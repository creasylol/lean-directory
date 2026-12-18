import FoundraSpendQuota

open LeanSVM LeanSVM.Verify Foundra.SpendQuota

/-- A computation frames the 72-byte span at `base`: whatever its outcome
(success or failure), every byte outside the span is unchanged. -/
private def Frame (base : Ptr) {α} (m : SolanaM α) : Prop :=
  ∀ s result addr, base.toNat + 72 ≤ 2 ^ 64 →
    (addr.toNat < base.toNat ∨ base.toNat + 72 ≤ addr.toNat) →
    ((∃ a, m s = .ok a result) ∨ (∃ c, m s = .err c result)) →
    result.readU8 addr = s.readU8 addr

private theorem frame_bind {base : Ptr} {α β} {m : SolanaM α} {f : α → SolanaM β}
    (hm : Frame base m) (hf : ∀ a, Frame base (f a)) : Frame base (m >>= f) := by
  intro s result addr fits outside outcome
  have hbind : (∃ b, SolanaM.bind m f s = .ok b result) ∨
      ∃ c, SolanaM.bind m f s = .err c result := outcome
  unfold SolanaM.bind at hbind
  cases hms : m s with
  | ok a st =>
    rw [hms] at hbind
    have hstep : result.readU8 addr = st.readU8 addr := by
      apply hf a st result addr fits outside
      rcases hbind with ⟨b, h⟩ | ⟨c, h⟩
      · exact Or.inl ⟨b, h⟩
      · exact Or.inr ⟨c, h⟩
    have hfirst : st.readU8 addr = s.readU8 addr :=
      hm s st addr fits outside (Or.inl ⟨a, hms⟩)
    rw [hstep, hfirst]
  | err c st =>
    rw [hms] at hbind
    rcases hbind with ⟨b, h⟩ | ⟨c', h⟩
    · cases h
    · cases h
      exact hm s result addr fits outside (Or.inr ⟨c, hms⟩)

private theorem frame_pure {base : Ptr} {α} (a : α) :
    Frame base (Pure.pure a : SolanaM α) := by
  intro s result addr _ _ outcome
  rcases outcome with ⟨b, h⟩ | ⟨c, h⟩ <;> cases h <;> rfl

private theorem frame_fail {base : Ptr} {α} (code : UInt64) :
    Frame base (SolanaM.fail code : SolanaM α) := by
  intro s result addr _ _ outcome
  rcases outcome with ⟨b, h⟩ | ⟨c, h⟩ <;> cases h <;> rfl

private theorem frame_require {base : Ptr} (cond : Bool) (code : UInt64) :
    Frame base (SolanaM.require cond code) := by
  unfold SolanaM.require
  split
  · exact frame_pure _
  · exact frame_fail _

private theorem frame_rawLoadU8 {base : Ptr} (p : Ptr) : Frame base (rawLoadU8 p) := by
  intro s result addr _ _ outcome
  rcases outcome with ⟨b, h⟩ | ⟨c, h⟩ <;> cases h <;> rfl

private theorem frame_rawLoadU64 {base : Ptr} (p : Ptr) : Frame base (rawLoadU64 p) := by
  intro s result addr _ _ outcome
  rcases outcome with ⟨b, h⟩ | ⟨c, h⟩ <;> cases h <;> rfl

private theorem frame_store {base off : Ptr} (hoff : off.toNat ≤ 64) (v : UInt64) :
    Frame base (rawStoreU64 (base + off) v) := by
  intro s result addr fits outside outcome
  rcases outcome with ⟨b, h⟩ | ⟨c, h⟩
  · cases h
    have hlt1 : base.toNat + off.toNat < 2 ^ 64 := by omega
    have hptr : (base + off).toNat = base.toNat + off.toNat :=
      u64_add_toNat_noWrap hlt1
    have hne : ∀ k : UInt64, k.toNat ≤ 7 → addr ≠ (base + off) + k := by
      intro k hk heq
      have hlt : (base + off).toNat + k.toNat < 2 ^ 64 := by
        rw [hptr]; omega
      have haddr : addr.toNat = base.toNat + off.toNat + k.toNat := by
        rw [heq, u64_add_toNat_noWrap hlt, hptr]
      rcases outside with hlt' | hge <;> omega
    have hne0 : addr ≠ base + off := by
      have h := hne 0 (by decide)
      rwa [UInt64.add_zero] at h
    have hne1 : addr ≠ base + off + 1 := hne 1 (by decide)
    have hne2 : addr ≠ base + off + 2 := hne 2 (by decide)
    have hne3 : addr ≠ base + off + 2 + 1 := by
      have h := hne 3 (by decide)
      rw [UInt64.add_assoc (base + off) 2 1]; exact h
    have hne4 : addr ≠ base + off + 4 := hne 4 (by decide)
    have hne5 : addr ≠ base + off + 4 + 1 := by
      have h := hne 5 (by decide)
      rw [UInt64.add_assoc (base + off) 4 1]; exact h
    have hne6 : addr ≠ base + off + 4 + 2 := by
      have h := hne 6 (by decide)
      rw [UInt64.add_assoc (base + off) 4 2]; exact h
    have hne7 : addr ≠ base + off + 4 + 2 + 1 := by
      have h := hne 7 (by decide)
      rw [UInt64.add_assoc (base + off) 4 2, UInt64.add_assoc (base + off) (4 + 2) 1]
      exact h
    unfold SvmState.readU8 SvmState.writeU64 SvmState.writeU32 SvmState.writeU16
      SvmState.writeU8
    simp [hne0, hne1, hne2, hne3, hne4, hne5, hne6, hne7]
  · cases h

private theorem frame_writeData {quota : AccountView} {off : Ptr}
    (hoff : off.toNat ≤ 64) (v : UInt64) :
    Frame (AccountView.dataPtr quota) (AccountView.writeDataU64 quota off v) := by
  unfold AccountView.writeDataU64 AccountView.dataPtr
  have hptr : quota + (ABI.accDataOffset + off) = quota + ABI.accDataOffset + off :=
    (UInt64.add_assoc quota ABI.accDataOffset off).symm
  rw [hptr]
  exact frame_store hoff v

private theorem frame_nextCursor {base : Ptr} (acc : AccountView) :
    Frame base (AccountView.nextCursor acc) := by
  unfold AccountView.nextCursor
  refine frame_bind (frame_rawLoadU8 _) (fun dup => ?_)
  split
  · exact frame_bind (frame_rawLoadU64 _) (fun _ => frame_pure _)
  · exact frame_pure _

private theorem frame_skipAccounts {base : Ptr} (cursor : Ptr) (remaining : UInt64) :
    Frame base (Input.skipAccounts cursor remaining) := by
  induction cursor, remaining using Input.skipAccounts.induct with
  | case1 cursor =>
    unfold Input.skipAccounts
    simp only [↓reduceDIte]
    exact frame_pure _
  | case2 cursor remaining h ih =>
    unfold Input.skipAccounts
    simp only [h, ↓reduceDIte]
    exact frame_bind (frame_nextCursor _) (fun next => ih next)

private theorem frame_parse2 {base : Ptr} (input : Ptr) :
    Frame base (Input.parse2 input) := by
  unfold Input.parse2 Input.numAccounts
  refine frame_bind (frame_rawLoadU64 _) (fun n => ?_)
  refine frame_bind (frame_require _ _) (fun _ => ?_)
  refine frame_bind (frame_nextCursor _) (fun acc1 => ?_)
  refine frame_bind (frame_nextCursor _) (fun after1 => ?_)
  refine frame_bind (frame_skipAccounts _ _) (fun after => ?_)
  refine frame_bind (frame_rawLoadU64 _) (fun ixLen => ?_)
  exact frame_pure _

private theorem nextCursor_ok_state {acc : AccountView} {s s' : SvmState} {p : Ptr}
    (h : AccountView.nextCursor acc s = .ok p s') : s' = s := by
  unfold AccountView.nextCursor at h
  simp only [bind_ok_iff, rawLoadU8_ok_iff] at h
  obtain ⟨dup, s1, ⟨-, rfl⟩, h⟩ := h
  split at h
  · obtain ⟨dlen, s2, ⟨-, rfl⟩, -, rfl⟩ := h; rfl
  · obtain ⟨-, rfl⟩ := h; rfl

private theorem skipAccounts_ok_state {cursor : Ptr} {remaining : UInt64}
    {s s' : SvmState} {p : Ptr}
    (h : Input.skipAccounts cursor remaining s = .ok p s') : s' = s := by
  induction cursor, remaining using Input.skipAccounts.induct generalizing s s' p with
  | case1 cursor =>
    unfold Input.skipAccounts at h
    simp only [↓reduceDIte, pure_ok_iff] at h
    exact h.2
  | case2 cursor remaining hne ih =>
    unfold Input.skipAccounts at h
    simp only [hne, ↓reduceDIte, bind_ok_iff] at h
    obtain ⟨next, s1, hnext, hrest⟩ := h
    rw [nextCursor_ok_state hnext] at hrest
    exact ih next hrest

private theorem parse2_ok_fst {input : Ptr} {state s' : SvmState}
    {parsed : AccountView × AccountView × ByteSlice × Ptr}
    (h : Input.parse2 input state = .ok parsed s') :
    parsed.1 = Input.firstAccount input ∧ s' = state := by
  unfold Input.parse2 Input.numAccounts at h
  simp only [bind_ok_iff, rawLoadU64_ok_iff, require_ok_iff, pure_ok_iff] at h
  obtain ⟨n, s1, ⟨hn, hs1⟩, -, s2, ⟨⟨-, hs2⟩, acc1, s3, hacc1, after1, s4, hafter1,
    after, s5, hskip, ixLen, s6, ⟨-, hs6⟩, hparsed, hs'⟩⟩ := h
  subst hs1; subst hs2; subst hs6; subst hs'
  rw [nextCursor_ok_state hacc1] at hafter1
  rw [nextCursor_ok_state hafter1] at hskip
  rw [skipAccounts_ok_state hskip]
  subst hparsed
  exact ⟨rfl, rfl⟩

private theorem frame_parse2_bind {base input : Ptr}
    {rest : AccountView × AccountView × ByteSlice × Ptr → SolanaM Unit}
    (h : ∀ authority ix pid,
      Frame base (rest (Input.firstAccount input, authority, ix, pid))) :
    Frame base (Input.parse2 input >>= rest) := by
  intro s result addr fits outside outcome
  have hbind : SolanaM.bind (Input.parse2 input) rest s = .ok () result ∨
      ∃ c, SolanaM.bind (Input.parse2 input) rest s = .err c result := by
    rcases outcome with ⟨a, hh⟩ | ⟨c, hh⟩
    · exact Or.inl (by cases a; exact hh)
    · exact Or.inr ⟨c, hh⟩
  unfold SolanaM.bind at hbind
  clear outcome
  cases hp : Input.parse2 input s with
  | err c st =>
    rw [hp] at hbind
    rcases hbind with hh | ⟨c', hh⟩
    · cases hh
    · cases hh
      exact frame_parse2 input s result addr fits outside (Or.inr ⟨c, hp⟩)
  | ok parsed st =>
    rw [hp] at hbind
    obtain ⟨hfst, hst⟩ := parse2_ok_fst hp
    obtain ⟨quota, authority, ix, pid⟩ := parsed
    simp only at hfst
    subst hfst
    subst hst
    apply h authority ix pid st result addr fits outside
    rcases hbind with hh | ⟨c, hh⟩
    · exact Or.inl ⟨(), hh⟩
    · exact Or.inr ⟨c, hh⟩

private theorem frame_requireNonDup {base : Ptr} (acc : AccountView) :
    Frame base (AccountView.requireNonDup acc) := by
  unfold AccountView.requireNonDup
  exact frame_bind (frame_rawLoadU8 _) (fun _ => frame_require _ _)

private theorem frame_requireWritable {base : Ptr} (acc : AccountView) :
    Frame base (AccountView.requireWritable acc) := by
  unfold AccountView.requireWritable AccountView.isWritable
  exact frame_bind (frame_bind (frame_rawLoadU8 _) (fun _ => frame_pure _))
    (fun _ => frame_require _ _)

private theorem frame_requireSigner {base : Ptr} (acc : AccountView) :
    Frame base (AccountView.requireSigner acc) := by
  unfold AccountView.requireSigner AccountView.isSigner
  exact frame_bind (frame_bind (frame_rawLoadU8 _) (fun _ => frame_pure _))
    (fun _ => frame_require _ _)

private theorem frame_pubkeyEq {base : Ptr} (p1 p2 : Ptr) :
    Frame base (pubkeyEq p1 p2) := by
  unfold pubkeyEq
  refine frame_bind (frame_rawLoadU64 _) (fun a0 => ?_)
  refine frame_bind (frame_rawLoadU64 _) (fun b0 => ?_)
  split
  · exact frame_pure _
  refine frame_bind (frame_rawLoadU64 _) (fun a1 => ?_)
  refine frame_bind (frame_rawLoadU64 _) (fun b1 => ?_)
  split
  · exact frame_pure _
  refine frame_bind (frame_rawLoadU64 _) (fun a2 => ?_)
  refine frame_bind (frame_rawLoadU64 _) (fun b2 => ?_)
  split
  · exact frame_pure _
  refine frame_bind (frame_rawLoadU64 _) (fun a3 => ?_)
  refine frame_bind (frame_rawLoadU64 _) (fun b3 => ?_)
  exact frame_pure _

private theorem frame_requireKeyEq {base : Ptr} (p1 p2 : Ptr) (err : UInt64) :
    Frame base (requireKeyEq p1 p2 err) := by
  unfold requireKeyEq
  exact frame_bind (frame_pubkeyEq _ _) (fun _ => frame_require _ _)

private theorem frame_pubkeyCopy {base : Ptr} (src : Ptr) :
    Frame base (pubkeyCopy (base + 8) src) := by
  unfold pubkeyCopy
  refine frame_bind (frame_rawLoadU64 _) (fun w0 => ?_)
  refine frame_bind (frame_store (by decide) w0) (fun _ => ?_)
  refine frame_bind (frame_rawLoadU64 _) (fun w1 => ?_)
  have e16 : base + 8 + 8 = base + 16 := UInt64.add_assoc base 8 8
  rw [e16]
  refine frame_bind (frame_store (by decide) w1) (fun _ => ?_)
  refine frame_bind (frame_rawLoadU64 _) (fun w2 => ?_)
  have e24 : base + 8 + 16 = base + 24 := UInt64.add_assoc base 8 16
  rw [e24]
  refine frame_bind (frame_store (by decide) w2) (fun _ => ?_)
  refine frame_bind (frame_rawLoadU64 _) (fun w3 => ?_)
  have e32 : base + 8 + 24 = base + 32 := UInt64.add_assoc base 8 24
  rw [e32]
  exact frame_store (by decide) w3

private theorem frame_initializeQuota (quota authority : AccountView)
    (budget perRequest : UInt64) :
    Frame (AccountView.dataPtr quota) (initializeQuota quota authority budget perRequest) := by
  unfold initializeQuota AccountView.readDataU64
  refine frame_bind (frame_requireSigner _) (fun _ => ?_)
  refine frame_bind (frame_rawLoadU64 _) (fun version => ?_)
  refine frame_bind (frame_require _ _) (fun _ => ?_)
  refine frame_bind (frame_require _ _) (fun _ => ?_)
  refine frame_bind (frame_pubkeyCopy _) (fun _ => ?_)
  refine frame_bind (frame_writeData (by decide) budget) (fun _ => ?_)
  refine frame_bind (frame_writeData (by decide) perRequest) (fun _ => ?_)
  refine frame_bind (frame_writeData (by decide) 0) (fun _ => ?_)
  refine frame_bind (frame_writeData (by decide) 1) (fun _ => ?_)
  exact frame_writeData (by decide) 1

private theorem frame_reserve {base : Ptr}
    (budget perRequest reserved expected sequence amount : UInt64) :
    Frame base (reserve budget perRequest reserved expected sequence amount) := by
  unfold reserve
  dsimp only
  split
  · exact frame_fail _
  split
  · exact frame_fail _
  split
  · exact frame_fail _
  split
  · exact frame_fail _
  · exact frame_pure _

private theorem frame_reserveQuota (quota authority : AccountView)
    (sequence amount : UInt64) :
    Frame (AccountView.dataPtr quota) (reserveQuota quota authority sequence amount) := by
  unfold reserveQuota AccountView.readDataU64
  refine frame_bind (frame_rawLoadU64 _) (fun version => ?_)
  refine frame_bind (frame_require _ _) (fun _ => ?_)
  refine frame_bind (frame_requireKeyEq _ _ _) (fun _ => ?_)
  refine frame_bind (frame_rawLoadU64 _) (fun budget => ?_)
  refine frame_bind (frame_rawLoadU64 _) (fun perRequest => ?_)
  refine frame_bind (frame_rawLoadU64 _) (fun reserved => ?_)
  refine frame_bind (frame_rawLoadU64 _) (fun expected => ?_)
  refine frame_bind (frame_reserve _ _ _ _ _ _) (fun vals => ?_)
  refine frame_bind (frame_writeData (by decide) vals.1) (fun _ => ?_)
  exact frame_writeData (by decide) vals.2

private theorem frame_entrypoint (input : Ptr) :
    Frame (AccountView.dataPtr (Input.firstAccount input)) (entrypoint input) := by
  unfold entrypoint Input.numAccounts AccountView.dataLen loadU64
  refine frame_bind (frame_rawLoadU64 _) (fun count => ?_)
  refine frame_bind (frame_require _ _) (fun _ => ?_)
  refine frame_parse2_bind (fun authority ix programId => ?_)
  refine frame_bind (frame_require _ _) (fun _ => ?_)
  refine frame_bind (frame_requireNonDup _) (fun _ => ?_)
  refine frame_bind (frame_requireNonDup _) (fun _ => ?_)
  refine frame_bind (frame_requireWritable _) (fun _ => ?_)
  refine frame_bind (frame_requireSigner _) (fun _ => ?_)
  refine frame_bind (frame_requireKeyEq _ _ _) (fun _ => ?_)
  refine frame_bind (frame_rawLoadU64 _) (fun size => ?_)
  refine frame_bind (frame_require _ _) (fun _ => ?_)
  refine frame_bind (frame_rawLoadU64 _) (fun operation => ?_)
  refine frame_bind (frame_rawLoadU64 _) (fun first => ?_)
  refine frame_bind (frame_rawLoadU64 _) (fun second => ?_)
  split
  · exact frame_initializeQuota _ _ _ _
  split
  · exact frame_reserveQuota _ _ _ _
  · exact frame_fail _

open LeanSVM LeanSVM.Verify in
theorem Foundra.SpendQuota.entrypoint_writes_only_quota_data (input : Ptr) (state result : SvmState)
    (fits : (AccountView.dataPtr (Input.firstAccount input)).toNat + 72 ≤ 2 ^ 64)
    (accepted : SolanaM.runEntry (entrypoint input) state = (0, result))
    (addr : UInt64)
    (outside : addr.toNat < (AccountView.dataPtr (Input.firstAccount input)).toNat ∨
      (AccountView.dataPtr (Input.firstAccount input)).toNat + 72 ≤ addr.toNat) :
    result.readU8 addr = state.readU8 addr := by
  apply frame_entrypoint input state result addr fits outside
  cases hm : Foundra.SpendQuota.entrypoint input state with
  | ok u st =>
    unfold SolanaM.runEntry at accepted
    rw [hm] at accepted
    cases accepted
    exact Or.inl ⟨u, rfl⟩
  | err c st =>
    unfold SolanaM.runEntry at accepted
    rw [hm] at accepted
    cases accepted
    exact Or.inr ⟨0, rfl⟩
