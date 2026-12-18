import FoundraSpendQuota

open LeanSVM LeanSVM.Verify Foundra.SpendQuota

/-- Every error this computation can raise has a nonzero code. -/
private def ErrNZ {α} (m : SolanaM α) : Prop :=
  ∀ s c s', m s = .err c s' → c ≠ 0

private theorem errNZ_bind {α β} {m : SolanaM α} {f : α → SolanaM β}
    (hm : ErrNZ m) (hf : ∀ a, ErrNZ (f a)) : ErrNZ (m >>= f) := by
  intro s c s' h
  have h2 : SolanaM.bind m f s = .err c s' := h
  unfold SolanaM.bind at h2
  cases hms : m s with
  | ok a st =>
    rw [hms] at h2
    exact hf a st c s' h2
  | err cc stt =>
    rw [hms] at h2
    cases h2
    exact hm s c s' hms

private theorem errNZ_pure {α} (a : α) : ErrNZ (Pure.pure a : SolanaM α) := by
  intro s c s' h; cases h

private theorem errNZ_fail {α} {code : UInt64} (h : code ≠ 0) :
    ErrNZ (SolanaM.fail code : SolanaM α) := by
  intro s c s' hh; cases hh; exact h

private theorem errNZ_require {cond : Bool} {code : UInt64} (h : code ≠ 0) :
    ErrNZ (SolanaM.require cond code) := by
  unfold SolanaM.require
  split
  · exact errNZ_pure _
  · exact errNZ_fail h

private theorem errNZ_rawLoadU8 (p : Ptr) : ErrNZ (rawLoadU8 p) := by
  intro s c s' h; cases h

private theorem errNZ_rawLoadU64 (p : Ptr) : ErrNZ (rawLoadU64 p) := by
  intro s c s' h; cases h

private theorem errNZ_rawStoreU64 (p : Ptr) (v : UInt64) : ErrNZ (rawStoreU64 p v) := by
  intro s c s' h; cases h

private theorem errNZ_nextCursor (acc : AccountView) :
    ErrNZ (AccountView.nextCursor acc) := by
  unfold AccountView.nextCursor
  refine errNZ_bind (errNZ_rawLoadU8 _) (fun dup => ?_)
  split
  · exact errNZ_bind (errNZ_rawLoadU64 _) (fun _ => errNZ_pure _)
  · exact errNZ_pure _

private theorem errNZ_skipAccounts (cursor : Ptr) (remaining : UInt64) :
    ErrNZ (Input.skipAccounts cursor remaining) := by
  induction cursor, remaining using Input.skipAccounts.induct with
  | case1 cursor =>
    unfold Input.skipAccounts
    simp only [↓reduceDIte]
    exact errNZ_pure _
  | case2 cursor remaining h ih =>
    unfold Input.skipAccounts
    simp only [h, ↓reduceDIte]
    exact errNZ_bind (errNZ_nextCursor _) (fun next => ih next)

private theorem errNZ_parse2 (input : Ptr) : ErrNZ (Input.parse2 input) := by
  unfold Input.parse2 Input.numAccounts
  refine errNZ_bind (errNZ_rawLoadU64 _) (fun n => ?_)
  refine errNZ_bind (errNZ_require (by decide)) (fun _ => ?_)
  refine errNZ_bind (errNZ_nextCursor _) (fun acc1 => ?_)
  refine errNZ_bind (errNZ_nextCursor _) (fun after1 => ?_)
  refine errNZ_bind (errNZ_skipAccounts _ _) (fun after => ?_)
  refine errNZ_bind (errNZ_rawLoadU64 _) (fun ixLen => ?_)
  exact errNZ_pure _

private theorem errNZ_requireNonDup (acc : AccountView) :
    ErrNZ (AccountView.requireNonDup acc) := by
  unfold AccountView.requireNonDup
  exact errNZ_bind (errNZ_rawLoadU8 _) (fun _ => errNZ_require (by decide))

private theorem errNZ_requireWritable (acc : AccountView) :
    ErrNZ (AccountView.requireWritable acc) := by
  unfold AccountView.requireWritable AccountView.isWritable
  exact errNZ_bind (errNZ_bind (errNZ_rawLoadU8 _) (fun _ => errNZ_pure _))
    (fun _ => errNZ_require (by decide))

private theorem errNZ_requireSigner (acc : AccountView) :
    ErrNZ (AccountView.requireSigner acc) := by
  unfold AccountView.requireSigner AccountView.isSigner
  exact errNZ_bind (errNZ_bind (errNZ_rawLoadU8 _) (fun _ => errNZ_pure _))
    (fun _ => errNZ_require (by decide))

private theorem errNZ_pubkeyEq (p1 p2 : Ptr) : ErrNZ (pubkeyEq p1 p2) := by
  unfold pubkeyEq
  refine errNZ_bind (errNZ_rawLoadU64 _) (fun a0 => ?_)
  refine errNZ_bind (errNZ_rawLoadU64 _) (fun b0 => ?_)
  split
  · exact errNZ_pure _
  refine errNZ_bind (errNZ_rawLoadU64 _) (fun a1 => ?_)
  refine errNZ_bind (errNZ_rawLoadU64 _) (fun b1 => ?_)
  split
  · exact errNZ_pure _
  refine errNZ_bind (errNZ_rawLoadU64 _) (fun a2 => ?_)
  refine errNZ_bind (errNZ_rawLoadU64 _) (fun b2 => ?_)
  split
  · exact errNZ_pure _
  refine errNZ_bind (errNZ_rawLoadU64 _) (fun a3 => ?_)
  refine errNZ_bind (errNZ_rawLoadU64 _) (fun b3 => ?_)
  exact errNZ_pure _

private theorem errNZ_requireKeyEq (p1 p2 : Ptr) (err : UInt64) (h : err ≠ 0) :
    ErrNZ (requireKeyEq p1 p2 err) := by
  unfold requireKeyEq
  exact errNZ_bind (errNZ_pubkeyEq _ _) (fun _ => errNZ_require h)

private theorem errNZ_pubkeyCopy (dst src : Ptr) : ErrNZ (pubkeyCopy dst src) := by
  unfold pubkeyCopy
  refine errNZ_bind (errNZ_rawLoadU64 _) (fun w0 => ?_)
  refine errNZ_bind (errNZ_rawStoreU64 _ _) (fun _ => ?_)
  refine errNZ_bind (errNZ_rawLoadU64 _) (fun w1 => ?_)
  refine errNZ_bind (errNZ_rawStoreU64 _ _) (fun _ => ?_)
  refine errNZ_bind (errNZ_rawLoadU64 _) (fun w2 => ?_)
  refine errNZ_bind (errNZ_rawStoreU64 _ _) (fun _ => ?_)
  refine errNZ_bind (errNZ_rawLoadU64 _) (fun w3 => ?_)
  exact errNZ_rawStoreU64 _ _

private theorem errNZ_initializeQuota (quota authority : AccountView)
    (budget perRequest : UInt64) : ErrNZ (initializeQuota quota authority budget perRequest) := by
  unfold initializeQuota AccountView.readDataU64 AccountView.writeDataU64
  refine errNZ_bind (errNZ_requireSigner _) (fun _ => ?_)
  refine errNZ_bind (errNZ_rawLoadU64 _) (fun version => ?_)
  refine errNZ_bind (errNZ_require (by decide)) (fun _ => ?_)
  refine errNZ_bind (errNZ_require (by decide)) (fun _ => ?_)
  refine errNZ_bind (errNZ_pubkeyCopy _ _) (fun _ => ?_)
  refine errNZ_bind (errNZ_rawStoreU64 _ _) (fun _ => ?_)
  refine errNZ_bind (errNZ_rawStoreU64 _ _) (fun _ => ?_)
  refine errNZ_bind (errNZ_rawStoreU64 _ _) (fun _ => ?_)
  refine errNZ_bind (errNZ_rawStoreU64 _ _) (fun _ => ?_)
  exact errNZ_rawStoreU64 _ _

private theorem errNZ_reserve (budget perRequest reserved expected sequence amount : UInt64) :
    ErrNZ (reserve budget perRequest reserved expected sequence amount) := by
  unfold reserve
  dsimp only
  split
  · exact errNZ_fail (by decide)
  split
  · exact errNZ_fail (by decide)
  split
  · exact errNZ_fail (by decide)
  split
  · exact errNZ_fail (by decide)
  · exact errNZ_pure _

private theorem errNZ_reserveQuota (quota authority : AccountView)
    (sequence amount : UInt64) : ErrNZ (reserveQuota quota authority sequence amount) := by
  unfold reserveQuota AccountView.readDataU64 AccountView.writeDataU64
  refine errNZ_bind (errNZ_rawLoadU64 _) (fun version => ?_)
  refine errNZ_bind (errNZ_require (by decide)) (fun _ => ?_)
  refine errNZ_bind (errNZ_requireKeyEq _ _ _ (by decide)) (fun _ => ?_)
  refine errNZ_bind (errNZ_rawLoadU64 _) (fun budget => ?_)
  refine errNZ_bind (errNZ_rawLoadU64 _) (fun perRequest => ?_)
  refine errNZ_bind (errNZ_rawLoadU64 _) (fun reserved => ?_)
  refine errNZ_bind (errNZ_rawLoadU64 _) (fun expected => ?_)
  refine errNZ_bind (errNZ_reserve _ _ _ _ _ _) (fun _ => ?_)
  refine errNZ_bind (errNZ_rawStoreU64 _ _) (fun _ => ?_)
  exact errNZ_rawStoreU64 _ _

private theorem errNZ_entrypoint (input : Ptr) : ErrNZ (entrypoint input) := by
  unfold entrypoint Input.numAccounts AccountView.dataLen loadU64
  refine errNZ_bind (errNZ_rawLoadU64 _) (fun count => ?_)
  refine errNZ_bind (errNZ_require (by decide)) (fun _ => ?_)
  refine errNZ_bind (errNZ_parse2 _) (fun parsed => ?_)
  obtain ⟨quota, authority, ix, programId⟩ := parsed
  refine errNZ_bind (errNZ_require (by decide)) (fun _ => ?_)
  refine errNZ_bind (errNZ_requireNonDup _) (fun _ => ?_)
  refine errNZ_bind (errNZ_requireNonDup _) (fun _ => ?_)
  refine errNZ_bind (errNZ_requireWritable _) (fun _ => ?_)
  refine errNZ_bind (errNZ_requireSigner _) (fun _ => ?_)
  refine errNZ_bind (errNZ_requireKeyEq _ _ _ (by decide)) (fun _ => ?_)
  refine errNZ_bind (errNZ_rawLoadU64 _) (fun size => ?_)
  refine errNZ_bind (errNZ_require (by decide)) (fun _ => ?_)
  refine errNZ_bind (errNZ_rawLoadU64 _) (fun operation => ?_)
  refine errNZ_bind (errNZ_rawLoadU64 _) (fun first => ?_)
  refine errNZ_bind (errNZ_rawLoadU64 _) (fun second => ?_)
  split
  · exact errNZ_initializeQuota _ _ _ _
  split
  · exact errNZ_reserveQuota _ _ _ _
  · exact errNZ_fail (by decide)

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

private theorem parse2_ok {input authority : Ptr} {state s' : SvmState}
    {parsed : AccountView × AccountView × ByteSlice × Ptr}
    (second : AccountView.nextCursor (Input.firstAccount input) state = .ok authority state)
    (hcount : state.readU64 input = 2)
    (h : Input.parse2 input state = .ok parsed s') :
    parsed.1 = Input.firstAccount input ∧ parsed.2.1 = authority ∧ s' = state := by
  unfold Input.parse2 Input.numAccounts at h
  simp only [bind_ok_iff, rawLoadU64_ok_iff, require_ok_iff, pure_ok_iff] at h
  obtain ⟨n, s1, ⟨hn, hs1⟩, -, s2, ⟨⟨-, hs2⟩, acc1, s3, hacc1, after1, s4, hafter1,
    after, s5, hskip, ixLen, s6, ⟨-, hs6⟩, hparsed, hs'⟩⟩ := h
  subst hs1; subst hs2; subst hs6; subst hs'
  rw [second] at hacc1
  cases hacc1
  rw [nextCursor_ok_state hafter1] at hskip
  rw [skipAccounts_ok_state hskip]
  subst hparsed
  exact ⟨rfl, rfl, rfl⟩


open LeanSVM LeanSVM.Verify in
theorem Foundra.SpendQuota.entrypoint_reserve_signed_by_stored_authority (input authority : Ptr)
    (state result : SvmState)
    (second : AccountView.nextCursor (Input.firstAccount input) state = .ok authority state)
    (initialized : state.readU64 (AccountView.dataPtr (Input.firstAccount input)) = 1)
    (accepted : SolanaM.runEntry (entrypoint input) state = (0, result)) :
    state.readU8 (authority + ABI.accIsSignerOffset) ≠ 0 ∧
      readPubkey state (AccountView.dataPtr (Input.firstAccount input) + authorityOffset) =
        readPubkey state (AccountView.keyPtr authority) := by
  have h : entrypoint input state = .ok () result := by
    cases hm : entrypoint input state with
    | ok u st =>
      cases u
      have : SolanaM.runEntry (entrypoint input) state = (0, st) := by
        unfold SolanaM.runEntry; rw [hm]
      rw [accepted] at this
      cases this
      rfl
    | err cc st =>
      have hrun : SolanaM.runEntry (entrypoint input) state = (cc, st) := by
        unfold SolanaM.runEntry; rw [hm]
      rw [accepted] at hrun
      cases hrun
      exact absurd rfl (errNZ_entrypoint input state 0 result hm)
  unfold entrypoint at h
  rcases (bind_ok_iff ..).mp h with ⟨count, s1, hcount, hrest1⟩
  obtain ⟨hcountb, hs1⟩ := (rawLoadU64_ok_iff input count state s1).mp hcount
  rw [hs1] at hrest1
  rcases (bind_ok_iff ..).mp hrest1 with ⟨us2, s2, hreq, hrest2⟩
  obtain ⟨hreqb, hs2⟩ := (require_ok_iff _ _ _ _ _).mp hreq
  rw [hs2] at hrest2
  rcases (bind_ok_iff ..).mp hrest2 with ⟨parsed, s3, hparse, hrest3⟩
  rcases (bind_ok_iff ..).mp hrest3 with ⟨us4, s4, hix, hrest4⟩
  obtain ⟨-, hs4⟩ := (require_ok_iff _ _ _ _ _).mp hix
  rw [hs4] at hrest4
  rcases (bind_ok_iff ..).mp hrest4 with ⟨us5, s5, hnd1, hrest5⟩
  rcases (bind_ok_iff ..).mp hrest5 with ⟨us6, s6, hnd2, hrest6⟩
  rcases (bind_ok_iff ..).mp hrest6 with ⟨us7, s7, hw, hrest7⟩
  rcases (bind_ok_iff ..).mp hrest7 with ⟨us8, s8, hsign, hrest8⟩
  rcases (bind_ok_iff ..).mp hrest8 with ⟨us9, s9, howner, hrest9⟩
  rcases (bind_ok_iff ..).mp hrest9 with ⟨size, s10, hsize, hrest10⟩
  obtain ⟨hsizeb, hs10⟩ := (rawLoadU64_ok_iff _ size s9 s10).mp hsize
  rw [hs10] at hrest10
  rcases (bind_ok_iff ..).mp hrest10 with ⟨us11, s11, hreq2, hrest11⟩
  obtain ⟨-, hs11⟩ := (require_ok_iff _ _ _ _ _).mp hreq2
  rw [hs11] at hrest11
  rcases (bind_ok_iff ..).mp hrest11 with ⟨operation, s12, hop, hrest12⟩
  obtain ⟨hopb, hs12⟩ := (rawLoadU64_ok_iff _ operation s9 s12).mp hop
  rw [hs12] at hrest12
  rcases (bind_ok_iff ..).mp hrest12 with ⟨first, s13, hfirst, hrest13⟩
  obtain ⟨hfirstb, hs13⟩ := (rawLoadU64_ok_iff _ first s9 s13).mp hfirst
  rw [hs13] at hrest13
  rcases (bind_ok_iff ..).mp hrest13 with ⟨secondv, s14, hsecondv, hdispatch⟩
  obtain ⟨hsecondvb, hs14⟩ := (rawLoadU64_ok_iff _ secondv s9 s14).mp hsecondv
  rw [hs14] at hdispatch
  have hcount2 : SvmState.readU64 state input = 2 := by
    have hc : count = 2 := eq_of_beq hreqb
    rw [← hcountb, hc]
  obtain ⟨hquota, hauth, hs2⟩ := parse2_ok second hcount2 hparse
  have hs5 : s5 = s3 := (AccountView.requireNonDup_ok_iff parsed.fst _ s3 s5).mp hnd1 |>.2
  have hs6 : s6 = s5 := (AccountView.requireNonDup_ok_iff parsed.2.fst _ s5 s6).mp hnd2 |>.2
  have hs7 : s7 = s6 := (requireWritable_ok_iff parsed.fst _ s6 s7).mp hw |>.2
  have hsigner := (requireSigner_ok_iff parsed.2.fst _ s7 s8).mp hsign
  obtain ⟨-, hs9⟩ := (requireKeyEq_ok_iff parsed.fst.ownerPtr parsed.2.2.snd _ s8 s9).mp howner
  subst hs2; subst hs5; subst hs6; subst hs7; obtain ⟨hsigner, hs8⟩ := hsigner; subst hs8; subst hs9
  refine ⟨by rw [hauth] at hsigner; exact hsigner, ?_⟩
  split at hdispatch
  · -- initializeQuota cannot succeed on initialized quota
    have hrej := initializeQuotaRejectsInitialized parsed.fst parsed.2.fst first secondv s9
      (by rw [hquota, initialized]; decide)
    simp only [SolanaM.runEntry, hdispatch] at hrej
    exact absurd rfl hrej.1
  · split at hdispatch
    · -- reserveQuota: key equality check
      unfold reserveQuota at hdispatch
      rcases (bind_ok_iff ..).mp hdispatch with ⟨version, t1, hver, hrestA⟩
      obtain ⟨hverb, ht1⟩ := (rawLoadU64_ok_iff _ version s9 t1).mp hver
      rw [ht1] at hrestA
      rcases (bind_ok_iff ..).mp hrestA with ⟨uA, t2, hreqA, hrestB⟩
      obtain ⟨-, ht2⟩ := (require_ok_iff _ _ _ _ _).mp hreqA
      rw [ht2] at hrestB
      rcases (bind_ok_iff ..).mp hrestB with ⟨uB, t3, hkey, hrestC⟩
      obtain ⟨hkeyeq, -⟩ := (requireKeyEq_ok_iff _ _ _ s9 t3).mp hkey
      rwa [hquota, hauth] at hkeyeq
    · cases hdispatch
