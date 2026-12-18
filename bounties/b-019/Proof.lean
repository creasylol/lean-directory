import LeanBunker.Action

open LeanSVM

private theorem bind_ok {α β : Type} {m : SolanaM α} {f : α → SolanaM β}
    {s s' : SvmState} {a : β} (h : (m >>= f) s = .ok a s') :
    ∃ b s'', m s = .ok b s'' ∧ f b s'' = .ok a s' := by
  change (match m s with | .ok b s'' => f b s'' | .err c s'' => .err c s'') = .ok a s' at h
  cases hm : m s with
  | err c s'' => rw [hm] at h; cases h
  | ok b s'' => exact ⟨b, s'', rfl, by rw [hm] at h; exact h⟩

private theorem require_ok {c : Bool} {e : UInt64} {s s' : SvmState}
    (h : SolanaM.require c e s = .ok () s') : c = true ∧ s = s' := by
  unfold SolanaM.require at h
  cases hc : c with
  | false => simp [hc, SolanaM.fail] at h
  | true =>
      simp [hc, SolanaM.pure] at h
      exact ⟨rfl, h⟩

private theorem takeOpt_spec {p len off size : UInt64} {s s' : SvmState}
    {present : Bool} {voff next : UInt64}
    (h : LeanBunker.Action.takeOpt p len off size s = .ok (present, voff, next) s') :
    s' = s ∧ s.readU8 (p + off) = (if present then 1 else 0) ∧
      next = off + 1 + (if present then size else 0) ∧
      voff = (if present then off + 1 else 0) := by
  unfold LeanBunker.Action.takeOpt at h
  obtain ⟨_, s1, h1, h⟩ := bind_ok h
  obtain ⟨-, rfl⟩ := require_ok h1
  obtain ⟨flag, s2, h2, h⟩ := bind_ok h
  have hflag : flag = s.readU8 (p + off) ∧ s2 = s := by
    simp [LeanSVM.loadU8, LeanSVM.rawLoadU8] at h2
    exact ⟨h2.1.symm, h2.2.symm⟩
  obtain ⟨hflageq, hs2⟩ := hflag
  subst hflageq
  by_cases hf : (s.readU8 (p + off) == 0) = true
  · rw [ite_eq_left hf] at h
    simp at h
    obtain ⟨⟨hpres, hvoff, hnext⟩, hs'⟩ := h
    subst hpres; subst hvoff; subst hnext
    have : s.readU8 (p + off) = 0 := beq_iff_eq.mp hf
    exact ⟨hs'.trans hs2, by simp [this], by simp, by simp⟩
  · rw [ite_eq_right hf] at h
    obtain ⟨_, s3, h3, h⟩ := bind_ok h
    obtain ⟨hreq, rfl⟩ := require_ok h3
    simp at h
    obtain ⟨⟨hpres, hvoff, hnext⟩, hs'⟩ := h
    subst hpres; subst hvoff; subst hnext
    have hflag1 : s.readU8 (p + off) = 1 := by
      have := hreq
      simp only [Bool.and_eq_true, beq_iff_eq] at this
      exact this.1
    exact ⟨hs'.trans hs2, by simp [hflag1], by simp, by simp⟩

private theorem map_ok {α β : Type} {f : α → β} {m : SolanaM α}
    {s s' : SvmState} {a : β} (h : (f <$> m) s = .ok a s') :
    ∃ b, m s = .ok b s' ∧ f b = a := by
  cases hm : m s with
  | err c s'' =>
      simp [Functor.map, hm, SolanaM.bind] at h
  | ok b s'' =>
      simp [Functor.map, hm, SolanaM.bind, SolanaM.pure] at h
      obtain ⟨h1, h2⟩ := h
      exact ⟨b, by rw [h2], h1⟩

open LeanSVM in
theorem LeanBunker.Action.decode_ok_exact_layout (p len : UInt64) (s s' : SvmState)
    (a : LeanBunker.ActionView) (h : LeanBunker.Action.decode p len s = .ok a s') :
    (a.tag = 0 ∧ len = 73) ∨ (a.tag = 1 ∧ len = 65) ∨
    (a.tag = 2 ∧
      s.readU8 (p + 33) = (if a.hasUnixTs then 1 else 0) ∧
      s.readU8 (p + 34 + (if a.hasUnixTs then 8 else 0)) = (if a.hasEpoch then 1 else 0) ∧
      s.readU8 (p + 35 + (if a.hasUnixTs then 8 else 0) + (if a.hasEpoch then 8 else 0)) =
        (if a.hasCustodian then 1 else 0) ∧
      len = 36 + (if a.hasUnixTs then 8 else 0) + (if a.hasEpoch then 8 else 0) +
        (if a.hasCustodian then 32 else 0)) ∨
    (a.tag = 3 ∧ len = 899) ∨ (a.tag = 4 ∧ len = 2) := by
  unfold LeanBunker.Action.decode at h
  obtain ⟨_, s1, h1, h⟩ := bind_ok h
  obtain ⟨-, rfl⟩ := require_ok h1
  obtain ⟨tag, s2, h2, h⟩ := bind_ok h
  have htag : tag = s.readU8 p ∧ s2 = s := by
    simp [LeanSVM.loadU8, LeanSVM.rawLoadU8] at h2
    exact ⟨h2.1.symm, h2.2.symm⟩
  obtain ⟨htageq, hs2⟩ := htag
  subst htageq
  rw [hs2] at h
  by_cases h0 : (s.readU8 p == LeanBunker.Action.TAG_WITHDRAW) = true
  · rw [ite_eq_left h0] at h
    obtain ⟨_, s3, h3, h⟩ := bind_ok h
    obtain ⟨hreq, rfl⟩ := require_ok h3
    obtain ⟨lamports, s4, h4, h⟩ := bind_ok h
    simp at h
    obtain ⟨ha, -⟩ := h
    subst ha
    exact Or.inl ⟨beq_iff_eq.mp h0, beq_iff_eq.mp hreq⟩
  rw [ite_eq_right h0] at h
  by_cases h1 : (s.readU8 p == LeanBunker.Action.TAG_AUTHORIZE_WITHDRAWER) = true
  · rw [ite_eq_left h1] at h
    obtain ⟨_, s3, h3, h⟩ := bind_ok h
    obtain ⟨hreq, rfl⟩ := require_ok h3
    simp at h
    obtain ⟨ha, -⟩ := h
    subst ha
    exact Or.inr (Or.inl ⟨beq_iff_eq.mp h1, beq_iff_eq.mp hreq⟩)
  rw [ite_eq_right h1] at h
  by_cases h2c : (s.readU8 p == LeanBunker.Action.TAG_SET_LOCKUP) = true
  · rw [ite_eq_left h2c] at h
    obtain ⟨⟨hasUnixTs, tsOff, o1⟩, s3, h3, h⟩ := bind_ok h
    obtain ⟨hs3, hflag1, ho1, -⟩ := takeOpt_spec h3
    rw [hs3] at h
    obtain ⟨⟨hasEpoch, epOff, o2⟩, s4, h4, h⟩ := bind_ok h
    obtain ⟨hs4, hflag2, ho2, -⟩ := takeOpt_spec h4
    rw [hs4] at h
    obtain ⟨⟨hasCustodian, cuOff, o3⟩, s5, h5, h⟩ := bind_ok h
    obtain ⟨hs5, hflag3, ho3, -⟩ := takeOpt_spec h5
    rw [hs5] at h
    obtain ⟨_, s6, h6, h⟩ := bind_ok h
    obtain ⟨hreq, rfl⟩ := require_ok h6
    clear hs3 hs4 hs5
    cases hu : hasUnixTs <;> cases he : hasEpoch <;> cases hc : hasCustodian <;>
      (try rw [map_eq_pure_bind] at h) <;> simp [hu, he, SolanaM.bind, SolanaM.pure, LeanSVM.loadU64, LeanSVM.rawLoadU64] at h <;>
      (first | obtain ⟨ha, -⟩ := h | obtain ⟨_, -, ha⟩ := map_ok h | (obtain ⟨_, _, -, h⟩ := bind_ok h; obtain ⟨_, -, ha⟩ := map_ok h)) <;> subst_vars <;>
      simp only [Bool.false_eq_true, ↓reduceIte] at hflag1 hflag2 hflag3 ⊢ <;>
      refine Or.inr (Or.inr (Or.inl ⟨beq_iff_eq.mp h2c, hflag1, ?_, ?_, ?_⟩))
    all_goals
      first
        | simpa using hflag2
        | simpa using hflag3
        | simpa using (beq_iff_eq.mp hreq).symm
        | (simp only [UInt64.add_assoc] at hflag2 ⊢; simpa using hflag2)
        | (simp only [UInt64.add_assoc] at hflag3 ⊢; simpa using hflag3)
  rw [ite_eq_right h2c] at h
  by_cases h3c : (s.readU8 p == LeanBunker.Action.TAG_REPLACE_KEY) = true
  · rw [ite_eq_left h3c] at h
    obtain ⟨_, s3, h3, h⟩ := bind_ok h
    obtain ⟨hreq, rfl⟩ := require_ok h3
    obtain ⟨index, s4, h4, h⟩ := bind_ok h
    simp at h
    obtain ⟨ha, -⟩ := h
    subst ha
    have hlen : len = 899 := by
      have := beq_iff_eq.mp hreq
      simp [LeanBunker.Action.REPLACE_KEY_LEN, LeanBunker.RAW_PUBKEY_LEN] at this
      omega
    exact Or.inr (Or.inr (Or.inr (Or.inl ⟨beq_iff_eq.mp h3c, hlen⟩)))
  rw [ite_eq_right h3c] at h
  by_cases h4c : (s.readU8 p == LeanBunker.Action.TAG_SET_THRESHOLD) = true
  · rw [ite_eq_left h4c] at h
    obtain ⟨_, s3, h3, h⟩ := bind_ok h
    obtain ⟨hreq, rfl⟩ := require_ok h3
    obtain ⟨threshold, s4, h4, h⟩ := bind_ok h
    simp at h
    obtain ⟨ha, -⟩ := h
    subst ha
    exact Or.inr (Or.inr (Or.inr (Or.inr ⟨beq_iff_eq.mp h4c, beq_iff_eq.mp hreq⟩)))
  rw [ite_eq_right h4c] at h
  simp [SolanaM.fail] at h
