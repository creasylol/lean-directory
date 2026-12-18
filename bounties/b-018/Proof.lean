import LeanMultisig.Model.Proofs

private def BountyInv (ms : LeanMultisig.Model.Multisig) (q : LeanMultisig.Model.Proposal) : Prop :=
  q.approved.Nodup ∧ q.rejected.Nodup ∧
    (∀ k, k ∈ q.approved → k ∉ q.rejected) ∧
    (∀ k ∈ q.approved, ms.memberHasPermission k .vote = true) ∧
    (∀ t : Int, q.status = .approved t → ms.threshold ≤ q.approved.length)

open LeanMultisig.Model in
theorem LeanMultisig.Model.approvedRun_threshold_distinct_voters
    (ms : Multisig) (multisigKey creator : Pubkey) (txIndex : Nat) (created : Int)
    (p0 p : Proposal) (votes : List (Bool × Pubkey × Int)) (ts : Int)
    (hcreate : proposalCreate ms multisigKey creator txIndex false created = .ok p0)
    (hrun : votes.foldlM (fun (q : Proposal) (v : Bool × Pubkey × Int) =>
        if v.1 then proposalApprove ms q v.2.1 v.2.2 else proposalReject ms q v.2.1 v.2.2)
        p0 = .ok p)
    (happ : p.status = .approved ts) :
    p.approved.Nodup ∧ (∀ k ∈ p.approved, ms.memberHasPermission k .vote = true) ∧
      ms.threshold ≤ p.approved.length := by
  -- Initial state from proposalCreate with draft = false.
  have hinit : BountyInv ms p0 := by
    unfold proposalCreate at hcreate
    split at hcreate; · cases hcreate
    split at hcreate; · cases hcreate
    split at hcreate; · cases hcreate
    split at hcreate; · cases hcreate
    cases hcreate
    refine ⟨by simp, by simp, by simp, by simp, ?_⟩
    intro t ht
    simp at ht
  -- One approve step preserves the invariant.
  have hstepA : ∀ (q q' : Proposal) (member : Pubkey) (now : Int),
      BountyInv ms q → proposalApprove ms q member now = .ok q' → BountyInv ms q' := by
    intro q q' member now hq h
    obtain ⟨hndA, hndR, hdisj, hvote, _⟩ := hq
    obtain ⟨h1, h2, h3⟩ :=
      LeanMultisig.Model.Proofs.proposalApprove_preserves_disjoint_and_nodup ms q q' member now hndA hndR hdisj h
    have hmem : q'.approved = insertKeySorted member q.approved := by
      unfold proposalApprove at h
      split at h; · cases h
      split at h; · cases h
      cases hst : q.status with
      | active _ =>
          rw [hst] at h
          dsimp only at h
          split at h; · cases h
          split at h; · cases h
          cases h
          rfl
      | _ => rw [hst] at h; cases h
    refine ⟨h1, h2, h3, ?_, ?_⟩
    · intro k hk
      rw [hmem, LeanMultisig.Model.Proofs.mem_insertKeySorted] at hk
      cases hk with
      | inl hkm =>
          subst hkm
          exact (LeanMultisig.Model.Proofs.proposalApprove_requires_vote ms q q' k now h).2
      | inr hk => exact hvote k hk
    · intro t ht
      exact LeanMultisig.Model.Proofs.proposalApprove_approved_implies_threshold ms q q' member now t h ht
  -- One reject step preserves the invariant; it can never produce Approved.
  have hstepR : ∀ (q q' : Proposal) (member : Pubkey) (now : Int),
      BountyInv ms q → proposalReject ms q member now = .ok q' → BountyInv ms q' := by
    intro q q' member now hq h
    obtain ⟨hndA, hndR, hdisj, hvote, _⟩ := hq
    obtain ⟨h1, h2, h3⟩ :=
      LeanMultisig.Model.Proofs.proposalReject_preserves_disjoint_and_nodup ms q q' member now hndA hndR hdisj h
    have hmem : q'.approved = removeKey member q.approved ∧
        ∀ t : Int, q'.status ≠ .approved t := by
      unfold proposalReject at h
      split at h; · cases h
      split at h; · cases h
      cases hst : q.status with
      | active _ =>
          rw [hst] at h
          dsimp only at h
          split at h; · cases h
          split at h; · cases h
          cases h
          refine ⟨rfl, ?_⟩
          intro t ht
          dsimp only at ht
          split at ht
          · cases ht
          · cases ht
      | _ => rw [hst] at h; cases h
    refine ⟨h1, h2, h3, ?_, ?_⟩
    · intro k hk
      rw [hmem.1] at hk
      exact hvote k (LeanMultisig.Model.Proofs.mem_removeKey_imp member k q.approved hk)
    · intro t ht
      exact absurd ht (hmem.2 t)
  -- Fold the invariant through the run.
  have hfold : ∀ (vs : List (Bool × Pubkey × Int)) (q q' : Proposal),
      BountyInv ms q →
      vs.foldlM (fun (r : Proposal) (v : Bool × Pubkey × Int) =>
        if v.1 then proposalApprove ms r v.2.1 v.2.2 else proposalReject ms r v.2.1 v.2.2)
        q = .ok q' →
      BountyInv ms q' := by
    intro vs
    induction vs with
    | nil =>
        intro q q' hq h
        simp only [List.foldlM_nil] at h
        have hqq : q = q' := Except.ok.inj h
        subst hqq
        exact hq
    | cons v vs ih =>
        intro q q' hq h
        rw [List.foldlM_cons] at h
        cases hv : (if v.1 then proposalApprove ms q v.2.1 v.2.2
            else proposalReject ms q v.2.1 v.2.2) with
        | error e =>
            rw [hv] at h
            cases h
        | ok q'' =>
            rw [hv] at h
            have hq'' : BountyInv ms q'' := by
              by_cases hb : v.1 = true
              · rw [ite_eq_left hb] at hv
                exact hstepA q q'' v.2.1 v.2.2 hq hv
              · have hb' : v.1 = false := by cases hvv : v.1 <;> simp_all
                rw [ite_eq_right (by simp [hb'])] at hv
                exact hstepR q q'' v.2.1 v.2.2 hq hv
            exact ih q'' q' hq'' h
  obtain ⟨h1, -, -, h4, h5⟩ := hfold votes p0 p hinit hrun
  exact ⟨h1, h4, h5 ts happ⟩
