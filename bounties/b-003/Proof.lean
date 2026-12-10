import LeanBunker.Model.Trace

namespace LeanBunker.Model

/-- A set approval bit belongs to a finalized bunker and has a signature
    witness for the slot's current key, nonce, and pending hash. -/
private def ApprovalWitnesses {T : Sorts} (o : Oracle T) (s : State T) : Prop :=
  ∀ j : Slot, s.approvals j = true → s.finalized = true ∧
    ∃ σ : T.Sig, o.valid (s.keys j) s.nonce s.pendingHash σ = .ok true

private theorem approvalWitness_set {T : Sorts} {o : Oracle T} {s : State T}
    (hs : ApprovalWitnesses o s) (hf : s.finalized = true) (i : Slot) (σ : T.Sig)
    (hv : o.valid (s.keys i) s.nonce s.pendingHash σ = .ok true) (j : Slot)
    (hj : setBit s.approvals i j = true) :
    s.finalized = true ∧ ∃ τ : T.Sig, o.valid (s.keys j) s.nonce s.pendingHash τ = .ok true := by
  by_cases hji : j = i
  · subst j
    exact ⟨hf, σ, hv⟩
  · exact hs j (by simpa [setBit, hji] using hj)

private theorem approvalWitness_step {T : Sorts} (o : Oracle T)
    (s s' : State T) (x : Instr T) (hs : ApprovalWitnesses o s)
    (h : step o s x = .ok s') : ApprovalWitnesses o s' := by
  cases x with
  | addKey caller signs idx raw =>
    obtain ⟨-, -, hf, hi, k, -, -, -, rfl⟩ := step_addKey_ok h
    intro j hj
    exact Bool.noConfusion ((hs j hj).1.symm.trans hf)
  | finalize caller signs =>
    obtain ⟨-, -, -, -, -, rfl⟩ := step_finalize_ok h
    intro j hj
    exact ⟨rfl, (hs j hj).2⟩
  | propose hash idx σ =>
    obtain ⟨hf, hi, -, -, hv, ⟨-, hh, -, rfl⟩ | ⟨-, rfl⟩⟩ := step_propose_ok h
    · intro j hj
      exact approvalWitness_set hs hf ⟨idx, hi⟩ σ (hh.symm ▸ hv) j hj
    · intro j hj
      change onlyBit ⟨idx, hi⟩ j = true at hj
      have he : j = (⟨idx, hi⟩ : Slot) := by simpa [onlyBit] using hj
      subst j
      exact ⟨hf, σ, hv⟩
  | approve idx σ =>
    obtain ⟨hf, -, hi, -, -, -, hv, rfl⟩ := step_approve_ok h
    exact approvalWitness_set hs hf ⟨idx, hi⟩ σ hv
  | execute action ctx =>
    obtain ⟨ks, t, -, rfl⟩ := runAction_ok (step_execute_ok h).2.2.2.2.2
    intro j hj
    change false = true at hj
    cases hj
  | executeWithSigs entries action ctx =>
    obtain ⟨ks, t, -, rfl⟩ := runAction_ok (step_executeWithSigs_ok h).2.2.2.2.2
    intro j hj
    change false = true at hj
    cases hj

private theorem approvalWitness_reachable {T : Sorts} (o : Oracle T)
    (s : State T) (hr : Reachable o s) : ApprovalWitnesses o s := by
  obtain ⟨a, t, n, zk, zh, s0, tr, hi, rfl⟩ := hr
  have h0 : ApprovalWitnesses o s0 := by
    unfold init at hi
    split at hi
    · cases hi
      intro j hj
      change false = true at hj
      cases hj
    · cases hi
  exact runs_preserves (ApprovalWitnesses o) o (approvalWitness_step o) tr s0 h0

end LeanBunker.Model

open LeanBunker.Model

theorem LeanBunker.Model.execute_backed_by_current_signatures {T : Sorts} (o : Oracle T)
    (s s' : State T) (action : T.Bytes) (ctx : T.Ctx) (hr : Reachable o s)
    (h : step o s (.execute action ctx) = .ok s') :
    ∃ S : List Slot, S.Nodup ∧ s.threshold ≤ S.length ∧
      ∀ i ∈ S, s.present i = true ∧ i.val < s.keyCount ∧
        ∃ σ : T.Sig, o.valid (s.keys i) s.nonce (o.sha action) σ = .ok true := by
  obtain ⟨-, -, hh, S, hnd, hq, hall⟩ := I1_execute_needs_quorum o s s' action ctx h
  have hw := approvalWitness_reachable o s hr
  refine ⟨S, hnd, hq, ?_⟩
  intro i hi
  obtain ⟨ha, hp, hk⟩ := hall i hi
  rw [hh]
  exact ⟨hp, hk, (hw i ha).2⟩
