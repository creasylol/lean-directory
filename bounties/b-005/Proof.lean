import Postbasis.Policy

namespace Postbasis.Policy

/-- One policy step changes the spendable balance by exactly the amount it
accepts as a withdrawal (op 1), counted as the accepted-withdrawal total. -/
theorem step_balance_accounted (s : State) (a : Action) (f : Facts) :
    (step s a f).state.balance.toNat +
      (if (step s a f).code = 0 ∧ a.op = 1 then a.amount.toNat else 0) = s.balance.toNat := by
  by_cases h : check s a f = 0
  · have hc : (step s a f).code = 0 := (success_iff_check s a f).mpr h
    by_cases hop : a.op = 1
    · have hne6 : a.op ≠ 6 := by rw [hop]; decide
      have hca := accepted_authorization_checked s a f hne6 hc
      have hle : a.amount ≤ s.balance := by
        unfold checkAuthorized at hca
        repeat' split at hca
        all_goals simp_all [UInt64.le_iff_toNat_le]
      have hcommit : (step s a f).state.balance = s.balance - a.amount := by
        simp [step, h, commit, hop]
      have hlen : a.amount.toNat ≤ s.balance.toNat := UInt64.le_iff_toNat_le.mp hle
      rw [if_pos ⟨hc, hop⟩, hcommit, UInt64.toNat_sub_of_le hle]
      omega
    · have hcommit : (step s a f).state.balance = s.balance := by
        simp [step, h, commit, hop]
      rw [if_neg (fun hh => hop hh.2), hcommit]
      simp
  · have hs : (step s a f).state = s := (rejection_preserves_state s a f h).1
    have hnc : ¬ (step s a f).code = 0 := fun hh => h ((success_iff_check s a f).mp hh)
    rw [hs, if_neg (fun hh => hnc hh.1)]
    simp

/-- The accepted-withdrawal total accumulated by the fold, plus the final
balance, equals the starting balance plus the starting accumulator. -/
theorem foldl_balance_accounted (tr : List (Action × Facts)) (s : State) (n : Nat) :
    (tr.foldl (fun (acc : State × Nat) af =>
      let res := step acc.1 af.1 af.2
      (res.state, acc.2 + (if res.code = 0 ∧ af.1.op = 1 then af.1.amount.toNat else 0))) (s, n)).1.balance.toNat +
    (tr.foldl (fun (acc : State × Nat) af =>
      let res := step acc.1 af.1 af.2
      (res.state, acc.2 + (if res.code = 0 ∧ af.1.op = 1 then af.1.amount.toNat else 0))) (s, n)).2
      = s.balance.toNat + n := by
  induction tr generalizing s n with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons]
    have hx := step_balance_accounted s x.1 x.2
    have ih' := ih (step s x.1 x.2).state
      (n + (if (step s x.1 x.2).code = 0 ∧ x.1.op = 1 then x.1.amount.toNat else 0))
    omega

/-- A successful step while a recovery is pending can only be a cancel (op 4)
or a completion (op 6). -/
theorem pending_step_op (t : State) (a : Action) (f : Facts)
    (ht : t.pending = 1) (hc : (step t a f).code = 0) : a.op = 4 ∨ a.op = 6 := by
  by_contra hne
  have h4 : a.op ≠ 4 := fun h => hne (Or.inl h)
  have h6 : a.op ≠ 6 := fun h => hne (Or.inr h)
  have hca := accepted_authorization_checked t a f h6 hc
  unfold checkAuthorized at hca
  repeat' split at hca
  all_goals simp_all

theorem withdrawals_paused_and_balance_accounted (s : State)
    (tr : List (Action × Facts)) :
    let r := tr.foldl (fun (acc : State × Nat) af =>
      let res := step acc.1 af.1 af.2
      (res.state, acc.2 + (if res.code = 0 ∧ af.1.op = 1 then af.1.amount.toNat else 0))) (s, 0)
    r.1.balance.toNat + r.2 = s.balance.toNat ∧
      ∀ (t : State) (a : Action) (f : Facts), t.pending = 1 → (step t a f).code = 0 →
        a.op = 4 ∨ a.op = 6 := by
  intro r
  refine ⟨?_, ?_⟩
  · have h := foldl_balance_accounted tr s 0
    rw [Nat.add_zero] at h
    exact h
  · intro t a f ht hc
    exact pending_step_op t a f ht hc

end Postbasis.Policy
