import Postbasis.Policy
import Postbasis.Proofs

namespace Postbasis.Policy

theorem bounty_step_balance (s : State) (a : Action) (f : Facts) :
    (step s a f).state.balance.toNat +
      (if (step s a f).code = 0 ∧ a.op = 1 then a.amount.toNat else 0) =
        s.balance.toNat := by
  by_cases hsuccess : (step s a f).code = 0
  · have hc := (success_iff_check s a f).mp hsuccess
    by_cases hop : a.op = 1
    · have hop6 : a.op ≠ 6 := by simp [hop]
      have hca := accepted_authorization_checked s a f hop6 hsuccess
      have hbound : a.amount ≤ s.balance := by
        simp [checkAuthorized, hop] at hca
        split at hca <;> try simp_all
        split at hca <;> try simp_all
        split at hca <;> try simp_all
        split at hca <;> try simp_all
        split at hca <;> try simp_all
        split at hca <;> try simp_all
        split at hca <;> try simp_all
        split at hca <;> try simp_all
      have hboundNat : a.amount.toNat ≤ s.balance.toNat :=
        UInt64.le_iff_toNat_le.mp hbound
      have hbal : (step s a f).state.balance.toNat = s.balance.toNat - a.amount.toNat := by
        simp [step, hc, commit, hop, UInt64.toNat_sub_of_le, hbound]
      rw [hbal]
      simp [hsuccess, hop]
      exact Nat.sub_add_cancel hboundNat
    · simp [step, hc, commit, hop]
  · have hcheck : check s a f ≠ 0 := by
      intro hcheck
      exact hsuccess ((success_iff_check s a f).mpr hcheck)
    have hrejected := (rejection_preserves_state s a f hcheck).1
    rw [hrejected]
    simp [hsuccess]

def bountyTraceStep (acc : State × Nat) (af : Action × Facts) : State × Nat :=
  let res := step acc.1 af.1 af.2
  (res.state, acc.2 + (if res.code = 0 ∧ af.1.op = 1 then af.1.amount.toNat else 0))

theorem bounty_fold_balance (s : State) (tr : List (Action × Facts)) (n : Nat) :
    let r := tr.foldl bountyTraceStep (s, n)
    r.1.balance.toNat + r.2 = s.balance.toNat + n := by
  induction tr generalizing s n with
  | nil => simp
  | cons af tr ih =>
      let res := step s af.1 af.2
      let inc := if res.code = 0 ∧ af.1.op = 1 then af.1.amount.toNat else 0
      have hstep : res.state.balance.toNat + inc = s.balance.toNat := by
        simpa [res, inc] using bounty_step_balance s af.1 af.2
      have htail := ih res.state (n + inc)
      simp only [List.foldl_cons]
      change (tr.foldl bountyTraceStep (res.state, n + inc)).1.balance.toNat +
        (tr.foldl bountyTraceStep (res.state, n + inc)).2 = s.balance.toNat + n
      rw [htail]
      omega

end Postbasis.Policy

open Postbasis.Policy

theorem Postbasis.Policy.withdrawals_paused_and_balance_accounted (s : State)
    (tr : List (Action × Facts)) :
    let r := tr.foldl (fun (acc : State × Nat) af =>
      let res := step acc.1 af.1 af.2
      (res.state, acc.2 + (if res.code = 0 ∧ af.1.op = 1 then af.1.amount.toNat else 0))) (s, 0)
    r.1.balance.toNat + r.2 = s.balance.toNat ∧
      ∀ (t : State) (a : Action) (f : Facts), t.pending = 1 → (step t a f).code = 0 →
        a.op = 4 ∨ a.op = 6 := by
  constructor
  · change (tr.foldl bountyTraceStep (s, 0)).1.balance.toNat +
      (tr.foldl bountyTraceStep (s, 0)).2 = s.balance.toNat
    exact bounty_fold_balance s tr 0
  · intro t a f hp hsuccess
    by_cases h6 : a.op = 6
    · exact Or.inr h6
    · have hca := accepted_authorization_checked t a f h6 hsuccess
      have h4 : a.op = 4 := by
        by_cases h4 : a.op = 4
        · exact h4
        · have hguard : (t.pending == 1 && a.op != 4) = true := by
            simp [hp, h4]
          simp only [checkAuthorized, hguard, ↓reduceIte] at hca
          split at hca <;> try simp_all
          split at hca <;> try simp_all
          split at hca <;> try simp_all
          split at hca <;> try simp_all
          split at hca <;> try simp_all
      exact Or.inl h4
