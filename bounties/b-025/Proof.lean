import Poc.Amm

open Poc.Amm in
theorem Poc.Amm.addLiq_removeLiq_le_deposit (p : Pool) (a0 a1 : Nat)
    (hempty : p.shares = 0 → p.r0 = 0 ∧ p.r1 = 0) :
    (removeLiq (addLiq p a0 a1).1 (addLiq p a0 a1).2).2.1 ≤ a0 ∧
      (removeLiq (addLiq p a0 a1).1 (addLiq p a0 a1).2).2.2 ≤ a1 := by
  by_cases hS : p.shares = 0
  · -- First deposit: reserves were empty, minted m = sqrt (a0 * a1),
    -- burning all m shares pays back m * a / m ≤ a.
    obtain ⟨hr0, hr1⟩ := hempty hS
    have h1 : (removeLiq (addLiq p a0 a1).1 (addLiq p a0 a1).2).2.1
        = Nat.sqrt (a0 * a1) * a0 / Nat.sqrt (a0 * a1) := by
      simp [addLiq, removeLiq, hS, hr0]
    have h2 : (removeLiq (addLiq p a0 a1).1 (addLiq p a0 a1).2).2.2
        = Nat.sqrt (a0 * a1) * a1 / Nat.sqrt (a0 * a1) := by
      simp [addLiq, removeLiq, hS, hr1]
    constructor
    · rw [h1]
      by_cases hm : Nat.sqrt (a0 * a1) = 0
      · simp [hm]
      · rw [Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero hm)]
        exact Nat.le_refl _
    · rw [h2]
      by_cases hm : Nat.sqrt (a0 * a1) = 0
      · simp [hm]
      · rw [Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero hm)]
        exact Nat.le_refl _
  · -- Later deposit: m = min (a0 * S / r0) (a1 * S / r1), so m * r0 ≤ a0 * S
    -- and m * r1 ≤ a1 * S; hence m * (r + a) ≤ a * (S + m).
    generalize hm : min (a0 * p.shares / p.r0) (a1 * p.shares / p.r1) = m
    have hm0 : m * p.r0 ≤ a0 * p.shares := by
      by_cases hr0 : p.r0 = 0
      · simp [hr0]
      · calc m * p.r0 ≤ (a0 * p.shares / p.r0) * p.r0 :=
            Nat.mul_le_mul_right p.r0 (hm ▸ Nat.min_le_left _ _)
          _ ≤ a0 * p.shares := Nat.div_mul_le_self _ _
    have hm1 : m * p.r1 ≤ a1 * p.shares := by
      by_cases hr1 : p.r1 = 0
      · simp [hr1]
      · calc m * p.r1 ≤ (a1 * p.shares / p.r1) * p.r1 :=
            Nat.mul_le_mul_right p.r1 (hm ▸ Nat.min_le_right _ _)
          _ ≤ a1 * p.shares := Nat.div_mul_le_self _ _
    have h1 : (removeLiq (addLiq p a0 a1).1 (addLiq p a0 a1).2).2.1
        = m * (p.r0 + a0) / (p.shares + m) := by
      simp [addLiq, removeLiq, hS, hm, Nat.min_eq_left (Nat.le_add_left m p.shares)]
    have h2 : (removeLiq (addLiq p a0 a1).1 (addLiq p a0 a1).2).2.2
        = m * (p.r1 + a1) / (p.shares + m) := by
      simp [addLiq, removeLiq, hS, hm, Nat.min_eq_left (Nat.le_add_left m p.shares)]
    constructor
    · rw [h1]
      apply Nat.div_le_of_le_mul
      have : m * (p.r0 + a0) ≤ a0 * (p.shares + m) := by
        have e1 : m * (p.r0 + a0) = m * p.r0 + m * a0 := Nat.mul_add m p.r0 a0
        have e2 : a0 * (p.shares + m) = a0 * p.shares + a0 * m := Nat.mul_add a0 p.shares m
        rw [e1, e2, Nat.mul_comm m a0]
        exact Nat.add_le_add_right hm0 _
      calc m * (p.r0 + a0) ≤ a0 * (p.shares + m) := this
        _ = (p.shares + m) * a0 := Nat.mul_comm _ _
    · rw [h2]
      apply Nat.div_le_of_le_mul
      have : m * (p.r1 + a1) ≤ a1 * (p.shares + m) := by
        have e1 : m * (p.r1 + a1) = m * p.r1 + m * a1 := Nat.mul_add m p.r1 a1
        have e2 : a1 * (p.shares + m) = a1 * p.shares + a1 * m := Nat.mul_add a1 p.shares m
        rw [e1, e2, Nat.mul_comm m a1]
        exact Nat.add_le_add_right hm1 _
      calc m * (p.r1 + a1) ≤ a1 * (p.shares + m) := this
        _ = (p.shares + m) * a1 := Nat.mul_comm _ _
