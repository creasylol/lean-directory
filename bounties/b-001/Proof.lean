import TokenSwap

namespace TokenSwap

/-- Two reserve-wise cross-product bounds imply the LP-normalized product bound. -/
private theorem share_product {a b a' b' s s' : Nat}
    (ha : a * s' ≤ a' * s) (hb : b * s' ≤ b' * s) :
    a * b * s' ^ 2 ≤ a' * b' * s ^ 2 := by
  simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]
  calc
    a * b * (s' * s') = (a * s') * (b * s') := by ac_rfl
    _ ≤ (a' * s) * (b' * s) := Nat.mul_le_mul ha hb
    _ = a' * b' * (s * s) := by ac_rfl

/-- Minting no more than the rounded-down proportional share protects one reserve. -/
private theorem deposit_side {vault owed supply added minted : Nat}
    (ho : owed ≤ vault)
    (hm : minted ≤ added * (supply + MINIMUM_LIQUIDITY) / (vault - owed)) :
    (vault - owed) * (supply + minted + MINIMUM_LIQUIDITY) ≤
      (vault + added - owed) * (supply + MINIMUM_LIQUIDITY) := by
  have hmul := Nat.le_trans (Nat.mul_le_mul_right (vault - owed) hm)
    (Nat.div_mul_le_self (added * (supply + MINIMUM_LIQUIDITY)) (vault - owed))
  rw [Nat.add_right_comm supply minted, Nat.sub_add_comm ho, Nat.mul_add, Nat.add_mul]
  rw [Nat.mul_comm (vault - owed) minted]
  exact Nat.add_le_add_left hmul _

/-- Burning LP pays at most the proportional share of one effective reserve. -/
private theorem withdraw_side {vault owed supply burned : Nat}
    (hb : burned ≤ supply) :
    (vault - owed) * (supply - burned + MINIMUM_LIQUIDITY) ≤
      (vault - (burned * (vault - owed) / (supply + MINIMUM_LIQUIDITY)) - owed) *
        (supply + MINIMUM_LIQUIDITY) := by
  let reserve := vault - owed
  let total := supply + MINIMUM_LIQUIDITY
  let out := burned * reserve / total
  have htotal : burned ≤ total := Nat.le_trans hb (Nat.le_add_right _ _)
  have hnew : supply - burned + MINIMUM_LIQUIDITY = total - burned := by
    dsimp [total]
    omega
  have hvault : vault - out - owed = reserve - out := by
    rw [Nat.sub_sub, Nat.add_comm out owed, ← Nat.sub_sub]
  have hround : out * total ≤ burned * reserve := Nat.div_mul_le_self _ _
  change reserve * (supply - burned + MINIMUM_LIQUIDITY) ≤ (vault - out - owed) * total
  calc
    reserve * (supply - burned + MINIMUM_LIQUIDITY) = reserve * total - burned * reserve := by
      rw [hnew, Nat.mul_sub, Nat.mul_comm reserve burned]
    _ ≤ reserve * total - out * total := Nat.sub_le_sub_left hround _
    _ = (vault - out - owed) * total := by
      rw [hvault]
      exact (Nat.sub_mul reserve out total).symm

private theorem deposit_product (pool pool' : Pool) (w w' : Wallet)
    (a b m : Nat) (hp : pool.Inv) (h : depositLiquidity pool w a b m = .ok (pool', w')) :
    pool.effectiveA * pool.effectiveB * (pool'.lpSupply + MINIMUM_LIQUIDITY) ^ 2 ≤
      pool'.effectiveA * pool'.effectiveB * (pool.lpSupply + MINIMUM_LIQUIDITY) ^ 2 := by
  unfold depositLiquidity depositAndMint at h
  ok_facts h
  all_goals
    try subst pool'
    simp only [Pool.effectiveA, Pool.effectiveB]
    apply share_product
    · exact deposit_side hp.owedA_le (Nat.min_le_left _ _)
    · exact deposit_side hp.owedB_le (Nat.min_le_right _ _)

private theorem withdraw_product (pool pool' : Pool) (w w' : Wallet)
    (a ma mb : Nat) (h : withdrawLiquidity pool w a ma mb = .ok (pool', w')) :
    pool.effectiveA * pool.effectiveB * (pool'.lpSupply + MINIMUM_LIQUIDITY) ^ 2 ≤
      pool'.effectiveA * pool'.effectiveB * (pool.lpSupply + MINIMUM_LIQUIDITY) ^ 2 := by
  unfold withdrawLiquidity at h
  ok_facts h
  simp only [Pool.effectiveA, Pool.effectiveB]
  apply share_product
  · exact withdraw_side (by assumption)
  · exact withdraw_side (by assumption)

/-- A successful swap checks the reserve product explicitly and never changes LP supply. -/
private theorem swap_facts (config : Config) (pool pool' : Pool) (w w' : Wallet)
    (d : Bool) (i m : Nat) (h : swapTokens config pool w d i m = .ok (pool', w')) :
    pool.effectiveA * pool.effectiveB ≤ pool'.effectiveA * pool'.effectiveB ∧
      pool'.lpSupply = pool.lpSupply := by
  unfold swapTokens feeSplit swapOutput at h
  cases d <;> simp only [Bool.false_eq_true, false_and, true_and, not_false_eq_true,
    not_true_eq_false, ↓reduceIte] at h <;> ok_facts h
  all_goals
    try subst pool'
    simp only [Pool.effectiveA, Pool.effectiveB]
    exact ⟨by assumption, trivial⟩

/-- Claiming fees debits each vault by exactly the claim it clears. -/
private theorem claim_facts (pool pool' : Pool) (w w' : Wallet)
    (h : claimAdminFees pool w = .ok (pool', w')) :
    pool'.effectiveA = pool.effectiveA ∧ pool'.effectiveB = pool.effectiveB ∧
      pool'.lpSupply = pool.lpSupply := by
  unfold claimAdminFees at h
  simp only [debit, credit] at h
  repeat' (first | (split at h) | (split at *))
  all_goals simp_all [throw, throwThe, MonadExceptOf.throw, bind, Except.bind, pure, Except.pure]
  all_goals
    obtain ⟨rfl, -⟩ := h
    try subst pool'
    simp only [Pool.effectiveA, Pool.effectiveB]
    exact ⟨by omega, by omega, trivial⟩

end TokenSwap

theorem TokenSwap.step_lp_share_value_nondecreasing (config : Config) (pool pool' : Pool)
    (hp : pool.Inv) (hs : Step config pool pool') :
    pool.effectiveA * pool.effectiveB * (pool'.lpSupply + MINIMUM_LIQUIDITY) ^ 2 ≤
      pool'.effectiveA * pool'.effectiveB * (pool.lpSupply + MINIMUM_LIQUIDITY) ^ 2 := by
  cases hs with
  | deposit w w' a b m h => exact deposit_product pool pool' w w' a b m hp h
  | withdraw w w' a ma mb h => exact withdraw_product pool pool' w w' a ma mb h
  | swap w w' d i m h =>
    obtain ⟨hk, hsupply⟩ := swap_facts config pool pool' w w' d i m h
    rw [hsupply]
    exact Nat.mul_le_mul_right _ hk
  | claim w w' h =>
    obtain ⟨ha, hb, hsupply⟩ := claim_facts pool pool' w w' h
    simp only [ha, hb, hsupply, Nat.le_refl]
