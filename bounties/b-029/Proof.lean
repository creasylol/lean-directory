import SplStakePoolCore

open Aeneas Aeneas.Std

private theorem b029_widen_val (x : U64) : (UScalar.cast .U128 x).val = x.val :=
  UScalar.cast_val_mod_pow_greater_numBits_eq .U128 x (by decide)

private theorem b029_narrow_val (q : U128) (out : U64)
    (h : (do
      let r ← U64.Insts.CoreConvertTryFromU128TryFromIntError.try_from q
      core.result.Result.ok r) = Result.ok (some out)) : out.val = q.val := by
  unfold U64.Insts.CoreConvertTryFromU128TryFromIntError.try_from core.num.tryFromUScalar at h
  split at h
  · rename_i hfit
    have he : UScalar.cast .U64 q = out := by simpa [core.result.Result.ok] using h
    rw [← he, UScalar.cast_val_eq, Nat.mod_eq_of_lt]
    exact Nat.lt_of_le_of_lt hfit (by rw [UScalar.max_def]; decide)
  · simp [core.result.Result.ok] at h

-- On success the minted tokens, priced at the old ratio, cost at most the deposit.
private theorem b029_deposit_bound (p : spl_stake_pool_core.state.StakePool) (a t : U64)
    (he : p.pool_token_supply.val = 0 → p.total_lamports.val = 0)
    (h : p.calc_pool_tokens_for_deposit a = Result.ok (some t)) :
    t.val * p.total_lamports.val ≤ a.val * p.pool_token_supply.val := by
  by_cases hz : p.total_lamports = 0#u64
  · have hzero : p.total_lamports.val = 0 := congrArg (fun x : U64 => x.val) hz
    simp [hzero]
  by_cases hs : p.pool_token_supply = 0#u64
  · exact (hz ((UScalar.eq_equiv _ _).mpr (he (congrArg (fun x : U64 => x.val) hs)))).elim
  simp only [spl_stake_pool_core.state.StakePool.calc_pool_tokens_for_deposit, hz, hs,
    ite_false, lift, bind_ok] at h
  cases hm : U128.checked_mul (UScalar.cast .U128 a) (UScalar.cast .U128 p.pool_token_supply) with
  | none =>
    simp [hm, core.option.Option.Insts.CoreOpsTry_traitTry.branch,
      core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual] at h
  | some m =>
    have hmv := U128.checked_mul_bv_spec (UScalar.cast .U128 a) (UScalar.cast .U128 p.pool_token_supply)
    rw [hm] at hmv
    obtain ⟨_, hmul, _⟩ := hmv
    simp only [b029_widen_val] at hmul
    simp only [hm, core.option.Option.Insts.CoreOpsTry_traitTry.branch, bind_ok] at h
    cases hd : U128.checked_div m (UScalar.cast .U128 p.total_lamports) with
    | none =>
      simp [hd,
        core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual] at h
    | some q =>
      have hqv := U128.checked_div_bv_spec m (UScalar.cast .U128 p.total_lamports)
      rw [hd] at hqv
      obtain ⟨_, hdiv, _⟩ := hqv
      simp only [b029_widen_val, hmul] at hdiv
      simp only [hd, bind_ok] at h
      rw [b029_narrow_val q t h, hdiv]
      exact Nat.div_mul_le_self _ _

private theorem b029_withdraw_val (p : spl_stake_pool_core.state.StakePool) (t out : U64)
    (h : p.calc_lamports_withdraw_amount t = Result.ok (some out)) :
    out.val = t.val * p.total_lamports.val / p.pool_token_supply.val := by
  simp only [spl_stake_pool_core.state.StakePool.calc_lamports_withdraw_amount, lift, bind_ok] at h
  cases hm : U128.checked_mul (UScalar.cast .U128 t) (UScalar.cast .U128 p.total_lamports) with
  | none =>
    simp [hm, core.option.Option.Insts.CoreOpsTry_traitTry.branch,
      core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual] at h
  | some m =>
    have hmv := U128.checked_mul_bv_spec (UScalar.cast .U128 t) (UScalar.cast .U128 p.total_lamports)
    rw [hm] at hmv
    obtain ⟨_, hmul, _⟩ := hmv
    simp only [b029_widen_val] at hmul
    simp only [hm, core.option.Option.Insts.CoreOpsTry_traitTry.branch, bind_ok] at h
    split at h
    · rename_i hlt
      have ho : (0#u64) = out := by simpa using h
      have hsmall : t.val * p.total_lamports.val < p.pool_token_supply.val := by
        have hv := (UScalar.lt_equiv _ _).mp hlt
        rwa [hmul, b029_widen_val] at hv
      rw [← ho, Nat.div_eq_of_lt hsmall]
      rfl
    · split at h
      · rename_i hz
        have ho : (0#u64) = out := by simpa using h
        have hs : p.pool_token_supply.val = 0 := by
          have hv := congrArg (fun x : U128 => x.val) hz
          exact (b029_widen_val _).symm.trans hv
        rw [← ho, hs, Nat.div_zero]
        rfl
      · cases hd : U128.checked_div m (UScalar.cast .U128 p.pool_token_supply) with
        | none =>
          simp [hd,
            core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual] at h
        | some q =>
          have hqv := U128.checked_div_bv_spec m (UScalar.cast .U128 p.pool_token_supply)
          rw [hd] at hqv
          obtain ⟨_, hdiv, _⟩ := hqv
          simp only [b029_widen_val, hmul] at hdiv
          simp only [hd, bind_ok] at h
          exact (b029_narrow_val q out h).trans hdiv

theorem spl_stake_pool_core.state.StakePool.deposit_then_withdraw_no_profit
    (pool pool' : spl_stake_pool_core.state.StakePool) (lamports tokens out : Aeneas.Std.U64)
    (hempty : pool.pool_token_supply.val = 0 → pool.total_lamports.val = 0)
    (hdeposit : spl_stake_pool_core.state.StakePool.calc_pool_tokens_for_deposit pool lamports =
      Aeneas.Std.Result.ok (some tokens))
    (hlamports : pool'.total_lamports.val = pool.total_lamports.val + lamports.val)
    (hsupply : pool'.pool_token_supply.val = pool.pool_token_supply.val + tokens.val)
    (hwithdraw : spl_stake_pool_core.state.StakePool.calc_lamports_withdraw_amount pool' tokens =
      Aeneas.Std.Result.ok (some out)) :
    out.val ≤ lamports.val := by
  have hprice := b029_deposit_bound pool lamports tokens hempty hdeposit
  rw [b029_withdraw_val pool' tokens out hwithdraw, hlamports, hsupply]
  apply Nat.div_le_of_le_mul
  rw [Nat.mul_add, Nat.add_mul, Nat.mul_comm pool.pool_token_supply.val lamports.val]
  -- The newly added lamports/tokens contribute the same cross-term on both sides.
  exact Nat.add_le_add_right hprice _
