import OrcaWhirlpoolMath

/-!
The inverse refinement and exhaustive endpoint checks below use a separate
Q32 digit model. Forward-price refinement is adapted, with attribution and MIT notice,
from Auguste Sirois’s b-031 PR #74. This does not reuse a b-032 submission.
-/


namespace OrcaNormalize
open Aeneas Aeneas.Std

/-- Input scaling as a pure function of the leading-bit index. -/
def mantissa (p m : Nat) : Nat :=
  if 63 ≤ m then p / 2 ^ (m - 63) else p * 2 ^ (63 - m)

theorem mantissa_interval (p m : Nat) (hl : 2 ^ m ≤ p) (hh : p < 2 ^ (m + 1)) :
    2 ^ 63 ≤ mantissa p m ∧ mantissa p m < 2 ^ 64 := by
  unfold mantissa
  split
  · rename_i hm
    obtain ⟨k, rfl⟩ : ∃ k, m = 63 + k := ⟨m - 63, by omega⟩
    rw [show 63 + k - 63 = k by omega]
    rw [Nat.pow_add] at hl
    rw [show 63 + k + 1 = 64 + k by omega, Nat.pow_add] at hh
    exact ⟨(Nat.le_div_iff_mul_le (Nat.two_pow_pos k)).mpr hl,
      (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos k)).mpr hh⟩
  · rename_i hm
    constructor
    · calc 2 ^ 63 = 2 ^ m * 2 ^ (63 - m) := by rw [← Nat.pow_add, show m + (63 - m) = 63 by omega]
        _ ≤ p * 2 ^ (63 - m) := Nat.mul_le_mul_right _ hl
    · calc p * 2 ^ (63 - m) < 2 ^ (m + 1) * 2 ^ (63 - m) := Nat.mul_lt_mul_of_pos_right hh (by positivity)
        _ = 2 ^ 64 := by rw [← Nat.pow_add, show m + 1 + (63 - m) = 64 by omega]

theorem mantissa_mono (m : Nat) : Monotone (fun p => mantissa p m) := by
  intro p q hpq
  unfold mantissa
  split
  · exact Nat.div_le_div_right hpq
  · exact Nat.mul_le_mul_right _ hpq

/-- The generated b-032 routine obtains the leading-bit index from leading-zero count. -/
theorem leading_zeros_value (p : Aeneas.Std.U128) (hp : 0 < p.val) :
    (Aeneas.Std.core.num.U128.leading_zeros p).val = 127 - Nat.log2 p.val := by
  simp only [Aeneas.Std.core.num.U128.leading_zeros]
  have hp0 : p.bv ≠ 0 := by
    intro h
    have hv : p.val = 0 := by simp [Aeneas.Std.UScalar.val, h]
    omega
  unfold BitVec.leadingZeros
  simp only [hp0, ↓reduceIte, ← Nat.log2_eq_log_two]
  have hb : p.bv.toNat = p.val := rfl
  rw [hb]
  simp only [Aeneas.Std.UScalar.val, BitVec.natCast_eq_ofNat, BitVec.toNat_ofNat]
  rw [show 128 - p.bv.toNat.log2 - 1 = 127 - p.bv.toNat.log2 by omega]
  change (127 - p.bv.toNat.log2) % (2 ^ 32) = 127 - p.bv.toNat.log2
  exact Nat.mod_eq_of_lt (by omega)

end OrcaNormalize

namespace OrcaSquaring

def nextBit (r : Nat) : Nat := r * r / 2 ^ 127

def renormalize (r : Nat) : Nat := r * r / 2 ^ (63 + nextBit r)

/-- The integer square fits in u128, the top-bit extraction produces 0 or 1,
and the next mantissa is again a normalized Q63 word. -/
theorem step_bounds (r : Nat) (h : 2 ^ 63 ≤ r) (h' : r < 2 ^ 64) :
    r * r < 2 ^ 128 ∧ nextBit r ≤ 1 ∧
    2 ^ 63 ≤ renormalize r ∧ renormalize r < 2 ^ 64 := by
  have hlow : 2 ^ 126 ≤ r * r := by
    have m := Nat.mul_le_mul h h
    exact m
  have hhigh : r * r < 2 ^ 128 := by
    have m := Nat.mul_lt_mul_of_pos_left h' (show 0 < r by omega)
    have m' := Nat.mul_le_mul_right (2 ^ 64) (Nat.le_of_lt h')
    exact m.trans_le m'
  have hb : nextBit r ≤ 1 := by
    unfold nextBit
    omega
  refine ⟨hhigh, hb, ?_⟩
  have hd : nextBit r = 0 ∨ nextBit r = 1 := by omega
  unfold renormalize
  rcases hd with e | e
  · rw [e]
    unfold nextBit at e
    omega
  · rw [e]
    unfold nextBit at e
    omega


/-- Accumulate the first `n` fractional bits as an `n`-bit natural number. -/
def digits : Nat → Nat → Nat
  | 0, _ => 0
  | n + 1, r => nextBit r * 2 ^ n + digits n (renormalize r)

theorem digits_lt (n r : Nat) (hl : 2 ^ 63 ≤ r) (hh : r < 2 ^ 64) :
    digits n r < 2 ^ n := by
  induction n generalizing r with
  | zero => simp [digits]
  | succ n ih =>
    obtain ⟨_, hb, h1, h2⟩ := step_bounds r hl hh
    have htail := ih _ h1 h2
    have hbit : nextBit r = 0 ∨ nextBit r = 1 := by omega
    rcases hbit with e | e <;> simp [digits, e, Nat.pow_succ] <;> omega

/-- Within a bin where the next bit agrees, renormalization is monotone.
Across bins the new leading bit dominates all lower bits. -/
theorem digits_mono (n r s : Nat) (hl : 2 ^ 63 ≤ r) (hle : r ≤ s) (hh : s < 2 ^ 64) :
    digits n r ≤ digits n s := by
  induction n generalizing r s with
  | zero => simp [digits]
  | succ n ih =>
    obtain ⟨_, hbr, hr1, hr2⟩ := step_bounds r hl (by omega)
    obtain ⟨_, hbs, hs1, hs2⟩ := step_bounds s (by omega) hh
    have hsq : r * r ≤ s * s := Nat.mul_le_mul hle hle
    have hb : nextBit r ≤ nextBit s := Nat.div_le_div_right hsq
    rcases eq_or_lt_of_le hb with he | hs
    · have hm : renormalize r ≤ renormalize s := by
        unfold renormalize
        rw [he]
        exact Nat.div_le_div_right hsq
      simp only [digits, he, Nat.add_le_add_iff_left]
      exact ih _ _ hr1 hm hs2
    · have e0 : nextBit r = 0 := by omega
      have e1 : nextBit s = 1 := by omega
      have htail := digits_lt n _ hr1 hr2
      simp [digits, e0, e1]
      omega

end OrcaSquaring

/-! Generic, independent correctness lemmas for Orca's one-step correction.
These do not certify its approximation bounds or model the generated routine. -/
namespace OrcaCorrection

/-- If the true tick is bracketed by adjacent candidates, a single exact price
comparison selects it. The lower candidate need not itself be a valid tick. -/
theorem select_of_bracket (price : Int → Nat) (p : Nat) (lo hi t : Int)
    (hlo : lo ≤ t) (hhi : t ≤ hi) (hadj : hi ≤ lo + 1)
    (ht : price t ≤ p) (hnext : t < hi → p < price hi) :
    (if price hi ≤ p then hi else lo) = t := by
  by_cases h : price hi ≤ p
  · simp only [h, ite_true]
    have hh : ¬ t < hi := fun hh => (Nat.not_lt_of_ge h) (hnext hh)
    omega
  · simp only [h, ite_false]
    have hh : t ≠ hi := fun he => h (he ▸ ht)
    omega

/-- A certified adjacent pair with a valid upper candidate suffices directly
for the maximality guarantee. In particular, `lo = minTick - 1` is harmless
if the high candidate passes the price test. -/
theorem select_is_greatest (price : Int → Nat) (p : Nat)
    (minTick maxTick lo hi : Int)
    (hhmin : minTick ≤ hi) (hhmax : hi ≤ maxTick)
    (hadj : lo ≤ hi ∧ hi ≤ lo + 1)
    (hmono : ∀ a b, minTick ≤ a → a < b → b ≤ maxTick → price a < price b)
    (hbelow : p < price hi → minTick ≤ lo ∧ price lo ≤ p)
    (habove : hi < maxTick → p < price (hi + 1)) :
    let t := if price hi ≤ p then hi else lo
    minTick ≤ t ∧ t ≤ maxTick ∧ price t ≤ p ∧
      ∀ u, t < u → u ≤ maxTick → p < price u := by
  dsimp only
  by_cases h : price hi ≤ p
  · simp only [h, ite_true]
    refine ⟨hhmin, hhmax, trivial, ?_⟩
    intro u hu hub
    have hnext := habove (by omega)
    rcases eq_or_lt_of_le (show hi + 1 ≤ u by omega) with he | hs
    · rwa [← he]
    · exact hnext.trans (hmono (hi + 1) u (by omega) hs hub)
  · simp only [h, ite_false]
    have hp : p < price hi := Nat.lt_of_not_ge h
    have hl := hbelow hp
    refine ⟨hl.1, by omega, hl.2, ?_⟩
    intro u hu hub
    rcases eq_or_lt_of_le (show hi ≤ u by omega) with he | hs
    · rwa [← he]
    · exact hp.trans (hmono hi u hhmin hs hub)


/-- Endpoint reduction: it suffices to certify `high` at each exact tick price
and `low` at the last integer price before the next tick. Monotonic estimates
extend the finite endpoint certificates to every price in between. -/
theorem select_of_endpoint_checks (price : Int → Nat) (low high : Nat → Int)
    (minTick maxTick : Int) (p : Nat) (hminmax : minTick ≤ maxTick)
    (hpmin : price minTick ≤ p)
    (hmono : ∀ a b, minTick ≤ a → a < b → b ≤ maxTick → price a < price b)
    (hloMono : Monotone low) (hhiMono : Monotone high)
    (hloCert : ∀ t, minTick ≤ t → t < maxTick → low (price (t + 1) - 1) ≤ t)
    (hhiCert : ∀ t, minTick ≤ t → t ≤ maxTick → t ≤ high (price t))
    (hhiMax : high p ≤ maxTick) (hadj : high p ≤ low p + 1) :
    let t := if price (high p) ≤ p then high p else low p
    minTick ≤ t ∧ t ≤ maxTick ∧ price t ≤ p ∧
      ∀ u, t < u → u ≤ maxTick → p < price u := by
  classical
  let doneAt (i : Nat) : Prop := maxTick ≤ minTick + (i : Int) ∨ p < price (minTick + (i : Int) + 1)
  have hex : ∃ i, doneAt i := ⟨(maxTick - minTick).toNat, Or.inl (by omega)⟩
  let i := Nat.find hex
  let t := minTick + (i : Int)
  have htmin : minTick ≤ t := by dsimp [t]; omega
  have hti : i ≤ (maxTick - minTick).toNat := Nat.find_min' hex (Or.inl (by omega))
  have htmax : t ≤ maxTick := by dsimp [t]; omega
  have hnxt : t < maxTick → p < price (t + 1) := by
    intro ht
    have hf : doneAt i := Nat.find_spec hex
    rcases hf with hf | hf
    · change maxTick ≤ t at hf
      omega
    · exact hf
  have hpt : price t ≤ p := by
    by_cases h0 : i = 0
    · have e : t = minTick := by simp [t, h0]
      rwa [e]
    · have hn : ¬ doneAt (i - 1) := Nat.find_min hex (by change i - 1 < i; omega)
      have e : minTick + (((i - 1 : Nat) : Int)) + 1 = t := by dsimp [t]; omega
      exact Nat.le_of_not_gt (fun h => hn (Or.inr (e.symm ▸ h)))
  have hth : t ≤ high p := (hhiCert t htmin htmax).trans (hhiMono hpt)
  have hc : (if price (high p) ≤ p then high p else low p) = t := by
    rcases eq_or_lt_of_le htmax with e | h
    · have he : high p = t := by omega
      simp [he, hpt]
    · have hlt : low p ≤ t := (hloMono (by have hp := hnxt h; omega)).trans (hloCert t htmin h)
      apply select_of_bracket price p (low p) (high p) t hlt hth hadj hpt
      intro hh
      have he : high p = t + 1 := by omega
      simpa [he] using hnxt h
  rw [hc]
  refine ⟨htmin, htmax, hpt, ?_⟩
  intro u htu humax
  have hn := hnxt (by omega)
  rcases eq_or_lt_of_le (show t + 1 ≤ u by omega) with he | hs
  · rwa [← he]
  · exact hn.trans (hmono (t + 1) u (by omega) hs humax)


/-- Candidate estimates applied to the signed Q32 logarithm. -/
def tickLow (logQ32 : Int) : Int :=
  (logQ32 * 59543866431248 - 184467440737095516) / 18446744073709551616

def tickHigh (logQ32 : Int) : Int :=
  (logQ32 * 59543866431248 + 15793534762490258745) / 18446744073709551616

/-- The sum of the two error margins is strictly smaller than a single Q64
unit, so the candidates coincide or differ by one, even for negative logs. -/
theorem tick_estimates_adjacent (logQ32 : Int) :
    tickLow logQ32 ≤ tickHigh logQ32 ∧ tickHigh logQ32 ≤ tickLow logQ32 + 1 := by
  unfold tickLow tickHigh
  omega

theorem tickLow_monotone : Monotone tickLow := by
  intro a b h
  unfold tickLow
  omega

theorem tickHigh_monotone : Monotone tickHigh := by
  intro a b h
  unfold tickHigh
  omega

end OrcaCorrection

namespace OrcaLogModel

/-- The Q32 fraction is the fourteen emitted bits followed by eighteen zeros. -/
def fraction (p : Nat) : Nat :=
  OrcaSquaring.digits 14 (OrcaNormalize.mantissa p p.log2) * 2 ^ 18

def approx (p : Nat) : Int :=
  ((p.log2 : Int) - 64) * 2 ^ 32 + (fraction p : Int)

theorem fraction_lt (p : Nat) (hp : 0 < p) : fraction p < 2 ^ 32 := by
  obtain ⟨hlo, hhi⟩ := OrcaNormalize.mantissa_interval p p.log2
    (Nat.log2_self_le (by omega)) (Nat.lt_log2_self (n := p))
  have hd := OrcaSquaring.digits_lt 14 _ hlo hhi
  unfold fraction
  omega

/-- The fixed-point logarithm model is monotone between and across power-of-two bins. -/
theorem approx_mono {p q : Nat} (hp : 0 < p) (hpq : p ≤ q) : approx p ≤ approx q := by
  have hlog : p.log2 ≤ q.log2 := (Nat.le_log2 (by omega)).mpr ((Nat.log2_self_le (by omega)).trans hpq)
  unfold approx
  rcases eq_or_lt_of_le hlog with he | hl
  · have hn := (OrcaNormalize.mantissa_mono p.log2 hpq :
        OrcaNormalize.mantissa p p.log2 ≤ OrcaNormalize.mantissa q p.log2)
    obtain ⟨hp1, _⟩ := OrcaNormalize.mantissa_interval p p.log2
      (Nat.log2_self_le (by omega)) (Nat.lt_log2_self (n := p))
    obtain ⟨_, hq2⟩ := OrcaNormalize.mantissa_interval q q.log2
      (Nat.log2_self_le (by omega)) (Nat.lt_log2_self (n := q))
    rw [← he] at hq2
    have hd := OrcaSquaring.digits_mono 14 _ _ hp1 hn hq2
    have hf : fraction p ≤ fraction q := by
      unfold fraction
      rw [← he]
      exact Nat.mul_le_mul_right _ hd
    omega
  · have hf := fraction_lt p hp
    omega

/-- Adjacent monotone candidates composed from the pure logarithm model. -/
theorem candidate_properties {p q : Nat} (hp : 0 < p) (hpq : p ≤ q) :
    OrcaCorrection.tickLow (approx p) ≤ OrcaCorrection.tickLow (approx q) ∧
    OrcaCorrection.tickHigh (approx p) ≤ OrcaCorrection.tickHigh (approx q) ∧
    OrcaCorrection.tickLow (approx p) ≤ OrcaCorrection.tickHigh (approx p) ∧
    OrcaCorrection.tickHigh (approx p) ≤ OrcaCorrection.tickLow (approx p) + 1 :=
  ⟨OrcaCorrection.tickLow_monotone (approx_mono hp hpq),
    OrcaCorrection.tickHigh_monotone (approx_mono hp hpq),
    OrcaCorrection.tick_estimates_adjacent _⟩

end OrcaLogModel

open Aeneas Aeneas.Std
open orca_whirlpool_math

namespace OrcaLoopModel

/-- Remaining digits represented at their final Q64 weight, not as a stateful
accumulator. This allows the generated loop to use a residual-value invariant. -/
def tail (k x : Nat) : Nat := OrcaSquaring.digits (14 - k) x * 2 ^ 50

theorem tail_step (k x : Nat) (hk : k < 14) :
    tail k x = 2 ^ (63 - k) * OrcaSquaring.nextBit x + tail (k + 1) (OrcaSquaring.renormalize x) := by
  have e : 14 - k = 14 - (k + 1) + 1 := by omega
  unfold tail
  nth_rewrite 1 [e]
  rw [OrcaSquaring.digits, Nat.add_mul, Nat.mul_assoc, ← Nat.pow_add]
  rw [show 14 - (k + 1) + 50 = 63 - k by omega, Nat.mul_comm (OrcaSquaring.nextBit x)]

theorem tail_lt (k x : Nat) (hk : k ≤ 14) (hl : 2 ^ 63 ≤ x) (hh : x < 2 ^ 64) :
    tail k x < 2 ^ (64 - k) := by
  have h := OrcaSquaring.digits_lt (14 - k) x hl hh
  unfold tail
  rw [show 64 - k = (14 - k) + 50 by omega, Nat.pow_add]
  exact Nat.mul_lt_mul_of_pos_right h (by decide)

private theorem fitsI128 (n : Nat) (hn : n ≤ 2 ^ 64) :
    IScalar.min .I128 ≤ (n : Int) ∧ (n : Int) ≤ IScalar.max .I128 := by
  simp only [IScalar.min_IScalarTy_I128_eq, IScalar.max_IScalarTy_I128_eq, I128.min_eq, I128.max_eq]
  omega

private theorem precision_value : math.tick_math.BIT_PRECISION = 14#u32 := by
  unfold math.tick_math.BIT_PRECISION
  rfl

private def stable (goal : Nat) (s : I128 × U32 × I128 × U128) : Prop :=
  s.2.1.val ≤ 14 ∧ s.1.val = ((2 ^ (63 - s.2.1.val) : Nat) : Int) ∧
    2 ^ 63 ≤ s.2.2.2.val ∧ s.2.2.2.val < 2 ^ 64 ∧
    ∃ a : Nat, s.2.2.1.val = (a : Int) ∧ a + tail s.2.1.val s.2.2.2.val = goal

set_option maxHeartbeats 3000000 in
/-- The actual translated loop returns the weighted fractional digits. -/
theorem run_fraction (r : U128) (hl : 2 ^ 63 ≤ r.val) (hh : r.val < 2 ^ 64) :
    math.tick_math.tick_index_from_sqrt_price_loop 9223372036854775808#i128 0#u32 0#i128 r ⦃ out =>
      out.val = (tail 0 r.val : Int) ⦄ := by
  let goal := tail 0 r.val
  have hgoal : goal < 2 ^ 64 := tail_lt 0 r.val (by decide) hl hh
  unfold math.tick_math.tick_index_from_sqrt_price_loop
  apply loop.spec_decr_nat (fun s => 14 - s.2.1.val) (stable goal)
  · rintro ⟨bit, k, acc, x⟩ ⟨hk, hb, hx0, hx1, a, ha, he⟩
    simp only at hk hb hx0 hx1 ha he
    have hbit : 0#i128 < bit := by
      have bp : (0 : Nat) < 2 ^ (63 - k.val) := Nat.two_pow_pos _
      simp
      omega
    unfold math.tick_math.tick_index_from_sqrt_price_loop.body
    simp only [hbit, ite_true, precision_value]
    by_cases hmore : k.val < 14
    · have hc : k < 14#u32 := by simpa using hmore
      simp only [hc, ite_true]
      obtain ⟨hm, hn, hr0, hr1⟩ := OrcaSquaring.step_bounds x.val hx0 hx1
      apply WP.spec_bind (UScalar.mul_spec (x := x) (y := x) (by simp [U128.max_eq]; omega))
      intro square hsq
      apply WP.spec_bind (UScalar.ShiftRight_spec square 127#u32 (by simp))
      rintro top ⟨htop, -⟩
      have htv : top.val = OrcaSquaring.nextBit x.val := by
        rw [htop, Nat.shiftRight_eq_div_pow, hsq]
        rfl
      apply WP.spec_bind (UScalar.add_spec (x := 63#u128) (y := top) (by simp [U128.max_eq]; omega))
      intro shift hshift
      have hsv : shift.val = 63 + OrcaSquaring.nextBit x.val := by rw [hshift, htv]; rfl
      apply WP.spec_bind (UScalar.ShiftRight_spec square shift (by rw [hsv]; simp; omega))
      rintro x' ⟨hnew, -⟩
      have hx' : x'.val = OrcaSquaring.renormalize x.val := by
        rw [hnew, Nat.shiftRight_eq_div_pow, hsq, hsv]
        rfl
      apply WP.spec_bind (UScalar.hcast_inBounds_spec .I128 top (by simp [I128.max_eq]; omega))
      intro castTop hcast
      let part := 2 ^ (63 - k.val) * OrcaSquaring.nextBit x.val
      have hpart : bit.val * castTop.val = (part : Int) := by rw [hb, hcast, htv]; push_cast; rfl
      have he' : a + part + tail (k.val + 1) x'.val = goal := by
        rw [hx', Nat.add_assoc]; change a + (2 ^ (63 - k.val) * OrcaSquaring.nextBit x.val + tail (k.val + 1) (OrcaSquaring.renormalize x.val)) = goal; rw [← tail_step _ _ hmore]
        exact he
      have hfit := fitsI128 part (by omega)
      apply WP.spec_bind (IScalar.mul_spec (x := bit) (y := castTop)
        (hpart ▸ hfit.1) (hpart ▸ hfit.2))
      intro added hadd
      have hasum : acc.val + added.val = ((a + part : Nat) : Int) := by rw [ha, hadd, hpart]; norm_cast
      have hsum := fitsI128 (a + part) (by omega)
      apply WP.spec_bind (IScalar.add_spec (x := acc) (y := added)
        (hasum ▸ hsum.1) (hasum ▸ hsum.2))
      intro acc' hacc'
      apply WP.spec_bind (IScalar.ShiftRight_IScalar_spec bit 1#i32 (by simp) (by simp))
      rintro bit' ⟨hbit', -⟩
      apply WP.spec_bind (UScalar.add_spec (x := k) (y := 1#u32) (by simp [U32.max_eq]; omega))
      intro k' hk'
      have hk1 : k'.val = k.val + 1 := by rw [hk']; rfl
      simp only [WP.spec_ok]
      refine ⟨⟨by simp [hk1]; omega, ?_, by simpa only [hx'] using hr0, by simpa only [hx'] using hr1,
          a + part, ?_, ?_⟩, ?_⟩
      · simp only
        rw [hbit', Int.shiftRight_eq_div_pow, hb, hk1,
          show 63 - k.val = (63 - (k.val + 1)) + 1 by omega, Nat.pow_succ]
        simp
      · simp only [hacc', hasum]
      · simpa only [hk1] using he'
      · change 14 - k'.val < 14 - k.val
        omega
    · have hk14 : k.val = 14 := by omega
      have hc : ¬ k < 14#u32 := by simpa using hmore
      simp only [hc, ite_false, WP.spec_ok]
      have hz : tail k.val x.val = 0 := by simp [tail, hk14, OrcaSquaring.digits]
      simp only [hz, Nat.add_zero] at he
      change acc.val = (goal : Int)
      rw [ha, he]
  · exact ⟨by change (0 : Nat) ≤ 14; omega, rfl, hl, hh, 0, rfl, by simp [goal]⟩

end OrcaLoopModel

namespace OrcaForward

def positiveCoeffs : List Nat := [79232123823359799118286999567, 79236085330515764027303304731, 79244008939048815603706035061, 79259858533276714757314932305, 79291567232598584799939703904, 79355022692464371645785046466, 79482085999252804386437311141, 79736823300114093921829183326, 80248749790819932309965073892, 81282483887344747381513967011, 83390072131320151908154831281, 87770609709833776024991924138, 97234110755111693312479820773, 119332217159966728226237229890, 179736315981702064433883588727, 407748233172238350107850275304, 2098478828474011932436660412517, 55581415166113811149459800483533, 38992368544603139932233054999993551]
def negativeCoeffs : List Nat := [18445821805675392311, 18444899583751176498, 18443055278223354162, 18439367220385604838, 18431993317065449817, 18417254355718160513, 18387811781193591352, 18329067761203520168, 18212142134806087854, 17980523815641551639, 17526086738831147013, 16651378430235024244, 15030750278693429944, 12247334978882834399, 8131365268884726200, 3584323654723342297, 696457651847595233, 26294789957452057, 37481735321082]

/-- Round at each multiplication, in the same order as the pinned implementation. -/
def foldRatio (cs : List Nat) (scale b a : Nat) : Nat :=
  match cs with
  | [] => a
  | c :: rest => foldRatio rest scale (b / 2) (if b % 2 = 1 then a * c / scale else a)

def price (t : Int) : Nat :=
  if 0 ≤ t then foldRatio positiveCoeffs (2 ^ 96) t.toNat (2 ^ 96) / 2 ^ 32
  else foldRatio negativeCoeffs (2 ^ 64) t.natAbs (2 ^ 64)

def low (p : Nat) : Int := OrcaCorrection.tickLow (OrcaLogModel.approx p)
def high (p : Nat) : Int := OrcaCorrection.tickHigh (OrcaLogModel.approx p)

theorem endpoints : price (-443636) = 4295048016 ∧ price 443636 = 79226673515401279992447579055 := by decide +kernel

theorem high_min : high 4295048016 = -443636 := by decide +kernel
theorem high_max : high 79226673515401279992447579055 = 443636 := by decide +kernel

theorem low_min : low 4295048016 = -443637 := by decide +kernel
theorem low_max : low 79226673515401279992447579055 = 443635 := by decide +kernel

end OrcaForward

/-
Forward-price refinement from Auguste Sirois (augustesirois), Lean Directory b-031 PR #74,
commit d6d22f7a94f00c9830abe2ac1f77b3811c767894. Used under the MIT license.
MIT License

Copyright (c) 2026 LeanSVM

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the "Software"), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.

-/
/-! A plain-`Nat` model of Orca's `sqrt_price_from_tick_index` (tick_math.rs at 0f478e7a), mirroring the Rust:
bit `i` of the tick (or of its absolute value, for negative ticks) multiplies the ratio by a fixed constant
and shifts right, positive ticks in Q96 (`mul_shift_96`) with a final `>> 32`, negative ticks in Q64. -/

namespace B031

def MIN_TICK : Int := -443636
def MAX_TICK : Int := 443636

/-- Multipliers for bits 1..18 of a positive tick (Q96). -/
def posMul : List Nat := [79236085330515764027303304731, 79244008939048815603706035061,
  79259858533276714757314932305, 79291567232598584799939703904, 79355022692464371645785046466,
  79482085999252804386437311141, 79736823300114093921829183326, 80248749790819932309965073892,
  81282483887344747381513967011, 83390072131320151908154831281, 87770609709833776024991924138,
  97234110755111693312479820773, 119332217159966728226237229890, 179736315981702064433883588727,
  407748233172238350107850275304, 2098478828474011932436660412517, 55581415166113811149459800483533,
  38992368544603139932233054999993551]

/-- Multipliers for bits 1..18 of the absolute value of a negative tick (Q64). -/
def negMul : List Nat := [18444899583751176498, 18443055278223354162, 18439367220385604838,
  18431993317065449817, 18417254355718160513, 18387811781193591352, 18329067761203520168,
  18212142134806087854, 17980523815641551639, 17526086738831147013, 16651378430235024244,
  15030750278693429944, 12247334978882834399, 8131365268884726200, 3584323654723342297,
  696457651847595233, 26294789957452057, 37481735321082]

/-- The Q96 ratio of a positive tick before the final shift: the value `get_sqrt_price_positive_tick`
holds just before `ratio >> 32`. -/
def posPre (t : Nat) : Nat :=
  (List.range 18).foldl (fun r i => if t.testBit (i + 1) then r * posMul[i]! / 2 ^ 96 else r)
    (if t.testBit 0 then 79232123823359799118286999567 else 2 ^ 96)

/-- `get_sqrt_price_negative_tick`, on the absolute value `a` of the tick. -/
def negVal (a : Nat) : Nat :=
  (List.range 18).foldl (fun r i => if a.testBit (i + 1) then r * negMul[i]! / 2 ^ 64 else r)
    (if a.testBit 0 then 18445821805675392311 else 2 ^ 64)

/-- `sqrt_price_from_tick_index`. -/
def sqrtPrice (t : Int) : Nat :=
  if 0 ≤ t then posPre t.toNat / 2 ^ 32 else negVal t.natAbs


/-! Proof helpers. -/

/-- One positive step, with the bit predicate abstracted. -/
def pstep (p : Nat → Bool) (r i : Nat) : Nat := if p (i + 1) then r * posMul[i]! / 2 ^ 96 else r

/-- The positive starting value, with the bit predicate abstracted. -/
def pinit (p : Nat → Bool) : Nat := if p 0 then 79232123823359799118286999567 else 2 ^ 96

/-- One negative step, with the bit predicate abstracted. -/
def nstep (p : Nat → Bool) (r i : Nat) : Nat := if p (i + 1) then r * negMul[i]! / 2 ^ 64 else r

/-- The negative starting value, with the bit predicate abstracted. -/
def ninit (p : Nat → Bool) : Nat := if p 0 then 18445821805675392311 else 2 ^ 64

/-- Every negative step applied (worst-case gap shrink). -/
def nall (r i : Nat) : Nat := r * negMul[i]! / 2 ^ 64

theorem posPre_eq (t : Nat) : posPre t = (List.range 18).foldl (pstep t.testBit) (pinit t.testBit) := rfl

theorem negVal_eq (a : Nat) : negVal a = (List.range 18).foldl (nstep a.testBit) (ninit a.testBit) := rfl

theorem posMul_ge : ∀ i, i < 18 → 2 ^ 96 ≤ posMul[i]! := by decide

theorem negMul_le : ∀ i, i < 18 → negMul[i]! ≤ 2 ^ 64 := by decide

/-- A step `x ↦ x*c/D` with `c ≥ D` keeps an additive gap. -/
theorem mul_div_gap {x y g c D : Nat} (hD : 0 < D) (hc : D ≤ c) (h : x + g ≤ y) :
    x * c / D + g ≤ y * c / D := by
  rw [← Nat.add_mul_div_right _ _ hD]
  apply Nat.div_le_div_right
  calc x * c + g * D ≤ x * c + g * c := Nat.add_le_add_left (Nat.mul_le_mul_left g hc) _
    _ = (x + g) * c := (Nat.add_mul x g c).symm
    _ ≤ y * c := Nat.mul_le_mul_right c h

/-- A step `x ↦ x*d/D` maps a gap `g` to at least `g*d/D`. -/
theorem mul_div_gap' {x y g d D : Nat} (h : x + g ≤ y) :
    x * d / D + g * d / D ≤ y * d / D := by
  refine Nat.le_trans Nat.div_add_div_le_add_div (Nat.div_le_div_right ?_)
  rw [← Nat.add_mul]
  exact Nat.mul_le_mul_right d h

theorem pfold_congr (p q : Nat → Bool) :
    ∀ (L : List Nat) (x : Nat), (∀ i ∈ L, p (i + 1) = q (i + 1)) →
      L.foldl (pstep p) x = L.foldl (pstep q) x := by
  intro L
  induction L with
  | nil => intro x _; rfl
  | cons a L ih =>
    intro x h
    simp only [List.foldl_cons]
    have ha : pstep p x a = pstep q x a := by
      unfold pstep; rw [h a (List.mem_cons_self ..)]
    rw [ha]
    exact ih _ (fun i hi => h i (List.mem_cons_of_mem _ hi))

theorem nfold_congr (p q : Nat → Bool) :
    ∀ (L : List Nat) (x : Nat), (∀ i ∈ L, p (i + 1) = q (i + 1)) →
      L.foldl (nstep p) x = L.foldl (nstep q) x := by
  intro L
  induction L with
  | nil => intro x _; rfl
  | cons a L ih =>
    intro x h
    simp only [List.foldl_cons]
    have ha : nstep p x a = nstep q x a := by
      unfold nstep; rw [h a (List.mem_cons_self ..)]
    rw [ha]
    exact ih _ (fun i hi => h i (List.mem_cons_of_mem _ hi))

/-- Positive side: common steps keep an additive gap. -/
theorem pfold_gap (p q : Nat → Bool) :
    ∀ (L : List Nat) (x y g : Nat), (∀ i ∈ L, p (i + 1) = q (i + 1)) → (∀ i ∈ L, i < 18) →
      x + g ≤ y → L.foldl (pstep p) x + g ≤ L.foldl (pstep q) y := by
  intro L
  induction L with
  | nil => intro x y g _ _ h; exact h
  | cons a L ih =>
    intro x y g hpq hL h
    simp only [List.foldl_cons]
    apply ih _ _ _ (fun i hi => hpq i (List.mem_cons_of_mem _ hi))
      (fun i hi => hL i (List.mem_cons_of_mem _ hi))
    unfold pstep
    rw [hpq a (List.mem_cons_self ..)]
    split
    · exact mul_div_gap (Nat.two_pow_pos 96) (posMul_ge a (hL a (List.mem_cons_self ..))) h
    · exact h

/-- Negative side: common steps shrink a gap `g` to at least its image under all the steps. -/
theorem nfold_gap (p q : Nat → Bool) :
    ∀ (L : List Nat) (x y g : Nat), (∀ i ∈ L, p (i + 1) = q (i + 1)) → (∀ i ∈ L, i < 18) →
      x + g ≤ y → L.foldl (nstep p) x + L.foldl nall g ≤ L.foldl (nstep q) y := by
  intro L
  induction L with
  | nil => intro x y g _ _ h; exact h
  | cons a L ih =>
    intro x y g hpq hL h
    simp only [List.foldl_cons]
    apply ih _ _ _ (fun i hi => hpq i (List.mem_cons_of_mem _ hi))
      (fun i hi => hL i (List.mem_cons_of_mem _ hi))
    unfold nstep nall
    rw [hpq a (List.mem_cons_self ..)]
    split
    · exact mul_div_gap' h
    · refine Nat.le_trans (Nat.add_le_add_left ?_ x) h
      apply Nat.div_le_of_le_mul
      rw [Nat.mul_comm]
      exact Nat.mul_le_mul_right g (negMul_le a (hL a (List.mem_cons_self ..)))

theorem foldl_range_split {β : Type} (f : β → Nat → β) (x : β) (k : Nat) (hk : k ≤ 18) :
    (List.range 18).foldl f x =
      ((List.range (18 - k)).map (k + ·)).foldl f ((List.range k).foldl f x) := by
  have e : List.range 18 = List.range (k + (18 - k)) := by congr 1; omega
  rw [e, List.range_add, List.foldl_append]

theorem mem_tail {k i : Nat} (hk : k ≤ 18) (hi : i ∈ (List.range (18 - k)).map (k + ·)) :
    k ≤ i ∧ i < 18 := by
  simp only [List.mem_map, List.mem_range] at hi
  obtain ⟨j, hj, rfl⟩ := hi
  omega

/-- The 19 literal positive gap facts: with only bit `k` set the prefix beats
bits `0..k-1` set by at least `2^32`. -/
theorem pos_lit : ∀ k, k < 19 →
    (List.range k).foldl (pstep (fun j => decide (j < k))) (pinit (fun j => decide (j < k))) + 2 ^ 32 ≤
      (List.range k).foldl (pstep (fun j => decide (j = k))) (pinit (fun j => decide (j = k))) := by
  decide

/-- The 19 literal negative gap facts. -/
theorem neg_lit : ∀ k, k < 19 →
    (List.range k).foldl (nstep (fun j => decide (j = k))) (ninit (fun j => decide (j = k))) ≤
      (List.range k).foldl (nstep (fun j => decide (j < k))) (ninit (fun j => decide (j < k))) ∧
    1 ≤ ((List.range (18 - k)).map (k + ·)).foldl nall
      ((List.range k).foldl (nstep (fun j => decide (j < k))) (ninit (fun j => decide (j < k))) -
        (List.range k).foldl (nstep (fun j => decide (j = k))) (ninit (fun j => decide (j = k)))) := by
  decide



/-- Bits of `t` and `t+1` when `k` is the number of trailing one bits of `t`. -/
theorem bits_succ (t k : Nat) (hlow : ∀ i < k, t.testBit i = true) (hk : t.testBit k = false) :
    (∀ i, i < k → t.testBit i = true ∧ (t + 1).testBit i = false) ∧ (t + 1).testBit k = true ∧
      (∀ i, k < i → (t + 1).testBit i = t.testBit i) ∧ 2 ^ k ≤ t + 1 := by
  have hmod : t % 2 ^ (k + 1) = 2 ^ k - 1 := by
    apply Nat.eq_of_testBit_eq; intro i
    rw [Nat.testBit_mod_two_pow, Nat.testBit_two_pow_sub_one]
    by_cases hi : i < k
    · simp [hi, hlow i hi, show i < k + 1 by omega]
    · by_cases hik : i = k
      · subst hik; simp [hk]
      · simp [hi, show ¬ i < k + 1 by omega]
  have hpos : 0 < 2 ^ k := Nat.two_pow_pos k
  have hp : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ, Nat.mul_comm]
  have hlt : 2 ^ k - 1 < 2 ^ (k + 1) := by omega
  have hlt2 : 2 ^ k < 2 ^ (k + 1) := by omega
  have ht : t = 2 ^ (k + 1) * (t / 2 ^ (k + 1)) + (2 ^ k - 1) := by
    rw [← hmod]; exact (Nat.div_add_mod t _).symm
  generalize t / 2 ^ (k + 1) = h at ht
  have ht1 : t + 1 = 2 ^ (k + 1) * h + 2 ^ k := by omega
  have b0 : ∀ i, t.testBit i = if i < k + 1 then decide (i < k) else h.testBit (i - (k + 1)) := by
    intro i; rw [ht, Nat.testBit_two_pow_mul_add _ hlt, Nat.testBit_two_pow_sub_one]
  have b1 : ∀ i, (t + 1).testBit i = if i < k + 1 then decide (k = i) else h.testBit (i - (k + 1)) := by
    intro i; rw [ht1, Nat.testBit_two_pow_mul_add _ hlt2, Nat.testBit_two_pow]
  refine ⟨fun i hi => ?_, ?_, fun i hi => ?_, by omega⟩
  · rw [b0, b1]; simp [hi, show i < k + 1 by omega, show k ≠ i by omega]
  · rw [b1]; simp
  · rw [b0, b1]; simp [show ¬ i < k + 1 by omega]

/-- Trailing ones: some `k ≤ 18` with bits `0..k-1` of `t` set and bit `k` clear. -/
theorem trailing (t : Nat) (ht : t + 1 < 2 ^ 19) :
    ∃ k, k ≤ 18 ∧ (∀ i < k, t.testBit i = true) ∧ t.testBit k = false := by
  classical
  have hex : ∃ k, t.testBit k = false := ⟨19, Nat.testBit_lt_two_pow (by omega)⟩
  have hlow : ∀ i < Nat.find hex, t.testBit i = true := by
    intro i hi; have := Nat.find_min hex hi; simpa using this
  have hk := Nat.find_spec hex
  refine ⟨Nat.find hex, ?_, hlow, hk⟩
  have h4 := (bits_succ t _ hlow hk).2.2.2
  by_contra hc
  have : 2 ^ 19 ≤ 2 ^ Nat.find hex := Nat.pow_le_pow_right (by norm_num) (by omega)
  omega

/-- The positive single step: consecutive ticks differ by at least `2^32` before the final shift. -/
theorem posPre_step (t : Nat) (ht : t + 1 < 2 ^ 19) : posPre t + 2 ^ 32 ≤ posPre (t + 1) := by
  obtain ⟨k, hk18, hlow, hk⟩ := trailing t ht
  obtain ⟨ha, hb, hc, -⟩ := bits_succ t k hlow hk
  have pt : ∀ j, j ≤ k → t.testBit j = decide (j < k) := by
    intro j hj
    rcases Nat.lt_or_eq_of_le hj with h | h
    · simp [h, (ha j h).1]
    · subst h; simp [hk]
  have pt1 : ∀ j, j ≤ k → (t + 1).testBit j = decide (j = k) := by
    intro j hj
    rcases Nat.lt_or_eq_of_le hj with h | h
    · simp [(ha j h).2, Nat.ne_of_lt h]
    · subst h; simp [hb]
  have e0 : (List.range k).foldl (pstep t.testBit) (pinit t.testBit) =
      (List.range k).foldl (pstep (fun j => decide (j < k))) (pinit (fun j => decide (j < k))) := by
    have : pinit t.testBit = pinit (fun j => decide (j < k)) := by
      unfold pinit; rw [pt 0 (Nat.zero_le _)]
    rw [this]
    exact pfold_congr _ _ _ _ (fun i hi => pt _ (by simp at hi; omega))
  have e1 : (List.range k).foldl (pstep (t + 1).testBit) (pinit (t + 1).testBit) =
      (List.range k).foldl (pstep (fun j => decide (j = k))) (pinit (fun j => decide (j = k))) := by
    have : pinit (t + 1).testBit = pinit (fun j => decide (j = k)) := by
      unfold pinit; rw [pt1 0 (Nat.zero_le _)]
    rw [this]
    exact pfold_congr _ _ _ _ (fun i hi => pt1 _ (by simp at hi; omega))
  rw [posPre_eq, posPre_eq, foldl_range_split _ _ k hk18, foldl_range_split _ _ k hk18, e0, e1]
  apply pfold_gap
  · intro i hi; exact (hc _ (by have := mem_tail hk18 hi; omega)).symm
  · intro i hi; exact (mem_tail hk18 hi).2
  · exact pos_lit k (by omega)

/-- The negative single step on absolute values: `negVal (a+1) < negVal a`. -/
theorem negVal_step (a : Nat) (ha1 : a + 1 < 2 ^ 19) : negVal (a + 1) < negVal a := by
  obtain ⟨k, hk18, hlow, hk⟩ := trailing a ha1
  obtain ⟨ha, hb, hc, -⟩ := bits_succ a k hlow hk
  have pt : ∀ j, j ≤ k → a.testBit j = decide (j < k) := by
    intro j hj
    rcases Nat.lt_or_eq_of_le hj with h | h
    · simp [h, (ha j h).1]
    · subst h; simp [hk]
  have pt1 : ∀ j, j ≤ k → (a + 1).testBit j = decide (j = k) := by
    intro j hj
    rcases Nat.lt_or_eq_of_le hj with h | h
    · simp [(ha j h).2, Nat.ne_of_lt h]
    · subst h; simp [hb]
  have e0 : (List.range k).foldl (nstep a.testBit) (ninit a.testBit) =
      (List.range k).foldl (nstep (fun j => decide (j < k))) (ninit (fun j => decide (j < k))) := by
    have : ninit a.testBit = ninit (fun j => decide (j < k)) := by
      unfold ninit; rw [pt 0 (Nat.zero_le _)]
    rw [this]
    exact nfold_congr _ _ _ _ (fun i hi => pt _ (by simp at hi; omega))
  have e1 : (List.range k).foldl (nstep (a + 1).testBit) (ninit (a + 1).testBit) =
      (List.range k).foldl (nstep (fun j => decide (j = k))) (ninit (fun j => decide (j = k))) := by
    have : ninit (a + 1).testBit = ninit (fun j => decide (j = k)) := by
      unfold ninit; rw [pt1 0 (Nat.zero_le _)]
    rw [this]
    exact nfold_congr _ _ _ _ (fun i hi => pt1 _ (by simp at hi; omega))
  rw [negVal_eq, negVal_eq, foldl_range_split _ _ k hk18, foldl_range_split _ _ k hk18, e0, e1]
  obtain ⟨hle, hone⟩ := neg_lit k (by omega)
  have := nfold_gap (a + 1).testBit a.testBit ((List.range (18 - k)).map (k + ·)) _ _ _
    (fun i hi => hc _ (by have := mem_tail hk18 hi; omega)) (fun i hi => (mem_tail hk18 hi).2)
    (Nat.add_sub_of_le hle).le
  omega

theorem posPre_le_of_le (t s : Nat) (hts : t ≤ s) (hs : s < 2 ^ 19) : posPre t ≤ posPre s := by
  induction s with
  | zero => rw [Nat.le_zero.mp hts]
  | succ n ih =>
    rcases Nat.lt_or_eq_of_le hts with h | h
    · have := posPre_step n hs
      have := ih (by omega) (by omega)
      omega
    · rw [h]

theorem sqrtPrice_step (t : Int) (h1 : MIN_TICK ≤ t) (h2 : t + 1 ≤ MAX_TICK) :
    sqrtPrice t < sqrtPrice (t + 1) := by
  unfold MIN_TICK at h1
  unfold MAX_TICK at h2
  unfold sqrtPrice
  rcases Int.lt_or_le t (-1) with h | h
  · simp only [show ¬ (0 : Int) ≤ t by omega, show ¬ (0 : Int) ≤ t + 1 by omega, ↓reduceIte]
    obtain ⟨a, ha⟩ : ∃ a : Nat, (t + 1).natAbs = a ∧ t.natAbs = a + 1 := ⟨(t + 1).natAbs, rfl, by omega⟩
    rw [ha.1, ha.2]
    exact negVal_step a (by omega)
  · rcases Int.lt_or_le t 0 with h' | h'
    · have : t = -1 := by omega
      subst this
      decide
    · simp only [h', show (0 : Int) ≤ t + 1 by omega, ↓reduceIte]
      have e : (t + 1).toNat = t.toNat + 1 := by omega
      rw [e]
      have := posPre_step t.toNat (by omega)
      have h32 : (posPre t.toNat + 2 ^ 32) / 2 ^ 32 = posPre t.toNat / 2 ^ 32 + 1 :=
        Nat.add_div_right _ (Nat.two_pow_pos 32)
      have := Nat.div_le_div_right (c := 2 ^ 32) this
      omega

/-- Strictly increasing on the valid ticks. -/
theorem sqrtPrice_strictMono (t1 t2 : Int) (h1 : MIN_TICK ≤ t1) (h12 : t1 < t2) (h2 : t2 ≤ MAX_TICK) :
    sqrtPrice t1 < sqrtPrice t2 := by
  have key : ∀ n : Nat, ∀ t : Int, MIN_TICK ≤ t → t + n + 1 ≤ MAX_TICK →
      sqrtPrice t < sqrtPrice (t + n + 1) := by
    intro n
    induction n with
    | zero => intro t ht h; simpa using sqrtPrice_step t ht (by simpa using h)
    | succ n ih =>
      intro t ht h
      have h1 := ih t ht (by push_cast at h; omega)
      have h2 := sqrtPrice_step (t + n + 1) (by omega) (by push_cast at h; omega)
      have e : t + ((n + 1 : Nat) : Int) + 1 = t + n + 1 + 1 := by push_cast; ring
      rw [e]
      omega
  have e : t2 = t1 + ((t2 - t1 - 1).toNat : Nat) + 1 := by omega
  rw [e]
  exact key _ t1 h1 (by omega)

/-- Every intermediate Q96 ratio of a valid positive tick stays below `2^128`, so `mul_shift_96`'s
`try_into_u128().unwrap()` never panics: the ratio after bits `0..i` is `posPre (t % 2^(i+1))`. -/
theorem posPre_lt (t : Nat) (ht : t ≤ 443636) : posPre t < 2 ^ 128 := by
  have h := posPre_le_of_le t 443636 ht (by norm_num)
  have h2 : posPre 443636 < 2 ^ 128 := by decide
  omega

end B031

open Aeneas Aeneas.Std Result orca_whirlpool_math

namespace B031Proof

theorem U64_MAX_eq : math.u256_math.U64_MAX = ok (UScalar.cast .U128 core.num.U64.MAX) := by
  unfold math.u256_math.U64_MAX; rfl

theorem RES_eq : math.u256_math.U64_RESOLUTION = 64#u32 := by
  unfold math.u256_math.U64_RESOLUTION; rfl

theorem and_rmax (n : Nat) : n &&& U64.rMax = n % 18446744073709551616 := by
  rw [show U64.rMax = 2^64 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]

theorem u128_lt (x : U128) : x.val < 340282366920938463463374607431768211456 := by
  have := x.hBounds; simpa using this

theorem and_max (x : U128) : (x &&& UScalar.cast .U128 core.num.U64.MAX).val = x.val % 2 ^ 64 := by
  have : U64.rMax = 2 ^ 64 - 1 := rfl
  simp [core.num.U64.MAX, this]
  rw [show (18446744073709551615:Nat) = 2^64 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]

theorem lo_u128_spec (x : U128) :
    U128.Insts.Orca_whirlpool_mathMathU256_mathLoHi.lo_u128 x ⦃ r => r.val = x.val % 2 ^ 64 ⦄ := by
  simp only [U128.Insts.Orca_whirlpool_mathMathU256_mathLoHi.lo_u128, U64_MAX_eq, bind_ok]
  simp [WP.spec_ok]
  rw [and_rmax]

theorem hi_u128_spec (x : U128) :
    U128.Insts.Orca_whirlpool_mathMathU256_mathLoHi.hi_u128 x ⦃ r => r.val = x.val / 2 ^ 64 ⦄ := by
  simp only [U128.Insts.Orca_whirlpool_mathMathU256_mathLoHi.hi_u128, RES_eq]
  apply WP.spec_mono (UScalar.ShiftRight_spec x 64#u32 (by simp))
  intro z hz; rw [hz.1]; simp [Nat.shiftRight_eq_div_pow]

theorem lo_spec (x : U128) :
    U128.Insts.Orca_whirlpool_mathMathU256_mathLoHi.lo x ⦃ r => r.val = x.val % 2 ^ 64 ⦄ := by
  simp only [U128.Insts.Orca_whirlpool_mathMathU256_mathLoHi.lo, U64_MAX_eq, lift, bind_ok]
  simp [WP.spec_ok]
  rw [and_rmax, Nat.mod_mod]

theorem hi_spec (x : U128) :
    U128.Insts.Orca_whirlpool_mathMathU256_mathLoHi.hi x ⦃ r => r.val = x.val / 2 ^ 64 ⦄ := by
  simp only [U128.Insts.Orca_whirlpool_mathMathU256_mathLoHi.hi, RES_eq]
  apply WP.spec_bind (UScalar.ShiftRight_spec x 64#u32 (by simp))
  intro z hz
  simp [WP.spec_ok]
  rw [hz.1, Nat.shiftRight_eq_div_pow]
  have := u128_lt x
  have h64 : (64#u32).val = 64 := by simp
  rw [h64]; omega

theorem or_add (a b k : Nat) (hb : b < 2 ^ k) : (a * 2 ^ k) ||| b = a * 2 ^ k + b := by
  rw [Nat.mul_comm, ← Nat.two_pow_add_eq_or_of_lt hb]

theorem hi_lo_spec (a b : U64) :
    math.u256_math.hi_lo a b ⦃ r => r.val = a.val * 2 ^ 64 + b.val ⦄ := by
  simp only [math.u256_math.hi_lo, RES_eq, lift, bind_ok]
  apply WP.spec_bind (UScalar.ShiftLeft_spec (UScalar.cast .U128 a) 64#u32 _ (by simp) rfl)
  intro c hc
  simp [WP.spec_ok]
  simp only [UScalar.val_or, hc.1]
  have ha := a.hBounds; have hb := b.hBounds
  have hs : U128.size = 2^128 := by simp [U128.size, U128.numBits]
  simp [hs] at *
  rw [Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega), or_add _ _ _ (by simpa using hb)]; rfl

def dg (a : math.u256_math.U256Muldiv) (i : Nat) : Nat := (a.items.val.getD i 0#u64).val

def V (a : math.u256_math.U256Muldiv) : Nat := dg a 0 + dg a 1 * 2 ^ 64 + dg a 2 * 2 ^ 128 + dg a 3 * 2 ^ 192

theorem new_spec (h l : U128) : math.u256_math.U256Muldiv.new h l ⦃ r =>
    dg r 0 = l.val % 2 ^ 64 ∧ dg r 1 = l.val / 2 ^ 64 ∧ dg r 2 = h.val % 2 ^ 64 ∧ dg r 3 = h.val / 2 ^ 64 ⦄ := by
  unfold math.u256_math.U256Muldiv.new
  apply WP.spec_bind (lo_spec l); intro a0 h0
  apply WP.spec_bind (hi_spec l); intro a1 h1
  apply WP.spec_bind (lo_spec h); intro a2 h2
  apply WP.spec_bind (hi_spec h); intro a3 h3
  simp only [WP.spec_ok, dg, Array.make]
  simp [h0, h1, h2, h3]

theorem U128_max_eq : UScalar.max .U128 = 2 ^ 128 - 1 := by simp [UScalar.max, UScalarTy.numBits, U128.max, U128.numBits]

theorem mul64 (a b : Nat) (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) : a * b ≤ UScalar.max .U128 := by
  rw [U128_max_eq]
  have := Nat.mul_lt_mul'' ha hb
  rw [← pow_add] at this; omega

theorem mul_arith (B vh nh c0 a1 b0 : Nat) :
    (vh * nh + (c0 / B + a1 % B + b0 % B) / B + a1 / B + b0 / B) * B ^ 2 +
      ((c0 / B + a1 % B + b0 % B) % B) * B + c0 % B = vh * nh * B ^ 2 + (a1 + b0) * B + c0 := by
  have h0 := Nat.div_add_mod c0 B; have h1 := Nat.div_add_mod a1 B; have h2 := Nat.div_add_mod b0 B
  generalize c0 / B = q0, c0 % B = r0 at *
  generalize a1 / B = q1, a1 % B = r1 at *
  generalize b0 / B = q2, b0 % B = r2 at *
  subst h0 h1 h2
  have h3 := Nat.div_add_mod (q0 + r1 + r2) B
  generalize (q0 + r1 + r2) / B = q3, (q0 + r1 + r2) % B = r3 at *
  have h4 : (B * q3 + r3) * B = (q0 + r1 + r2) * B := by rw [h3]
  nlinarith [h4]

theorem mul_u256_spec (v n : U128) : math.u256_math.mul_u256 v n ⦃ r => V r = v.val * n.val ⦄ := by
  unfold math.u256_math.mul_u256
  have hv := u128_lt v; have hn := u128_lt n
  apply WP.spec_bind (lo_u128_spec v); intro i hi
  apply WP.spec_bind (lo_u128_spec n); intro i1 hi1
  have hil : i.val < 2 ^ 64 := by rw [hi]; omega
  have hi1l : i1.val < 2 ^ 64 := by rw [hi1]; omega
  apply WP.spec_bind (UScalar.mul_spec (mul64 _ _ hil hi1l)); intro c0 hc0
  apply WP.spec_bind (hi_u128_spec n); intro i2 hi2
  have hi2l : i2.val < 2 ^ 64 := by rw [hi2]; omega
  apply WP.spec_bind (UScalar.mul_spec (mul64 _ _ hil hi2l)); intro a1 ha1
  apply WP.spec_bind (hi_u128_spec v); intro i3 hi3
  have hi3l : i3.val < 2 ^ 64 := by rw [hi3]; omega
  apply WP.spec_bind (UScalar.mul_spec (mul64 _ _ hi3l hi1l)); intro b0 hb0
  apply WP.spec_bind (hi_u128_spec c0); intro i4 hi4
  apply WP.spec_bind (lo_u128_spec a1); intro i5 hi5
  have hc0l := u128_lt c0
  apply WP.spec_bind (UScalar.add_spec (by rw [U128_max_eq, hi4, hi5]; omega)); intro i6 hi6
  apply WP.spec_bind (lo_u128_spec b0); intro i7 hi7
  apply WP.spec_bind (UScalar.add_spec (by rw [U128_max_eq, hi6, hi7, hi4, hi5]; omega)); intro c1 hc1
  apply WP.spec_bind (lo_spec c1); intro i8 hi8
  apply WP.spec_bind (lo_spec c0); intro i9 hi9
  apply WP.spec_bind (hi_lo_spec i8 i9); intro c01 hc01
  have key := mul_arith (2 ^ 64) i3.val i2.val c0.val a1.val b0.val
  have hvn : v.val * n.val = i3.val * i2.val * (2 ^ 64) ^ 2 + (a1.val + b0.val) * 2 ^ 64 + c0.val := by
    rw [ha1, hb0, hc0, hi, hi1, hi2, hi3]
    have e1 := Nat.div_add_mod v.val (2 ^ 64); have e2 := Nat.div_add_mod n.val (2 ^ 64)
    generalize v.val / 2 ^ 64 = p1, v.val % 2 ^ 64 = p2 at *
    generalize n.val / 2 ^ 64 = p3, n.val % 2 ^ 64 = p4 at *
    rw [← e1, ← e2]; ring
  have hprod : v.val * n.val < 2 ^ 256 := by
    have := Nat.mul_lt_mul'' hv hn; norm_num at this ⊢; exact this
  rw [← hvn] at key
  rw [← hi4, ← hi5, ← hi7] at key
  rw [show i4.val + i5.val + i7.val = c1.val by rw [hc1, hi6]] at key
  have hC : i3.val * i2.val + c1.val / 2 ^ 64 + a1.val / 2 ^ 64 + b0.val / 2 ^ 64 < 2 ^ 128 := by
    generalize i3.val * i2.val + c1.val / 2 ^ 64 + a1.val / 2 ^ 64 + b0.val / 2 ^ 64 = C at key ⊢
    by_contra hc
    have h1 := Nat.mul_le_mul_right ((2 ^ 64) ^ 2) (not_lt.mp hc)
    have h2 : C * (2 ^ 64) ^ 2 ≤ v.val * n.val := by
      rw [← key]; exact le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)
    have h3 : (2:Nat) ^ 128 * (2 ^ 64) ^ 2 = 2 ^ 256 := by norm_num
    have := h1.trans h2; rw [h3] at this
    exact absurd hprod (not_lt.mpr this)
  apply WP.spec_bind (UScalar.mul_spec (mul64 _ _ hi3l hi2l)); intro i10 hi10
  apply WP.spec_bind (hi_u128_spec c1); intro i11 hi11
  apply WP.spec_bind (UScalar.add_spec (by rw [U128_max_eq, hi10, hi11]; omega)); intro i12 hi12
  apply WP.spec_bind (hi_u128_spec a1); intro i13 hi13
  apply WP.spec_bind (UScalar.add_spec (by rw [U128_max_eq, hi12, hi10, hi11, hi13]; omega)); intro i14 hi14
  apply WP.spec_bind (hi_u128_spec b0); intro i15 hi15
  apply WP.spec_bind (UScalar.add_spec (by rw [U128_max_eq, hi14, hi12, hi10, hi11, hi13, hi15]; omega)); intro c11 hc11
  apply WP.spec_mono (new_spec c11 c01)
  rintro r ⟨d0, d1, d2, d3⟩
  have hc11' : c11.val = i3.val * i2.val + c1.val / 2 ^ 64 + a1.val / 2 ^ 64 + b0.val / 2 ^ 64 := by
    rw [hc11, hi14, hi12, hi10, hi11, hi13, hi15]
  have hi8l : i8.val < 2 ^ 64 := by rw [hi8]; omega
  have hi9l : i9.val < 2 ^ 64 := by rw [hi9]; omega
  rw [V, d0, d1, d2, d3, hc01, ← key, ← hc11', ← hi8, ← hi9]
  have e1 := Nat.div_add_mod c11.val (2 ^ 64)
  generalize c11.val / 2 ^ 64 = p, c11.val % 2 ^ 64 = q at e1
  rw [← e1]
  omega

theorem range_next (a b : Usize) :
    core.iter.range.IteratorRange.next core.iter.range.StepUsize ⟨a, b⟩ = if h : a.val < b.val then
      ok (some a, ⟨UScalar.ofNatCore (a.val + 1) (by have := b.hBounds; omega), b⟩)
      else ok (none, ⟨a, b⟩) := by
  simp only [core.iter.range.IteratorRange.next, core.iter.range.StepUsize, core.iter.range.UScalarStep,
    liftFun2, bind_ok]
  by_cases h : a.val < b.val
  · have h1 : a.val < UScalar.max .Usize := by have := b.hBounds; scalar_tac
    split
    · simp [core.iter.range.UScalarStep.forward_checked, h1, bind_ok, core.clone.impls.CloneUsize.clone]
    · rename_i hc; exact absurd (decide_eq_true h) hc
  · split
    · rename_i hc; exact absurd (of_decide_eq_true hc) h
    · simp

theorem NUM_eq : math.u256_math.NUM_WORDS = 4#usize := by
  unfold math.u256_math.NUM_WORDS; rfl

theorem idx_spec (a : Std.Array U64 4#usize) (i : Usize) (hi : i.val < 4) :
    Array.index_usize a i ⦃ x => x.val = (a.val.getD i.val 0#u64).val ⦄ := by
  apply WP.spec_mono (Array.index_usize_spec a i (by simpa using hi))
  intro x hx; rw [hx, List.getD_eq_getElem]

theorem upd_spec (a : Std.Array U64 4#usize) (i : Usize) (x : U64) (hi : i.val < 4) :
    Array.update a i x ⦃ a' => ∀ k, (a'.val.getD k 0#u64).val =
      if k = i.val then x.val else (a.val.getD k 0#u64).val ⦄ := by
  apply WP.spec_mono (Array.update_spec a i x (by simpa using hi))
  intro a' ha' k; subst ha'
  simp only [Array.set_val_eq, List.getD_eq_getElem?_getD]
  by_cases hk : k = i.val
  · subst hk; have : i.val < a.val.length := by simpa using hi
    rw [List.getElem?_set_self this]; simp
  · simp [hk, List.getElem?_set_ne (Ne.symm hk)]

theorem dg_ge (a : math.u256_math.U256Muldiv) (i : Nat) (h : 4 ≤ i) : dg a i = 0 := by
  have hl : a.items.val.length = 4 := by simp
  simp [dg, List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega : a.items.val.length ≤ i)]

theorem dg_lt (a : math.u256_math.U256Muldiv) (i : Nat) : dg a i < 2 ^ 64 := by
  have := (a.items.val.getD i 0#u64).hBounds
  simpa [dg] using this

theorem usize_sub (x y : Usize) (h : y.val ≤ x.val) : (x - y) ⦃ z => z.val = x.val - y.val ⦄ := by
  apply WP.spec_mono (UScalar.sub_spec h); intro z hz; omega

theorem usize_add (x y : Usize) (h : x.val + y.val ≤ 10) : (x + y) ⦃ z => z.val = x.val + y.val ⦄ := by
  apply WP.spec_mono (UScalar.add_spec (by scalar_tac)); intro z hz; exact hz

theorem swr_spec (a : math.u256_math.U256Muldiv) : math.u256_math.U256Muldiv.shift_word_right a ⦃ r =>
    ∀ i, dg r i = if i < 3 then dg a (i + 1) else 0 ⦄ := by
  unfold math.u256_math.U256Muldiv.shift_word_right math.u256_math.U256Muldiv.shift_word_right_loop
  apply WP.spec_bind (new_spec 0#u128 0#u128); rintro res ⟨d0, d1, d2, d3⟩
  rw [NUM_eq]
  apply WP.spec_bind (usize_sub 4#usize 1#usize (by simp)); intro e he
  simp at he d0 d1 d2 d3
  apply loop.spec_decr_nat (fun p => 3 - p.1.start.val)
    (fun p => p.1.end.val = 3 ∧ p.1.start.val ≤ 3 ∧ (∀ i, i < p.1.start.val → dg p.2 i = dg a (i + 1)) ∧
      ∀ i, p.1.start.val ≤ i → dg p.2 i = 0)
  · rintro ⟨⟨st, en⟩, cur⟩ ⟨hen, hst, hlo, hhi⟩
    simp only at hen hst hlo hhi ⊢
    simp only [math.u256_math.U256Muldiv.shift_word_right_loop.body, range_next]
    split
    · rename_i hlt
      simp only [bind_ok]
      apply WP.spec_bind (usize_add st 1#usize (by simp; omega)); intro i1 hi1
      simp at hi1
      apply WP.spec_bind (idx_spec a.items i1 (by omega)); intro i2 hi2
      apply WP.spec_bind (upd_spec cur.items st i2 (by omega)); intro a' ha'
      simp only [WP.spec_ok]
      refine ⟨⟨hen, by simp; omega, ?_, ?_⟩, by simp; omega⟩
      · intro i hi; simp at hi
        simp only [dg]; rw [ha']
        by_cases him : i = st.val
        · subst him; simp only [ite_eq_left rfl]; rw [hi2, hi1]; rfl
        · rw [ite_eq_right him]; exact hlo i (by omega)
      · intro i hi; simp at hi
        simp only [dg]; rw [ha', ite_eq_right (by omega)]; exact hhi i (by omega)
    · rename_i hlt
      simp only [bind_ok]
      refine (WP.spec_ok (ControlFlow.done cur)).mpr ?_
      intro i
      split
      · exact hlo i (by omega)
      · exact hhi i (by omega)
  · refine ⟨he, by simp, fun i hi => by simp at hi, fun i _ => ?_⟩
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ 4 ≤ i) with rfl | rfl | rfl | rfl | hi
    · exact d0
    · exact d1
    · exact d2
    · exact d3
    · exact dg_ge _ _ hi

theorem shr_word (x y s : Nat) (hx : x < 2 ^ 64) (hs : s ≤ 64) :
    (x >>> s) ||| (y <<< (64 - s)) % 2 ^ 64 = x / 2 ^ s + (y % 2 ^ s) * 2 ^ (64 - s) := by
  have hP : (2:Nat) ^ 64 = 2 ^ s * 2 ^ (64 - s) := by rw [← pow_add]; congr 1; omega
  rw [Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow, hP, Nat.mul_mod_mul_right, Nat.lor_comm]
  rw [or_add _ _ _ ?_]; · ring
  rw [hP] at hx
  exact Nat.div_lt_of_lt_mul hx

theorem copy_spec (a : math.u256_math.U256Muldiv) :
    math.u256_math.U256Muldiv.copy a ⦃ r => dg r = dg a ⦄ := by
  unfold math.u256_math.U256Muldiv.copy
  simp only [lift, bind_ok, Array.to_slice_mut, Array.to_slice]
  simp only [core.slice.Slice.copy_from_slice]
  simp [Slice.len]
  funext i
  simp [dg, Array.from_slice]

theorem loop1_spec (s : U32) (hs0 : 0 < s.val) (hs : s.val < 64) (e : Usize) (he : e.val = 3)
    (cur : math.u256_math.U256Muldiv) :
    math.u256_math.U256Muldiv.shift_right_loop1 ⟨0#usize, e⟩ s cur ⦃ r =>
      (∀ i, i < 3 → dg r i = dg cur i / 2 ^ s.val + (dg cur (i + 1) % 2 ^ s.val) * 2 ^ (64 - s.val)) ∧
      dg r 3 = dg cur 3 ⦄ := by
  unfold math.u256_math.U256Muldiv.shift_right_loop1
  apply loop.spec_decr_nat (fun p => 3 - p.1.start.val)
    (fun p => p.1.end.val = 3 ∧ p.1.start.val ≤ 3 ∧
      (∀ i, i < p.1.start.val → dg p.2 i = dg cur i / 2 ^ s.val + (dg cur (i + 1) % 2 ^ s.val) * 2 ^ (64 - s.val)) ∧
      ∀ i, p.1.start.val ≤ i → dg p.2 i = dg cur i)
  · rintro ⟨⟨st, en⟩, w⟩ ⟨hen, hst, hlo, hhi⟩
    simp only at hen hst hlo hhi ⊢
    simp only [math.u256_math.U256Muldiv.shift_right_loop1.body, range_next]
    split
    · rename_i hlt
      simp only [bind_ok]
      apply WP.spec_bind (idx_spec w.items st (by omega)); intro i1 hi1
      apply WP.spec_bind (UScalar.ShiftRight_spec i1 s (by simpa using hs)); intro i2 hi2
      apply WP.spec_bind (usize_add st 1#usize (by simp; omega)); intro i3 hi3
      simp at hi3
      apply WP.spec_bind (idx_spec w.items i3 (by omega)); intro i4 hi4
      rw [RES_eq]
      apply WP.spec_bind (UScalar.sub_spec (x := 64#u32) (y := s) (by simp; omega)); intro i5 hi5
      simp at hi5
      apply WP.spec_bind (UScalar.ShiftLeft_spec i4 i5 _ (by simp; omega) rfl); intro i6 hi6
      simp only [lift, bind_ok]
      apply WP.spec_bind (upd_spec w.items st (i2 ||| i6) (by omega)); intro a' ha'
      simp only [WP.spec_ok]
      have e1 : i1.val = dg cur st.val := by rw [hi1]; exact hhi st.val (le_refl _)
      have e4 : i4.val = dg cur (st.val + 1) := by rw [hi4, hi3]; exact hhi _ (by omega)
      have hw : (i2 ||| i6).val = dg cur st.val / 2 ^ s.val + (dg cur (st.val + 1) % 2 ^ s.val) * 2 ^ (64 - s.val) := by
        rw [UScalar.val_or, hi2.1, hi6.1, e1, e4, show i5.val = 64 - s.val by omega]
        have hsz : UScalar.size .U64 = 2 ^ 64 := by simp [U64.size, U64.numBits]
        rw [hsz]
        exact shr_word _ _ _ (dg_lt cur _) (by omega)
      refine ⟨⟨hen, by simp; omega, ?_, ?_⟩, by simp; omega⟩
      · intro i hi; simp at hi
        simp only [dg]; rw [ha']
        by_cases him : i = st.val
        · subst him; rw [ite_eq_left rfl]; exact hw
        · rw [ite_eq_right him]; exact hlo i (by omega)
      · intro i hi; simp at hi
        simp only [dg]; rw [ha', ite_eq_right (by omega)]; exact hhi i (by omega)
    · rename_i hlt
      simp only [bind_ok]
      refine (WP.spec_ok (ControlFlow.done w)).mpr ?_
      exact ⟨fun i hi => hlo i (by omega), hhi 3 (by omega)⟩
  · exact ⟨he, by simp, fun i hi => by simp at hi, fun i _ => rfl⟩

theorem shr_val (x0 x1 x2 x3 P Q B : Nat) (hB : B = P * Q) (hP : 0 < P) :
    (x0 + x1 * B + x2 * B ^ 2 + x3 * B ^ 3) / P =
      (x0 / P + (x1 % P) * Q) + (x1 / P + (x2 % P) * Q) * B + (x2 / P + (x3 % P) * Q) * B ^ 2 +
        x3 / P * B ^ 3 := by
  have h0 := Nat.div_add_mod x0 P; have h1 := Nat.div_add_mod x1 P
  have h2 := Nat.div_add_mod x2 P; have h3 := Nat.div_add_mod x3 P
  have hm := Nat.mod_lt x0 hP
  generalize x0 / P = a0, x0 % P = m0 at h0 hm ⊢
  generalize x1 / P = a1, x1 % P = m1 at h1 ⊢
  generalize x2 / P = a2, x2 % P = m2 at h2 ⊢
  generalize x3 / P = a3, x3 % P = m3 at h3 ⊢
  subst h0 h1 h2 h3 hB
  rw [show P * a0 + m0 + (P * a1 + m1) * (P * Q) + (P * a2 + m2) * (P * Q) ^ 2 + (P * a3 + m3) * (P * Q) ^ 3 =
    P * ((a0 + m1 * Q) + (a1 + m2 * Q) * (P * Q) + (a2 + m3 * Q) * (P * Q) ^ 2 + a3 * (P * Q) ^ 3) + m0 by ring]
  rw [Nat.mul_add_div hP, Nat.div_eq_of_lt hm, Nat.add_zero]

theorem word_div (d0 d1 d2 d3 B : Nat) (h0 : d0 < B) :
    (d0 + d1 * B + d2 * B ^ 2 + d3 * B ^ 3) / B = d1 + d2 * B + d3 * B ^ 2 := by
  rw [show d0 + d1 * B + d2 * B ^ 2 + d3 * B ^ 3 = d0 + B * (d1 + d2 * B + d3 * B ^ 2) by ring,
    Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt h0, Nat.zero_add]

theorem shift_right_96_spec (a : math.u256_math.U256Muldiv) :
    math.u256_math.U256Muldiv.shift_right a 96#u32 ⦃ r => V r = V a / 2 ^ 96 ⦄ := by
  unfold math.u256_math.U256Muldiv.shift_right
  simp only [lift, bind_ok, NUM_eq, RES_eq]
  apply WP.spec_bind (UScalar.mul_spec (x := 64#u32) (y := UScalar.cast .U32 4#usize) (by simp [U32.max, U32.numBits])); intro i1 hi1
  simp at hi1
  rw [ite_eq_right (by intro h; have := h; simp [hi1] at this)]
  apply WP.spec_bind (copy_spec a); intro res hres
  have post : ∀ p : U32 × math.u256_math.U256Muldiv, (p.1.val = 32 ∧ ∀ i, dg p.2 i = if i < 3 then dg a (i + 1) else 0) →
      (p.1.val = 32 ∧ ∀ i, dg p.2 i = if i < 3 then dg a (i + 1) else 0) := fun p h => h
  apply WP.spec_bind (Pₘ := fun p : U32 × math.u256_math.U256Muldiv =>
    p.1.val = 32 ∧ ∀ i, dg p.2 i = if i < 3 then dg a (i + 1) else 0)
  · unfold math.u256_math.U256Muldiv.shift_right_loop0
    apply loop.spec_decr_nat (fun p => p.1.val)
      (fun p => (p.1.val = 96 ∧ dg p.2 = dg a) ∨ (p.1.val = 32 ∧ ∀ i, dg p.2 i = if i < 3 then dg a (i + 1) else 0))
    · rintro ⟨s, w⟩ hinv
      simp only [math.u256_math.U256Muldiv.shift_right_loop0.body, RES_eq]
      split
      · rename_i hge
        have hge' : 64 ≤ s.val := by simpa using hge
        rcases hinv with ⟨hs, hw⟩ | ⟨hs, hw⟩
        · simp only at hs hw
          apply WP.spec_bind (swr_spec w); intro w1 hw1
          apply WP.spec_bind (UScalar.sub_spec (x := s) (y := 64#u32) (by simp; omega)); intro s1 hs1
          simp only [WP.spec_ok]
          simp at hs1
          have hs1' : s1.val = 32 := by omega
          have hlt : s1.val < s.val := by omega
          exact ⟨Or.inr ⟨hs1', fun i => by rw [hw1, hw]⟩, hlt⟩
        · simp only at hs; omega
      · rename_i hlt
        have hlt' : s.val < 64 := by simpa using hlt
        simp only [WP.spec_ok]
        rcases hinv with ⟨hs, hw⟩ | ⟨hs, hw⟩
        · simp only at hs; omega
        · exact ⟨hs, hw⟩
    · exact Or.inl ⟨by simp, hres⟩
  rintro ⟨s1, r1⟩ ⟨hs1, hr1⟩
  simp only at hs1 hr1
  simp only [uncurry_apply_pair]
  rw [ite_eq_right (by intro h; rw [h] at hs1; simp at hs1)]
  apply WP.spec_bind (usize_sub 4#usize 1#usize (by simp)); intro e he
  simp at he
  apply WP.spec_bind (loop1_spec s1 (by omega) (by omega) e he r1); rintro r2 ⟨hl, h3⟩
  apply WP.spec_bind (idx_spec r2.items 3#usize (by simp)); intro i3 hi3
  apply WP.spec_bind (UScalar.ShiftRight_spec i3 s1 (by simp; omega)); intro i4 hi4
  apply WP.spec_bind (upd_spec r2.items 3#usize i4 (by simp)); intro a' ha'
  simp only [WP.spec_ok]
  have hd : ∀ k, dg { items := a' } k = if k = 3 then i4.val else dg r2 k := by
    intro k; simp only [dg]; rw [ha']; simp
  have e4 : i4.val = 0 := by
    rw [hi4.1, hi3]
    have : (r2.items.val.getD 3 0#u64).val = 0 := by
      have := h3; simp only [dg] at this; rw [this]
      show dg r1 3 = 0
      rw [hr1]; simp
    simp only [show ((3#usize : Usize).val) = 3 from rfl]; rw [this]; simp
  rw [V, V, hd, hd, hd, hd]
  simp only [show (0:Nat) ≠ 3 by omega, show (1:Nat) ≠ 3 by omega, show (2:Nat) ≠ 3 by omega, if_false, if_true, e4]
  rw [hl 0 (by omega), hl 1 (by omega), hl 2 (by omega), hr1, hr1, hr1, hr1, hs1]
  simp only [show (0:Nat) < 3 by omega, show (1:Nat) < 3 by omega, show (2:Nat) < 3 by omega,
    show ¬ (3:Nat) < 3 by omega, if_true, if_false]
  rw [show (2:Nat) ^ 96 = 2 ^ 64 * 2 ^ 32 by norm_num, ← Nat.div_div_eq_div_mul,
    show (2:Nat) ^ 128 = (2 ^ 64) ^ 2 by norm_num, show (2:Nat) ^ 192 = (2 ^ 64) ^ 3 by norm_num,
    word_div _ _ _ _ _ (dg_lt a 0)]
  rw [show dg a 1 + dg a 2 * 2 ^ 64 + dg a 3 * (2 ^ 64) ^ 2 =
    dg a 1 + dg a 2 * 2 ^ 64 + dg a 3 * (2 ^ 64) ^ 2 + 0 * (2 ^ 64) ^ 3 by ring,
    shr_val (dg a 1) (dg a 2) (dg a 3) 0 (2 ^ 32) (2 ^ 32) (2 ^ 64) (by norm_num) (by norm_num)]
  norm_num

theorem rev_next (a b : Usize) :
    core.iter.adapters.rev.Rev.Insts.CoreIterTraitsIteratorIterator.next
      (core.ops.range.Range.Insts.DoubleEndedIterator core.iter.range.StepUsize) ⟨⟨a, b⟩⟩ =
      if h : a.val < b.val then
      ok (some (UScalar.ofNatCore (b.val - 1) (by have := b.hBounds; omega)),
        ⟨⟨a, UScalar.ofNatCore (b.val - 1) (by have := b.hBounds; omega)⟩⟩)
      else ok (none, ⟨⟨a, b⟩⟩) := by
  simp only [core.iter.adapters.rev.Rev.Insts.CoreIterTraitsIteratorIterator.next,
    core.ops.range.Range.Insts.CoreIterTraitsDoubleEndedIterator.next_back,
    core.iter.range.StepUsize, core.iter.range.UScalarStep, liftFun2, bind_ok]
  by_cases h : a.val < b.val
  · have h1 : (1 : Nat) ≤ b.val := by omega
    split
    · simp [core.iter.range.UScalarStep.backward_checked, h, h1, bind_ok]
    · rename_i hc; exact absurd (decide_eq_true h) hc
  · split
    · rename_i hc; exact absurd (of_decide_eq_true hc) h
    · simp [h]

theorem num_words_spec (a : math.u256_math.U256Muldiv) (h2 : dg a 2 = 0) (h3 : dg a 3 = 0) :
    math.u256_math.U256Muldiv.num_words a ⦃ r => r.val ≤ 2 ⦄ := by
  unfold math.u256_math.U256Muldiv.num_words math.u256_math.U256Muldiv.num_words_loop
  simp only [lift, bind_ok, Array.to_slice, core.iter.traits.iterator.Iterator.rev.trait_default,
    core.iter.traits.iterator.Iterator.rev.default]
  apply loop.spec_decr_nat (fun p => p.iter.end.val)
    (fun p => p.iter.start.val = 0 ∧ p.iter.end.val ≤ 4)
  · rintro ⟨⟨st, en⟩⟩ ⟨hst, hen⟩
    simp only at hst hen ⊢
    simp only [math.u256_math.U256Muldiv.num_words_loop.body, rev_next]
    split
    · rename_i hlt
      simp only [bind_ok]
      apply WP.spec_bind (idx_spec a.items _ (by simp; omega)); intro i1 hi1
      simp at hi1
      split
      · rename_i hne
        apply WP.spec_bind (usize_add _ 1#usize (by simp; omega)); intro i2 hi2
        simp only [WP.spec_ok]
        simp at hi2
        have hnz : i1.val ≠ 0 := by
          intro h0
          have hne' : i1 ≠ 0#u64 := by simpa using hne
          apply hne'
          exact UScalar.eq_of_val_eq (by simp [h0])
        rw [hi2]
        by_contra hc
        have : en.val - 1 = 2 ∨ en.val - 1 = 3 := by omega
        rcases this with h | h
        · apply hnz; rw [hi1, h]; exact h2
        · apply hnz; rw [hi1, h]; exact h3
      · simp only [WP.spec_ok]
        refine ⟨⟨hst, by simp; omega⟩, by simp; omega⟩
    · simp only [bind_ok]
      refine (WP.spec_ok (ControlFlow.done 0#usize)).mpr ?_
      simp
  · refine ⟨by simp, ?_⟩
    simp [Slice.len]

theorem try_into_spec (a : math.u256_math.U256Muldiv) (h : V a < 2 ^ 128) :
    math.u256_math.U256Muldiv.try_into_u128 a ⦃ r => ∃ x, r = core.result.Result.Ok x ∧ x.val = V a ⦄ := by
  have h2 : dg a 2 = 0 := by
    by_contra hc
    have : 2 ^ 128 ≤ dg a 2 * 2 ^ 128 := Nat.le_mul_of_pos_left _ (by omega)
    unfold V at h; omega
  have h3 : dg a 3 = 0 := by
    by_contra hc
    have : 2 ^ 192 ≤ dg a 3 * 2 ^ 192 := Nat.le_mul_of_pos_left _ (by omega)
    unfold V at h; omega
  unfold math.u256_math.U256Muldiv.try_into_u128
  apply WP.spec_bind (num_words_spec a h2 h3); intro i hi
  rw [ite_eq_right (by simp; omega)]
  apply WP.spec_bind (idx_spec a.items 1#usize (by simp)); intro i1 hi1
  simp only [lift, bind_ok, RES_eq]
  apply WP.spec_bind (UScalar.ShiftLeft_spec (UScalar.cast .U128 i1) 64#u32 _ (by simp) rfl); intro i3 hi3
  apply WP.spec_bind (idx_spec a.items 0#usize (by simp)); intro i4 hi4
  simp only [WP.spec_ok]
  refine ⟨_, rfl, ?_⟩
  simp only [UScalar.val_or, hi3.1]
  have ha := i1.hBounds; have hb := i4.hBounds
  have hs : U128.size = 2^128 := by simp [U128.size, U128.numBits]
  simp [hs] at *
  rw [Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega), or_add _ _ _ (by simpa using hb)]
  unfold V; rw [h2, h3, hi1, hi4]
  simp [dg]
  ring

theorem unwrap_ok {T E : Type} (inst : core.fmt.Debug E) (x : T) :
    core.result.Result.unwrap inst (core.result.Result.Ok x) = ok x := by
  unfold core.result.Result.unwrap; rfl

theorem mul_shift_96_spec (r c : U128) (h : r.val * c.val / 2 ^ 96 < 2 ^ 128) :
    math.tick_math.mul_shift_96 r c ⦃ z => z.val = r.val * c.val / 2 ^ 96 ⦄ := by
  unfold math.tick_math.mul_shift_96
  apply WP.spec_bind (mul_u256_spec r c); intro um hum
  apply WP.spec_bind (shift_right_96_spec um); intro um1 hum1
  rw [hum] at hum1
  apply WP.spec_bind (try_into_spec um1 (by rw [hum1]; exact h)); rintro x ⟨y, rfl, hy⟩
  rw [unwrap_ok, WP.spec_ok, hy, hum1]

/-! ## The model's folds, step by step -/

def acc (b : Nat → Bool) (L : List Nat) (S A B : Nat) (n : Nat) : Nat :=
  (List.range n).foldl (fun r i => if b (i + 1) then r * L[i]! / S else r) (if b 0 then A else B)

theorem acc_zero (b : Nat → Bool) (L : List Nat) (S A B : Nat) :
    acc b L S A B 0 = if b 0 then A else B := rfl

theorem acc_succ (b : Nat → Bool) (L : List Nat) (S A B n : Nat) :
    acc b L S A B (n + 1) = if b (n + 1) then acc b L S A B n * L[n]! / S else acc b L S A B n := by
  simp [acc, List.range_succ, List.foldl_append]

theorem acc_congr (b b' : Nat → Bool) (L : List Nat) (S A B : Nat) :
    ∀ n, (∀ i, i ≤ n → b i = b' i) → acc b L S A B n = acc b' L S A B n := by
  intro n
  induction n with
  | zero => intro h; simp [acc_zero, h 0 (le_refl _)]
  | succ n ih =>
    intro h
    rw [acc_succ, acc_succ, ih (fun i hi => h i (by omega)), h (n + 1) (le_refl _)]

theorem acc_const (b : Nat → Bool) (L : List Nat) (S A B k : Nat) (h : ∀ i, k < i → b i = false) :
    ∀ n, k ≤ n → acc b L S A B n = acc b L S A B k := by
  intro n hn
  induction n with
  | zero => have : k = 0 := by omega
            subst this; rfl
  | succ n ih =>
    rcases Nat.eq_or_lt_of_le hn with h1 | h1
    · rw [h1]
    · rw [acc_succ, h (n + 1) (by omega), ite_eq_right (by simp), ih (by omega)]

def posA : Nat := 79232123823359799118286999567
def negA : Nat := 18445821805675392311

theorem posPre_eq (t : Nat) : B031.posPre t = acc t.testBit B031.posMul (2 ^ 96) posA (2 ^ 96) 18 := rfl

theorem negVal_eq (a : Nat) : B031.negVal a = acc a.testBit B031.negMul (2 ^ 64) negA (2 ^ 64) 18 := rfl

theorem acc_mod (t : Nat) (L : List Nat) (S A B n : Nat) (hn : n ≤ 18) :
    acc t.testBit L S A B n = acc (t % 2 ^ (n + 1)).testBit L S A B 18 := by
  rw [acc_const (t % 2 ^ (n + 1)).testBit L S A B n _ 18 hn]
  · apply acc_congr
    intro i hi
    rw [Nat.testBit_mod_two_pow]; simp; omega
  · intro i hi
    rw [Nat.testBit_mod_two_pow]; simp; omega

theorem pos_bound (t n : Nat) (ht : t ≤ 443636) (hn : n ≤ 18) :
    acc t.testBit B031.posMul (2 ^ 96) posA (2 ^ 96) n < 2 ^ 128 := by
  rw [acc_mod t _ _ _ _ n hn, ← posPre_eq]
  apply B031.posPre_lt
  exact le_trans (Nat.mod_le _ _) ht

theorem negMul_lt : ∀ n, n < 18 → B031.negMul[n]! < 2 ^ 64 := by
  decide

theorem neg_bound (a : Nat) : ∀ n, n ≤ 18 → acc a.testBit B031.negMul (2 ^ 64) negA (2 ^ 64) n ≤ 2 ^ 64 := by
  intro n hn
  induction n with
  | zero => rw [acc_zero]; split <;> simp [negA]
  | succ n ih =>
    rw [acc_succ]
    split
    · have h1 := ih (by omega)
      have h2 := negMul_lt n (by omega)
      apply le_trans (Nat.div_le_div_right (Nat.mul_le_mul_left _ (le_of_lt h2)))
      rw [Nat.mul_div_cancel _ (by positivity)]
      exact h1
    · exact ih (by omega)

/-! ## Bit tests on `I32` -/

theorem bv_nonneg (x : I32) (hx : 0 ≤ x.val) : x.bv.toNat = x.val.toNat := by
  have e : x.val = x.bv.toInt := rfl
  have h := BitVec.toInt_eq_toNat_cond x.bv
  have hb := x.bv.isLt
  rw [e] at hx ⊢
  split at h
  · rw [h]; simp
  · rw [h] at hx ⊢; simp at hb hx; omega

theorem bit_test (x m : I32) (k : Nat) (hx : 0 ≤ x.val) (hm : m.val = 2 ^ k) :
    ((x &&& m) != 0#i32) = x.val.toNat.testBit k := by
  have hm' : m.bv.toNat = 2 ^ k := by
    rw [bv_nonneg m (by rw [hm]; positivity), hm, show (2:Int)^k = ((2^k:Nat):Int) by push_cast; rfl,
      Int.toNat_natCast]
  have e : ((x &&& m) != 0#i32) = decide ((x &&& m).bv.toNat ≠ 0) := by
    rcases h : (x &&& m) with ⟨b⟩
    simp
    by_cases hb : b = 0
    · subst hb; decide
    · have : b.toNat ≠ 0 := by intro h0; apply hb; exact BitVec.eq_of_toNat_eq (by simpa using h0)
      simp only [this, decide_false, Bool.not_false, bne_iff_ne, ne_eq]
      intro h2; apply hb; have := congrArg IScalar.bv h2; simpa using this
  rw [e, IScalar.bv_and, BitVec.toNat_and, hm', bv_nonneg x hx]
  rw [Nat.and_two_pow]
  cases x.val.toNat.testBit k <;> simp

/-! ## Positive ticks -/

abbrev PA (t n : Nat) : Nat := acc t.testBit B031.posMul (2 ^ 96) posA (2 ^ 96) n
abbrev NA (t n : Nat) : Nat := acc t.testBit B031.negMul (2 ^ 64) negA (2 ^ 64) n

theorem pos_init (tick : I32) (hx : 0 ≤ tick.val) :
    (if (tick &&& 1#i32) != 0#i32 then ok 79232123823359799118286999567#u128
      else ok 79228162514264337593543950336#u128) ⦃ z => z.val = PA tick.val.toNat 0 ⦄ := by
  rw [bit_test tick 1#i32 0 hx (by simp), PA, acc_zero]
  cases tick.val.toNat.testBit 0 <;> simp [WP.spec_ok, posA]

theorem pos_step (tick : I32) (hx : 0 ≤ tick.val) (ht : tick.val.toNat ≤ 443636) (n : Nat) (hn : n < 18)
    (m : I32) (hm : m.val = 2 ^ (n + 1)) (c : U128) (hc : c.val = B031.posMul[n]!) (r : U128)
    (hr : r.val = PA tick.val.toNat n) :
    (if (tick &&& m) != 0#i32 then math.tick_math.mul_shift_96 r c else ok r) ⦃ z =>
      z.val = PA tick.val.toNat (n + 1) ⦄ := by
  rw [bit_test tick m (n + 1) hx hm]
  have hb := pos_bound _ (n + 1) ht (by omega)
  rw [acc_succ] at hb
  rw [PA, acc_succ]
  cases hbit : tick.val.toNat.testBit (n + 1)
  · simp only [hbit, Bool.false_eq_true, ↓reduceIte] at hb ⊢
    rw [WP.spec_ok]; exact hr
  · simp only [hbit, ↓reduceIte] at hb ⊢
    apply WP.spec_mono (mul_shift_96_spec r c (by rw [hr, hc]; exact hb))
    intro z hz; rw [hz, hr, hc]

/-! ## Negative ticks -/

theorem neg_init (x : I32) (hx : 0 ≤ x.val) :
    (if (x &&& 1#i32) != 0#i32 then ok 18445821805675392311#u128
      else ok 18446744073709551616#u128) ⦃ z => z.val = NA x.val.toNat 0 ⦄ := by
  rw [bit_test x 1#i32 0 hx (by simp), NA, acc_zero]
  cases x.val.toNat.testBit 0 <;> simp [WP.spec_ok, negA]

theorem neg_step (x : I32) (hx : 0 ≤ x.val) (n : Nat) (hn : n < 18)
    (m : I32) (hm : m.val = 2 ^ (n + 1)) (d : U128) (hd : d.val = B031.negMul[n]!) (r : U128)
    (hr : r.val = NA x.val.toNat n) :
    (if (x &&& m) != 0#i32 then (do let i ← r * d; i >>> 64#i32) else ok r) ⦃ z =>
      z.val = NA x.val.toNat (n + 1) ⦄ := by
  rw [bit_test x m (n + 1) hx hm]
  have hb := neg_bound x.val.toNat n (by omega)
  have hdl := negMul_lt n hn
  rw [NA, acc_succ]
  cases hbit : x.val.toNat.testBit (n + 1)
  · simp only [Bool.false_eq_true, ↓reduceIte]
    rw [WP.spec_ok]; exact hr
  · simp only [↓reduceIte]
    have hmul : r.val * d.val ≤ UScalar.max .U128 := by
      rw [U128_max_eq, hr, hd]
      have h1 : NA x.val.toNat n * B031.negMul[n]! ≤ 2 ^ 64 * (2 ^ 64 - 1) := Nat.mul_le_mul hb (by omega)
      have h2 : (2:Nat) ^ 64 * (2 ^ 64 - 1) ≤ 2 ^ 128 - 1 := by norm_num
      exact h1.trans h2
    apply WP.spec_bind (UScalar.mul_spec hmul); intro i hi
    apply WP.spec_mono (UScalar.ShiftRight_IScalar_spec i 64#i32 (by simp) (by simp))
    intro z hz
    rw [hz.1, hi, hr, hd, Nat.shiftRight_eq_div_pow, show (64#i32).toNat = 64 by simp]

theorem abs_spec (x : I32) (h : -443636 ≤ x.val) (h' : x.val < 0) :
    core.num.I32.abs x ⦃ y => y.val = x.val.natAbs ∧ 0 ≤ y.val ⦄ := by
  have hb : IScalar.check_bounds .I32 (x.val.natAbs : Int) = true := by
    have e : ((x.val.natAbs : Int)) = -x.val := by omega
    have e2 : IScalarTy.I32.numBits = 32 := rfl
    simp only [IScalar.check_bounds, e, e2, decide_eq_true_eq]
    norm_num; omega
  rw [show core.num.I32.abs x = IScalar.tryMk .I32 (x.val.natAbs : Int) from rfl, IScalar.tryMk,
    IScalar.tryMkOpt, dif_pos hb]
  simp only [Result.ofOption, WP.spec_ok]
  have := I32.ofInt_val_eq (x := (x.val.natAbs : Int)) (IScalar.check_bounds_imp_inBounds hb)
  exact ⟨this, le_of_le_of_eq (Int.natCast_nonneg _) this.symm⟩

set_option maxHeartbeats 1000000 in
theorem pos_spec (tick : I32) (hx : 0 ≤ tick.val) (ht : tick.val ≤ 443636) :
    math.tick_math.get_sqrt_price_positive_tick tick ⦃ z => z.val = B031.posPre tick.val.toNat / 2 ^ 32 ⦄ := by
  have ht' : tick.val.toNat ≤ 443636 := by omega
  unfold math.tick_math.get_sqrt_price_positive_tick
  simp only [lift, bind_ok]
  apply WP.spec_bind (pos_init tick hx); intro r0 h0
  refine WP.spec_bind (pos_step tick hx ht' 0 (by norm_num) _ (by simp) _ (by decide) r0 h0) ?_; intro r1 h1
  refine WP.spec_bind (pos_step tick hx ht' 1 (by norm_num) _ (by simp) _ (by decide) r1 h1) ?_; intro r2 h2
  refine WP.spec_bind (pos_step tick hx ht' 2 (by norm_num) _ (by simp) _ (by decide) r2 h2) ?_; intro r3 h3
  refine WP.spec_bind (pos_step tick hx ht' 3 (by norm_num) _ (by simp) _ (by decide) r3 h3) ?_; intro r4 h4
  refine WP.spec_bind (pos_step tick hx ht' 4 (by norm_num) _ (by simp) _ (by decide) r4 h4) ?_; intro r5 h5
  refine WP.spec_bind (pos_step tick hx ht' 5 (by norm_num) _ (by simp) _ (by decide) r5 h5) ?_; intro r6 h6
  refine WP.spec_bind (pos_step tick hx ht' 6 (by norm_num) _ (by simp) _ (by decide) r6 h6) ?_; intro r7 h7
  refine WP.spec_bind (pos_step tick hx ht' 7 (by norm_num) _ (by simp) _ (by decide) r7 h7) ?_; intro r8 h8
  refine WP.spec_bind (pos_step tick hx ht' 8 (by norm_num) _ (by simp) _ (by decide) r8 h8) ?_; intro r9 h9
  refine WP.spec_bind (pos_step tick hx ht' 9 (by norm_num) _ (by simp) _ (by decide) r9 h9) ?_; intro r10 h10
  refine WP.spec_bind (pos_step tick hx ht' 10 (by norm_num) _ (by simp) _ (by decide) r10 h10) ?_; intro r11 h11
  refine WP.spec_bind (pos_step tick hx ht' 11 (by norm_num) _ (by simp) _ (by decide) r11 h11) ?_; intro r12 h12
  refine WP.spec_bind (pos_step tick hx ht' 12 (by norm_num) _ (by simp) _ (by decide) r12 h12) ?_; intro r13 h13
  refine WP.spec_bind (pos_step tick hx ht' 13 (by norm_num) _ (by simp) _ (by decide) r13 h13) ?_; intro r14 h14
  refine WP.spec_bind (pos_step tick hx ht' 14 (by norm_num) _ (by simp) _ (by decide) r14 h14) ?_; intro r15 h15
  refine WP.spec_bind (pos_step tick hx ht' 15 (by norm_num) _ (by simp) _ (by decide) r15 h15) ?_; intro r16 h16
  refine WP.spec_bind (pos_step tick hx ht' 16 (by norm_num) _ (by simp) _ (by decide) r16 h16) ?_; intro r17 h17
  refine WP.spec_bind (pos_step tick hx ht' 17 (by norm_num) _ (by simp) _ (by decide) r17 h17) ?_; intro r18 h18
  apply WP.spec_mono (UScalar.ShiftRight_IScalar_spec r18 32#i32 (by simp) (by simp))
  intro z hz
  rw [hz.1, h18, posPre_eq, Nat.shiftRight_eq_div_pow]
  rfl


set_option maxHeartbeats 1000000 in
theorem neg_spec (tick : I32) (h1 : -443636 ≤ tick.val) (h2 : tick.val < 0) :
    math.tick_math.get_sqrt_price_negative_tick tick ⦃ z => z.val = B031.negVal tick.val.natAbs ⦄ := by
  unfold math.tick_math.get_sqrt_price_negative_tick
  apply WP.spec_bind (abs_spec tick h1 h2); rintro x ⟨hxv, hx⟩
  have hxn : x.val.toNat = tick.val.natAbs := by omega
  simp only [lift, bind_ok]
  apply WP.spec_bind (neg_init x hx); intro r0 h0
  refine WP.spec_bind (neg_step x hx 0 (by norm_num) _ (by simp) _ (by decide) r0 h0) ?_; intro r1 h1
  refine WP.spec_bind (neg_step x hx 1 (by norm_num) _ (by simp) _ (by decide) r1 h1) ?_; intro r2 h2
  refine WP.spec_bind (neg_step x hx 2 (by norm_num) _ (by simp) _ (by decide) r2 h2) ?_; intro r3 h3
  refine WP.spec_bind (neg_step x hx 3 (by norm_num) _ (by simp) _ (by decide) r3 h3) ?_; intro r4 h4
  refine WP.spec_bind (neg_step x hx 4 (by norm_num) _ (by simp) _ (by decide) r4 h4) ?_; intro r5 h5
  refine WP.spec_bind (neg_step x hx 5 (by norm_num) _ (by simp) _ (by decide) r5 h5) ?_; intro r6 h6
  refine WP.spec_bind (neg_step x hx 6 (by norm_num) _ (by simp) _ (by decide) r6 h6) ?_; intro r7 h7
  refine WP.spec_bind (neg_step x hx 7 (by norm_num) _ (by simp) _ (by decide) r7 h7) ?_; intro r8 h8
  refine WP.spec_bind (neg_step x hx 8 (by norm_num) _ (by simp) _ (by decide) r8 h8) ?_; intro r9 h9
  refine WP.spec_bind (neg_step x hx 9 (by norm_num) _ (by simp) _ (by decide) r9 h9) ?_; intro r10 h10
  refine WP.spec_bind (neg_step x hx 10 (by norm_num) _ (by simp) _ (by decide) r10 h10) ?_; intro r11 h11
  refine WP.spec_bind (neg_step x hx 11 (by norm_num) _ (by simp) _ (by decide) r11 h11) ?_; intro r12 h12
  refine WP.spec_bind (neg_step x hx 12 (by norm_num) _ (by simp) _ (by decide) r12 h12) ?_; intro r13 h13
  refine WP.spec_bind (neg_step x hx 13 (by norm_num) _ (by simp) _ (by decide) r13 h13) ?_; intro r14 h14
  refine WP.spec_bind (neg_step x hx 14 (by norm_num) _ (by simp) _ (by decide) r14 h14) ?_; intro r15 h15
  refine WP.spec_bind (neg_step x hx 15 (by norm_num) _ (by simp) _ (by decide) r15 h15) ?_; intro r16 h16
  refine WP.spec_bind (neg_step x hx 16 (by norm_num) _ (by simp) _ (by decide) r16 h16) ?_; intro r17 h17
  apply WP.spec_mono (neg_step x hx 17 (by norm_num) _ (by simp) _ (by decide) r17 h17)
  intro z hz
  rw [hz, NA, ← hxn, negVal_eq]


theorem main_spec (tick : I32) (h1 : -443636 ≤ tick.val) (h2 : tick.val ≤ 443636) :
    math.tick_math.sqrt_price_from_tick_index tick ⦃ p => p.val = B031.sqrtPrice tick.val ⦄ := by
  unfold math.tick_math.sqrt_price_from_tick_index
  split
  · rename_i hge
    have hx : 0 ≤ tick.val := by simpa using hge
    apply WP.spec_mono (pos_spec tick hx h2)
    intro z hz; rw [hz, B031.sqrtPrice, ite_eq_left hx]
  · rename_i hlt
    have hx : tick.val < 0 := by simp at hlt; omega
    apply WP.spec_mono (neg_spec tick h1 hx)
    intro z hz; rw [hz, B031.sqrtPrice, ite_eq_right (by omega)]

theorem spec_ex {α} {m : Result α} {p : α → Prop} (h : m ⦃ z => p z ⦄) : ∃ z, m = ok z ∧ p z := by
  cases m with
  | ret r => exact ⟨r, rfl, by simpa [WP.spec_ok] using h⟩
  | vis i k => simp [WP.spec_vis] at h
  | div => simp [WP.spec_div] at h

theorem returns_on_valid (tick : Std.I32) (h1 : -443636 ≤ tick.val) (h2 : tick.val ≤ 443636) :
    ∃ p, math.tick_math.sqrt_price_from_tick_index tick = ok p ∧ p.val = B031.sqrtPrice tick.val :=
  spec_ex (main_spec tick h1 h2)

theorem strictly_increasing (t1 t2 : Std.I32) (h1 : -443636 ≤ t1.val) (h12 : t1.val < t2.val)
    (h2 : t2.val ≤ 443636) (p1 p2 : Std.U128) (e1 : math.tick_math.sqrt_price_from_tick_index t1 = ok p1)
    (e2 : math.tick_math.sqrt_price_from_tick_index t2 = ok p2) : p1.val < p2.val := by
  obtain ⟨q1, f1, g1⟩ := returns_on_valid t1 h1 (by omega)
  obtain ⟨q2, f2, g2⟩ := returns_on_valid t2 (by omega) h2
  rw [e1] at f1; rw [e2] at f2
  simp at f1 f2
  rw [f1, f2, g1, g2]
  exact B031.sqrtPrice_strictMono t1.val t2.val h1 h12 h2

end B031Proof


namespace OrcaForward

def indexedRatio (t scale : Nat) (c : List Nat) (shift a : Nat) : Nat :=
  (c.zipIdx shift).foldl (fun r (k, j) => if t.testBit j then r * k / scale else r) a

theorem foldRatio_as_indexed (c : List Nat) (scale t shift a b : Nat)
    (bits : ∀ j, b.testBit j = t.testBit (shift + j)) :
    foldRatio c scale b a = indexedRatio t scale c shift a := by
  induction c generalizing b shift a with
  | nil => rfl
  | cons k c ih =>
    have hb : (if b % 2 = 1 then a * k / scale else a) = (if t.testBit shift then a * k / scale else a) := by
      simpa [Nat.testBit_zero] using congrArg (fun (v : Bool) => if v then a * k / scale else a) (bits 0)
    simp only [foldRatio, indexedRatio, List.zipIdx_cons, List.foldl_cons]
    rw [hb]
    exact ih _ _ _ (fun j => by rw [Nat.testBit_div_two, bits]; congr 1; omega)

private theorem positive_model (t : Nat) :
    foldRatio positiveCoeffs (2 ^ 96) t (2 ^ 96) = B031.posPre t := by
  rw [foldRatio_as_indexed _ _ t 0 _ t (by simp)]
  unfold indexedRatio B031.posPre positiveCoeffs B031.posMul
  simp only [List.zipIdx_cons, List.zipIdx_nil, List.foldl_cons, List.foldl_nil]
  have e : (if t.testBit 0 then (2 ^ 96 : Nat) * 79232123823359799118286999567 / 2 ^ 96 else 2 ^ 96) =
      (if t.testBit 0 then 79232123823359799118286999567 else 2 ^ 96) := by split <;> simp [Nat.mul_comm]
  let rest := fun a : Nat => indexedRatio t (2 ^ 96) B031.posMul 1 a
  change rest (if t.testBit 0 then (2 ^ 96 : Nat) * 79232123823359799118286999567 / 2 ^ 96 else 2 ^ 96) = _
  calc
    _ = rest (if t.testBit 0 then 79232123823359799118286999567 else 2 ^ 96) := congrArg rest e
    _ = _ := rfl

private theorem negative_model (t : Nat) :
    foldRatio negativeCoeffs (2 ^ 64) t (2 ^ 64) = B031.negVal t := by
  rw [foldRatio_as_indexed _ _ t 0 _ t (by simp)]
  unfold indexedRatio B031.negVal negativeCoeffs B031.negMul
  simp only [List.zipIdx_cons, List.zipIdx_nil, List.foldl_cons, List.foldl_nil]
  have e : (if t.testBit 0 then (2 ^ 64 : Nat) * 18445821805675392311 / 2 ^ 64 else 2 ^ 64) =
      (if t.testBit 0 then 18445821805675392311 else 2 ^ 64) := by split <;> simp [Nat.mul_comm]
  let rest := fun a : Nat => indexedRatio t (2 ^ 64) B031.negMul 1 a
  change rest (if t.testBit 0 then (2 ^ 64 : Nat) * 18445821805675392311 / 2 ^ 64 else 2 ^ 64) = _
  calc
    _ = rest (if t.testBit 0 then 18445821805675392311 else 2 ^ 64) := congrArg rest e
    _ = _ := rfl

theorem price_eq (t : Int) : price t = B031.sqrtPrice t := by
  unfold price B031.sqrtPrice
  split
  · rw [positive_model]
  · rw [negative_model]

open Aeneas Aeneas.Std

theorem forward_spec (t : I32) (h1 : -443636 ≤ t.val) (h2 : t.val ≤ 443636) :
    orca_whirlpool_math.math.tick_math.sqrt_price_from_tick_index t ⦃ p => p.val = price t.val ⦄ := by
  simpa only [price_eq] using B031Proof.main_spec t h1 h2

end OrcaForward

open Aeneas Aeneas.Std
open orca_whirlpool_math
namespace OrcaInverse

private theorem wideFits {x : Int} (hx : -2 ^ 110 ≤ x ∧ x ≤ 2 ^ 110) :
    IScalar.min .I128 ≤ x ∧ x ≤ IScalar.max .I128 := by
  simp only [IScalar.min_IScalarTy_I128_eq, IScalar.max_IScalarTy_I128_eq, I128.min_eq, I128.max_eq]
  omega

private theorem mantissa_spec (p : U128) (m : U32) (hm : m.val = p.val.log2)
    (hp : 0 < p.val) (hb : p.val.log2 < 128) :
    (if m ≥ 64#u32 then (do
      let a ← m - 63#u32
      Shared0U128.Insts.CoreOpsBitShrU32U128.shr p a)
    else (do
      let a ← 63#u32 - m
      Shared0U128.Insts.CoreOpsBitShlU32U128.shl p a)) ⦃ z =>
      z.val = OrcaNormalize.mantissa p.val p.val.log2 ⦄ := by
  have hr := OrcaNormalize.mantissa_interval p.val p.val.log2
    (Nat.log2_self_le (by omega)) (Nat.lt_log2_self (n := p.val))
  split
  · rename_i h
    have h' : 64 ≤ m.val := by simpa using h
    apply WP.spec_bind (UScalar.sub_spec (x := m) (y := 63#u32) (by simp; omega))
    rintro a ⟨ha, -⟩
    apply WP.spec_mono (UScalar.ShiftRight_spec p a (by simp [ha]; omega))
    rintro z ⟨hz, -⟩
    rw [hz, Nat.shiftRight_eq_div_pow, ha, OrcaNormalize.mantissa, ite_eq_left (by omega)]
    rw [← hm]
    rfl
  · rename_i h
    have h' : m.val < 64 := by simpa using h
    apply WP.spec_bind (UScalar.sub_spec (x := 63#u32) (y := m) (by simp; omega))
    rintro a ⟨ha, -⟩
    apply WP.spec_mono (UScalar.ShiftLeft_spec p a _ (by simp [ha]; omega) rfl)
    rintro z ⟨hz, -⟩
    rw [hz, Nat.shiftLeft_eq, ha]
    have eq : OrcaNormalize.mantissa p.val p.val.log2 = p.val * 2 ^ ((63#u32).val - m.val) := by
      unfold OrcaNormalize.mantissa
      by_cases hb : 63 ≤ p.val.log2
      · rw [ite_eq_left hb, show p.val.log2 - 63 = 0 by omega, show (63#u32).val - m.val = 0 by simp; omega]
        simp
      · rw [ite_eq_right hb, hm]
        rfl
    rw [← eq, show UScalar.size .U128 = 2 ^ 128 by simp [U128.size, U128.numBits], Nat.mod_eq_of_lt (by omega)]

private theorem downcast (x : I128) (h : -2147483648 ≤ x.val ∧ x.val < 2147483648) :
    I32.Insts.CoreConvertTryFromI128TryFromIntError.try_from x ⦃ t =>
      ∃ y : I32, t = core.result.Result.Ok y ∧ y.val = x.val ⦄ := by
  have hb : IScalar.check_bounds .I32 x.val = true := by
    simp only [IScalar.check_bounds, show IScalarTy.I32.numBits = 32 by rfl, decide_eq_true_eq]
    norm_num
    omega
  unfold I32.Insts.CoreConvertTryFromI128TryFromIntError.try_from
  simp only [IScalar.tryMkOpt, dite_eq_left hb, WP.spec_ok]
  exact ⟨_, rfl, I32.ofInt_val_eq (IScalar.check_bounds_imp_inBounds hb)⟩

set_option maxHeartbeats 3000000 in
/-- Relates the generated inverse to the model. The forward model is an explicit
premise so that its proof can be audited separately. -/
theorem inverse_spec (p : U128) (hp : 0 < p.val)
    (hlo : -443637 ≤ OrcaForward.low p.val ∧ OrcaForward.low p.val ≤ 443636)
    (hhi : -443636 ≤ OrcaForward.high p.val ∧ OrcaForward.high p.val ≤ 443636)
    (forward : ∀ t : I32, -443636 ≤ t.val → t.val ≤ 443636 →
      math.tick_math.sqrt_price_from_tick_index t ⦃ q => q.val = OrcaForward.price t.val ⦄) :
    math.tick_math.tick_index_from_sqrt_price p ⦃ t => t.val =
      (if OrcaForward.price (OrcaForward.high p.val) ≤ p.val then OrcaForward.high p.val else OrcaForward.low p.val) ⦄ := by
  have hp128 : p.val < 2 ^ 128 := by have h := p.hBounds; simpa using h
  have hm128 : p.val.log2 < 128 := (Nat.log2_lt (by omega)).mpr hp128
  have hz := OrcaNormalize.leading_zeros_value p hp
  have frac := OrcaLogModel.fraction_lt p.val hp
  have approx : -2 ^ 40 ≤ OrcaLogModel.approx p.val ∧ OrcaLogModel.approx p.val ≤ 2 ^ 40 := by
    unfold OrcaLogModel.approx
    omega
  unfold math.tick_math.tick_index_from_sqrt_price
  rw [lift, bind_ok]
  apply WP.spec_bind (UScalar.sub_spec (x := 128#u32) (y := core.num.U128.leading_zeros p) (by simp [hz]; omega))
  rintro a ⟨ha, -⟩
  apply WP.spec_bind (UScalar.sub_spec (x := a) (y := 1#u32) (by simp [ha, hz]; omega))
  rintro m ⟨hm, -⟩
  have mv : m.val = p.val.log2 := by simp [hm, ha, hz]; omega
  apply WP.spec_bind (UScalar.hcast_inBounds_spec .I128 m (by simp [mv, I128.max_eq]; omega))
  intro mi hmi
  have hd : mi.val - (64#i128).val = (p.val.log2 : Int) - 64 := by rw [hmi,mv]; rfl
  have dFits : IScalar.min .I128 ≤ mi.val - (64#i128).val ∧ mi.val - (64#i128).val ≤ IScalar.max .I128 := by
    rw [hd]; exact wideFits (by omega)
  apply WP.spec_bind (IScalar.sub_spec (x := mi) (y := 64#i128) dFits.1 dFits.2)
  intro d hdi
  apply WP.spec_bind (IScalar.ShiftLeft_IScalar_spec d 32#i32 (by simp) (by simp))
  rintro d32 ⟨hd32, -⟩
  have hInt : d32.val = ((p.val.log2 : Int) - 64) * 2 ^ 32 := by
    rw [hd32, Int.shiftLeft_eq, hdi, hd, show (32#i32).toNat = 32 by rfl]
    apply Int.bmod_eq_of_le <;> norm_num <;> omega
  apply WP.spec_bind (mantissa_spec p m mv hp hm128)
  intro r hr
  obtain ⟨hrl, hrh⟩ := OrcaNormalize.mantissa_interval p.val p.val.log2 (Nat.log2_self_le (by omega)) (Nat.lt_log2_self (n := p.val))
  rw [← hr] at hrl hrh
  apply WP.spec_bind (OrcaLoopModel.run_fraction r hrl hrh)
  intro f hf
  apply WP.spec_bind (IScalar.ShiftRight_IScalar_spec f 32#i32 (by simp) (by simp))
  rintro f32 ⟨hf32, -⟩
  have hFrac : f32.val = (OrcaLogModel.fraction p.val : Int) := by
    rw [hf32, Int.shiftRight_eq_div_pow, hf, hr, show (32#i32).toNat = 32 by rfl]
    unfold OrcaLogModel.fraction OrcaLoopModel.tail
    change ((OrcaSquaring.digits 14 _ * (2 ^ 50 : Nat) : Nat) : Int) / (2 ^ 32 : Int) = _
    push_cast
    rw [show (1125899906842624 : Int) = 262144 * 4294967296 by decide, ← Int.mul_assoc, Int.mul_ediv_cancel _ (by decide)]
  have sum : d32.val + f32.val = OrcaLogModel.approx p.val := by rw [hInt, hFrac]; rfl
  have sumFits : IScalar.min .I128 ≤ d32.val + f32.val ∧ d32.val + f32.val ≤ IScalar.max .I128 := by
    rw [sum]; exact wideFits (by omega)
  apply WP.spec_bind (IScalar.add_spec (x := d32) (y := f32) sumFits.1 sumFits.2)
  intro z hzv
  have zval : z.val = OrcaLogModel.approx p.val := hzv.trans sum
  simp only [math.tick_math.LOG_B_2_X32, math.tick_math.LOG_B_P_ERR_MARGIN_LOWER_X64, math.tick_math.LOG_B_P_ERR_MARGIN_UPPER_X64]
  have prod : z.val * (59543866431248#i128).val = OrcaLogModel.approx p.val * 59543866431248 := by rw [zval]; rfl
  have prodFits : IScalar.min .I128 ≤ z.val * (59543866431248#i128).val ∧ z.val * (59543866431248#i128).val ≤ IScalar.max .I128 := by
    rw [prod]; exact wideFits (by omega)
  apply WP.spec_bind (IScalar.mul_spec (x := z) (y := 59543866431248#i128) prodFits.1 prodFits.2)
  intro scaled hs
  have scaledv := hs.trans prod
  have subFits : IScalar.min .I128 ≤ scaled.val - (184467440737095516#i128).val ∧ scaled.val - (184467440737095516#i128).val ≤ IScalar.max .I128 := by
    rw [scaledv]; exact wideFits (by simp; omega)
  apply WP.spec_bind (IScalar.sub_spec (x := scaled) (y := 184467440737095516#i128) subFits.1 subFits.2)
  intro lo hlo'
  apply WP.spec_bind (IScalar.ShiftRight_IScalar_spec lo 64#i32 (by simp) (by simp))
  rintro los ⟨hlos, -⟩
  have losv : los.val = OrcaForward.low p.val := by
    rw [hlos, Int.shiftRight_eq_div_pow, hlo', scaledv]
    rfl
  apply WP.spec_bind (downcast los (by rw [losv]; omega))
  rintro _ ⟨low, rfl, hlow'⟩
  simp only [core.result.Result.unwrap, bind_ok]
  have lowv := hlow'.trans losv
  have addFits : IScalar.min .I128 ≤ scaled.val + (15793534762490258745#i128).val ∧ scaled.val + (15793534762490258745#i128).val ≤ IScalar.max .I128 := by
    rw [scaledv]; exact wideFits (by simp; omega)
  apply WP.spec_bind (IScalar.add_spec (x := scaled) (y := 15793534762490258745#i128) addFits.1 addFits.2)
  intro hi hhi'
  apply WP.spec_bind (IScalar.ShiftRight_IScalar_spec hi 64#i32 (by simp) (by simp))
  rintro his ⟨hhis, -⟩
  have hisv : his.val = OrcaForward.high p.val := by
    rw [hhis, Int.shiftRight_eq_div_pow, hhi', scaledv]
    rfl
  apply WP.spec_bind (downcast his (by rw [hisv]; omega))
  rintro _ ⟨high, rfl, hhigh'⟩
  simp only [bind_ok]
  have highv := hhigh'.trans hisv
  split
  · rename_i e
    have ev : OrcaForward.low p.val = OrcaForward.high p.val := by rw [← lowv, ← highv, e]
    rw [WP.spec_ok, lowv, ← ev, ite_self]
  · apply WP.spec_bind (forward high (by rw [highv]; omega) (by rw [highv]; omega))
    intro q hq
    rw [highv] at hq
    split
    · rename_i h
      have hqle : q.val ≤ p.val := by simpa using h
      rw [WP.spec_ok, ite_eq_left (by rwa [← hq]), highv]
    · rename_i h
      have hqle : ¬ q.val ≤ p.val := by simpa using h
      rw [WP.spec_ok, ite_eq_right (by rwa [← hq]), lowv]

end OrcaInverse

namespace OrcaCert
open OrcaForward

/-- Search a fixed-width bit index by testing the midpoint of its interval. -/
def bitIndex (p : Nat) : Nat → Nat → Nat
  | 0, base => base
  | n + 1, base =>
    let mid := base + 2 ^ n
    if p < 2 ^ mid then bitIndex p n base else bitIndex p n mid

theorem bitIndex_eq (p n base : Nat) (ha : base ≤ p.log2) (hb : p.log2 < base + 2 ^ n) :
    bitIndex p n base = p.log2 := by
  induction n generalizing base with
  | zero => simp [bitIndex]; simp at hb; omega
  | succ n ih =>
    by_cases hp : p = 0
    · subst p
      have : base = 0 := by simp at ha; omega
      subst base
      simp only [Nat.log2_zero]
      rw [bitIndex, ite_eq_left (Nat.two_pow_pos _)]
      exact ih 0 (by simp) (by simp)
    · rw [bitIndex]
      have htwo : base + 2 ^ (n + 1) = (base + 2 ^ n) + 2 ^ n := by rw [Nat.pow_succ]; omega
      split
      · rename_i h
        exact ih base ha ((Nat.log2_lt hp).mpr h)
      · rename_i h
        exact ih (base + 2 ^ n) ((Nat.le_log2 hp).mpr (Nat.le_of_not_gt h)) (by rwa [← htwo])

def quickLog (p : Nat) : Int :=
  let m := bitIndex p 7 0
  ((m : Int) - 64) * 2 ^ 32 + (OrcaSquaring.digits 14 (OrcaNormalize.mantissa p m) * 2 ^ 18 : Nat)

theorem quickLog_eq (p : Nat) (h : p < 2 ^ 128) : quickLog p = OrcaLogModel.approx p := by
  have hm : p.log2 < 128 := by rcases Nat.eq_zero_or_pos p with rfl | hp
                                              <;> first | decide | exact (Nat.log2_lt (by omega)).mpr h
  unfold quickLog OrcaLogModel.approx OrcaLogModel.fraction
  rw [bitIndex_eq p 7 0 (by omega) (by simpa using hm)]


end OrcaCert

namespace OrcaKernel
open OrcaForward

/-- Branching directly on a boolean keeps the closed arithmetic certificate cheap to replay. -/
noncomputable def choose {α : Type} (cond : Bool) (yes no : α) : α := Bool.rec no yes cond

theorem choose_eq {α : Type} (c : Bool) (yes no : α) :
    choose c yes no = (if c then yes else no) := by cases c <;> rfl

noncomputable def step (b j scale c a : Nat) : Nat :=
  choose (Nat.beq (Nat.land b (Nat.pow 2 j)) 0) a (Nat.div (Nat.mul a c) scale)

private theorem step_eq (b j scale c a : Nat) : step b j scale c a = (if b.testBit j then a*c/scale else a) := by
  unfold step
  have h := Nat.and_two_pow b j
  cases hb : b.testBit j
  · simp [hb] at h
    change Nat.land b (Nat.pow 2 j) = 0 at h
    rw [h]
    rfl
  · simp [hb] at h
    change Nat.land b (Nat.pow 2 j) = Nat.pow 2 j at h
    rw [h]
    have hn : Nat.beq (Nat.pow 2 j) 0 = false := by
      cases he : Nat.beq (Nat.pow 2 j) 0 with
      | false => rfl
      | true => exact (Nat.ne_of_gt (Nat.two_pow_pos j) (Nat.eq_of_beq_eq_true he)).elim
    rw [hn]
    rfl

private theorem indexed_succ (t scale c j a : Nat) (l : List Nat) :
    ( (c :: l).zipIdx j).foldl (fun r (k,i) => if t.testBit i then r*k/scale else r) a =
    (l.zipIdx (j+1)).foldl (fun r (k,i) => if t.testBit i then r*k/scale else r) (step t j scale c a) := by
  simp only [List.zipIdx_cons, List.foldl_cons, step_eq]

noncomputable def pos (b : Nat) : Nat := (step b 18 79228162514264337593543950336 38992368544603139932233054999993551 (step b 17 79228162514264337593543950336 55581415166113811149459800483533 (step b 16 79228162514264337593543950336 2098478828474011932436660412517 (step b 15 79228162514264337593543950336 407748233172238350107850275304 (step b 14 79228162514264337593543950336 179736315981702064433883588727 (step b 13 79228162514264337593543950336 119332217159966728226237229890 (step b 12 79228162514264337593543950336 97234110755111693312479820773 (step b 11 79228162514264337593543950336 87770609709833776024991924138 (step b 10 79228162514264337593543950336 83390072131320151908154831281 (step b 9 79228162514264337593543950336 81282483887344747381513967011 (step b 8 79228162514264337593543950336 80248749790819932309965073892 (step b 7 79228162514264337593543950336 79736823300114093921829183326 (step b 6 79228162514264337593543950336 79482085999252804386437311141 (step b 5 79228162514264337593543950336 79355022692464371645785046466 (step b 4 79228162514264337593543950336 79291567232598584799939703904 (step b 3 79228162514264337593543950336 79259858533276714757314932305 (step b 2 79228162514264337593543950336 79244008939048815603706035061 (step b 1 79228162514264337593543950336 79236085330515764027303304731 (step b 0 79228162514264337593543950336 79232123823359799118286999567 79228162514264337593543950336)))))))))))))))))))

noncomputable def neg (b : Nat) : Nat := (step b 18 18446744073709551616 37481735321082 (step b 17 18446744073709551616 26294789957452057 (step b 16 18446744073709551616 696457651847595233 (step b 15 18446744073709551616 3584323654723342297 (step b 14 18446744073709551616 8131365268884726200 (step b 13 18446744073709551616 12247334978882834399 (step b 12 18446744073709551616 15030750278693429944 (step b 11 18446744073709551616 16651378430235024244 (step b 10 18446744073709551616 17526086738831147013 (step b 9 18446744073709551616 17980523815641551639 (step b 8 18446744073709551616 18212142134806087854 (step b 7 18446744073709551616 18329067761203520168 (step b 6 18446744073709551616 18387811781193591352 (step b 5 18446744073709551616 18417254355718160513 (step b 4 18446744073709551616 18431993317065449817 (step b 3 18446744073709551616 18439367220385604838 (step b 2 18446744073709551616 18443055278223354162 (step b 1 18446744073709551616 18444899583751176498 (step b 0 18446744073709551616 18445821805675392311 18446744073709551616)))))))))))))))))))

noncomputable def priceAt (i : Nat) : Nat := choose (Nat.ble 443636 i) (pos (i - 443636) / 4294967296) (neg (443636 - i))

private noncomputable def index0_1 (_ : Nat) : Nat := 0
private noncomputable def index1_2 (_ : Nat) : Nat := 1
private noncomputable def index0_2 (p : Nat) : Nat := choose (p.blt 2) (index0_1 p) (index1_2 p)
private noncomputable def index2_3 (_ : Nat) : Nat := 2
private noncomputable def index3_4 (_ : Nat) : Nat := 3
private noncomputable def index2_4 (p : Nat) : Nat := choose (p.blt 8) (index2_3 p) (index3_4 p)
private noncomputable def index0_4 (p : Nat) : Nat := choose (p.blt 4) (index0_2 p) (index2_4 p)
private noncomputable def index4_5 (_ : Nat) : Nat := 4
private noncomputable def index5_6 (_ : Nat) : Nat := 5
private noncomputable def index4_6 (p : Nat) : Nat := choose (p.blt 32) (index4_5 p) (index5_6 p)
private noncomputable def index6_7 (_ : Nat) : Nat := 6
private noncomputable def index7_8 (_ : Nat) : Nat := 7
private noncomputable def index6_8 (p : Nat) : Nat := choose (p.blt 128) (index6_7 p) (index7_8 p)
private noncomputable def index4_8 (p : Nat) : Nat := choose (p.blt 64) (index4_6 p) (index6_8 p)
private noncomputable def index0_8 (p : Nat) : Nat := choose (p.blt 16) (index0_4 p) (index4_8 p)
private noncomputable def index8_9 (_ : Nat) : Nat := 8
private noncomputable def index9_10 (_ : Nat) : Nat := 9
private noncomputable def index8_10 (p : Nat) : Nat := choose (p.blt 512) (index8_9 p) (index9_10 p)
private noncomputable def index10_11 (_ : Nat) : Nat := 10
private noncomputable def index11_12 (_ : Nat) : Nat := 11
private noncomputable def index10_12 (p : Nat) : Nat := choose (p.blt 2048) (index10_11 p) (index11_12 p)
private noncomputable def index8_12 (p : Nat) : Nat := choose (p.blt 1024) (index8_10 p) (index10_12 p)
private noncomputable def index12_13 (_ : Nat) : Nat := 12
private noncomputable def index13_14 (_ : Nat) : Nat := 13
private noncomputable def index12_14 (p : Nat) : Nat := choose (p.blt 8192) (index12_13 p) (index13_14 p)
private noncomputable def index14_15 (_ : Nat) : Nat := 14
private noncomputable def index15_16 (_ : Nat) : Nat := 15
private noncomputable def index14_16 (p : Nat) : Nat := choose (p.blt 32768) (index14_15 p) (index15_16 p)
private noncomputable def index12_16 (p : Nat) : Nat := choose (p.blt 16384) (index12_14 p) (index14_16 p)
private noncomputable def index8_16 (p : Nat) : Nat := choose (p.blt 4096) (index8_12 p) (index12_16 p)
private noncomputable def index0_16 (p : Nat) : Nat := choose (p.blt 256) (index0_8 p) (index8_16 p)
private noncomputable def index16_17 (_ : Nat) : Nat := 16
private noncomputable def index17_18 (_ : Nat) : Nat := 17
private noncomputable def index16_18 (p : Nat) : Nat := choose (p.blt 131072) (index16_17 p) (index17_18 p)
private noncomputable def index18_19 (_ : Nat) : Nat := 18
private noncomputable def index19_20 (_ : Nat) : Nat := 19
private noncomputable def index18_20 (p : Nat) : Nat := choose (p.blt 524288) (index18_19 p) (index19_20 p)
private noncomputable def index16_20 (p : Nat) : Nat := choose (p.blt 262144) (index16_18 p) (index18_20 p)
private noncomputable def index20_21 (_ : Nat) : Nat := 20
private noncomputable def index21_22 (_ : Nat) : Nat := 21
private noncomputable def index20_22 (p : Nat) : Nat := choose (p.blt 2097152) (index20_21 p) (index21_22 p)
private noncomputable def index22_23 (_ : Nat) : Nat := 22
private noncomputable def index23_24 (_ : Nat) : Nat := 23
private noncomputable def index22_24 (p : Nat) : Nat := choose (p.blt 8388608) (index22_23 p) (index23_24 p)
private noncomputable def index20_24 (p : Nat) : Nat := choose (p.blt 4194304) (index20_22 p) (index22_24 p)
private noncomputable def index16_24 (p : Nat) : Nat := choose (p.blt 1048576) (index16_20 p) (index20_24 p)
private noncomputable def index24_25 (_ : Nat) : Nat := 24
private noncomputable def index25_26 (_ : Nat) : Nat := 25
private noncomputable def index24_26 (p : Nat) : Nat := choose (p.blt 33554432) (index24_25 p) (index25_26 p)
private noncomputable def index26_27 (_ : Nat) : Nat := 26
private noncomputable def index27_28 (_ : Nat) : Nat := 27
private noncomputable def index26_28 (p : Nat) : Nat := choose (p.blt 134217728) (index26_27 p) (index27_28 p)
private noncomputable def index24_28 (p : Nat) : Nat := choose (p.blt 67108864) (index24_26 p) (index26_28 p)
private noncomputable def index28_29 (_ : Nat) : Nat := 28
private noncomputable def index29_30 (_ : Nat) : Nat := 29
private noncomputable def index28_30 (p : Nat) : Nat := choose (p.blt 536870912) (index28_29 p) (index29_30 p)
private noncomputable def index30_31 (_ : Nat) : Nat := 30
private noncomputable def index31_32 (_ : Nat) : Nat := 31
private noncomputable def index30_32 (p : Nat) : Nat := choose (p.blt 2147483648) (index30_31 p) (index31_32 p)
private noncomputable def index28_32 (p : Nat) : Nat := choose (p.blt 1073741824) (index28_30 p) (index30_32 p)
private noncomputable def index24_32 (p : Nat) : Nat := choose (p.blt 268435456) (index24_28 p) (index28_32 p)
private noncomputable def index16_32 (p : Nat) : Nat := choose (p.blt 16777216) (index16_24 p) (index24_32 p)
private noncomputable def index0_32 (p : Nat) : Nat := choose (p.blt 65536) (index0_16 p) (index16_32 p)
private noncomputable def index32_33 (_ : Nat) : Nat := 32
private noncomputable def index33_34 (_ : Nat) : Nat := 33
private noncomputable def index32_34 (p : Nat) : Nat := choose (p.blt 8589934592) (index32_33 p) (index33_34 p)
private noncomputable def index34_35 (_ : Nat) : Nat := 34
private noncomputable def index35_36 (_ : Nat) : Nat := 35
private noncomputable def index34_36 (p : Nat) : Nat := choose (p.blt 34359738368) (index34_35 p) (index35_36 p)
private noncomputable def index32_36 (p : Nat) : Nat := choose (p.blt 17179869184) (index32_34 p) (index34_36 p)
private noncomputable def index36_37 (_ : Nat) : Nat := 36
private noncomputable def index37_38 (_ : Nat) : Nat := 37
private noncomputable def index36_38 (p : Nat) : Nat := choose (p.blt 137438953472) (index36_37 p) (index37_38 p)
private noncomputable def index38_39 (_ : Nat) : Nat := 38
private noncomputable def index39_40 (_ : Nat) : Nat := 39
private noncomputable def index38_40 (p : Nat) : Nat := choose (p.blt 549755813888) (index38_39 p) (index39_40 p)
private noncomputable def index36_40 (p : Nat) : Nat := choose (p.blt 274877906944) (index36_38 p) (index38_40 p)
private noncomputable def index32_40 (p : Nat) : Nat := choose (p.blt 68719476736) (index32_36 p) (index36_40 p)
private noncomputable def index40_41 (_ : Nat) : Nat := 40
private noncomputable def index41_42 (_ : Nat) : Nat := 41
private noncomputable def index40_42 (p : Nat) : Nat := choose (p.blt 2199023255552) (index40_41 p) (index41_42 p)
private noncomputable def index42_43 (_ : Nat) : Nat := 42
private noncomputable def index43_44 (_ : Nat) : Nat := 43
private noncomputable def index42_44 (p : Nat) : Nat := choose (p.blt 8796093022208) (index42_43 p) (index43_44 p)
private noncomputable def index40_44 (p : Nat) : Nat := choose (p.blt 4398046511104) (index40_42 p) (index42_44 p)
private noncomputable def index44_45 (_ : Nat) : Nat := 44
private noncomputable def index45_46 (_ : Nat) : Nat := 45
private noncomputable def index44_46 (p : Nat) : Nat := choose (p.blt 35184372088832) (index44_45 p) (index45_46 p)
private noncomputable def index46_47 (_ : Nat) : Nat := 46
private noncomputable def index47_48 (_ : Nat) : Nat := 47
private noncomputable def index46_48 (p : Nat) : Nat := choose (p.blt 140737488355328) (index46_47 p) (index47_48 p)
private noncomputable def index44_48 (p : Nat) : Nat := choose (p.blt 70368744177664) (index44_46 p) (index46_48 p)
private noncomputable def index40_48 (p : Nat) : Nat := choose (p.blt 17592186044416) (index40_44 p) (index44_48 p)
private noncomputable def index32_48 (p : Nat) : Nat := choose (p.blt 1099511627776) (index32_40 p) (index40_48 p)
private noncomputable def index48_49 (_ : Nat) : Nat := 48
private noncomputable def index49_50 (_ : Nat) : Nat := 49
private noncomputable def index48_50 (p : Nat) : Nat := choose (p.blt 562949953421312) (index48_49 p) (index49_50 p)
private noncomputable def index50_51 (_ : Nat) : Nat := 50
private noncomputable def index51_52 (_ : Nat) : Nat := 51
private noncomputable def index50_52 (p : Nat) : Nat := choose (p.blt 2251799813685248) (index50_51 p) (index51_52 p)
private noncomputable def index48_52 (p : Nat) : Nat := choose (p.blt 1125899906842624) (index48_50 p) (index50_52 p)
private noncomputable def index52_53 (_ : Nat) : Nat := 52
private noncomputable def index53_54 (_ : Nat) : Nat := 53
private noncomputable def index52_54 (p : Nat) : Nat := choose (p.blt 9007199254740992) (index52_53 p) (index53_54 p)
private noncomputable def index54_55 (_ : Nat) : Nat := 54
private noncomputable def index55_56 (_ : Nat) : Nat := 55
private noncomputable def index54_56 (p : Nat) : Nat := choose (p.blt 36028797018963968) (index54_55 p) (index55_56 p)
private noncomputable def index52_56 (p : Nat) : Nat := choose (p.blt 18014398509481984) (index52_54 p) (index54_56 p)
private noncomputable def index48_56 (p : Nat) : Nat := choose (p.blt 4503599627370496) (index48_52 p) (index52_56 p)
private noncomputable def index56_57 (_ : Nat) : Nat := 56
private noncomputable def index57_58 (_ : Nat) : Nat := 57
private noncomputable def index56_58 (p : Nat) : Nat := choose (p.blt 144115188075855872) (index56_57 p) (index57_58 p)
private noncomputable def index58_59 (_ : Nat) : Nat := 58
private noncomputable def index59_60 (_ : Nat) : Nat := 59
private noncomputable def index58_60 (p : Nat) : Nat := choose (p.blt 576460752303423488) (index58_59 p) (index59_60 p)
private noncomputable def index56_60 (p : Nat) : Nat := choose (p.blt 288230376151711744) (index56_58 p) (index58_60 p)
private noncomputable def index60_61 (_ : Nat) : Nat := 60
private noncomputable def index61_62 (_ : Nat) : Nat := 61
private noncomputable def index60_62 (p : Nat) : Nat := choose (p.blt 2305843009213693952) (index60_61 p) (index61_62 p)
private noncomputable def index62_63 (_ : Nat) : Nat := 62
private noncomputable def index63_64 (_ : Nat) : Nat := 63
private noncomputable def index62_64 (p : Nat) : Nat := choose (p.blt 9223372036854775808) (index62_63 p) (index63_64 p)
private noncomputable def index60_64 (p : Nat) : Nat := choose (p.blt 4611686018427387904) (index60_62 p) (index62_64 p)
private noncomputable def index56_64 (p : Nat) : Nat := choose (p.blt 1152921504606846976) (index56_60 p) (index60_64 p)
private noncomputable def index48_64 (p : Nat) : Nat := choose (p.blt 72057594037927936) (index48_56 p) (index56_64 p)
private noncomputable def index32_64 (p : Nat) : Nat := choose (p.blt 281474976710656) (index32_48 p) (index48_64 p)
private noncomputable def index0_64 (p : Nat) : Nat := choose (p.blt 4294967296) (index0_32 p) (index32_64 p)
private noncomputable def index64_65 (_ : Nat) : Nat := 64
private noncomputable def index65_66 (_ : Nat) : Nat := 65
private noncomputable def index64_66 (p : Nat) : Nat := choose (p.blt 36893488147419103232) (index64_65 p) (index65_66 p)
private noncomputable def index66_67 (_ : Nat) : Nat := 66
private noncomputable def index67_68 (_ : Nat) : Nat := 67
private noncomputable def index66_68 (p : Nat) : Nat := choose (p.blt 147573952589676412928) (index66_67 p) (index67_68 p)
private noncomputable def index64_68 (p : Nat) : Nat := choose (p.blt 73786976294838206464) (index64_66 p) (index66_68 p)
private noncomputable def index68_69 (_ : Nat) : Nat := 68
private noncomputable def index69_70 (_ : Nat) : Nat := 69
private noncomputable def index68_70 (p : Nat) : Nat := choose (p.blt 590295810358705651712) (index68_69 p) (index69_70 p)
private noncomputable def index70_71 (_ : Nat) : Nat := 70
private noncomputable def index71_72 (_ : Nat) : Nat := 71
private noncomputable def index70_72 (p : Nat) : Nat := choose (p.blt 2361183241434822606848) (index70_71 p) (index71_72 p)
private noncomputable def index68_72 (p : Nat) : Nat := choose (p.blt 1180591620717411303424) (index68_70 p) (index70_72 p)
private noncomputable def index64_72 (p : Nat) : Nat := choose (p.blt 295147905179352825856) (index64_68 p) (index68_72 p)
private noncomputable def index72_73 (_ : Nat) : Nat := 72
private noncomputable def index73_74 (_ : Nat) : Nat := 73
private noncomputable def index72_74 (p : Nat) : Nat := choose (p.blt 9444732965739290427392) (index72_73 p) (index73_74 p)
private noncomputable def index74_75 (_ : Nat) : Nat := 74
private noncomputable def index75_76 (_ : Nat) : Nat := 75
private noncomputable def index74_76 (p : Nat) : Nat := choose (p.blt 37778931862957161709568) (index74_75 p) (index75_76 p)
private noncomputable def index72_76 (p : Nat) : Nat := choose (p.blt 18889465931478580854784) (index72_74 p) (index74_76 p)
private noncomputable def index76_77 (_ : Nat) : Nat := 76
private noncomputable def index77_78 (_ : Nat) : Nat := 77
private noncomputable def index76_78 (p : Nat) : Nat := choose (p.blt 151115727451828646838272) (index76_77 p) (index77_78 p)
private noncomputable def index78_79 (_ : Nat) : Nat := 78
private noncomputable def index79_80 (_ : Nat) : Nat := 79
private noncomputable def index78_80 (p : Nat) : Nat := choose (p.blt 604462909807314587353088) (index78_79 p) (index79_80 p)
private noncomputable def index76_80 (p : Nat) : Nat := choose (p.blt 302231454903657293676544) (index76_78 p) (index78_80 p)
private noncomputable def index72_80 (p : Nat) : Nat := choose (p.blt 75557863725914323419136) (index72_76 p) (index76_80 p)
private noncomputable def index64_80 (p : Nat) : Nat := choose (p.blt 4722366482869645213696) (index64_72 p) (index72_80 p)
private noncomputable def index80_81 (_ : Nat) : Nat := 80
private noncomputable def index81_82 (_ : Nat) : Nat := 81
private noncomputable def index80_82 (p : Nat) : Nat := choose (p.blt 2417851639229258349412352) (index80_81 p) (index81_82 p)
private noncomputable def index82_83 (_ : Nat) : Nat := 82
private noncomputable def index83_84 (_ : Nat) : Nat := 83
private noncomputable def index82_84 (p : Nat) : Nat := choose (p.blt 9671406556917033397649408) (index82_83 p) (index83_84 p)
private noncomputable def index80_84 (p : Nat) : Nat := choose (p.blt 4835703278458516698824704) (index80_82 p) (index82_84 p)
private noncomputable def index84_85 (_ : Nat) : Nat := 84
private noncomputable def index85_86 (_ : Nat) : Nat := 85
private noncomputable def index84_86 (p : Nat) : Nat := choose (p.blt 38685626227668133590597632) (index84_85 p) (index85_86 p)
private noncomputable def index86_87 (_ : Nat) : Nat := 86
private noncomputable def index87_88 (_ : Nat) : Nat := 87
private noncomputable def index86_88 (p : Nat) : Nat := choose (p.blt 154742504910672534362390528) (index86_87 p) (index87_88 p)
private noncomputable def index84_88 (p : Nat) : Nat := choose (p.blt 77371252455336267181195264) (index84_86 p) (index86_88 p)
private noncomputable def index80_88 (p : Nat) : Nat := choose (p.blt 19342813113834066795298816) (index80_84 p) (index84_88 p)
private noncomputable def index88_89 (_ : Nat) : Nat := 88
private noncomputable def index89_90 (_ : Nat) : Nat := 89
private noncomputable def index88_90 (p : Nat) : Nat := choose (p.blt 618970019642690137449562112) (index88_89 p) (index89_90 p)
private noncomputable def index90_91 (_ : Nat) : Nat := 90
private noncomputable def index91_92 (_ : Nat) : Nat := 91
private noncomputable def index90_92 (p : Nat) : Nat := choose (p.blt 2475880078570760549798248448) (index90_91 p) (index91_92 p)
private noncomputable def index88_92 (p : Nat) : Nat := choose (p.blt 1237940039285380274899124224) (index88_90 p) (index90_92 p)
private noncomputable def index92_93 (_ : Nat) : Nat := 92
private noncomputable def index93_94 (_ : Nat) : Nat := 93
private noncomputable def index92_94 (p : Nat) : Nat := choose (p.blt 9903520314283042199192993792) (index92_93 p) (index93_94 p)
private noncomputable def index94_95 (_ : Nat) : Nat := 94
private noncomputable def index95_96 (_ : Nat) : Nat := 95
private noncomputable def index94_96 (p : Nat) : Nat := choose (p.blt 39614081257132168796771975168) (index94_95 p) (index95_96 p)
private noncomputable def index92_96 (p : Nat) : Nat := choose (p.blt 19807040628566084398385987584) (index92_94 p) (index94_96 p)
private noncomputable def index88_96 (p : Nat) : Nat := choose (p.blt 4951760157141521099596496896) (index88_92 p) (index92_96 p)
private noncomputable def index80_96 (p : Nat) : Nat := choose (p.blt 309485009821345068724781056) (index80_88 p) (index88_96 p)
private noncomputable def index64_96 (p : Nat) : Nat := choose (p.blt 1208925819614629174706176) (index64_80 p) (index80_96 p)
private noncomputable def index96_97 (_ : Nat) : Nat := 96
private noncomputable def index97_98 (_ : Nat) : Nat := 97
private noncomputable def index96_98 (p : Nat) : Nat := choose (p.blt 158456325028528675187087900672) (index96_97 p) (index97_98 p)
private noncomputable def index98_99 (_ : Nat) : Nat := 98
private noncomputable def index99_100 (_ : Nat) : Nat := 99
private noncomputable def index98_100 (p : Nat) : Nat := choose (p.blt 633825300114114700748351602688) (index98_99 p) (index99_100 p)
private noncomputable def index96_100 (p : Nat) : Nat := choose (p.blt 316912650057057350374175801344) (index96_98 p) (index98_100 p)
private noncomputable def index100_101 (_ : Nat) : Nat := 100
private noncomputable def index101_102 (_ : Nat) : Nat := 101
private noncomputable def index100_102 (p : Nat) : Nat := choose (p.blt 2535301200456458802993406410752) (index100_101 p) (index101_102 p)
private noncomputable def index102_103 (_ : Nat) : Nat := 102
private noncomputable def index103_104 (_ : Nat) : Nat := 103
private noncomputable def index102_104 (p : Nat) : Nat := choose (p.blt 10141204801825835211973625643008) (index102_103 p) (index103_104 p)
private noncomputable def index100_104 (p : Nat) : Nat := choose (p.blt 5070602400912917605986812821504) (index100_102 p) (index102_104 p)
private noncomputable def index96_104 (p : Nat) : Nat := choose (p.blt 1267650600228229401496703205376) (index96_100 p) (index100_104 p)
private noncomputable def index104_105 (_ : Nat) : Nat := 104
private noncomputable def index105_106 (_ : Nat) : Nat := 105
private noncomputable def index104_106 (p : Nat) : Nat := choose (p.blt 40564819207303340847894502572032) (index104_105 p) (index105_106 p)
private noncomputable def index106_107 (_ : Nat) : Nat := 106
private noncomputable def index107_108 (_ : Nat) : Nat := 107
private noncomputable def index106_108 (p : Nat) : Nat := choose (p.blt 162259276829213363391578010288128) (index106_107 p) (index107_108 p)
private noncomputable def index104_108 (p : Nat) : Nat := choose (p.blt 81129638414606681695789005144064) (index104_106 p) (index106_108 p)
private noncomputable def index108_109 (_ : Nat) : Nat := 108
private noncomputable def index109_110 (_ : Nat) : Nat := 109
private noncomputable def index108_110 (p : Nat) : Nat := choose (p.blt 649037107316853453566312041152512) (index108_109 p) (index109_110 p)
private noncomputable def index110_111 (_ : Nat) : Nat := 110
private noncomputable def index111_112 (_ : Nat) : Nat := 111
private noncomputable def index110_112 (p : Nat) : Nat := choose (p.blt 2596148429267413814265248164610048) (index110_111 p) (index111_112 p)
private noncomputable def index108_112 (p : Nat) : Nat := choose (p.blt 1298074214633706907132624082305024) (index108_110 p) (index110_112 p)
private noncomputable def index104_112 (p : Nat) : Nat := choose (p.blt 324518553658426726783156020576256) (index104_108 p) (index108_112 p)
private noncomputable def index96_112 (p : Nat) : Nat := choose (p.blt 20282409603651670423947251286016) (index96_104 p) (index104_112 p)
private noncomputable def index112_113 (_ : Nat) : Nat := 112
private noncomputable def index113_114 (_ : Nat) : Nat := 113
private noncomputable def index112_114 (p : Nat) : Nat := choose (p.blt 10384593717069655257060992658440192) (index112_113 p) (index113_114 p)
private noncomputable def index114_115 (_ : Nat) : Nat := 114
private noncomputable def index115_116 (_ : Nat) : Nat := 115
private noncomputable def index114_116 (p : Nat) : Nat := choose (p.blt 41538374868278621028243970633760768) (index114_115 p) (index115_116 p)
private noncomputable def index112_116 (p : Nat) : Nat := choose (p.blt 20769187434139310514121985316880384) (index112_114 p) (index114_116 p)
private noncomputable def index116_117 (_ : Nat) : Nat := 116
private noncomputable def index117_118 (_ : Nat) : Nat := 117
private noncomputable def index116_118 (p : Nat) : Nat := choose (p.blt 166153499473114484112975882535043072) (index116_117 p) (index117_118 p)
private noncomputable def index118_119 (_ : Nat) : Nat := 118
private noncomputable def index119_120 (_ : Nat) : Nat := 119
private noncomputable def index118_120 (p : Nat) : Nat := choose (p.blt 664613997892457936451903530140172288) (index118_119 p) (index119_120 p)
private noncomputable def index116_120 (p : Nat) : Nat := choose (p.blt 332306998946228968225951765070086144) (index116_118 p) (index118_120 p)
private noncomputable def index112_120 (p : Nat) : Nat := choose (p.blt 83076749736557242056487941267521536) (index112_116 p) (index116_120 p)
private noncomputable def index120_121 (_ : Nat) : Nat := 120
private noncomputable def index121_122 (_ : Nat) : Nat := 121
private noncomputable def index120_122 (p : Nat) : Nat := choose (p.blt 2658455991569831745807614120560689152) (index120_121 p) (index121_122 p)
private noncomputable def index122_123 (_ : Nat) : Nat := 122
private noncomputable def index123_124 (_ : Nat) : Nat := 123
private noncomputable def index122_124 (p : Nat) : Nat := choose (p.blt 10633823966279326983230456482242756608) (index122_123 p) (index123_124 p)
private noncomputable def index120_124 (p : Nat) : Nat := choose (p.blt 5316911983139663491615228241121378304) (index120_122 p) (index122_124 p)
private noncomputable def index124_125 (_ : Nat) : Nat := 124
private noncomputable def index125_126 (_ : Nat) : Nat := 125
private noncomputable def index124_126 (p : Nat) : Nat := choose (p.blt 42535295865117307932921825928971026432) (index124_125 p) (index125_126 p)
private noncomputable def index126_127 (_ : Nat) : Nat := 126
private noncomputable def index127_128 (_ : Nat) : Nat := 127
private noncomputable def index126_128 (p : Nat) : Nat := choose (p.blt 170141183460469231731687303715884105728) (index126_127 p) (index127_128 p)
private noncomputable def index124_128 (p : Nat) : Nat := choose (p.blt 85070591730234615865843651857942052864) (index124_126 p) (index126_128 p)
private noncomputable def index120_128 (p : Nat) : Nat := choose (p.blt 21267647932558653966460912964485513216) (index120_124 p) (index124_128 p)
private noncomputable def index112_128 (p : Nat) : Nat := choose (p.blt 1329227995784915872903807060280344576) (index112_120 p) (index120_128 p)
private noncomputable def index96_128 (p : Nat) : Nat := choose (p.blt 5192296858534827628530496329220096) (index96_112 p) (index112_128 p)
private noncomputable def index64_128 (p : Nat) : Nat := choose (p.blt 79228162514264337593543950336) (index64_96 p) (index96_128 p)
private noncomputable def index0_128 (p : Nat) : Nat := choose (p.blt 18446744073709551616) (index0_64 p) (index64_128 p)

private theorem eqindex0_1 (p : Nat) : index0_1 p = OrcaCert.bitIndex p 0 0 := by
  rfl
private theorem eqindex1_2 (p : Nat) : index1_2 p = OrcaCert.bitIndex p 0 1 := by
  rfl
private theorem eqindex0_2 (p : Nat) : index0_2 p = OrcaCert.bitIndex p 1 0 := by
  simp only [index0_2, choose_eq, Nat.blt_eq, OrcaCert.bitIndex, eqindex0_1, eqindex1_2]
  rfl
private theorem eqindex2_3 (p : Nat) : index2_3 p = OrcaCert.bitIndex p 0 2 := by
  rfl
private theorem eqindex3_4 (p : Nat) : index3_4 p = OrcaCert.bitIndex p 0 3 := by
  rfl
private theorem eqindex2_4 (p : Nat) : index2_4 p = OrcaCert.bitIndex p 1 2 := by
  simp only [index2_4, choose_eq, Nat.blt_eq, OrcaCert.bitIndex, eqindex2_3, eqindex3_4]
  rfl
private theorem eqindex0_4 (p : Nat) : index0_4 p = OrcaCert.bitIndex p 2 0 := by
  simp only [index0_4, choose_eq, Nat.blt_eq, OrcaCert.bitIndex, eqindex0_2, eqindex2_4]
  rfl
private theorem eqindex4_5 (p : Nat) : index4_5 p = OrcaCert.bitIndex p 0 4 := by
  rfl
private theorem eqindex5_6 (p : Nat) : index5_6 p = OrcaCert.bitIndex p 0 5 := by
  rfl
private theorem eqindex4_6 (p : Nat) : index4_6 p = OrcaCert.bitIndex p 1 4 := by
  simp only [index4_6, choose_eq, Nat.blt_eq, OrcaCert.bitIndex, eqindex4_5, eqindex5_6]
  rfl
private theorem eqindex6_7 (p : Nat) : index6_7 p = OrcaCert.bitIndex p 0 6 := by
  rfl
private theorem eqindex7_8 (p : Nat) : index7_8 p = OrcaCert.bitIndex p 0 7 := by
  rfl
private theorem eqindex6_8 (p : Nat) : index6_8 p = OrcaCert.bitIndex p 1 6 := by
  simp only [index6_8, choose_eq, Nat.blt_eq, OrcaCert.bitIndex, eqindex6_7, eqindex7_8]
  rfl
private theorem eqindex4_8 (p : Nat) : index4_8 p = OrcaCert.bitIndex p 2 4 := by
  simp only [index4_8, choose_eq, Nat.blt_eq, OrcaCert.bitIndex, eqindex4_6, eqindex6_8]
  rfl
private theorem eqindex0_8 (p : Nat) : index0_8 p = OrcaCert.bitIndex p 3 0 := by
  simp only [index0_8, choose_eq, Nat.blt_eq, OrcaCert.bitIndex, eqindex0_4, eqindex4_8]
  rfl
private theorem eqindex8_9 (p : Nat) : index8_9 p = OrcaCert.bitIndex p 0 8 := by
  rfl
private theorem eqindex9_10 (p : Nat) : index9_10 p = OrcaCert.bitIndex p 0 9 := by
  rfl
private theorem eqindex8_10 (p : Nat) : index8_10 p = OrcaCert.bitIndex p 1 8 := by
  simp only [index8_10, choose_eq, Nat.blt_eq, OrcaCert.bitIndex, eqindex8_9, eqindex9_10]
  rfl
private theorem eqindex10_11 (p : Nat) : index10_11 p = OrcaCert.bitIndex p 0 10 := by
  rfl
private theorem eqindex11_12 (p : Nat) : index11_12 p = OrcaCert.bitIndex p 0 11 := by
  rfl
private theorem eqindex10_12 (p : Nat) : index10_12 p = OrcaCert.bitIndex p 1 10 := by
  simp only [index10_12, choose_eq, Nat.blt_eq, OrcaCert.bitIndex, eqindex10_11, eqindex11_12]
  rfl
private theorem eqindex8_12 (p : Nat) : index8_12 p = OrcaCert.bitIndex p 2 8 := by
  simp only [index8_12, choose_eq, Nat.blt_eq, OrcaCert.bitIndex, eqindex8_10, eqindex10_12]
  rfl
private theorem eqindex12_13 (p : Nat) : index12_13 p = OrcaCert.bitIndex p 0 12 := by
  rfl
private theorem eqindex13_14 (p : Nat) : index13_14 p = OrcaCert.bitIndex p 0 13 := by
  rfl
private theorem eqindex12_14 (p : Nat) : index12_14 p = OrcaCert.bitIndex p 1 12 := by
  simp only [index12_14, choose_eq, Nat.blt_eq, OrcaCert.bitIndex, eqindex12_13, eqindex13_14]
  rfl
private theorem eqindex14_15 (p : Nat) : index14_15 p = OrcaCert.bitIndex p 0 14 := by
  rfl
private theorem eqindex15_16 (p : Nat) : index15_16 p = OrcaCert.bitIndex p 0 15 := by
  rfl
private theorem eqindex14_16 (p : Nat) : index14_16 p = OrcaCert.bitIndex p 1 14 := by
  simp only [index14_16, choose_eq, Nat.blt_eq, OrcaCert.bitIndex, eqindex14_15, eqindex15_16]
  rfl
private theorem eqindex12_16 (p : Nat) : index12_16 p = OrcaCert.bitIndex p 2 12 := by
  simp only [index12_16, choose_eq, Nat.blt_eq, OrcaCert.bitIndex, eqindex12_14, eqindex14_16]
  rfl
private theorem eqindex8_16 (p : Nat) : index8_16 p = OrcaCert.bitIndex p 3 8 := by
  simp only [index8_16, choose_eq, Nat.blt_eq, OrcaCert.bitIndex, eqindex8_12, eqindex12_16]
  rfl
private theorem eqindex0_16 (p : Nat) : index0_16 p = OrcaCert.bitIndex p 4 0 := by
  simp only [index0_16, choose_eq, Nat.blt_eq, OrcaCert.bitIndex, eqindex0_8, eqindex8_16]
  rfl
private theorem eqindex16_17 (p : Nat) : index16_17 p = OrcaCert.bitIndex p 0 16 := by
  rfl
private theorem eqindex17_18 (p : Nat) : index17_18 p = OrcaCert.bitIndex p 0 17 := by
  rfl
private theorem eqindex16_18 (p : Nat) : index16_18 p = OrcaCert.bitIndex p 1 16 := by
  simp only [index16_18, choose_eq, Nat.blt_eq, OrcaCert.bitIndex, eqindex16_17, eqindex17_18]
  rfl
private theorem eqindex18_19 (p : Nat) : index18_19 p = OrcaCert.bitIndex p 0 18 := by
  rfl
private theorem eqindex19_20 (p : Nat) : index19_20 p = OrcaCert.bitIndex p 0 19 := by
  rfl
private theorem eqindex18_20 (p : Nat) : index18_20 p = OrcaCert.bitIndex p 1 18 := by
  simp only [index18_20, choose_eq, Nat.blt_eq, OrcaCert.bitIndex, eqindex18_19, eqindex19_20]
  rfl
private theorem eqindex16_20 (p : Nat) : index16_20 p = OrcaCert.bitIndex p 2 16 := by
  simp only [index16_20, choose_eq, Nat.blt_eq, OrcaCert.bitIndex, eqindex16_18, eqindex18_20]
  rfl
private theorem eqindex20_21 (p : Nat) : index20_21 p = OrcaCert.bitIndex p 0 20 := by
  rfl
private theorem eqindex21_22 (p : Nat) : index21_22 p = OrcaCert.bitIndex p 0 21 := by
  rfl
private theorem eqindex20_22 (p : Nat) : index20_22 p = OrcaCert.bitIndex p 1 20 := by
  simp only [index20_22, choose_eq, Nat.blt_eq, OrcaCert.bitIndex, eqindex20_21, eqindex21_22]
  rfl
private theorem eqindex22_23 (p : Nat) : index22_23 p = OrcaCert.bitIndex p 0 22 := by
  rfl
private theorem eqindex23_24 (p : Nat) : index23_24 p = OrcaCert.bitIndex p 0 23 := by
  rfl
private theorem eqindex22_24 (p : Nat) : index22_24 p = OrcaCert.bitIndex p 1 22 := by
  simp only [index22_24, choose_eq, Nat.blt_eq, OrcaCert.bitIndex, eqindex22_23, eqindex23_24]
  rfl
private theorem eqindex20_24 (p : Nat) : index20_24 p = OrcaCert.bitIndex p 2 20 := by
  simp only [index20_24, choose_eq, Nat.blt_eq, OrcaCert.bitIndex, eqindex20_22, eqindex22_24]
  rfl
private theorem eqindex16_24 (p : Nat) : index16_24 p = OrcaCert.bitIndex p 3 16 := by
  simp only [index16_24, choose_eq, Nat.blt_eq, OrcaCert.bitIndex, eqindex16_20, eqindex20_24]
  rfl
private theorem eqindex24_25 (p : Nat) : index24_25 p = OrcaCert.bitIndex p 0 24 := by
  rfl
private theorem eqindex25_26 (p : Nat) : index25_26 p = OrcaCert.bitIndex p 0 25 := by
  rfl
private theorem eqindex24_26 (p : Nat) : index24_26 p = OrcaCert.bitIndex p 1 24 := by
  simp only [index24_26, choose_eq, Nat.blt_eq, OrcaCert.bitIndex, eqindex24_25, eqindex25_26]
  rfl
private theorem eqindex26_27 (p : Nat) : index26_27 p = OrcaCert.bitIndex p 0 26 := by
  rfl
private theorem eqindex27_28 (p : Nat) : index27_28 p = OrcaCert.bitIndex p 0 27 := by
  rfl
private theorem eqindex26_28 (p : Nat) : index26_28 p = OrcaCert.bitIndex p 1 26 := by
  simp only [index26_28, choose_eq, Nat.blt_eq, OrcaCert.bitIndex, eqindex26_27, eqindex27_28]
  rfl
private theorem eqindex24_28 (p : Nat) : index24_28 p = OrcaCert.bitIndex p 2 24 := by
  simp only [index24_28, choose_eq, Nat.blt_eq, OrcaCert.bitIndex, eqindex24_26, eqindex26_28]
  rfl
private theorem eqindex28_29 (p : Nat) : index28_29 p = OrcaCert.bitIndex p 0 28 := by
  rfl
private theorem eqindex29_30 (p : Nat) : index29_30 p = OrcaCert.bitIndex p 0 29 := by
  rfl
private theorem eqindex28_30 (p : Nat) : index28_30 p = OrcaCert.bitIndex p 1 28 := by
  simp only [index28_30, choose_eq, Nat.blt_eq, OrcaCert.bitIndex, eqindex28_29, eqindex29_30]
  rfl
private theorem eqindex30_31 (p : Nat) : index30_31 p = OrcaCert.bitIndex p 0 30 := by
  rfl
private theorem eqindex31_32 (p : Nat) : index31_32 p = OrcaCert.bitIndex p 0 31 := by
  rfl
private theorem eqindex30_32 (p : Nat) : index30_32 p = OrcaCert.bitIndex p 1 30 := by
  simp only [index30_32, choose_eq, Nat.blt_eq, OrcaCert.bitIndex, eqindex30_31, eqindex31_32]
  rfl
private theorem eqindex28_32 (p : Nat) : index28_32 p = OrcaCert.bitIndex p 2 28 := by
  simp only [index28_32, choose_eq, Nat.blt_eq, OrcaCert.bitIndex, eqindex28_30, eqindex30_32]
  rfl
private theorem eqindex24_32 (p : Nat) : index24_32 p = OrcaCert.bitIndex p 3 24 := by
  simp only [index24_32, choose_eq, Nat.blt_eq, OrcaCert.bitIndex, eqindex24_28, eqindex28_32]
  rfl
private theorem eqindex16_32 (p : Nat) : index16_32 p = OrcaCert.bitIndex p 4 16 := by
  simp only [index16_32, choose_eq, Nat.blt_eq, OrcaCert.bitIndex, eqindex16_24, eqindex24_32]
  rfl
private theorem eqindex0_32 (p : Nat) : index0_32 p = OrcaCert.bitIndex p 5 0 := by
  simp only [index0_32, choose_eq, Nat.blt_eq, OrcaCert.bitIndex, eqindex0_16, eqindex16_32]
  rfl
private theorem eqindex32_33 (p : Nat) : index32_33 p = OrcaCert.bitIndex p 0 32 := by
  rfl
private theorem eqindex33_34 (p : Nat) : index33_34 p = OrcaCert.bitIndex p 0 33 := by
  rfl
private theorem eqindex32_34 (p : Nat) : index32_34 p = OrcaCert.bitIndex p 1 32 := by
  simp only [index32_34, choose_eq, Nat.blt_eq, OrcaCert.bitIndex, eqindex32_33, eqindex33_34]
  rfl
private theorem eqindex34_35 (p : Nat) : index34_35 p = OrcaCert.bitIndex p 0 34 := by
  rfl
private theorem eqindex35_36 (p : Nat) : index35_36 p = OrcaCert.bitIndex p 0 35 := by
  rfl
private theorem eqindex34_36 (p : Nat) : index34_36 p = OrcaCert.bitIndex p 1 34 := by
  simp only [index34_36, choose_eq, Nat.blt_eq, OrcaCert.bitIndex, eqindex34_35, eqindex35_36]
  rfl
private theorem eqindex32_36 (p : Nat) : index32_36 p = OrcaCert.bitIndex p 2 32 := by
  simp only [index32_36, choose_eq, Nat.blt_eq, OrcaCert.bitIndex, eqindex32_34, eqindex34_36]
  rfl
private theorem eqindex36_37 (p : Nat) : index36_37 p = OrcaCert.bitIndex p 0 36 := by
  rfl
private theorem eqindex37_38 (p : Nat) : index37_38 p = OrcaCert.bitIndex p 0 37 := by
  rfl
private theorem eqindex36_38 (p : Nat) : index36_38 p = OrcaCert.bitIndex p 1 36 := by
  simp only [index36_38, choose_eq, Nat.blt_eq, OrcaCert.bitIndex, eqindex36_37, eqindex37_38]
  rfl
private theorem eqindex38_39 (p : Nat) : index38_39 p = OrcaCert.bitIndex p 0 38 := by
  rfl
private theorem eqindex39_40 (p : Nat) : index39_40 p = OrcaCert.bitIndex p 0 39 := by
  rfl
private theorem eqindex38_40 (p : Nat) : index38_40 p = OrcaCert.bitIndex p 1 38 := by
  simp only [index38_40, choose_eq, Nat.blt_eq, OrcaCert.bitIndex, eqindex38_39, eqindex39_40]
  rfl
private theorem eqindex36_40 (p : Nat) : index36_40 p = OrcaCert.bitIndex p 2 36 := by
  simp only [index36_40, choose_eq, Nat.blt_eq, OrcaCert.bitIndex, eqindex36_38, eqindex38_40]
  rfl
private theorem eqindex32_40 (p : Nat) : index32_40 p = OrcaCert.bitIndex p 3 32 := by
  simp only [index32_40, choose_eq, Nat.blt_eq, OrcaCert.bitIndex, eqindex32_36, eqindex36_40]
  rfl
private theorem eqindex40_41 (p : Nat) : index40_41 p = OrcaCert.bitIndex p 0 40 := by
  rfl
private theorem eqindex41_42 (p : Nat) : index41_42 p = OrcaCert.bitIndex p 0 41 := by
  rfl
private theorem eqindex40_42 (p : Nat) : index40_42 p = OrcaCert.bitIndex p 1 40 := by
  simp only [index40_42, choose_eq, Nat.blt_eq, OrcaCert.bitIndex, eqindex40_41, eqindex41_42]
  rfl
private theorem eqindex42_43 (p : Nat) : index42_43 p = OrcaCert.bitIndex p 0 42 := by
  rfl
private theorem eqindex43_44 (p : Nat) : index43_44 p = OrcaCert.bitIndex p 0 43 := by
  rfl
private theorem eqindex42_44 (p : Nat) : index42_44 p = OrcaCert.bitIndex p 1 42 := by
  simp only [index42_44, choose_eq, Nat.blt_eq, OrcaCert.bitIndex, eqindex42_43, eqindex43_44]
  rfl
private theorem eqindex40_44 (p : Nat) : index40_44 p = OrcaCert.bitIndex p 2 40 := by
  simp only [index40_44, choose_eq, Nat.blt_eq, OrcaCert.bitIndex, eqindex40_42, eqindex42_44]
  rfl
private theorem eqindex44_45 (p : Nat) : index44_45 p = OrcaCert.bitIndex p 0 44 := by
  rfl
private theorem eqindex45_46 (p : Nat) : index45_46 p = OrcaCert.bitIndex p 0 45 := by
  rfl
private theorem eqindex44_46 (p : Nat) : index44_46 p = OrcaCert.bitIndex p 1 44 := by
  simp only [index44_46, choose_eq, Nat.blt_eq, OrcaCert.bitIndex, eqindex44_45, eqindex45_46]
  rfl
private theorem eqindex46_47 (p : Nat) : index46_47 p = OrcaCert.bitIndex p 0 46 := by
  rfl
private theorem eqindex47_48 (p : Nat) : index47_48 p = OrcaCert.bitIndex p 0 47 := by
  rfl
private theorem eqindex46_48 (p : Nat) : index46_48 p = OrcaCert.bitIndex p 1 46 := by
  simp only [index46_48, choose_eq, Nat.blt_eq, OrcaCert.bitIndex, eqindex46_47, eqindex47_48]
  rfl
private theorem eqindex44_48 (p : Nat) : index44_48 p = OrcaCert.bitIndex p 2 44 := by
  simp only [index44_48, choose_eq, Nat.blt_eq, OrcaCert.bitIndex, eqindex44_46, eqindex46_48]
  rfl
private theorem eqindex40_48 (p : Nat) : index40_48 p = OrcaCert.bitIndex p 3 40 := by
  simp only [index40_48, choose_eq, Nat.blt_eq, OrcaCert.bitIndex, eqindex40_44, eqindex44_48]
  rfl
private theorem eqindex32_48 (p : Nat) : index32_48 p = OrcaCert.bitIndex p 4 32 := by
  simp only [index32_48, choose_eq, Nat.blt_eq, OrcaCert.bitIndex, eqindex32_40, eqindex40_48]
  rfl
private theorem eqindex48_49 (p : Nat) : index48_49 p = OrcaCert.bitIndex p 0 48 := by
  rfl
private theorem eqindex49_50 (p : Nat) : index49_50 p = OrcaCert.bitIndex p 0 49 := by
  rfl
private theorem eqindex48_50 (p : Nat) : index48_50 p = OrcaCert.bitIndex p 1 48 := by
  simp only [index48_50, choose_eq, Nat.blt_eq, OrcaCert.bitIndex, eqindex48_49, eqindex49_50]
  rfl
private theorem eqindex50_51 (p : Nat) : index50_51 p = OrcaCert.bitIndex p 0 50 := by
  rfl
private theorem eqindex51_52 (p : Nat) : index51_52 p = OrcaCert.bitIndex p 0 51 := by
  rfl
private theorem eqindex50_52 (p : Nat) : index50_52 p = OrcaCert.bitIndex p 1 50 := by
  simp only [index50_52, choose_eq, Nat.blt_eq, OrcaCert.bitIndex, eqindex50_51, eqindex51_52]
  rfl
private theorem eqindex48_52 (p : Nat) : index48_52 p = OrcaCert.bitIndex p 2 48 := by
  simp only [index48_52, choose_eq, Nat.blt_eq, OrcaCert.bitIndex, eqindex48_50, eqindex50_52]
  rfl
private theorem eqindex52_53 (p : Nat) : index52_53 p = OrcaCert.bitIndex p 0 52 := by
  rfl
private theorem eqindex53_54 (p : Nat) : index53_54 p = OrcaCert.bitIndex p 0 53 := by
  rfl
private theorem eqindex52_54 (p : Nat) : index52_54 p = OrcaCert.bitIndex p 1 52 := by
  simp only [index52_54, choose_eq, Nat.blt_eq, OrcaCert.bitIndex, eqindex52_53, eqindex53_54]
  rfl
private theorem eqindex54_55 (p : Nat) : index54_55 p = OrcaCert.bitIndex p 0 54 := by
  rfl
private theorem eqindex55_56 (p : Nat) : index55_56 p = OrcaCert.bitIndex p 0 55 := by
  rfl
private theorem eqindex54_56 (p : Nat) : index54_56 p = OrcaCert.bitIndex p 1 54 := by
  simp only [index54_56, choose_eq, Nat.blt_eq, OrcaCert.bitIndex, eqindex54_55, eqindex55_56]
  rfl
private theorem eqindex52_56 (p : Nat) : index52_56 p = OrcaCert.bitIndex p 2 52 := by
  simp only [index52_56, choose_eq, Nat.blt_eq, OrcaCert.bitIndex, eqindex52_54, eqindex54_56]
  rfl
private theorem eqindex48_56 (p : Nat) : index48_56 p = OrcaCert.bitIndex p 3 48 := by
  simp only [index48_56, choose_eq, Nat.blt_eq, OrcaCert.bitIndex, eqindex48_52, eqindex52_56]
  rfl
private theorem eqindex56_57 (p : Nat) : index56_57 p = OrcaCert.bitIndex p 0 56 := by
  rfl
private theorem eqindex57_58 (p : Nat) : index57_58 p = OrcaCert.bitIndex p 0 57 := by
  rfl
private theorem eqindex56_58 (p : Nat) : index56_58 p = OrcaCert.bitIndex p 1 56 := by
  simp only [index56_58, choose_eq, Nat.blt_eq, OrcaCert.bitIndex, eqindex56_57, eqindex57_58]
  rfl
private theorem eqindex58_59 (p : Nat) : index58_59 p = OrcaCert.bitIndex p 0 58 := by
  rfl
private theorem eqindex59_60 (p : Nat) : index59_60 p = OrcaCert.bitIndex p 0 59 := by
  rfl
private theorem eqindex58_60 (p : Nat) : index58_60 p = OrcaCert.bitIndex p 1 58 := by
  simp only [index58_60, choose_eq, Nat.blt_eq, OrcaCert.bitIndex, eqindex58_59, eqindex59_60]
  rfl
private theorem eqindex56_60 (p : Nat) : index56_60 p = OrcaCert.bitIndex p 2 56 := by
  simp only [index56_60, choose_eq, Nat.blt_eq, OrcaCert.bitIndex, eqindex56_58, eqindex58_60]
  rfl
private theorem eqindex60_61 (p : Nat) : index60_61 p = OrcaCert.bitIndex p 0 60 := by
  rfl
private theorem eqindex61_62 (p : Nat) : index61_62 p = OrcaCert.bitIndex p 0 61 := by
  rfl
private theorem eqindex60_62 (p : Nat) : index60_62 p = OrcaCert.bitIndex p 1 60 := by
  simp only [index60_62, choose_eq, Nat.blt_eq, OrcaCert.bitIndex, eqindex60_61, eqindex61_62]
  rfl
private theorem eqindex62_63 (p : Nat) : index62_63 p = OrcaCert.bitIndex p 0 62 := by
  rfl
private theorem eqindex63_64 (p : Nat) : index63_64 p = OrcaCert.bitIndex p 0 63 := by
  rfl
private theorem eqindex62_64 (p : Nat) : index62_64 p = OrcaCert.bitIndex p 1 62 := by
  simp only [index62_64, choose_eq, Nat.blt_eq, OrcaCert.bitIndex, eqindex62_63, eqindex63_64]
  rfl
private theorem eqindex60_64 (p : Nat) : index60_64 p = OrcaCert.bitIndex p 2 60 := by
  simp only [index60_64, choose_eq, Nat.blt_eq, OrcaCert.bitIndex, eqindex60_62, eqindex62_64]
  rfl
private theorem eqindex56_64 (p : Nat) : index56_64 p = OrcaCert.bitIndex p 3 56 := by
  simp only [index56_64, choose_eq, Nat.blt_eq, OrcaCert.bitIndex, eqindex56_60, eqindex60_64]
  rfl
private theorem eqindex48_64 (p : Nat) : index48_64 p = OrcaCert.bitIndex p 4 48 := by
  simp only [index48_64, choose_eq, Nat.blt_eq, OrcaCert.bitIndex, eqindex48_56, eqindex56_64]
  rfl
private theorem eqindex32_64 (p : Nat) : index32_64 p = OrcaCert.bitIndex p 5 32 := by
  simp only [index32_64, choose_eq, Nat.blt_eq, OrcaCert.bitIndex, eqindex32_48, eqindex48_64]
  rfl
private theorem eqindex0_64 (p : Nat) : index0_64 p = OrcaCert.bitIndex p 6 0 := by
  simp only [index0_64, choose_eq, Nat.blt_eq, OrcaCert.bitIndex, eqindex0_32, eqindex32_64]
  rfl
private theorem eqindex64_65 (p : Nat) : index64_65 p = OrcaCert.bitIndex p 0 64 := by
  rfl
private theorem eqindex65_66 (p : Nat) : index65_66 p = OrcaCert.bitIndex p 0 65 := by
  rfl
private theorem eqindex64_66 (p : Nat) : index64_66 p = OrcaCert.bitIndex p 1 64 := by
  simp only [index64_66, choose_eq, Nat.blt_eq, OrcaCert.bitIndex, eqindex64_65, eqindex65_66]
  rfl
private theorem eqindex66_67 (p : Nat) : index66_67 p = OrcaCert.bitIndex p 0 66 := by
  rfl
private theorem eqindex67_68 (p : Nat) : index67_68 p = OrcaCert.bitIndex p 0 67 := by
  rfl
private theorem eqindex66_68 (p : Nat) : index66_68 p = OrcaCert.bitIndex p 1 66 := by
  simp only [index66_68, choose_eq, Nat.blt_eq, OrcaCert.bitIndex, eqindex66_67, eqindex67_68]
  rfl
private theorem eqindex64_68 (p : Nat) : index64_68 p = OrcaCert.bitIndex p 2 64 := by
  simp only [index64_68, choose_eq, Nat.blt_eq, OrcaCert.bitIndex, eqindex64_66, eqindex66_68]
  rfl
private theorem eqindex68_69 (p : Nat) : index68_69 p = OrcaCert.bitIndex p 0 68 := by
  rfl
private theorem eqindex69_70 (p : Nat) : index69_70 p = OrcaCert.bitIndex p 0 69 := by
  rfl
private theorem eqindex68_70 (p : Nat) : index68_70 p = OrcaCert.bitIndex p 1 68 := by
  simp only [index68_70, choose_eq, Nat.blt_eq, OrcaCert.bitIndex, eqindex68_69, eqindex69_70]
  rfl
private theorem eqindex70_71 (p : Nat) : index70_71 p = OrcaCert.bitIndex p 0 70 := by
  rfl
private theorem eqindex71_72 (p : Nat) : index71_72 p = OrcaCert.bitIndex p 0 71 := by
  rfl
private theorem eqindex70_72 (p : Nat) : index70_72 p = OrcaCert.bitIndex p 1 70 := by
  simp only [index70_72, choose_eq, Nat.blt_eq, OrcaCert.bitIndex, eqindex70_71, eqindex71_72]
  rfl
private theorem eqindex68_72 (p : Nat) : index68_72 p = OrcaCert.bitIndex p 2 68 := by
  simp only [index68_72, choose_eq, Nat.blt_eq, OrcaCert.bitIndex, eqindex68_70, eqindex70_72]
  rfl
private theorem eqindex64_72 (p : Nat) : index64_72 p = OrcaCert.bitIndex p 3 64 := by
  simp only [index64_72, choose_eq, Nat.blt_eq, OrcaCert.bitIndex, eqindex64_68, eqindex68_72]
  rfl
private theorem eqindex72_73 (p : Nat) : index72_73 p = OrcaCert.bitIndex p 0 72 := by
  rfl
private theorem eqindex73_74 (p : Nat) : index73_74 p = OrcaCert.bitIndex p 0 73 := by
  rfl
private theorem eqindex72_74 (p : Nat) : index72_74 p = OrcaCert.bitIndex p 1 72 := by
  simp only [index72_74, choose_eq, Nat.blt_eq, OrcaCert.bitIndex, eqindex72_73, eqindex73_74]
  rfl
private theorem eqindex74_75 (p : Nat) : index74_75 p = OrcaCert.bitIndex p 0 74 := by
  rfl
private theorem eqindex75_76 (p : Nat) : index75_76 p = OrcaCert.bitIndex p 0 75 := by
  rfl
private theorem eqindex74_76 (p : Nat) : index74_76 p = OrcaCert.bitIndex p 1 74 := by
  simp only [index74_76, choose_eq, Nat.blt_eq, OrcaCert.bitIndex, eqindex74_75, eqindex75_76]
  rfl
private theorem eqindex72_76 (p : Nat) : index72_76 p = OrcaCert.bitIndex p 2 72 := by
  simp only [index72_76, choose_eq, Nat.blt_eq, OrcaCert.bitIndex, eqindex72_74, eqindex74_76]
  rfl
private theorem eqindex76_77 (p : Nat) : index76_77 p = OrcaCert.bitIndex p 0 76 := by
  rfl
private theorem eqindex77_78 (p : Nat) : index77_78 p = OrcaCert.bitIndex p 0 77 := by
  rfl
private theorem eqindex76_78 (p : Nat) : index76_78 p = OrcaCert.bitIndex p 1 76 := by
  simp only [index76_78, choose_eq, Nat.blt_eq, OrcaCert.bitIndex, eqindex76_77, eqindex77_78]
  rfl
private theorem eqindex78_79 (p : Nat) : index78_79 p = OrcaCert.bitIndex p 0 78 := by
  rfl
private theorem eqindex79_80 (p : Nat) : index79_80 p = OrcaCert.bitIndex p 0 79 := by
  rfl
private theorem eqindex78_80 (p : Nat) : index78_80 p = OrcaCert.bitIndex p 1 78 := by
  simp only [index78_80, choose_eq, Nat.blt_eq, OrcaCert.bitIndex, eqindex78_79, eqindex79_80]
  rfl
private theorem eqindex76_80 (p : Nat) : index76_80 p = OrcaCert.bitIndex p 2 76 := by
  simp only [index76_80, choose_eq, Nat.blt_eq, OrcaCert.bitIndex, eqindex76_78, eqindex78_80]
  rfl
private theorem eqindex72_80 (p : Nat) : index72_80 p = OrcaCert.bitIndex p 3 72 := by
  simp only [index72_80, choose_eq, Nat.blt_eq, OrcaCert.bitIndex, eqindex72_76, eqindex76_80]
  rfl
private theorem eqindex64_80 (p : Nat) : index64_80 p = OrcaCert.bitIndex p 4 64 := by
  simp only [index64_80, choose_eq, Nat.blt_eq, OrcaCert.bitIndex, eqindex64_72, eqindex72_80]
  rfl
private theorem eqindex80_81 (p : Nat) : index80_81 p = OrcaCert.bitIndex p 0 80 := by
  rfl
private theorem eqindex81_82 (p : Nat) : index81_82 p = OrcaCert.bitIndex p 0 81 := by
  rfl
private theorem eqindex80_82 (p : Nat) : index80_82 p = OrcaCert.bitIndex p 1 80 := by
  simp only [index80_82, choose_eq, Nat.blt_eq, OrcaCert.bitIndex, eqindex80_81, eqindex81_82]
  rfl
private theorem eqindex82_83 (p : Nat) : index82_83 p = OrcaCert.bitIndex p 0 82 := by
  rfl
private theorem eqindex83_84 (p : Nat) : index83_84 p = OrcaCert.bitIndex p 0 83 := by
  rfl
private theorem eqindex82_84 (p : Nat) : index82_84 p = OrcaCert.bitIndex p 1 82 := by
  simp only [index82_84, choose_eq, Nat.blt_eq, OrcaCert.bitIndex, eqindex82_83, eqindex83_84]
  rfl
private theorem eqindex80_84 (p : Nat) : index80_84 p = OrcaCert.bitIndex p 2 80 := by
  simp only [index80_84, choose_eq, Nat.blt_eq, OrcaCert.bitIndex, eqindex80_82, eqindex82_84]
  rfl
private theorem eqindex84_85 (p : Nat) : index84_85 p = OrcaCert.bitIndex p 0 84 := by
  rfl
private theorem eqindex85_86 (p : Nat) : index85_86 p = OrcaCert.bitIndex p 0 85 := by
  rfl
private theorem eqindex84_86 (p : Nat) : index84_86 p = OrcaCert.bitIndex p 1 84 := by
  simp only [index84_86, choose_eq, Nat.blt_eq, OrcaCert.bitIndex, eqindex84_85, eqindex85_86]
  rfl
private theorem eqindex86_87 (p : Nat) : index86_87 p = OrcaCert.bitIndex p 0 86 := by
  rfl
private theorem eqindex87_88 (p : Nat) : index87_88 p = OrcaCert.bitIndex p 0 87 := by
  rfl
private theorem eqindex86_88 (p : Nat) : index86_88 p = OrcaCert.bitIndex p 1 86 := by
  simp only [index86_88, choose_eq, Nat.blt_eq, OrcaCert.bitIndex, eqindex86_87, eqindex87_88]
  rfl
private theorem eqindex84_88 (p : Nat) : index84_88 p = OrcaCert.bitIndex p 2 84 := by
  simp only [index84_88, choose_eq, Nat.blt_eq, OrcaCert.bitIndex, eqindex84_86, eqindex86_88]
  rfl
private theorem eqindex80_88 (p : Nat) : index80_88 p = OrcaCert.bitIndex p 3 80 := by
  simp only [index80_88, choose_eq, Nat.blt_eq, OrcaCert.bitIndex, eqindex80_84, eqindex84_88]
  rfl
private theorem eqindex88_89 (p : Nat) : index88_89 p = OrcaCert.bitIndex p 0 88 := by
  rfl
private theorem eqindex89_90 (p : Nat) : index89_90 p = OrcaCert.bitIndex p 0 89 := by
  rfl
private theorem eqindex88_90 (p : Nat) : index88_90 p = OrcaCert.bitIndex p 1 88 := by
  simp only [index88_90, choose_eq, Nat.blt_eq, OrcaCert.bitIndex, eqindex88_89, eqindex89_90]
  rfl
private theorem eqindex90_91 (p : Nat) : index90_91 p = OrcaCert.bitIndex p 0 90 := by
  rfl
private theorem eqindex91_92 (p : Nat) : index91_92 p = OrcaCert.bitIndex p 0 91 := by
  rfl
private theorem eqindex90_92 (p : Nat) : index90_92 p = OrcaCert.bitIndex p 1 90 := by
  simp only [index90_92, choose_eq, Nat.blt_eq, OrcaCert.bitIndex, eqindex90_91, eqindex91_92]
  rfl
private theorem eqindex88_92 (p : Nat) : index88_92 p = OrcaCert.bitIndex p 2 88 := by
  simp only [index88_92, choose_eq, Nat.blt_eq, OrcaCert.bitIndex, eqindex88_90, eqindex90_92]
  rfl
private theorem eqindex92_93 (p : Nat) : index92_93 p = OrcaCert.bitIndex p 0 92 := by
  rfl
private theorem eqindex93_94 (p : Nat) : index93_94 p = OrcaCert.bitIndex p 0 93 := by
  rfl
private theorem eqindex92_94 (p : Nat) : index92_94 p = OrcaCert.bitIndex p 1 92 := by
  simp only [index92_94, choose_eq, Nat.blt_eq, OrcaCert.bitIndex, eqindex92_93, eqindex93_94]
  rfl
private theorem eqindex94_95 (p : Nat) : index94_95 p = OrcaCert.bitIndex p 0 94 := by
  rfl
private theorem eqindex95_96 (p : Nat) : index95_96 p = OrcaCert.bitIndex p 0 95 := by
  rfl
private theorem eqindex94_96 (p : Nat) : index94_96 p = OrcaCert.bitIndex p 1 94 := by
  simp only [index94_96, choose_eq, Nat.blt_eq, OrcaCert.bitIndex, eqindex94_95, eqindex95_96]
  rfl
private theorem eqindex92_96 (p : Nat) : index92_96 p = OrcaCert.bitIndex p 2 92 := by
  simp only [index92_96, choose_eq, Nat.blt_eq, OrcaCert.bitIndex, eqindex92_94, eqindex94_96]
  rfl
private theorem eqindex88_96 (p : Nat) : index88_96 p = OrcaCert.bitIndex p 3 88 := by
  simp only [index88_96, choose_eq, Nat.blt_eq, OrcaCert.bitIndex, eqindex88_92, eqindex92_96]
  rfl
private theorem eqindex80_96 (p : Nat) : index80_96 p = OrcaCert.bitIndex p 4 80 := by
  simp only [index80_96, choose_eq, Nat.blt_eq, OrcaCert.bitIndex, eqindex80_88, eqindex88_96]
  rfl
private theorem eqindex64_96 (p : Nat) : index64_96 p = OrcaCert.bitIndex p 5 64 := by
  simp only [index64_96, choose_eq, Nat.blt_eq, OrcaCert.bitIndex, eqindex64_80, eqindex80_96]
  rfl
private theorem eqindex96_97 (p : Nat) : index96_97 p = OrcaCert.bitIndex p 0 96 := by
  rfl
private theorem eqindex97_98 (p : Nat) : index97_98 p = OrcaCert.bitIndex p 0 97 := by
  rfl
private theorem eqindex96_98 (p : Nat) : index96_98 p = OrcaCert.bitIndex p 1 96 := by
  simp only [index96_98, choose_eq, Nat.blt_eq, OrcaCert.bitIndex, eqindex96_97, eqindex97_98]
  rfl
private theorem eqindex98_99 (p : Nat) : index98_99 p = OrcaCert.bitIndex p 0 98 := by
  rfl
private theorem eqindex99_100 (p : Nat) : index99_100 p = OrcaCert.bitIndex p 0 99 := by
  rfl
private theorem eqindex98_100 (p : Nat) : index98_100 p = OrcaCert.bitIndex p 1 98 := by
  simp only [index98_100, choose_eq, Nat.blt_eq, OrcaCert.bitIndex, eqindex98_99, eqindex99_100]
  rfl
private theorem eqindex96_100 (p : Nat) : index96_100 p = OrcaCert.bitIndex p 2 96 := by
  simp only [index96_100, choose_eq, Nat.blt_eq, OrcaCert.bitIndex, eqindex96_98, eqindex98_100]
  rfl
private theorem eqindex100_101 (p : Nat) : index100_101 p = OrcaCert.bitIndex p 0 100 := by
  rfl
private theorem eqindex101_102 (p : Nat) : index101_102 p = OrcaCert.bitIndex p 0 101 := by
  rfl
private theorem eqindex100_102 (p : Nat) : index100_102 p = OrcaCert.bitIndex p 1 100 := by
  simp only [index100_102, choose_eq, Nat.blt_eq, OrcaCert.bitIndex, eqindex100_101, eqindex101_102]
  rfl
private theorem eqindex102_103 (p : Nat) : index102_103 p = OrcaCert.bitIndex p 0 102 := by
  rfl
private theorem eqindex103_104 (p : Nat) : index103_104 p = OrcaCert.bitIndex p 0 103 := by
  rfl
private theorem eqindex102_104 (p : Nat) : index102_104 p = OrcaCert.bitIndex p 1 102 := by
  simp only [index102_104, choose_eq, Nat.blt_eq, OrcaCert.bitIndex, eqindex102_103, eqindex103_104]
  rfl
private theorem eqindex100_104 (p : Nat) : index100_104 p = OrcaCert.bitIndex p 2 100 := by
  simp only [index100_104, choose_eq, Nat.blt_eq, OrcaCert.bitIndex, eqindex100_102, eqindex102_104]
  rfl
private theorem eqindex96_104 (p : Nat) : index96_104 p = OrcaCert.bitIndex p 3 96 := by
  simp only [index96_104, choose_eq, Nat.blt_eq, OrcaCert.bitIndex, eqindex96_100, eqindex100_104]
  rfl
private theorem eqindex104_105 (p : Nat) : index104_105 p = OrcaCert.bitIndex p 0 104 := by
  rfl
private theorem eqindex105_106 (p : Nat) : index105_106 p = OrcaCert.bitIndex p 0 105 := by
  rfl
private theorem eqindex104_106 (p : Nat) : index104_106 p = OrcaCert.bitIndex p 1 104 := by
  simp only [index104_106, choose_eq, Nat.blt_eq, OrcaCert.bitIndex, eqindex104_105, eqindex105_106]
  rfl
private theorem eqindex106_107 (p : Nat) : index106_107 p = OrcaCert.bitIndex p 0 106 := by
  rfl
private theorem eqindex107_108 (p : Nat) : index107_108 p = OrcaCert.bitIndex p 0 107 := by
  rfl
private theorem eqindex106_108 (p : Nat) : index106_108 p = OrcaCert.bitIndex p 1 106 := by
  simp only [index106_108, choose_eq, Nat.blt_eq, OrcaCert.bitIndex, eqindex106_107, eqindex107_108]
  rfl
private theorem eqindex104_108 (p : Nat) : index104_108 p = OrcaCert.bitIndex p 2 104 := by
  simp only [index104_108, choose_eq, Nat.blt_eq, OrcaCert.bitIndex, eqindex104_106, eqindex106_108]
  rfl
private theorem eqindex108_109 (p : Nat) : index108_109 p = OrcaCert.bitIndex p 0 108 := by
  rfl
private theorem eqindex109_110 (p : Nat) : index109_110 p = OrcaCert.bitIndex p 0 109 := by
  rfl
private theorem eqindex108_110 (p : Nat) : index108_110 p = OrcaCert.bitIndex p 1 108 := by
  simp only [index108_110, choose_eq, Nat.blt_eq, OrcaCert.bitIndex, eqindex108_109, eqindex109_110]
  rfl
private theorem eqindex110_111 (p : Nat) : index110_111 p = OrcaCert.bitIndex p 0 110 := by
  rfl
private theorem eqindex111_112 (p : Nat) : index111_112 p = OrcaCert.bitIndex p 0 111 := by
  rfl
private theorem eqindex110_112 (p : Nat) : index110_112 p = OrcaCert.bitIndex p 1 110 := by
  simp only [index110_112, choose_eq, Nat.blt_eq, OrcaCert.bitIndex, eqindex110_111, eqindex111_112]
  rfl
private theorem eqindex108_112 (p : Nat) : index108_112 p = OrcaCert.bitIndex p 2 108 := by
  simp only [index108_112, choose_eq, Nat.blt_eq, OrcaCert.bitIndex, eqindex108_110, eqindex110_112]
  rfl
private theorem eqindex104_112 (p : Nat) : index104_112 p = OrcaCert.bitIndex p 3 104 := by
  simp only [index104_112, choose_eq, Nat.blt_eq, OrcaCert.bitIndex, eqindex104_108, eqindex108_112]
  rfl
private theorem eqindex96_112 (p : Nat) : index96_112 p = OrcaCert.bitIndex p 4 96 := by
  simp only [index96_112, choose_eq, Nat.blt_eq, OrcaCert.bitIndex, eqindex96_104, eqindex104_112]
  rfl
private theorem eqindex112_113 (p : Nat) : index112_113 p = OrcaCert.bitIndex p 0 112 := by
  rfl
private theorem eqindex113_114 (p : Nat) : index113_114 p = OrcaCert.bitIndex p 0 113 := by
  rfl
private theorem eqindex112_114 (p : Nat) : index112_114 p = OrcaCert.bitIndex p 1 112 := by
  simp only [index112_114, choose_eq, Nat.blt_eq, OrcaCert.bitIndex, eqindex112_113, eqindex113_114]
  rfl
private theorem eqindex114_115 (p : Nat) : index114_115 p = OrcaCert.bitIndex p 0 114 := by
  rfl
private theorem eqindex115_116 (p : Nat) : index115_116 p = OrcaCert.bitIndex p 0 115 := by
  rfl
private theorem eqindex114_116 (p : Nat) : index114_116 p = OrcaCert.bitIndex p 1 114 := by
  simp only [index114_116, choose_eq, Nat.blt_eq, OrcaCert.bitIndex, eqindex114_115, eqindex115_116]
  rfl
private theorem eqindex112_116 (p : Nat) : index112_116 p = OrcaCert.bitIndex p 2 112 := by
  simp only [index112_116, choose_eq, Nat.blt_eq, OrcaCert.bitIndex, eqindex112_114, eqindex114_116]
  rfl
private theorem eqindex116_117 (p : Nat) : index116_117 p = OrcaCert.bitIndex p 0 116 := by
  rfl
private theorem eqindex117_118 (p : Nat) : index117_118 p = OrcaCert.bitIndex p 0 117 := by
  rfl
private theorem eqindex116_118 (p : Nat) : index116_118 p = OrcaCert.bitIndex p 1 116 := by
  simp only [index116_118, choose_eq, Nat.blt_eq, OrcaCert.bitIndex, eqindex116_117, eqindex117_118]
  rfl
private theorem eqindex118_119 (p : Nat) : index118_119 p = OrcaCert.bitIndex p 0 118 := by
  rfl
private theorem eqindex119_120 (p : Nat) : index119_120 p = OrcaCert.bitIndex p 0 119 := by
  rfl
private theorem eqindex118_120 (p : Nat) : index118_120 p = OrcaCert.bitIndex p 1 118 := by
  simp only [index118_120, choose_eq, Nat.blt_eq, OrcaCert.bitIndex, eqindex118_119, eqindex119_120]
  rfl
private theorem eqindex116_120 (p : Nat) : index116_120 p = OrcaCert.bitIndex p 2 116 := by
  simp only [index116_120, choose_eq, Nat.blt_eq, OrcaCert.bitIndex, eqindex116_118, eqindex118_120]
  rfl
private theorem eqindex112_120 (p : Nat) : index112_120 p = OrcaCert.bitIndex p 3 112 := by
  simp only [index112_120, choose_eq, Nat.blt_eq, OrcaCert.bitIndex, eqindex112_116, eqindex116_120]
  rfl
private theorem eqindex120_121 (p : Nat) : index120_121 p = OrcaCert.bitIndex p 0 120 := by
  rfl
private theorem eqindex121_122 (p : Nat) : index121_122 p = OrcaCert.bitIndex p 0 121 := by
  rfl
private theorem eqindex120_122 (p : Nat) : index120_122 p = OrcaCert.bitIndex p 1 120 := by
  simp only [index120_122, choose_eq, Nat.blt_eq, OrcaCert.bitIndex, eqindex120_121, eqindex121_122]
  rfl
private theorem eqindex122_123 (p : Nat) : index122_123 p = OrcaCert.bitIndex p 0 122 := by
  rfl
private theorem eqindex123_124 (p : Nat) : index123_124 p = OrcaCert.bitIndex p 0 123 := by
  rfl
private theorem eqindex122_124 (p : Nat) : index122_124 p = OrcaCert.bitIndex p 1 122 := by
  simp only [index122_124, choose_eq, Nat.blt_eq, OrcaCert.bitIndex, eqindex122_123, eqindex123_124]
  rfl
private theorem eqindex120_124 (p : Nat) : index120_124 p = OrcaCert.bitIndex p 2 120 := by
  simp only [index120_124, choose_eq, Nat.blt_eq, OrcaCert.bitIndex, eqindex120_122, eqindex122_124]
  rfl
private theorem eqindex124_125 (p : Nat) : index124_125 p = OrcaCert.bitIndex p 0 124 := by
  rfl
private theorem eqindex125_126 (p : Nat) : index125_126 p = OrcaCert.bitIndex p 0 125 := by
  rfl
private theorem eqindex124_126 (p : Nat) : index124_126 p = OrcaCert.bitIndex p 1 124 := by
  simp only [index124_126, choose_eq, Nat.blt_eq, OrcaCert.bitIndex, eqindex124_125, eqindex125_126]
  rfl
private theorem eqindex126_127 (p : Nat) : index126_127 p = OrcaCert.bitIndex p 0 126 := by
  rfl
private theorem eqindex127_128 (p : Nat) : index127_128 p = OrcaCert.bitIndex p 0 127 := by
  rfl
private theorem eqindex126_128 (p : Nat) : index126_128 p = OrcaCert.bitIndex p 1 126 := by
  simp only [index126_128, choose_eq, Nat.blt_eq, OrcaCert.bitIndex, eqindex126_127, eqindex127_128]
  rfl
private theorem eqindex124_128 (p : Nat) : index124_128 p = OrcaCert.bitIndex p 2 124 := by
  simp only [index124_128, choose_eq, Nat.blt_eq, OrcaCert.bitIndex, eqindex124_126, eqindex126_128]
  rfl
private theorem eqindex120_128 (p : Nat) : index120_128 p = OrcaCert.bitIndex p 3 120 := by
  simp only [index120_128, choose_eq, Nat.blt_eq, OrcaCert.bitIndex, eqindex120_124, eqindex124_128]
  rfl
private theorem eqindex112_128 (p : Nat) : index112_128 p = OrcaCert.bitIndex p 4 112 := by
  simp only [index112_128, choose_eq, Nat.blt_eq, OrcaCert.bitIndex, eqindex112_120, eqindex120_128]
  rfl
private theorem eqindex96_128 (p : Nat) : index96_128 p = OrcaCert.bitIndex p 5 96 := by
  simp only [index96_128, choose_eq, Nat.blt_eq, OrcaCert.bitIndex, eqindex96_112, eqindex112_128]
  rfl
private theorem eqindex64_128 (p : Nat) : index64_128 p = OrcaCert.bitIndex p 6 64 := by
  simp only [index64_128, choose_eq, Nat.blt_eq, OrcaCert.bitIndex, eqindex64_96, eqindex96_128]
  rfl
private theorem eqindex0_128 (p : Nat) : index0_128 p = OrcaCert.bitIndex p 7 0 := by
  simp only [index0_128, choose_eq, Nat.blt_eq, OrcaCert.bitIndex, eqindex0_64, eqindex64_128]
  rfl


noncomputable def digitsAcc (n : Nat) : Nat → Nat → Nat := Nat.rec (fun _ a => a)
  (fun _ tail r a => let y := Nat.mul r r; let b := Nat.div y 170141183460469231731687303715884105728; tail (Nat.div y (Nat.pow 2 (Nat.add 63 b))) (Nat.add (Nat.mul 2 a) b)) n

noncomputable def logAt (p : Nat) : Nat :=
  let m := index0_128 p
  let r := choose (Nat.ble 63 m) (p / 2^(m-63)) (p * 2^(63-m))
  m * 4294967296 + digitsAcc 14 r 0 * 262144

noncomputable def test (i p y : Nat) : Bool :=
  choose (p.blt 340282366920938463463374607431768211456)
    (choose ((i * 18446744073709551616 + 16367293375974553117786112).ble (y * 59543866431248 + 8183655547418973130974521))
      ((y * 59543866431248 + 8183639753884210640715776).blt (i * 18446744073709551616 + 16367293560441993854881628)) false) false

noncomputable def quickCheck (i : Nat) : Bool := let p := priceAt i; test i p (logAt p)

noncomputable def block (n : Nat) : Nat → Bool := Nat.rec (fun _ => true)
  (fun _ ih i => choose (quickCheck i) (ih (i+1)) false) n

end OrcaKernel

namespace OrcaKernel
open OrcaForward

private theorem pos_eq (b : Nat) : pos b = foldRatio positiveCoeffs (2 ^ 96) b (2 ^ 96) := by
  rw [OrcaForward.foldRatio_as_indexed _ _ b 0 _ b (by simp)]
  unfold OrcaForward.indexedRatio positiveCoeffs pos
  simp only [indexed_succ, List.zipIdx_nil, List.foldl_nil]
  rfl

private theorem neg_eq (b : Nat) : neg b = foldRatio negativeCoeffs (2 ^ 64) b (2 ^ 64) := by
  rw [OrcaForward.foldRatio_as_indexed _ _ b 0 _ b (by simp)]
  unfold OrcaForward.indexedRatio negativeCoeffs neg
  simp only [indexed_succ, List.zipIdx_nil, List.foldl_nil]
  rfl

private theorem priceAt_eq (i : Nat) : priceAt i = price ((i : Int) - 443636) := by
  unfold priceAt price
  simp only [choose_eq, Nat.ble_eq]
  by_cases h : 443636 ≤ i
  · have hi : 0 ≤ (i : Int) - 443636 := by omega
    rw [ite_eq_left h, ite_eq_left hi, pos_eq, show ((i : Int) - 443636).toNat = i - 443636 by omega]
    rfl
  · have hi : ¬ 0 ≤ (i : Int) - 443636 := by omega
    rw [ite_eq_right h, ite_eq_right hi, neg_eq, show ((i : Int) - 443636).natAbs = 443636 - i by omega]

private theorem digitsAcc_eq (n r a : Nat) : digitsAcc n r a = a * 2 ^ n + OrcaSquaring.digits n r := by
  induction n generalizing r a with
  | zero => simp [digitsAcc, OrcaSquaring.digits]
  | succ n ih =>
    change digitsAcc n (OrcaSquaring.renormalize r) (2*a + OrcaSquaring.nextBit r) = _
    rw [ih, OrcaSquaring.digits, Nat.pow_succ]
    ring

private theorem logAt_eq (p : Nat) (h : p < 2^128) : (logAt p : Int) = OrcaLogModel.approx p + 274877906944 := by
  unfold logAt
  rw [eqindex0_128]
  have hq := OrcaCert.quickLog_eq p h
  unfold OrcaCert.quickLog at hq
  rw [← hq]
  dsimp only
  simp only [choose_eq, Nat.ble_eq, digitsAcc_eq]
  simp only [Nat.zero_mul, Nat.zero_add, OrcaNormalize.mantissa, Nat.cast_add, Nat.cast_mul]
  omega

theorem check_means_bounds (i : Nat) (h : quickCheck i = true) :
    let t := (i : Int) - 443636
    t ≤ high (price t) ∧ low (price t) < t := by
  unfold quickCheck test at h
  simp only [choose_eq, Nat.blt_eq, Nat.ble_eq] at h
  split at h
  next hp =>
    split at h
    next c1 =>
      have c2 := Nat.blt_eq.mp h
      have hh := logAt_eq (priceAt i) hp
      unfold high low OrcaCorrection.tickHigh OrcaCorrection.tickLow
      dsimp only
      rw [← priceAt_eq]
      omega
    next => contradiction
  next => contradiction

end OrcaKernel

namespace OrcaKernel
open OrcaForward

private theorem block_succ (n start : Nat) :
  block (n+1) start = choose (quickCheck start) (block n (start+1)) false := rfl

theorem get (n start : Nat) (h : block n start = true) (i : Nat) (hi : i < n) : quickCheck (start + i) = true := by
  induction n generalizing start i with
  | zero => omega
  | succ n ih =>
    rw [block_succ, choose_eq] at h
    split at h
    · rename_i he
      cases i with
      | zero => simpa using he
      | succ i => simpa [Nat.add_assoc, Nat.add_comm 1 i] using ih (start + 1) h i (by omega)
    · contradiction

theorem combine (a b start : Nat) (ha : block a start = true) (hb : block b (start + a) = true) :
    block (a + b) start = true := by
  induction a generalizing start with
  | zero => simpa using hb
  | succ a ih =>
    rw [block_succ, choose_eq] at ha
    rw [show a + 1 + b = a + b + 1 by omega, block_succ, choose_eq]
    split at ha
    · rename_i hc
      simpa only [hc, ite_true] using ih (start + 1) ha (by simpa [Nat.add_assoc, Nat.add_comm 1 a] using hb)
    · contradiction

theorem upper_and_previous (hall : block 887273 0 = true) (t : Int) (ht : -443636 < t) (hu : t ≤ 443636) :
    t ≤ high (price t) ∧ low (price t - 1) < t := by
  let i := (t + 443636).toNat
  have hi : (i : Int) - 443636 = t := by dsimp [i]; omega
  have hb : i < 887273 := by dsimp [i]; omega
  have h : quickCheck i = true := by simpa only [Nat.zero_add] using get 887273 0 hall i hb
  have hc := check_means_bounds i h
  dsimp only at hc
  rw [hi] at hc
  have hp := B031.sqrtPrice_strictMono (-443636) t (by decide) ht hu
  rw [← price_eq, ← price_eq, endpoints.1] at hp
  have hm : low (price t - 1) ≤ low (price t) :=
    (OrcaLogModel.candidate_properties (show 0 < price t - 1 by omega) (Nat.sub_le _ _)).1
  exact ⟨hc.1, hm.trans_lt hc.2⟩

end OrcaKernel

namespace OrcaKernel

section
set_option maxRecDepth 100000
set_option maxHeartbeats 16000000

/-- Join two adjacent certificates without re-running their arithmetic. -/
private theorem extend (n k : Nat) (h : block n 0 = true) (hk : block k n = true) : block (n+k) 0 = true :=
  combine n k 0 h (by simpa using hk)

private theorem through7200 : block 7200 0 = true := by
  iterate 23 refine extend _ 300 ?_ (by decide +kernel)
  decide +kernel

private theorem through14400 : block 14400 0 = true := by
  iterate 24 refine extend _ 300 ?_ (by decide +kernel)
  exact through7200

private theorem through21600 : block 21600 0 = true := by
  iterate 24 refine extend _ 300 ?_ (by decide +kernel)
  exact through14400

private theorem through28800 : block 28800 0 = true := by
  iterate 24 refine extend _ 300 ?_ (by decide +kernel)
  exact through21600

private theorem through36000 : block 36000 0 = true := by
  iterate 24 refine extend _ 300 ?_ (by decide +kernel)
  exact through28800

private theorem through43200 : block 43200 0 = true := by
  iterate 24 refine extend _ 300 ?_ (by decide +kernel)
  exact through36000

private theorem through50400 : block 50400 0 = true := by
  iterate 24 refine extend _ 300 ?_ (by decide +kernel)
  exact through43200

private theorem through57600 : block 57600 0 = true := by
  iterate 24 refine extend _ 300 ?_ (by decide +kernel)
  exact through50400

private theorem through64800 : block 64800 0 = true := by
  iterate 24 refine extend _ 300 ?_ (by decide +kernel)
  exact through57600

private theorem through72000 : block 72000 0 = true := by
  iterate 24 refine extend _ 300 ?_ (by decide +kernel)
  exact through64800

private theorem through79200 : block 79200 0 = true := by
  iterate 24 refine extend _ 300 ?_ (by decide +kernel)
  exact through72000

private theorem through86400 : block 86400 0 = true := by
  iterate 24 refine extend _ 300 ?_ (by decide +kernel)
  exact through79200

private theorem through93600 : block 93600 0 = true := by
  iterate 24 refine extend _ 300 ?_ (by decide +kernel)
  exact through86400

private theorem through100800 : block 100800 0 = true := by
  iterate 24 refine extend _ 300 ?_ (by decide +kernel)
  exact through93600

private theorem through108000 : block 108000 0 = true := by
  iterate 24 refine extend _ 300 ?_ (by decide +kernel)
  exact through100800

private theorem through115200 : block 115200 0 = true := by
  iterate 24 refine extend _ 300 ?_ (by decide +kernel)
  exact through108000

private theorem through122400 : block 122400 0 = true := by
  iterate 24 refine extend _ 300 ?_ (by decide +kernel)
  exact through115200

private theorem through129600 : block 129600 0 = true := by
  iterate 24 refine extend _ 300 ?_ (by decide +kernel)
  exact through122400

private theorem through136800 : block 136800 0 = true := by
  iterate 24 refine extend _ 300 ?_ (by decide +kernel)
  exact through129600

private theorem through144000 : block 144000 0 = true := by
  iterate 24 refine extend _ 300 ?_ (by decide +kernel)
  exact through136800

private theorem through151200 : block 151200 0 = true := by
  iterate 24 refine extend _ 300 ?_ (by decide +kernel)
  exact through144000

private theorem through158400 : block 158400 0 = true := by
  iterate 24 refine extend _ 300 ?_ (by decide +kernel)
  exact through151200

private theorem through165600 : block 165600 0 = true := by
  iterate 24 refine extend _ 300 ?_ (by decide +kernel)
  exact through158400

private theorem through172800 : block 172800 0 = true := by
  iterate 24 refine extend _ 300 ?_ (by decide +kernel)
  exact through165600

private theorem through180000 : block 180000 0 = true := by
  iterate 24 refine extend _ 300 ?_ (by decide +kernel)
  exact through172800

private theorem through187200 : block 187200 0 = true := by
  iterate 24 refine extend _ 300 ?_ (by decide +kernel)
  exact through180000

private theorem through194400 : block 194400 0 = true := by
  iterate 24 refine extend _ 300 ?_ (by decide +kernel)
  exact through187200

private theorem through201600 : block 201600 0 = true := by
  iterate 24 refine extend _ 300 ?_ (by decide +kernel)
  exact through194400

private theorem through208800 : block 208800 0 = true := by
  iterate 24 refine extend _ 300 ?_ (by decide +kernel)
  exact through201600

private theorem through216000 : block 216000 0 = true := by
  iterate 24 refine extend _ 300 ?_ (by decide +kernel)
  exact through208800

private theorem through223200 : block 223200 0 = true := by
  iterate 24 refine extend _ 300 ?_ (by decide +kernel)
  exact through216000

private theorem through230400 : block 230400 0 = true := by
  iterate 24 refine extend _ 300 ?_ (by decide +kernel)
  exact through223200

private theorem through237600 : block 237600 0 = true := by
  iterate 24 refine extend _ 300 ?_ (by decide +kernel)
  exact through230400

private theorem through244800 : block 244800 0 = true := by
  iterate 24 refine extend _ 300 ?_ (by decide +kernel)
  exact through237600

private theorem through252000 : block 252000 0 = true := by
  iterate 24 refine extend _ 300 ?_ (by decide +kernel)
  exact through244800

private theorem through259200 : block 259200 0 = true := by
  iterate 24 refine extend _ 300 ?_ (by decide +kernel)
  exact through252000

private theorem through266400 : block 266400 0 = true := by
  iterate 24 refine extend _ 300 ?_ (by decide +kernel)
  exact through259200

private theorem through273600 : block 273600 0 = true := by
  iterate 24 refine extend _ 300 ?_ (by decide +kernel)
  exact through266400

private theorem through280800 : block 280800 0 = true := by
  iterate 24 refine extend _ 300 ?_ (by decide +kernel)
  exact through273600

private theorem through288000 : block 288000 0 = true := by
  iterate 24 refine extend _ 300 ?_ (by decide +kernel)
  exact through280800

private theorem through295200 : block 295200 0 = true := by
  iterate 24 refine extend _ 300 ?_ (by decide +kernel)
  exact through288000

private theorem through302400 : block 302400 0 = true := by
  iterate 24 refine extend _ 300 ?_ (by decide +kernel)
  exact through295200

private theorem through309600 : block 309600 0 = true := by
  iterate 24 refine extend _ 300 ?_ (by decide +kernel)
  exact through302400

private theorem through316800 : block 316800 0 = true := by
  iterate 24 refine extend _ 300 ?_ (by decide +kernel)
  exact through309600

private theorem through324000 : block 324000 0 = true := by
  iterate 24 refine extend _ 300 ?_ (by decide +kernel)
  exact through316800

private theorem through331200 : block 331200 0 = true := by
  iterate 24 refine extend _ 300 ?_ (by decide +kernel)
  exact through324000

private theorem through338400 : block 338400 0 = true := by
  iterate 24 refine extend _ 300 ?_ (by decide +kernel)
  exact through331200

private theorem through345600 : block 345600 0 = true := by
  iterate 24 refine extend _ 300 ?_ (by decide +kernel)
  exact through338400

private theorem through352800 : block 352800 0 = true := by
  iterate 24 refine extend _ 300 ?_ (by decide +kernel)
  exact through345600

private theorem through360000 : block 360000 0 = true := by
  iterate 24 refine extend _ 300 ?_ (by decide +kernel)
  exact through352800

private theorem through367200 : block 367200 0 = true := by
  iterate 24 refine extend _ 300 ?_ (by decide +kernel)
  exact through360000

private theorem through374400 : block 374400 0 = true := by
  iterate 24 refine extend _ 300 ?_ (by decide +kernel)
  exact through367200

private theorem through381600 : block 381600 0 = true := by
  iterate 24 refine extend _ 300 ?_ (by decide +kernel)
  exact through374400

private theorem through388800 : block 388800 0 = true := by
  iterate 24 refine extend _ 300 ?_ (by decide +kernel)
  exact through381600

private theorem through396000 : block 396000 0 = true := by
  iterate 24 refine extend _ 300 ?_ (by decide +kernel)
  exact through388800

private theorem through403200 : block 403200 0 = true := by
  iterate 24 refine extend _ 300 ?_ (by decide +kernel)
  exact through396000

private theorem through410400 : block 410400 0 = true := by
  iterate 24 refine extend _ 300 ?_ (by decide +kernel)
  exact through403200

private theorem through417600 : block 417600 0 = true := by
  iterate 24 refine extend _ 300 ?_ (by decide +kernel)
  exact through410400

private theorem through424800 : block 424800 0 = true := by
  iterate 24 refine extend _ 300 ?_ (by decide +kernel)
  exact through417600

private theorem through432000 : block 432000 0 = true := by
  iterate 24 refine extend _ 300 ?_ (by decide +kernel)
  exact through424800

private theorem through439200 : block 439200 0 = true := by
  iterate 24 refine extend _ 300 ?_ (by decide +kernel)
  exact through432000

private theorem through446400 : block 446400 0 = true := by
  iterate 24 refine extend _ 300 ?_ (by decide +kernel)
  exact through439200

private theorem through453600 : block 453600 0 = true := by
  iterate 24 refine extend _ 300 ?_ (by decide +kernel)
  exact through446400

private theorem through460800 : block 460800 0 = true := by
  iterate 24 refine extend _ 300 ?_ (by decide +kernel)
  exact through453600

private theorem through468000 : block 468000 0 = true := by
  iterate 24 refine extend _ 300 ?_ (by decide +kernel)
  exact through460800

private theorem through475200 : block 475200 0 = true := by
  iterate 24 refine extend _ 300 ?_ (by decide +kernel)
  exact through468000

private theorem through482400 : block 482400 0 = true := by
  iterate 24 refine extend _ 300 ?_ (by decide +kernel)
  exact through475200

private theorem through489600 : block 489600 0 = true := by
  iterate 24 refine extend _ 300 ?_ (by decide +kernel)
  exact through482400

private theorem through496800 : block 496800 0 = true := by
  iterate 24 refine extend _ 300 ?_ (by decide +kernel)
  exact through489600

private theorem through504000 : block 504000 0 = true := by
  iterate 24 refine extend _ 300 ?_ (by decide +kernel)
  exact through496800

private theorem through511200 : block 511200 0 = true := by
  iterate 24 refine extend _ 300 ?_ (by decide +kernel)
  exact through504000

private theorem through518400 : block 518400 0 = true := by
  iterate 24 refine extend _ 300 ?_ (by decide +kernel)
  exact through511200

private theorem through525600 : block 525600 0 = true := by
  iterate 24 refine extend _ 300 ?_ (by decide +kernel)
  exact through518400

private theorem through532800 : block 532800 0 = true := by
  iterate 24 refine extend _ 300 ?_ (by decide +kernel)
  exact through525600

private theorem through540000 : block 540000 0 = true := by
  iterate 24 refine extend _ 300 ?_ (by decide +kernel)
  exact through532800

private theorem through547200 : block 547200 0 = true := by
  iterate 24 refine extend _ 300 ?_ (by decide +kernel)
  exact through540000

private theorem through554400 : block 554400 0 = true := by
  iterate 24 refine extend _ 300 ?_ (by decide +kernel)
  exact through547200

private theorem through561600 : block 561600 0 = true := by
  iterate 24 refine extend _ 300 ?_ (by decide +kernel)
  exact through554400

private theorem through568800 : block 568800 0 = true := by
  iterate 24 refine extend _ 300 ?_ (by decide +kernel)
  exact through561600

private theorem through576000 : block 576000 0 = true := by
  iterate 24 refine extend _ 300 ?_ (by decide +kernel)
  exact through568800

private theorem through583200 : block 583200 0 = true := by
  iterate 24 refine extend _ 300 ?_ (by decide +kernel)
  exact through576000

private theorem through590400 : block 590400 0 = true := by
  iterate 24 refine extend _ 300 ?_ (by decide +kernel)
  exact through583200

private theorem through597600 : block 597600 0 = true := by
  iterate 24 refine extend _ 300 ?_ (by decide +kernel)
  exact through590400

private theorem through604800 : block 604800 0 = true := by
  iterate 24 refine extend _ 300 ?_ (by decide +kernel)
  exact through597600

private theorem through612000 : block 612000 0 = true := by
  iterate 24 refine extend _ 300 ?_ (by decide +kernel)
  exact through604800

private theorem through619200 : block 619200 0 = true := by
  iterate 24 refine extend _ 300 ?_ (by decide +kernel)
  exact through612000

private theorem through626400 : block 626400 0 = true := by
  iterate 24 refine extend _ 300 ?_ (by decide +kernel)
  exact through619200

private theorem through633600 : block 633600 0 = true := by
  iterate 24 refine extend _ 300 ?_ (by decide +kernel)
  exact through626400

private theorem through640800 : block 640800 0 = true := by
  iterate 24 refine extend _ 300 ?_ (by decide +kernel)
  exact through633600

private theorem through648000 : block 648000 0 = true := by
  iterate 24 refine extend _ 300 ?_ (by decide +kernel)
  exact through640800

private theorem through655200 : block 655200 0 = true := by
  iterate 24 refine extend _ 300 ?_ (by decide +kernel)
  exact through648000

private theorem through662400 : block 662400 0 = true := by
  iterate 24 refine extend _ 300 ?_ (by decide +kernel)
  exact through655200

private theorem through669600 : block 669600 0 = true := by
  iterate 24 refine extend _ 300 ?_ (by decide +kernel)
  exact through662400

private theorem through676800 : block 676800 0 = true := by
  iterate 24 refine extend _ 300 ?_ (by decide +kernel)
  exact through669600

private theorem through684000 : block 684000 0 = true := by
  iterate 24 refine extend _ 300 ?_ (by decide +kernel)
  exact through676800

private theorem through691200 : block 691200 0 = true := by
  iterate 24 refine extend _ 300 ?_ (by decide +kernel)
  exact through684000

private theorem through698400 : block 698400 0 = true := by
  iterate 24 refine extend _ 300 ?_ (by decide +kernel)
  exact through691200

private theorem through705600 : block 705600 0 = true := by
  iterate 24 refine extend _ 300 ?_ (by decide +kernel)
  exact through698400

private theorem through712800 : block 712800 0 = true := by
  iterate 24 refine extend _ 300 ?_ (by decide +kernel)
  exact through705600

private theorem through720000 : block 720000 0 = true := by
  iterate 24 refine extend _ 300 ?_ (by decide +kernel)
  exact through712800

private theorem through727200 : block 727200 0 = true := by
  iterate 24 refine extend _ 300 ?_ (by decide +kernel)
  exact through720000

private theorem through734400 : block 734400 0 = true := by
  iterate 24 refine extend _ 300 ?_ (by decide +kernel)
  exact through727200

private theorem through741600 : block 741600 0 = true := by
  iterate 24 refine extend _ 300 ?_ (by decide +kernel)
  exact through734400

private theorem through748800 : block 748800 0 = true := by
  iterate 24 refine extend _ 300 ?_ (by decide +kernel)
  exact through741600

private theorem through756000 : block 756000 0 = true := by
  iterate 24 refine extend _ 300 ?_ (by decide +kernel)
  exact through748800

private theorem through763200 : block 763200 0 = true := by
  iterate 24 refine extend _ 300 ?_ (by decide +kernel)
  exact through756000

private theorem through770400 : block 770400 0 = true := by
  iterate 24 refine extend _ 300 ?_ (by decide +kernel)
  exact through763200

private theorem through777600 : block 777600 0 = true := by
  iterate 24 refine extend _ 300 ?_ (by decide +kernel)
  exact through770400

private theorem through784800 : block 784800 0 = true := by
  iterate 24 refine extend _ 300 ?_ (by decide +kernel)
  exact through777600

private theorem through792000 : block 792000 0 = true := by
  iterate 24 refine extend _ 300 ?_ (by decide +kernel)
  exact through784800

private theorem through799200 : block 799200 0 = true := by
  iterate 24 refine extend _ 300 ?_ (by decide +kernel)
  exact through792000

private theorem through806400 : block 806400 0 = true := by
  iterate 24 refine extend _ 300 ?_ (by decide +kernel)
  exact through799200

private theorem through813600 : block 813600 0 = true := by
  iterate 24 refine extend _ 300 ?_ (by decide +kernel)
  exact through806400

private theorem through820800 : block 820800 0 = true := by
  iterate 24 refine extend _ 300 ?_ (by decide +kernel)
  exact through813600

private theorem through828000 : block 828000 0 = true := by
  iterate 24 refine extend _ 300 ?_ (by decide +kernel)
  exact through820800

private theorem through835200 : block 835200 0 = true := by
  iterate 24 refine extend _ 300 ?_ (by decide +kernel)
  exact through828000

private theorem through842400 : block 842400 0 = true := by
  iterate 24 refine extend _ 300 ?_ (by decide +kernel)
  exact through835200

private theorem through849600 : block 849600 0 = true := by
  iterate 24 refine extend _ 300 ?_ (by decide +kernel)
  exact through842400

private theorem through856800 : block 856800 0 = true := by
  iterate 24 refine extend _ 300 ?_ (by decide +kernel)
  exact through849600

private theorem through864000 : block 864000 0 = true := by
  iterate 24 refine extend _ 300 ?_ (by decide +kernel)
  exact through856800

private theorem through871200 : block 871200 0 = true := by
  iterate 24 refine extend _ 300 ?_ (by decide +kernel)
  exact through864000

private theorem through878400 : block 878400 0 = true := by
  iterate 24 refine extend _ 300 ?_ (by decide +kernel)
  exact through871200

private theorem through885600 : block 885600 0 = true := by
  iterate 24 refine extend _ 300 ?_ (by decide +kernel)
  exact through878400

private theorem through887273 : block 887273 0 = true := by
  refine extend 887100 173 ?_ (by decide +kernel)
  iterate 5 refine extend _ 300 ?_ (by decide +kernel)
  exact through885600

end

theorem all_checks : block 887273 0 = true := through887273

end OrcaKernel

open Aeneas Aeneas.Std
open orca_whirlpool_math

namespace OrcaFinish
open OrcaForward

private theorem price_mono (x y : Int) (hx : -443636 ≤ x) (hxy : x < y) (hy : y ≤ 443636) :
    price x < price y := by
  rw [price_eq, price_eq]
  exact B031.sqrtPrice_strictMono x y hx hxy hy

private theorem candidates (p : Nat) (hmin : 4295048016 ≤ p) (hmax : p ≤ 79226673515401279992447579055) :
    -443637 ≤ low p ∧ low p ≤ 443636 ∧ -443636 ≤ high p ∧ high p ≤ 443636 := by
  obtain ⟨hl0, hh0, _, _⟩ := OrcaLogModel.candidate_properties (p := 4295048016) (q := p) (by decide) hmin
  obtain ⟨hl1, hh1, _, _⟩ := OrcaLogModel.candidate_properties (p := p) (q := 79226673515401279992447579055) (by omega) hmax
  change low 4295048016 ≤ low p at hl0
  change high 4295048016 ≤ high p at hh0
  change low p ≤ low 79226673515401279992447579055 at hl1
  change high p ≤ high 79226673515401279992447579055 at hh1
  rw [low_min] at hl0
  rw [high_min] at hh0
  rw [low_max] at hl1
  rw [high_max] at hh1
  omega

private theorem maximum (hall : OrcaKernel.block 887273 0 = true) (p : Nat)
    (hmin : 4295048016 ≤ p) (hmax : p ≤ 79226673515401279992447579055) :
    let t := if price (high p) ≤ p then high p else low p;
    -443636 ≤ t ∧ t ≤ 443636 ∧ price t ≤ p ∧ ∀ u, t < u → u ≤ 443636 → p < price u := by
  obtain ⟨_, _, _, hhmax⟩ := candidates p hmin hmax
  let low' := fun n : Nat => low (max n 1)
  let high' := fun n : Nat => high (max n 1)
  have hlMono : Monotone low' := fun a b h =>
    (OrcaLogModel.candidate_properties (show 0 < max a 1 by omega) (show max a 1 ≤ max b 1 by omega)).1
  have hhMono : Monotone high' := fun a b h =>
    (OrcaLogModel.candidate_properties (show 0 < max a 1 by omega) (show max a 1 ≤ max b 1 by omega)).2.1
  have hpmin : price (-443636) ≤ p := by rwa [endpoints.1]
  have hadj : high p ≤ low p + 1 := (OrcaLogModel.candidate_properties (show 0 < p by omega) (le_refl p)).2.2.2
  have hpx : max p 1 = p := max_eq_left (by omega)
  change -443636 ≤ (if price (high p) ≤ p then high p else low p) ∧ _
  suffices h : (let t := if price (high' p) ≤ p then high' p else low' p;
    -443636 ≤ t ∧ t ≤ 443636 ∧ price t ≤ p ∧ ∀ u, t < u → u ≤ 443636 → p < price u) by
    simpa only [low', high', hpx] using h
  refine OrcaCorrection.select_of_endpoint_checks price low' high' (-443636) 443636 p
    (by decide) hpmin price_mono hlMono hhMono ?_ ?_ ?_ ?_
  · intro t h1 h2
    have hp1 : 1 ≤ price (t + 1) - 1 := by
      have hp2 := price_mono (-443636) (t + 1) (by omega) (by omega) (by omega)
      rw [endpoints.1] at hp2
      omega
    simpa only [low', max_eq_left hp1] using
      (show low (price (t + 1) - 1) ≤ t by
        have h := (OrcaKernel.upper_and_previous hall (t + 1) (by omega) (by omega)).2
        omega)
  · intro t h1 h2
    rcases eq_or_lt_of_le h1 with rfl | ht
    · simp [high', endpoints.1, high_min]
    · have hp1 : 1 ≤ price t := by
        have hp2 := price_mono (-443636) t (by omega) ht h2
        rw [endpoints.1] at hp2
        omega
      simpa only [high', max_eq_left hp1] using (OrcaKernel.upper_and_previous hall t ht h2).1
  · simpa only [high', hpx] using hhmax
  · simpa only [high', low', hpx] using hadj

/-- Converts the result postcondition into the equality used in the bounty statement. -/
private theorem output {α} {m : Result α} {P : α → Prop} (h : m ⦃ z => P z ⦄) :
    ∃ z, m = Result.ok z ∧ P z := B031Proof.spec_ex h

theorem result (hall : OrcaKernel.block 887273 0 = true)
    (p : U128) (hlo : 4295048016 ≤ p.val) (hhi : p.val ≤ 79226673515401279992447579055) :
    ∃ t : I32,
      math.tick_math.tick_index_from_sqrt_price p = Result.ok t ∧
      -443636 ≤ t.val ∧ t.val ≤ 443636 ∧
      (∃ q : U128, math.tick_math.sqrt_price_from_tick_index t = Result.ok q ∧ q.val ≤ p.val) ∧
      ∀ (t' : I32) (q' : U128), t.val < t'.val → t'.val ≤ 443636 →
        math.tick_math.sqrt_price_from_tick_index t' = Result.ok q' → p.val < q'.val := by
  obtain ⟨hl0, hl1, hh0, hh1⟩ := candidates p.val hlo hhi
  obtain ⟨t, ht, hv⟩ := output (OrcaInverse.inverse_spec p (by omega) ⟨hl0, hl1⟩ ⟨hh0, hh1⟩ forward_spec)
  obtain ⟨h1, h2, h3, h4⟩ := maximum hall p.val hlo hhi
  rw [← hv] at h1 h2 h3 h4
  obtain ⟨q, hq, hqv⟩ := output (forward_spec t h1 h2)
  refine ⟨t, ht, h1, h2, ⟨q, hq, hqv.le.trans h3⟩, ?_⟩
  intro t' q' htt htmax hq'
  obtain ⟨r, hr, hrv⟩ := output (forward_spec t' (by omega) htmax)
  rw [hq'] at hr
  have e : q' = r := by simpa using hr
  rw [e, hrv]
  exact h4 t'.val htt htmax

end OrcaFinish

theorem orca_whirlpool_math.math.tick_math.tick_index_from_sqrt_price_spec
    (p : Aeneas.Std.U128) (hlo : 4295048016 ≤ p.val) (hhi : p.val ≤ 79226673515401279992447579055) :
    ∃ t : Aeneas.Std.I32,
      orca_whirlpool_math.math.tick_math.tick_index_from_sqrt_price p = Aeneas.Std.Result.ok t ∧
      -443636 ≤ t.val ∧ t.val ≤ 443636 ∧
      (∃ q : Aeneas.Std.U128,
        orca_whirlpool_math.math.tick_math.sqrt_price_from_tick_index t = Aeneas.Std.Result.ok q ∧
        q.val ≤ p.val) ∧
      ∀ (t' : Aeneas.Std.I32) (q' : Aeneas.Std.U128), t.val < t'.val → t'.val ≤ 443636 →
        orca_whirlpool_math.math.tick_math.sqrt_price_from_tick_index t' = Aeneas.Std.Result.ok q' →
        p.val < q'.val := by
  exact OrcaFinish.result OrcaKernel.all_checks p hlo hhi
