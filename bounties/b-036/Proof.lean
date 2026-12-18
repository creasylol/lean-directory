import AmmMath.TickMath

namespace B036

open AmmMath.TickMath

/-- The 19 factors in order, starting with the bit-0 factor. -/
def factorsList : List Nat := BIT0_FACTOR :: FACTORS.map Prod.snd

/-- Apply factors in order, testing successive bits of the tick. -/
def applyFactors : List Nat → Nat → Nat → Nat
  | [], _, r => r
  | c :: cs, a, r =>
      applyFactors cs (a / 2) (if a % 2 = 1 then mulShift r c else r)

/-- The same process, but testing bits of a fixed number from an offset. -/
def applyFactorsFrom (k : Nat) : List Nat → Nat → Nat → Nat
  | [], _, r => r
  | c :: cs, a, r =>
      applyFactorsFrom (k + 1) cs a (if a.testBit k then mulShift r c else r)

/-- Apply every factor, regardless of the tick. -/
def applyAllFactors : List Nat → Nat → Nat
  | [], r => r
  | c :: cs, r => applyAllFactors cs (mulShift r c)

/-- Properties of the factor list used below: every factor is at most `Q64`;
every factor that has a successor is large, and its successor is at most
`c * c / Q64 + 2619` (the successor of `c` approximates `c ^ 2 / Q64`,
since it corresponds to twice as many ticks). -/
def good : List Nat → Bool
  | [] => true
  | c :: cs =>
      decide (c ≤ Q64) &&
        (match cs with
         | [] => true
         | c' :: _ =>
             decide (10000000000000000 ≤ c) &&
               decide (c' * Q64 ≤ c * c + 2619 * Q64)) &&
        good cs

theorem good_factorsList : good factorsList = true := by decide

theorem good_cons_le {c : Nat} {cs : List Nat} (h : good (c :: cs) = true) :
    c ≤ Q64 := by
  simp only [good, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1.1

theorem good_cons_tail {c : Nat} {cs : List Nat} (h : good (c :: cs) = true) :
    good cs = true := by
  simp only [good, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.2

theorem good_cons_next {c c' : Nat} {cs : List Nat}
    (h : good (c :: c' :: cs) = true) :
    10000000000000000 ≤ c ∧ c' * Q64 ≤ c * c + 2619 * Q64 := by
  simp only [good, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1.2

theorem good_all_le {cs : List Nat} (h : good cs = true) :
    ∀ c ∈ cs, c ≤ Q64 := by
  induction cs with
  | nil => intro c hc; simp at hc
  | cons c cs ih =>
      intro x hx
      simp only [List.mem_cons] at hx
      rcases hx with rfl | hx
      · exact good_cons_le h
      · exact ih (good_cons_tail h) x hx

theorem mulShift_mono {r r' c : Nat} (h : r ≤ r') :
    mulShift r c ≤ mulShift r' c :=
  Nat.div_le_div_right (Nat.mul_le_mul_right c h)

theorem mulShift_le_self {r c : Nat} (hc : c ≤ Q64) : mulShift r c ≤ r :=
  Nat.div_le_of_le_mul (by
    rw [Nat.mul_comm Q64 r]
    exact Nat.mul_le_mul_left r hc)

theorem testBit_eq (k a : Nat) :
    a.testBit k = decide ((a / 2 ^ k) % 2 = 1) := by
  induction k generalizing a with
  | zero => simp [Nat.testBit_zero]
  | succ k ih =>
      rw [Nat.testBit_succ, ih (a / 2)]
      congr 2
      rw [Nat.pow_succ', Nat.div_div_eq_div_mul]

theorem from_eq (cs : List Nat) (k a r : Nat) :
    applyFactorsFrom k cs a r = applyFactors cs (a / 2 ^ k) r := by
  induction cs generalizing k r with
  | nil => rfl
  | cons c cs ih =>
      show applyFactorsFrom (k + 1) cs a
            (if a.testBit k then mulShift r c else r) =
          applyFactors cs ((a / 2 ^ k) / 2)
            (if (a / 2 ^ k) % 2 = 1 then mulShift r c else r)
      rw [ih (k + 1), testBit_eq]
      congr 1
      · rw [Nat.pow_succ, Nat.div_div_eq_div_mul]
      · by_cases h : (a / 2 ^ k) % 2 = 1 <;> simp [h]

theorem ratio_eq_applyFactors (a : Nat) :
    ratioAtAbsTick a = applyFactors factorsList a Q64 := by
  have h1 : applyFactorsFrom 0 factorsList a Q64 = ratioAtAbsTick a := by
    unfold factorsList ratioAtAbsTick
    show applyFactorsFrom 1 (FACTORS.map Prod.snd) a
          (if a.testBit 0 then mulShift Q64 BIT0_FACTOR else Q64) = _
    rw [show mulShift Q64 BIT0_FACTOR = BIT0_FACTOR from by decide]
    rfl
  rw [← h1, from_eq]
  simp

theorem applyAllFactors_le (cs : List Nat) (a r r' : Nat)
    (hcs : ∀ c ∈ cs, c ≤ Q64) (h : r' ≤ r) :
    applyAllFactors cs r' ≤ applyFactors cs a r := by
  induction cs generalizing a r r' with
  | nil => exact h
  | cons c cs ih =>
      have hc : c ≤ Q64 := hcs c (by simp)
      have hcs' : ∀ x ∈ cs, x ≤ Q64 :=
        fun x hx => hcs x (List.mem_cons_of_mem c hx)
      show applyAllFactors cs (mulShift r' c) ≤
        applyFactors cs (a / 2) (if a % 2 = 1 then mulShift r c else r)
      refine ih _ _ _ hcs' ?_
      by_cases hodd : a % 2 = 1
      · rw [ite_eq_left hodd]
        exact mulShift_mono h
      · rw [ite_eq_right hodd]
        exact Nat.le_trans (mulShift_le_self hc) h

theorem ratio_lower (a : Nat) : 76162531 ≤ ratioAtAbsTick a := by
  rw [ratio_eq_applyFactors]
  have h := applyAllFactors_le factorsList a Q64 Q64
    (good_all_le good_factorsList) (Nat.le_refl Q64)
  have heq : applyAllFactors factorsList Q64 = 76162531 := by decide
  omega

theorem ratio_pos_le (a : Nat) :
    0 < ratioAtAbsTick a ∧ ratioAtAbsTick a ≤ Q64 := by
  have h := sqrt_price_at_tick_well_defined (a : Int)
  simpa using ⟨h.1, h.2.1⟩

/-- One step of the "done" phase: applying the same factor to both sides
preserves the bound `10000000 * y ≤ 9999600 * x + E`, at the cost of
increasing `E` by `9999600` (the floor in `mulShift` loses less than 1). -/
theorem step_done (x y c E : Nat) (hc : c ≤ Q64)
    (h : 10000000 * y ≤ 9999600 * x + E) :
    10000000 * mulShift y c ≤ 9999600 * mulShift x c + (E + 9999600) := by
  have hQ : Q64 = 18446744073709551616 := by decide
  have hc' : c ≤ 18446744073709551616 := by omega
  unfold mulShift
  rw [hQ]
  have hy : 18446744073709551616 *
        (10000000 * ((y * c) / 18446744073709551616)) ≤
      10000000 * (y * c) := by
    have h1 : 18446744073709551616 * ((y * c) / 18446744073709551616) ≤
        y * c := Nat.mul_div_le _ _
    have h2 := Nat.mul_le_mul_left 10000000 h1
    grind
  have hx : 9999600 * (x * c) ≤
      18446744073709551616 *
          (9999600 * ((x * c) / 18446744073709551616)) +
        9999600 * 18446744073709551616 := by
    have h1 : x * c ≤
        18446744073709551616 * ((x * c) / 18446744073709551616) +
          18446744073709551616 := by
      have hdm := Nat.div_add_mod (x * c) 18446744073709551616
      have hmod : (x * c) % 18446744073709551616 <
          18446744073709551616 := Nat.mod_lt _ (by omega)
      omega
    have h2 := Nat.mul_le_mul_left 9999600 h1
    grind
  have hmul : 10000000 * (y * c) ≤ 9999600 * (x * c) + E * c := by
    have h2 := Nat.mul_le_mul_right c h
    grind
  have hEc : E * c ≤ 18446744073709551616 * E := by
    have h2 := Nat.mul_le_mul_left E hc'
    grind
  omega

/-- The "done" phase: once the two ticks agree on all remaining bits, both
sides are transformed by the same factors, so the bound is preserved up to
an additive error of `9999600` per remaining factor. -/
theorem done_bound (cs : List Nat) (a x y E : Nat)
    (hcs : ∀ c ∈ cs, c ≤ Q64)
    (h : 10000000 * y ≤ 9999600 * x + E) :
    10000000 * applyFactors cs a y ≤
      9999600 * applyFactors cs a x + E + cs.length * 9999600 := by
  induction cs generalizing a x y E with
  | nil =>
      show 10000000 * y ≤ 9999600 * x + E + [].length * 9999600
      simp
      omega
  | cons c cs ih =>
      have hc : c ≤ Q64 := hcs c (by simp)
      have hcs' : ∀ x ∈ cs, x ≤ Q64 :=
        fun x hx => hcs x (List.mem_cons_of_mem c hx)
      show 10000000 *
            applyFactors cs (a / 2) (if a % 2 = 1 then mulShift y c else y) ≤
          9999600 *
            applyFactors cs (a / 2) (if a % 2 = 1 then mulShift x c else x) +
            E + (c :: cs).length * 9999600
      by_cases hodd : a % 2 = 1
      · rw [ite_eq_left hodd, ite_eq_left hodd]
        have hstep := step_done x y c E hc h
        have hih := ih (a / 2) (mulShift x c) (mulShift y c)
          (E + 9999600) hcs' hstep
        simp only [List.length_cons] at hih ⊢
        clear ih hcs h hc hcs' hodd hstep
        omega
      · rw [ite_eq_right hodd, ite_eq_right hodd]
        have hih := ih (a / 2) x y E hcs' h
        simp only [List.length_cons] at hih ⊢
        exact Nat.le_trans hih
          (Nat.add_le_add_left
            (Nat.mul_le_mul_right 9999600 (Nat.le_succ _)) _)

/-- One step of the "carry" phase. While the lower bits of `a` are all 1,
the `a + 1` side still holds `Q64` and the `a` side holds `r`, with the
next factor `c` satisfying `10000000 * c + (e + 1) * r ≤ 9999600 * r`
(i.e. `c` is smaller than `r` by a factor of about `0.99995`, with `e`
units of margin to spare). After applying `c` to the `a` side, the same
invariant holds for the next factor `c'` with one fewer unit of margin:
`c'` approximates `c ^ 2 / Q64` and the new `r` approximates `r * c / Q64`,
so their ratio is again about `c / r`; the slack in that approximation and
the floor are absorbed by one unit of margin because `r * c` is huge. -/
theorem transition (e r c c' : Nat) (hc_big : 10000000000000000 ≤ c)
    (hslack : c' * Q64 ≤ c * c + 2619 * Q64)
    (hinv : 10000000 * c + (e + 1) * r ≤ 9999600 * r) :
    10000000 * c' + e * mulShift r c ≤ 9999600 * mulShift r c := by
  have hQ : Q64 = 18446744073709551616 := by decide
  have hcr : c < r := by
    rcases Nat.lt_or_ge c r with h | h
    · exact h
    · have h2 := Nat.mul_le_mul_left 9999600 h
      omega
  have hrc : 100000000000000000000000000000000 ≤ r * c := by
    have h2 := Nat.mul_le_mul (show 10000000000000000 ≤ r by omega) hc_big
    omega
  unfold mulShift
  rw [hQ] at hslack ⊢
  have hA : 18446744073709551616 * (10000000 * c') ≤
      10000000 * (c * c) + 10000000 * 2619 * 18446744073709551616 := by
    have h2 := Nat.mul_le_mul_left 10000000 hslack
    grind
  have he : 18446744073709551616 * (e * ((r * c) / 18446744073709551616)) ≤
      e * (r * c) := by
    have h1 : 18446744073709551616 * ((r * c) / 18446744073709551616) ≤
        r * c := Nat.mul_div_le _ _
    have h2 := Nat.mul_le_mul_left e h1
    grind
  have hB : 9999600 * (r * c) ≤
      18446744073709551616 *
          (9999600 * ((r * c) / 18446744073709551616)) +
        9999600 * 18446744073709551616 := by
    have h1 : r * c ≤
        18446744073709551616 * ((r * c) / 18446744073709551616) +
          18446744073709551616 := by
      have hdm := Nat.div_add_mod (r * c) 18446744073709551616
      have hmod : (r * c) % 18446744073709551616 <
          18446744073709551616 := Nat.mod_lt _ (by omega)
      omega
    have h2 := Nat.mul_le_mul_left 9999600 h1
    grind
  have hmul : 10000000 * (c * c) + e * (r * c) + (r * c) ≤
      9999600 * (r * c) := by
    have h2 := Nat.mul_le_mul_right c hinv
    grind
  omega

/-- Comparing `a` and `a + 1` through the factor list. In the carry phase
(the lower bits of `a` are all 1) the invariant of `transition` is
maintained, with the margin `d` counting down the remaining factors; the
hypothesis `a + 1 < 2 ^ cs.length` ensures the carry flips within the
list. At the flip, the `a + 1` side applies the current factor to `Q64`,
giving exactly that factor, which the invariant says is smaller than the
`a` side's `r` by the required factor; from then on `done_bound` applies. -/
theorem carry_bound (cs : List Nat) (d a r : Nat)
    (hgood : good cs = true)
    (hdlen : d + 1 = cs.length)
    (ha : a + 1 < 2 ^ cs.length)
    (hinv : ∀ c cs', cs = c :: cs' →
      10000000 * c + d * r ≤ 9999600 * r) :
    10000000 * applyFactors cs (a + 1) Q64 ≤
      9999600 * applyFactors cs a r + cs.length * 9999600 := by
  induction cs generalizing d a r with
  | nil => simp at hdlen
  | cons c cs ih =>
      have hinv_c : 10000000 * c + d * r ≤ 9999600 * r := hinv c cs rfl
      by_cases hodd : a % 2 = 1
      · -- Carry phase: `a` applies `c`, `a + 1` does not.
        cases cs with
        | nil =>
            simp only [List.length_cons, List.length_nil] at ha
            omega
        | cons c' cs2 =>
            have hnext := good_cons_next hgood
            have hgood_tail : good (c' :: cs2) = true := good_cons_tail hgood
            obtain ⟨e, rfl⟩ : ∃ e, d = e + 1 := by
              simp only [List.length_cons] at hdlen
              exact ⟨d - 1, by omega⟩
            have hih := ih e (a / 2) (mulShift r c) hgood_tail
              (by simp only [List.length_cons] at hdlen ⊢; omega)
              (by
                have hpow : 2 ^ (c :: c' :: cs2).length =
                    2 * 2 ^ (c' :: cs2).length := by
                  simp only [List.length_cons]
                  rw [Nat.pow_succ]
                  omega
                omega)
              (by
                intro x xs hx
                injection hx with hx1 hx2
                subst hx1
                have htrans := transition e r c c' hnext.1 hnext.2 hinv_c
                omega)
            have h1 : (a + 1) % 2 ≠ 1 := by omega
            have h2 : (a + 1) / 2 = a / 2 + 1 := by omega
            show 10000000 *
                  applyFactors (c' :: cs2) ((a + 1) / 2)
                    (if (a + 1) % 2 = 1 then mulShift Q64 c else Q64) ≤
                9999600 *
                  applyFactors (c' :: cs2) (a / 2)
                    (if a % 2 = 1 then mulShift r c else r) +
                  (c :: c' :: cs2).length * 9999600
            rw [ite_eq_right h1, ite_eq_left hodd, h2]
            simp only [List.length_cons] at hih ⊢
            exact Nat.le_trans hih
              (Nat.add_le_add_left
                (Nat.mul_le_mul_right 9999600 (Nat.le_succ _)) _)
      · -- Flip: `a + 1` applies `c` to `Q64`, `a` does not apply it.
        have hc : c ≤ Q64 := good_cons_le hgood
        have h1 : (a + 1) % 2 = 1 := by omega
        have h2 : (a + 1) / 2 = a / 2 := by omega
        have hmul : mulShift Q64 c = c := by
          unfold mulShift
          exact Nat.mul_div_cancel_left c (by
            have hQ : Q64 = 18446744073709551616 := by decide
            omega)
        have hdone := done_bound cs (a / 2) r c 0
          (good_all_le (good_cons_tail hgood)) (by omega)
        show 10000000 *
              applyFactors cs ((a + 1) / 2)
                (if (a + 1) % 2 = 1 then mulShift Q64 c else Q64) ≤
            9999600 *
              applyFactors cs (a / 2)
                (if a % 2 = 1 then mulShift r c else r) +
              (c :: cs).length * 9999600
        rw [ite_eq_left h1, ite_eq_right hodd, h2, hmul]
        simp only [List.length_cons]
        refine Nat.le_trans hdone ?_
        rw [Nat.add_zero]
        exact Nat.add_le_add_left
          (Nat.mul_le_mul_right 9999600 (Nat.le_succ _)) _

theorem ratio_succ_lt {a : Nat} (ha : a ≤ 443635) :
    ratioAtAbsTick (a + 1) < ratioAtAbsTick a := by
  have hlen : factorsList.length = 19 := rfl
  have hbound := carry_bound factorsList 18 a Q64 good_factorsList
    (by rw [hlen])
    (by rw [hlen]; omega)
    (by
      intro c cs' hc
      have hc_eq : c = BIT0_FACTOR := by
        unfold factorsList at hc
        injection hc with hc1 _
        exact hc1.symm
      subst hc_eq
      decide)
  rw [ratio_eq_applyFactors, ratio_eq_applyFactors]
  rw [hlen] at hbound
  have hlower : 76162531 ≤ applyFactors factorsList a Q64 := by
    rw [← ratio_eq_applyFactors]
    exact ratio_lower a
  clear ha hlen
  omega

/-- Inverting a strictly smaller positive ratio gives a strictly larger
quotient, because the larger ratio is at most `2 ^ 64`, so consecutive
values of `U128_MAX / s` differ by more than 1. -/
theorem div_strict {s s' : Nat} (hs' : 0 < s') (hss : s' < s)
    (hs : s ≤ Q64) :
    U128_MAX / s < U128_MAX / s' := by
  have hQ : Q64 = 18446744073709551616 := by decide
  have hU : U128_MAX = 340282366920938463463374607431768211455 := by decide
  obtain ⟨u, rfl⟩ : ∃ u, s = u + 1 := ⟨s - 1, by omega⟩
  have hq_ge : u ≤ U128_MAX / (u + 1) := by
    rw [Nat.le_div_iff_mul_le (by omega : 0 < u + 1)]
    have h1 : u * (u + 1) ≤
        18446744073709551615 * 18446744073709551616 :=
      Nat.mul_le_mul (by omega) (by omega)
    omega
  have hq_mul : (u + 1) * (U128_MAX / (u + 1)) ≤ U128_MAX :=
    Nat.mul_div_le _ _
  have hgoal : U128_MAX / (u + 1) + 1 ≤ U128_MAX / s' := by
    rw [Nat.le_div_iff_mul_le hs']
    have h1 : (U128_MAX / (u + 1) + 1) * s' ≤
        (U128_MAX / (u + 1) + 1) * u :=
      Nat.mul_le_mul_left _ (by omega)
    have h2 : (U128_MAX / (u + 1) + 1) * u + U128_MAX / (u + 1) =
        (U128_MAX / (u + 1)) * (u + 1) + u := by grind
    have h3 : (U128_MAX / (u + 1)) * (u + 1) =
        (u + 1) * (U128_MAX / (u + 1)) := Nat.mul_comm _ _
    omega
  omega

theorem sqrt_step {t : Int} (hlo : MIN_TICK ≤ t) (hhi : t < MAX_TICK) :
    sqrtPriceAtTick t < sqrtPriceAtTick (t + 1) := by
  have hmin : MIN_TICK = -443636 := rfl
  have hmax : MAX_TICK = 443636 := rfl
  by_cases ht : t < 0
  · unfold sqrtPriceAtTick
    rw [ite_eq_right (by omega : ¬ 0 < t), ite_eq_right (by omega : ¬ 0 < t + 1)]
    have hnat : t.natAbs = (t + 1).natAbs + 1 := by omega
    rw [hnat]
    exact ratio_succ_lt (by omega)
  · by_cases ht0 : t = 0
    · subst ht0
      have h0 : sqrtPriceAtTick 0 = Q64 :=
        sqrt_price_at_extreme_ticks.2.1
      have h1 : sqrtPriceAtTick (0 + 1) = U128_MAX / BIT0_FACTOR := by
        unfold sqrtPriceAtTick
        rw [ite_eq_left (by omega : (0 : Int) < 0 + 1)]
        congr 1
      rw [h0, h1]
      decide
    · have htpos : 0 < t := by omega
      unfold sqrtPriceAtTick
      rw [ite_eq_left htpos, ite_eq_left (by omega : 0 < t + 1)]
      have hnat : (t + 1).natAbs = t.natAbs + 1 := by omega
      rw [hnat]
      exact div_strict (ratio_pos_le _).1
        (ratio_succ_lt (by omega)) (ratio_pos_le _).2

theorem sqrt_iterate (n : Nat) (t : Int)
    (hlo : MIN_TICK ≤ t) (hhi : t + ((n + 1 : Nat) : Int) ≤ MAX_TICK) :
    sqrtPriceAtTick t < sqrtPriceAtTick (t + ((n + 1 : Nat) : Int)) := by
  induction n generalizing t with
  | zero =>
      have h1 : t + ((0 + 1 : Nat) : Int) = t + 1 := by omega
      rw [h1] at hhi ⊢
      exact sqrt_step hlo (by omega)
  | succ n ih =>
      have hcast : t + ((n + 1 + 1 : Nat) : Int) =
          (t + ((n + 1 : Nat) : Int)) + 1 := by omega
      have hmid := ih t hlo (by omega)
      have hstep := sqrt_step (t := t + ((n + 1 : Nat) : Int))
        (by
          have hmin : MIN_TICK = -443636 := rfl
          omega)
        (by omega)
      rw [hcast]
      omega

end B036

open AmmMath.TickMath in
theorem AmmMath.TickMath.sqrtPriceAtTick_strictMono (t t' : Int)
    (hlo : MIN_TICK ≤ t) (hlt : t < t') (hhi : t' ≤ MAX_TICK) :
    sqrtPriceAtTick t < sqrtPriceAtTick t' := by
  obtain ⟨n, hn⟩ : ∃ n : Nat, t' = t + ((n + 1 : Nat) : Int) := by
    refine ⟨(t' - t - 1).toNat, ?_⟩
    have hcast : (((t' - t - 1).toNat : Nat) : Int) = t' - t - 1 := by omega
    omega
  rw [hn] at hhi ⊢
  exact B036.sqrt_iterate n t hlo hhi
