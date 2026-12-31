import OMAReductions.R_Hall_weak_hall_conjecture_R1

/-!
# Positive Minimal-Model Reduction and Parity Split for Hall's Conjecture (`R1.H2`)

Unconditionally proves:
1. All pairs `(x, y) : ℤ × ℤ` with `x ≤ 0`, `x = 1`, or `y = 0` satisfy
   `|y^2 - x^3| > (1/2) * |x|^(1/2)` whenever `y^2 ≠ x^3`.
2. Sign symmetry `(-y)^2 = y^2` restricts to `x, y : ℕ` with `2 ≤ x` and `1 ≤ y`,
   replacing `(|x| : ℝ) ^ (2 : ℝ)⁻¹` by `Real.sqrt (x : ℝ)`.
3. Weighted `(d^2, d^3)` descent: factoring out any `d ≥ 2` with `d^2 ∣ x` and `d^3 ∣ y`
   scales `|y^2 - x^3|` by `d^6` and `√x` by `d`, strictly strengthening the bound by `d^5 ≥ 32`.

Splits `Hall.weak_hall_conjecture.R1.H2` (`Hall.HallConjectureExp 2⁻¹`) cleanly into
minimal-model positive integer pairs with:
- `H1`: even `x ≥ 2` (`Even x`, `1 ≤ y`, no `d ≥ 2` with `d^2 ∣ x ∧ d^3 ∣ y`);
- `H2`: odd `x ≥ 3` (`Odd x`, `1 ≤ y`, no `d ≥ 2` with `d^2 ∣ x ∧ d^3 ∣ y`).
-/

namespace OMA.R_Hall_weak_hall_conjecture_R1_H2_R1

private lemma sqrt_le_self_of_one_le {x : ℝ} (hx : 1 ≤ x) : Real.sqrt x ≤ x := by
  have hx0 : 0 ≤ x := by linarith
  have hsq : x ≤ x ^ 2 := by nlinarith
  calc Real.sqrt x ≤ Real.sqrt (x ^ 2) := Real.sqrt_le_sqrt hsq
    _ = x := Real.sqrt_sq hx0

private lemma nat_minimal_descent {C : ℝ} (hCpos : 0 < C) (hCle : C ≤ 1 / 2)
    (hmin : ∀ x y : ℕ, 2 ≤ x → 1 ≤ y → y ^ 2 ≠ x ^ 3 →
      (¬ ∃ d : ℕ, 2 ≤ d ∧ d ^ 2 ∣ x ∧ d ^ 3 ∣ y) →
      C * Real.sqrt (x : ℝ) < |(y : ℝ) ^ 2 - (x : ℝ) ^ 3|) :
    ∀ x y : ℕ, 1 ≤ x → 1 ≤ y → y ^ 2 ≠ x ^ 3 →
      C * Real.sqrt (x : ℝ) < |(y : ℝ) ^ 2 - (x : ℝ) ^ 3| := by
  intro x
  induction x using Nat.strong_induction_on with
  | h x ih =>
    intro y hx hy hne
    by_cases hred : ∃ d : ℕ, 2 ≤ d ∧ d ^ 2 ∣ x ∧ d ^ 3 ∣ y
    · obtain ⟨d, hd2, ⟨x', hx'⟩, ⟨y', hy'⟩⟩ := hred
      have hx'pos : 1 ≤ x' := by
        by_contra h0
        have : x' = 0 := by omega
        subst this
        simp at hx'
        omega
      have hy'pos : 1 ≤ y' := by
        by_contra h0
        have : y' = 0 := by omega
        subst this
        simp at hy'
        omega
      have hx'lt : x' < x := by
        have hd4 : 4 ≤ d ^ 2 := by nlinarith
        nlinarith
      have hne' : y' ^ 2 ≠ x' ^ 3 := by
        intro heq
        apply hne
        rw [hx', hy']
        calc (d ^ 3 * y') ^ 2 = d ^ 6 * y' ^ 2 := by ring
          _ = d ^ 6 * x' ^ 3 := by rw [heq]
          _ = (d ^ 2 * x') ^ 3 := by ring
      have hih := ih x' hx'lt y' hx'pos hy'pos hne'
      have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
      have hd_ge1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (by omega : 1 ≤ d)
      have hd6_ge : (d : ℝ) ≤ (d : ℝ) ^ 6 := by
        have h1 : (1 : ℝ) ≤ (d : ℝ) ^ 5 := one_le_pow₀ hd_ge1
        calc (d : ℝ) = (d : ℝ) * 1 := (mul_one _).symm
          _ ≤ (d : ℝ) * (d : ℝ) ^ 5 := mul_le_mul_of_nonneg_left h1 hd_pos.le
          _ = (d : ℝ) ^ 6 := by ring
      have hsqrt_eq : Real.sqrt (x : ℝ) = (d : ℝ) * Real.sqrt (x' : ℝ) := by
        rw [hx']
        push_cast
        rw [Real.sqrt_mul (by positivity : (0 : ℝ) ≤ (d : ℝ) ^ 2), Real.sqrt_sq hd_pos.le]
      have habs_eq : |(y : ℝ) ^ 2 - (x : ℝ) ^ 3| =
          (d : ℝ) ^ 6 * |(y' : ℝ) ^ 2 - (x' : ℝ) ^ 3| := by
        rw [hx', hy']
        push_cast
        have hfac : ((d : ℝ) ^ 3 * (y' : ℝ)) ^ 2 - ((d : ℝ) ^ 2 * (x' : ℝ)) ^ 3 =
            (d : ℝ) ^ 6 * ((y' : ℝ) ^ 2 - (x' : ℝ) ^ 3) := by ring
        rw [hfac, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (d : ℝ) ^ 6)]
      have hsqrt_nn : 0 ≤ Real.sqrt (x' : ℝ) := Real.sqrt_nonneg _
      rw [hsqrt_eq, habs_eq]
      calc C * ((d : ℝ) * Real.sqrt (x' : ℝ))
          = (d : ℝ) * (C * Real.sqrt (x' : ℝ)) := by ring
        _ ≤ (d : ℝ) ^ 6 * (C * Real.sqrt (x' : ℝ)) :=
            mul_le_mul_of_nonneg_right hd6_ge (mul_nonneg hCpos.le hsqrt_nn)
        _ < (d : ℝ) ^ 6 * |(y' : ℝ) ^ 2 - (x' : ℝ) ^ 3| :=
            mul_lt_mul_of_pos_left hih (by positivity)
    · by_cases hx1 : x = 1
      · subst hx1
        have hy2 : 2 ≤ y := by
          by_contra hlt
          have : y = 1 := by omega
          subst this
          exact hne rfl
        have hdiff : (1 : ℝ) ≤ (y : ℝ) ^ 2 - (1 : ℝ) ^ 3 := by
          have hyr : (2 : ℝ) ≤ (y : ℝ) := by exact_mod_cast hy2
          nlinarith
        rw [Nat.cast_one, Real.sqrt_one, mul_one, abs_of_nonneg (by linarith)]
        linarith
      · exact hmin x y (by omega) hy hne hred

/-- Minimal positive integer pairs with even `x ≥ 2`. -/
def H1 : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ x y : ℕ, 2 ≤ x → Even x → 1 ≤ y → y ^ 2 ≠ x ^ 3 →
    (¬ ∃ d : ℕ, 2 ≤ d ∧ d ^ 2 ∣ x ∧ d ^ 3 ∣ y) →
    C * Real.sqrt (x : ℝ) < |(y : ℝ) ^ 2 - (x : ℝ) ^ 3|

/-- Minimal positive integer pairs with odd `x ≥ 3`. -/
def H2 : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ x y : ℕ, 3 ≤ x → Odd x → 1 ≤ y → y ^ 2 ≠ x ^ 3 →
    (¬ ∃ d : ℕ, 2 ≤ d ∧ d ^ 2 ∣ x ∧ d ^ 3 ∣ y) →
    C * Real.sqrt (x : ℝ) < |(y : ℝ) ^ 2 - (x : ℝ) ^ 3|

theorem main : H1 → H2 → OMA.R_Hall_weak_hall_conjecture_R1.H2 := by
  rintro ⟨C₁, hC₁, h₁⟩ ⟨C₂, hC₂, h₂⟩
  let C : ℝ := min (min C₁ C₂) (1 / 2)
  have hCpos : 0 < C := lt_min (lt_min hC₁ hC₂) (by norm_num)
  have hCle1 : C ≤ C₁ := le_trans (min_le_left _ _) (min_le_left _ _)
  have hCle2 : C ≤ C₂ := le_trans (min_le_left _ _) (min_le_right _ _)
  have hCleHalf : C ≤ 1 / 2 := min_le_right _ _
  have hnat : ∀ x y : ℕ, 1 ≤ x → 1 ≤ y → y ^ 2 ≠ x ^ 3 →
      C * Real.sqrt (x : ℝ) < |(y : ℝ) ^ 2 - (x : ℝ) ^ 3| := by
    refine nat_minimal_descent hCpos hCleHalf (fun x y hx hy hne hmin => ?_)
    have hsqrt_nn : 0 ≤ Real.sqrt (x : ℝ) := Real.sqrt_nonneg _
    rcases Nat.even_or_odd x with hev | hodd
    · exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right hCle1 hsqrt_nn)
        (h₁ x y hx hev hy hne hmin)
    · have hx3 : 3 ≤ x := by
        obtain ⟨k, hk⟩ := hodd
        omega
      exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right hCle2 hsqrt_nn)
        (h₂ x y hx3 hodd hy hne hmin)
  refine ⟨C, hCpos, fun x y hne => ?_⟩
  change C * (|x| : ℝ) ^ (2 : ℝ)⁻¹ < ((|y ^ 2 - x ^ 3| : ℤ) : ℝ)
  have hlhs_eq : ((|y ^ 2 - x ^ 3| : ℤ) : ℝ) = |(y : ℝ) ^ 2 - (x : ℝ) ^ 3| := by
    push_cast
    rfl
  rw [hlhs_eq, show (2 : ℝ)⁻¹ = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow]
  have hxabs_cast : (|x| : ℝ) = ((x.natAbs : ℕ) : ℝ) := by
    rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
  rcases lt_trichotomy x 0 with hxneg | rfl | hxpos
  · have hm1 : 1 ≤ x.natAbs := by omega
    have hmr : (1 : ℝ) ≤ (x.natAbs : ℝ) := by exact_mod_cast hm1
    have hx_eq : (x : ℝ) = -((x.natAbs : ℕ) : ℝ) := by
      have : x = -(x.natAbs : ℤ) := by omega
      exact_mod_cast this
    rw [hxabs_cast, hx_eq]
    have hval : (y : ℝ) ^ 2 - (-((x.natAbs : ℕ) : ℝ)) ^ 3 =
        (y : ℝ) ^ 2 + (x.natAbs : ℝ) ^ 3 := by ring
    rw [hval, abs_of_nonneg (by positivity)]
    have hsqrt_le : Real.sqrt (x.natAbs : ℝ) ≤ (x.natAbs : ℝ) := sqrt_le_self_of_one_le hmr
    have hcube : (x.natAbs : ℝ) ≤ (x.natAbs : ℝ) ^ 3 := by
      have hsq : (1 : ℝ) ≤ (x.natAbs : ℝ) ^ 2 := by nlinarith
      calc (x.natAbs : ℝ) = (x.natAbs : ℝ) * 1 := (mul_one _).symm
        _ ≤ (x.natAbs : ℝ) * (x.natAbs : ℝ) ^ 2 := mul_le_mul_of_nonneg_left hsq (by linarith)
        _ = (x.natAbs : ℝ) ^ 3 := by ring
    have hy2_nn : (0 : ℝ) ≤ (y : ℝ) ^ 2 := sq_nonneg _
    nlinarith
  · simp only [abs_zero, Int.cast_zero, Real.sqrt_zero, mul_zero, zero_pow (by norm_num : 3 ≠ 0),
      sub_zero]
    have hy0 : y ≠ 0 := by
      intro hy0
      subst hy0
      exact hne rfl
    have hyr : (y : ℝ) ≠ 0 := by exact_mod_cast hy0
    have hy2_pos : 0 < (y : ℝ) ^ 2 := sq_pos_of_ne_zero hyr
    rw [abs_of_pos hy2_pos]
    exact hy2_pos
  · have hxn : x = (x.natAbs : ℤ) := by omega
    have hx1 : 1 ≤ x.natAbs := by omega
    have hx_cast : (x : ℝ) = (x.natAbs : ℝ) := by
      rw [hxn]
      simp
    rw [hxabs_cast, hx_cast]
    by_cases hy0 : y = 0
    · subst hy0
      simp only [Int.cast_zero, zero_pow (by norm_num : 2 ≠ 0), zero_sub, abs_neg]
      have hxr : (1 : ℝ) ≤ (x.natAbs : ℝ) := by exact_mod_cast hx1
      rw [abs_of_nonneg (by positivity : (0 : ℝ) ≤ (x.natAbs : ℝ) ^ 3)]
      have hsqrt_le : Real.sqrt (x.natAbs : ℝ) ≤ (x.natAbs : ℝ) := sqrt_le_self_of_one_le hxr
      have hcube : (x.natAbs : ℝ) ≤ (x.natAbs : ℝ) ^ 3 := by
        have hsq : (1 : ℝ) ≤ (x.natAbs : ℝ) ^ 2 := by nlinarith
        calc (x.natAbs : ℝ) = (x.natAbs : ℝ) * 1 := (mul_one _).symm
          _ ≤ (x.natAbs : ℝ) * (x.natAbs : ℝ) ^ 2 := mul_le_mul_of_nonneg_left hsq (by linarith)
          _ = (x.natAbs : ℝ) ^ 3 := by ring
      nlinarith
    · have hy1 : 1 ≤ y.natAbs := by omega
      have hy_sq : (y : ℝ) ^ 2 = (y.natAbs : ℝ) ^ 2 := by
        rw [← sq_abs (y : ℝ), ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
      have hne_nat : y.natAbs ^ 2 ≠ x.natAbs ^ 3 := by
        intro heq
        apply hne
        have hy2z : y ^ 2 = ((y.natAbs ^ 2 : ℕ) : ℤ) := by
          rw [← Int.natAbs_sq y]; push_cast; rfl
        have hx3z : x ^ 3 = ((x.natAbs ^ 3 : ℕ) : ℤ) := by
          conv_lhs => rw [hxn]
          push_cast
          rfl
        rw [hy2z, hx3z, heq]
      rw [hy_sq]
      exact hnat x.natAbs y.natAbs hx1 hy1 hne_nat

end OMA.R_Hall_weak_hall_conjecture_R1_H2_R1
