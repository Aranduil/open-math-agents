import OMAStatements.S_mo_269405

open scoped Interval
open OMA.S_mo_269405

namespace OMA.Mo269405

private noncomputable def p : ℝ := 3.141592653589794

private theorem pi_bounds : 0 < Real.pi ∧ Real.pi ≤ p ∧ p - Real.pi ≤ 1 / 10^15 := by
  refine ⟨Real.pi_pos, ?_, ?_⟩ <;> unfold p
  · linarith [Real.pi_lt_d20]
  · linarith [Real.pi_gt_d20]

private noncomputable def lower (x : ℝ) : ℝ :=
  1 - x^2 / 6 + x^4 / 120 - x^6 / 5040 + x^8 / 362880 -
    x^10 / 39916800 + x^12 / 6227020800 - x^14 / 1307674368000

private noncomputable def upper (x : ℝ) : ℝ :=
  lower x + x^14 / 1307674368000

/-- The even and odd partial sums enclose the sine series on the unit interval. -/
private theorem sin_bounds {x : ℝ} (hx : 0 ≤ x) (h1 : x ≤ 1) :
    x * lower x ≤ Real.sin x ∧ Real.sin x ≤ x * upper x := by
  have ha : Antitone (fun n : ℕ => x ^ (2*n+1) / (Nat.factorial (2*n+1) : ℝ)) := by
    refine antitone_nat_of_succ_le fun n => ?_
    have hp : x ^ (2*(n+1)+1) ≤ x ^ (2*n+1) :=
      pow_le_pow_of_le_one hx h1 (by omega)
    have hf : (Nat.factorial (2*n+1) : ℝ) ≤ (Nat.factorial (2*(n+1)+1) : ℝ) := by
      exact_mod_cast Nat.factorial_le (show 2*n+1 ≤ 2*(n+1)+1 by omega)
    exact (div_le_div_of_nonneg_right hp (by positivity)).trans
      (div_le_div_of_nonneg_left (pow_nonneg hx _) (by positivity) hf)
  have ht := (Real.hasSum_sin x).tendsto_sum_nat
  simp only [mul_div_assoc] at ht
  have hl := ha.alternating_series_le_tendsto ht 4
  have hu := ha.tendsto_le_alternating_series ht 3
  constructor
  · convert hl using 1
    · rfl
    · norm_num [Finset.sum_range_succ, lower, Nat.factorial]
      ring
  · convert hu using 1
    · rfl
    · norm_num [Finset.sum_range_succ, lower, upper, Nat.factorial]
      ring

private theorem sin_pi_approx (a : ℝ) (ha : 0 ≤ a) (ha1 : a ≤ 1) :
    |Real.sin (a * Real.pi) - Real.sin (a * p)| ≤ 1 / 10^15 := by
  refine (Real.abs_sin_sub_sin_le _ _).trans ?_
  rw [← mul_sub, abs_mul, abs_of_nonneg ha, abs_of_nonpos (sub_nonpos.mpr pi_bounds.2.1),
    neg_sub]
  exact (mul_le_of_le_one_left (sub_nonneg.mpr pi_bounds.2.1) ha1).trans pi_bounds.2.2

private theorem comparison_bounds :
    0.427509655269 < comparisonValue ∧ comparisonValue < 0.428 := by
  let x := 13 * p / 46
  let y := 6 * p / 53
  have hx := sin_bounds (x := x) (by norm_num [x, p]) (by norm_num [x, p])
  have hy := sin_bounds (x := y) (by norm_num [y, p]) (by norm_num [y, p])
  have h₁ := abs_le.mp (sin_pi_approx (13 / 46) (by norm_num) (by norm_num))
  have h₂ := abs_le.mp (sin_pi_approx (6 / 53) (by norm_num) (by norm_num))
  simp only [div_mul_eq_mul_div] at h₁ h₂
  dsimp [x, y] at hx hy
  have hlo : (0.427509655269 : ℝ) < x * lower x - y * upper y - 2 / 10^15 := by
    norm_num [x, y, p, lower, upper]
  have hhi : x * upper x - y * lower y + 2 / 10^15 < (0.428 : ℝ) := by
    norm_num [x, y, p, lower, upper]
  dsimp [x, y] at hlo hhi
  unfold comparisonValue
  exact ⟨by linarith only [hlo, hx.1, hy.2, h₁.1, h₂.2],
    by linarith only [hhi, hx.2, hy.1, h₁.2, h₂.1]⟩

/-- The Taylor polynomial of degree 22 for `x / sin x` at zero. -/
private noncomputable def reciprocal (x : ℝ) : ℝ :=
  1 + (1 / 6) * x^2 + (7 / 360) * x^4 + (31 / 15120) * x^6 +
    (127 / 604800) * x^8 + (73 / 3421440) * x^10 + (1414477 / 653837184000) * x^12 +
    (8191 / 37362124800) * x^14 + (3485831 / 156920924160000) * x^16 +
    (1780091 / 790881457766400) * x^18 + (991988329 / 4349848017715200000) * x^20 +
    (120611459 / 5219817621258240000) * x^22

private noncomputable def scale : ℝ := 0.999999999997

/-- After multiplication, the coefficients through degree 22 agree with the constant 1. -/
private theorem reciprocal_certificate {x : ℝ} (hx : 0 ≤ x) (h1 : x ≤ 1) :
    scale ≤ reciprocal x * lower x := by
  have identity : reciprocal x * lower x =
      1 - (667239508421 / 285002042120699904000000) * x^24 +
        (196204733987 / 1282509189543149568000000) * x^26 -
        (16188191 / 4037809333469184000000) * x^28 +
        (10967528161 / 188101347799661936640000000) * x^30 -
        (23801275247 / 43755267365090592030720000000) * x^32 +
        (5028754249 / 1422046189365444240998400000000) * x^34 -
        (120611459 / 6825821708954132356792320000000) * x^36 := by
    unfold reciprocal lower
    ring
  have pow_le (n : ℕ) : x^n ≤ 1 := pow_le_one₀ hx h1
  have pow_ge (n : ℕ) : 0 ≤ x^n := pow_nonneg hx n
  rw [identity]
  calc
    scale ≤ 1 - (667239508421 / 285002042120699904000000) -
        (16188191 / 4037809333469184000000) - (23801275247 / 43755267365090592030720000000) -
        (120611459 / 6825821708954132356792320000000) := by
      norm_num [scale]
    _ ≤ _ := by
      linarith only [
        mul_le_mul_of_nonneg_left (pow_le 24)
          (show (0 : ℝ) ≤ 667239508421 / 285002042120699904000000 by norm_num),
        mul_nonneg (show (0 : ℝ) ≤ 196204733987 / 1282509189543149568000000 by norm_num)
          (pow_ge 26),
        mul_le_mul_of_nonneg_left (pow_le 28)
          (show (0 : ℝ) ≤ 16188191 / 4037809333469184000000 by norm_num),
        mul_nonneg (show (0 : ℝ) ≤ 10967528161 / 188101347799661936640000000 by norm_num)
          (pow_ge 30),
        mul_le_mul_of_nonneg_left (pow_le 32)
          (show (0 : ℝ) ≤ 23801275247 / 43755267365090592030720000000 by norm_num),
        mul_nonneg (show (0 : ℝ) ≤ 5028754249 / 1422046189365444240998400000000 by norm_num)
          (pow_ge 34),
        mul_le_mul_of_nonneg_left (pow_le 36)
          (show (0 : ℝ) ≤ 120611459 / 6825821708954132356792320000000 by norm_num)]

private noncomputable def majorant (x : ℝ) : ℝ :=
  (x - x^2 / p) * reciprocal x / scale

private theorem integral_majorant :
    (∫ x in (0 : ℝ)..1, majorant x) < 0.427509655121 := by
  have expand (x : ℝ) : (x - x^2 / p) * reciprocal x =
      1 * (x^1 - x^2 / p) + (1 / 6) * (x^3 - x^4 / p) +
        (7 / 360) * (x^5 - x^6 / p) + (31 / 15120) * (x^7 - x^8 / p) +
        (127 / 604800) * (x^9 - x^10 / p) + (73 / 3421440) * (x^11 - x^12 / p) +
        (1414477 / 653837184000) * (x^13 - x^14 / p) +
        (8191 / 37362124800) * (x^15 - x^16 / p) +
        (3485831 / 156920924160000) * (x^17 - x^18 / p) +
        (1780091 / 790881457766400) * (x^19 - x^20 / p) +
        (991988329 / 4349848017715200000) * (x^21 - x^22 / p) +
        (120611459 / 5219817621258240000) * (x^23 - x^24 / p) := by
    unfold reciprocal
    ring
  simp only [majorant, intervalIntegral.integral_div, expand]
  simp (disch := exact Continuous.intervalIntegrable (by fun_prop) _ _) only
    [intervalIntegral.integral_add, intervalIntegral.integral_sub,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_div, integral_pow]
  norm_num [p, scale]

private theorem sinc_pos_on {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    0 < Real.sinc x := by
  rcases eq_or_lt_of_le hx.1 with h | h
  · rw [← h, Real.sinc_zero]
    norm_num
  · rw [Real.sinc_of_ne_zero h.ne']
    exact div_pos (Real.sin_pos_of_pos_of_lt_pi h (by linarith [hx.2, Real.pi_gt_d20])) h

private theorem integral_upper : integralValue < 0.427509655121 := by
  let f (x : ℝ) := (x - x^2 / Real.pi) / Real.sinc x
  have hf : ContinuousOn f (Set.Icc (0 : ℝ) 1) :=
    (show Continuous (fun x : ℝ => x - x^2 / Real.pi) by fun_prop).continuousOn.div
      Real.continuous_sinc.continuousOn (fun _ hx => (sinc_pos_on hx).ne')
  have heq : integralValue = ∫ x in (0 : ℝ)..1, f x := by
    unfold integralValue
    apply intervalIntegral.integral_congr
    intro x hx
    by_cases h : x = 0
    · simp [h, f]
    · have hp := Real.pi_pos.ne'
      dsimp [f]
      rw [Real.sinc_of_ne_zero h]
      field_simp
  rw [heq]
  refine lt_of_le_of_lt (intervalIntegral.integral_mono_on (by norm_num) ?_ ?_ ?_) integral_majorant
  · exact hf.intervalIntegrable_of_Icc (by norm_num)
  · exact (show Continuous majorant by unfold majorant reciprocal; fun_prop).intervalIntegrable _ _
  · intro x hx
    have hs := sinc_pos_on hx
    have hl : lower x ≤ Real.sinc x := by
      rcases eq_or_lt_of_le hx.1 with h | h
      · norm_num [← h, lower]
      · rw [Real.sinc_of_ne_zero h.ne', le_div_iff₀ h, mul_comm]
        exact (sin_bounds hx.1 hx.2).1
    have hq : 0 ≤ reciprocal x := by
      unfold reciprocal
      positivity
    have hr : 1 / Real.sinc x ≤ reciprocal x / scale := by
      have h := (reciprocal_certificate hx.1 hx.2).trans (mul_le_mul_of_nonneg_left hl hq)
      rw [div_le_div_iff₀ hs (show 0 < scale by norm_num [scale]), one_mul]
      exact h
    have hw : x - x^2 / Real.pi ≤ x - x^2 / p := by
      exact sub_le_sub_left (div_le_div_of_nonneg_left (sq_nonneg x) pi_bounds.1 pi_bounds.2.1) _
    have hp : (1 : ℝ) ≤ p := by norm_num [p]
    have hn : 0 ≤ x - x^2 / p := by
      rw [sub_nonneg, div_le_iff₀ (show 0 < p by positivity [p])]
      nlinarith only [mul_nonneg hx.1 (sub_nonneg.mpr (hx.2.trans hp))]
    calc
      f x ≤ (x - x^2 / p) / Real.sinc x := div_le_div_of_nonneg_right hw hs.le
      _ = (x - x^2 / p) * (1 / Real.sinc x) := by ring
      _ ≤ (x - x^2 / p) * (reciprocal x / scale) := mul_le_mul_of_nonneg_left hr hn
      _ = majorant x := by unfold majorant; ring

end OMA.Mo269405

open OMA.Mo269405 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_269405.main) := by
  have hc : 0 < comparisonValue := by linarith [comparison_bounds.1]
  have hi : integralValue < comparisonValue :=
    integral_upper.trans (by linarith [comparison_bounds.1])
  apply not_le.mpr
  rw [relativeError, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hi.le),
    abs_of_pos hc, lt_div_iff₀ hc]
  norm_num
  linarith only [comparison_bounds.1, comparison_bounds.2, integral_upper]
