import FormalConjectures.GreensOpenProblems.«42»

/-! One-dimensional Cohn-Elkies optimal certificate via the tent function `max 0 (2 - |x|)`.
Uses the incumbent proof from @Typelin (PR #181085), with earlier contributions by
@unbowedgod (PR #121995) and @Genbox (PR #50). -/

open Real Complex MeasureTheory
open scoped Real EuclideanGeometry FourierTransform Convolution

theorem OMA.solution : type_of% @Green42.green_42.variants.dimension_one := by
  classical
  let e : ℝ^1 ≃ₗᵢ[ℝ] ℝ := (OrthonormalBasis.singleton (Fin 1) ℝ).repr.symm
  let b : ℝ → ℂ := (Set.Icc (-1 : ℝ) 1).indicator fun _ => 1
  let g (x : ℝ) : ℝ := max 0 (2 - |x|)
  have hb : Integrable b :=
    (integrableOn_const isCompact_Icc.measure_ne_top).integrable_indicator measurableSet_Icc
  have hconv : (fun x => (g x : ℂ)) = b ⋆[ContinuousLinearMap.mul ℂ ℂ] b := by
    ext x
    rw [convolution_mul, show (fun y => b y * b (x - y)) =
        (Set.Icc (max (-1) (x - 1)) (min 1 (x + 1))).indicator fun _ => 1 by
      funext y
      grind [Set.indicator_apply],
      integral_indicator measurableSet_Icc, setIntegral_const, volume_real_Icc, real_smul, mul_one]
    congr 1
    grind [abs_eq_max_neg]
  have hbF (t : ℝ) : 𝓕 b t = ↑(2 * sinc (-2 * π * t)) := by
    simp_rw [fourier_real_eq_integral_exp_smul, b, ← Set.indicator_smul,
      integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
      smul_eq_mul, mul_one]
    simpa [Real.inner_apply,mul_assoc,mul_left_comm,mul_comm] using
      (integral_charFun_Icc (μ := Measure.dirac (-2 * π * t)) (by norm_num : (0 : ℝ) < 1))
  have hgf (t) : Green42.fHat (g ∘ e) t = (2 * sinc (-2 * π * e t)) ^ 2 := by
    change (𝓕 ((fun x => (g x : ℂ)) ∘ e) t).re = _
    rw [fourier_comp_linearIsometry e, hconv, fourier_mul_convolution_eq hb hb,
      hbF, ← ofReal_mul, ofReal_re, sq]
  have hn (x) : |e x| = ‖x‖ := e.norm_map x
  refine ⟨g ∘ e, ⟨⟨Continuous.comp (by fun_prop) e.continuous, 16, by norm_num, 1,
    by norm_num, fun x => ?_, fun t => ?_⟩, fun x y h => by simp [g, hn, h],
    fun x hx => by simp [g,hn,sub_nonpos.mpr hx], fun t => by rw [hgf]; positivity,
    by simp [hgf], by simp [g]⟩,
    by norm_num [g, hgf]⟩
  all_goals norm_num only [finrank_euclideanSpace_fin,rpow_two]
  · dsimp [g]
    rw [hn, abs_of_nonneg (le_max_left _ _), max_le_iff]
    exact ⟨by positivity, (le_div_iff₀ (by positivity)).2 <| by
      nlinarith [sq_nonneg (‖x‖ - 1), norm_nonneg x]⟩
  · rw [hgf, abs_of_nonneg (sq_nonneg _), le_div_iff₀ (by positivity)]
    set u := -2 * π * e t
    have : |sinc u| * |u| ≤ 1 := by
      by_cases hu : u = 0 <;> simp [hu, sinc_of_ne_zero, abs_div, abs_sin_le_one]
    have : ‖t‖ ≤ |u| := by
      rw [← hn]
      simp [u, abs_mul, abs_of_pos pi_pos] <;> nlinarith [pi_gt_three, abs_nonneg (e t)]
    have h1 : |sinc u| * (1 + ‖t‖) ≤ 2 := by nlinarith [abs_sinc_le_one u, abs_nonneg (sinc u)]
    nlinarith [sq_abs (sinc u), mul_self_le_mul_self (by positivity : 0 ≤ |sinc u| * (1 + ‖t‖)) h1]
