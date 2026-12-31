import OMAReductions.R_Mandelbrot_density_of_hyperbolicity_general_exponent_R1_H1_R1_H1_R1
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Tactic

/-!
# Density of Superattracting Parameters in the Multibrot Frontier (`n > 302`)

Author: Xavier Butler (with AI research assistance).

Proves `OMA.R_Mandelbrot_density_of_hyperbolicity_general_exponent_R1_H1_R1_H1_R1.H2`:
for every `n > 302`, every `x ∈ frontier (Mandelbrot.multibrotSet n)`, and every `t > 0`,
there exist `a ∈ ℂ` and `p > 0` with `(fun z => z ^ n + a)^[p] 0 = 0` and `dist a x < t`.

Proof outline (self-contained elementary complex analysis, zero modular functions):
1. Construct holomorphic primitives and logarithms on open balls via radial integration and FTC.
2. Prove an elementary quantitative Bloch derivative bound via Cauchy's estimate and the Banach
   fixed-point theorem: if a holomorphic function `w` on `ball z₀ R` omits a point in every open
   ball of radius `2`, then `‖deriv w z₀‖ ≤ 128 / R`.
3. Show that the set of points `p ∈ ℂ` with `((exp p + exp (-p)) / 2)^2 ∈ ℤ` forms a `2`-net in `ℂ`.
4. Given a disk `ball x (2 R)` avoiding `0` on which `P_p(a) ≠ 0` for all `p ≥ 1`, divide `P_p(a)`
   by a holomorphic `n`-th root `r(a)` of `-a`, lift `g_p = P_p / r` (which omits `0` and `1`)
   to `g_p = exp(2πi u_p)` and `u_p = ((exp w_p + exp (-w_p)) / 2)^2`, bound `‖deriv w_p‖ ≤ 128 / R`
   uniformly on `closedBall x R`, and contradict escaping at `a₁ ∉ multibrotSet n` vs. boundedness
   at `a₀ ∈ multibrotSet n`.
-/

namespace MandelbrotDensityH2Aux

open Complex Filter Metric Set Topology

-- Section 1: Holomorphic primitives and logarithms on open balls

private lemma holo_primitive {f : ℂ → ℂ} {x₀ : ℂ} {R : ℝ}
    (hf : DifferentiableOn ℂ f (ball x₀ R)) :
    ∃ F : ℂ → ℂ, F x₀ = 0 ∧ ∀ z ∈ ball x₀ R, HasDerivAt F (f z) z := by
  let F : ℂ → ℂ := fun z => ∫ t in (0 : ℝ)..1, f (x₀ + (t : ℂ) * (z - x₀)) * (z - x₀)
  refine ⟨F, ?_, ?_⟩
  · simp only [F, sub_self, mul_zero, intervalIntegral.integral_zero]
  · intro z hz
    have hdz : dist z x₀ < R := mem_ball.mp hz
    set r : ℝ := (dist z x₀ + R) / 2
    have hdz_lt_r : dist z x₀ < r := by dsimp only [r]; linarith
    have hr_lt_R : r < R := by dsimp only [r]; linarith
    have hr_pos : 0 < r := lt_of_le_of_lt dist_nonneg hdz_lt_r
    have hsub : closedBall x₀ r ⊆ ball x₀ R := closedBall_subset_ball hr_lt_R
    have hf_cont : ContinuousOn f (closedBall x₀ r) := hf.continuousOn.mono hsub
    have hf'_diff : DifferentiableOn ℂ (deriv f) (ball x₀ R) := hf.deriv isOpen_ball
    have hf'_cont : ContinuousOn (deriv f) (closedBall x₀ r) := hf'_diff.continuousOn.mono hsub
    obtain ⟨M₁, hM₁⟩ := (isCompact_closedBall x₀ r).exists_bound_of_continuousOn hf_cont
    obtain ⟨M₂, hM₂⟩ := (isCompact_closedBall x₀ r).exists_bound_of_continuousOn hf'_cont
    set M : ℝ := max (max M₁ M₂) 0
    have hM0 : 0 ≤ M := le_max_right _ _
    have hM1 : ∀ w ∈ closedBall x₀ r, ‖f w‖ ≤ M := fun w hw =>
      (hM₁ w hw).trans ((le_max_left _ _).trans (le_max_left _ _))
    have hM2 : ∀ w ∈ closedBall x₀ r, ‖deriv f w‖ ≤ M := fun w hw =>
      (hM₂ w hw).trans ((le_max_right _ _).trans (le_max_left _ _))
    set s : Set ℂ := closedBall x₀ r
    have hs_nhds : s ∈ 𝓝 z := closedBall_mem_nhds_of_mem hdz_lt_r
    let K : ℂ → ℝ → ℂ := fun w t => f (x₀ + (t : ℂ) * (w - x₀)) * (w - x₀)
    let K' : ℂ → ℝ → ℂ := fun w t =>
      deriv f (x₀ + (t : ℂ) * (w - x₀)) * (t : ℂ) * (w - x₀) + f (x₀ + (t : ℂ) * (w - x₀))
    have hmem_seg : ∀ w ∈ s, ∀ t ∈ Icc (0 : ℝ) 1, x₀ + (t : ℂ) * (w - x₀) ∈ closedBall x₀ r := by
      intro w hw t ht
      rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg ht.1]
      have hw' : ‖w - x₀‖ ≤ r := by
        dsimp only [s] at hw
        simpa only [mem_closedBall, dist_eq_norm] using hw
      calc t * ‖w - x₀‖ ≤ 1 * r := mul_le_mul ht.2 hw' (norm_nonneg _) zero_le_one
        _ = r := one_mul r
    have hK_cont : ∀ w ∈ s, ContinuousOn (K w) (Icc (0 : ℝ) 1) := by
      intro w hw
      have hc1 : ContinuousOn (fun t : ℝ => x₀ + (t : ℂ) * (w - x₀)) (Icc (0 : ℝ) 1) :=
        (continuous_const.add ((Complex.continuous_ofReal).mul continuous_const)).continuousOn
      exact (hf_cont.comp hc1 (fun t ht => hmem_seg w hw t ht)).mul continuousOn_const
    have hK'_cont : ContinuousOn (K' z) (Icc (0 : ℝ) 1) := by
      have hc1 : ContinuousOn (fun t : ℝ => x₀ + (t : ℂ) * (z - x₀)) (Icc (0 : ℝ) 1) :=
        (continuous_const.add ((Complex.continuous_ofReal).mul continuous_const)).continuousOn
      have h1 := (hf'_cont.comp hc1 (fun t ht => hmem_seg z (mem_closedBall.mpr hdz_lt_r.le) t ht)).mul
        Complex.continuous_ofReal.continuousOn
      have h2 := h1.mul (continuousOn_const (c := z - x₀))
      have h3 := hf_cont.comp hc1 (fun t ht => hmem_seg z (mem_closedBall.mpr hdz_lt_r.le) t ht)
      exact h2.add h3
    have hF_meas : ∀ᶠ w in 𝓝 z,
        MeasureTheory.AEStronglyMeasurable (K w) (MeasureTheory.volume.restrict (Ioc (0 : ℝ) 1)) := by
      filter_upwards [hs_nhds] with w hw
      exact ((hK_cont w hw).mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
    have hF_int : MeasureTheory.Integrable (K z) (MeasureTheory.volume.restrict (Ioc (0 : ℝ) 1)) :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
        ((hK_cont z (mem_closedBall.mpr hdz_lt_r.le)).intervalIntegrable_of_Icc zero_le_one)
    have hF'_meas : MeasureTheory.AEStronglyMeasurable (K' z)
        (MeasureTheory.volume.restrict (Ioc (0 : ℝ) 1)) :=
      (hK'_cont.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
    have h_bound : ∀ᵐ t ∂(MeasureTheory.volume.restrict (Ioc (0 : ℝ) 1)),
        ∀ w ∈ s, ‖K' w t‖ ≤ M * r + M := by
      filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioc] with t ht w hw
      have ht_icc : t ∈ Icc (0 : ℝ) 1 := Ioc_subset_Icc_self ht
      have hpt := hmem_seg w hw t ht_icc
      have hw' : ‖w - x₀‖ ≤ r := by
        dsimp only [s] at hw
        simpa only [mem_closedBall, dist_eq_norm] using hw
      have h1 : ‖deriv f (x₀ + (t : ℂ) * (w - x₀)) * (t : ℂ) * (w - x₀)‖ ≤ M * r := by
        rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht_icc.1]
        have hm1 : ‖deriv f (x₀ + (t : ℂ) * (w - x₀))‖ * t ≤ M * 1 :=
          mul_le_mul (hM2 _ hpt) ht_icc.2 ht_icc.1 hM0
        rw [mul_one] at hm1
        exact mul_le_mul hm1 hw' (norm_nonneg _) hM0
      exact (norm_add_le _ _).trans (add_le_add h1 (hM1 _ hpt))
    have h_bound_int : MeasureTheory.Integrable (fun _ : ℝ => M * r + M)
        (MeasureTheory.volume.restrict (Ioc (0 : ℝ) 1)) :=
      MeasureTheory.integrable_const _
    have h_diff : ∀ᵐ t ∂(MeasureTheory.volume.restrict (Ioc (0 : ℝ) 1)),
        ∀ w ∈ s, HasDerivAt (fun u => K u t) (K' w t) w := by
      filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioc] with t ht w hw
      have hpt : x₀ + (t : ℂ) * (w - x₀) ∈ ball x₀ R := hsub (hmem_seg w hw t (Ioc_subset_Icc_self ht))
      have hlin : HasDerivAt (fun u : ℂ => x₀ + (t : ℂ) * (u - x₀)) (t : ℂ) w := by
        have h1 : HasDerivAt (fun u : ℂ => u - x₀) 1 w := (hasDerivAt_id w).sub_const x₀
        have h2 : HasDerivAt (fun u : ℂ => (t : ℂ) * (u - x₀)) ((t : ℂ) * 1) w := h1.const_mul (t : ℂ)
        simpa only [mul_one] using h2.const_add x₀
      have hcomp : HasDerivAt (fun u : ℂ => f (x₀ + (t : ℂ) * (u - x₀)))
          (deriv f (x₀ + (t : ℂ) * (w - x₀)) * (t : ℂ)) w :=
        ((hf.differentiableAt (isOpen_ball.mem_nhds hpt)).hasDerivAt).comp w hlin
      have hmul := hcomp.mul ((hasDerivAt_id w).sub_const x₀)
      change HasDerivAt (fun u => K u t)
        (deriv f (x₀ + (t : ℂ) * (w - x₀)) * (t : ℂ) * (w - x₀) +
          f (x₀ + (t : ℂ) * (w - x₀)) * 1) w at hmul
      simpa only [K', mul_one] using hmul
    have hderiv_int := (hasDerivAt_integral_of_dominated_loc_of_deriv_le hs_nhds hF_meas hF_int
      hF'_meas h_bound h_bound_int h_diff).2
    have hFeq : F = fun w => ∫ t in Ioc (0 : ℝ) 1, K w t := by
      ext w
      exact intervalIntegral.integral_of_le zero_le_one
    rw [hFeq]
    have hftc : (∫ t in Ioc (0 : ℝ) 1, K' z t) = f z := by
      rw [← intervalIntegral.integral_of_le zero_le_one]
      have hder_t : ∀ t ∈ uIcc (0 : ℝ) 1,
          HasDerivAt (fun s : ℝ => (s : ℂ) * f (x₀ + (s : ℂ) * (z - x₀))) (K' z t) t := by
        intro t ht
        rw [Set.uIcc_of_le zero_le_one] at ht
        have hpt : x₀ + (t : ℂ) * (z - x₀) ∈ ball x₀ R :=
          hsub (hmem_seg z (mem_closedBall.mpr hdz_lt_r.le) t ht)
        have hofReal : HasDerivAt (fun s : ℝ => (s : ℂ)) 1 t := Complex.ofRealCLM.hasDerivAt
        have hlin : HasDerivAt (fun s : ℝ => x₀ + (s : ℂ) * (z - x₀)) (z - x₀) t := by
          simpa only [one_mul] using (hofReal.mul_const (z - x₀)).const_add x₀
        have hf_at : HasDerivAt f (deriv f (x₀ + (t : ℂ) * (z - x₀))) (x₀ + (t : ℂ) * (z - x₀)) :=
          (hf.differentiableAt (isOpen_ball.mem_nhds hpt)).hasDerivAt
        have hcomp : HasDerivAt (fun s : ℝ => f (x₀ + (s : ℂ) * (z - x₀)))
            (deriv f (x₀ + (t : ℂ) * (z - x₀)) * (z - x₀)) t := by
          have hC : HasDerivAt (fun u : ℂ => f (x₀ + u * (z - x₀)))
              (deriv f (x₀ + (t : ℂ) * (z - x₀)) * (z - x₀)) (t : ℂ) :=
            hf_at.comp (t : ℂ) (by
              simpa only [one_mul] using ((hasDerivAt_id' (t : ℂ)).mul_const (z - x₀)).const_add x₀)
          exact hC.comp_ofReal
        have hprod := hofReal.mul hcomp
        change HasDerivAt (fun s : ℝ => (s : ℂ) * f (x₀ + (s : ℂ) * (z - x₀)))
          (1 * f (x₀ + (t : ℂ) * (z - x₀)) +
            (t : ℂ) * (deriv f (x₀ + (t : ℂ) * (z - x₀)) * (z - x₀))) t at hprod
        convert hprod using 1
        dsimp only [K']
        ring
      have hK'_int : IntervalIntegrable (K' z) MeasureTheory.volume 0 1 :=
        hK'_cont.intervalIntegrable_of_Icc zero_le_one
      have heval := intervalIntegral.integral_eq_sub_of_hasDerivAt hder_t hK'_int
      simpa only [Complex.ofReal_one, one_mul, add_sub_cancel, Complex.ofReal_zero, zero_mul,
        sub_zero] using heval
    rwa [hftc] at hderiv_int

private lemma holo_log {g : ℂ → ℂ} {x₀ : ℂ} {R : ℝ} (hR : 0 < R)
    (hg : DifferentiableOn ℂ g (ball x₀ R)) (hnz : ∀ z ∈ ball x₀ R, g z ≠ 0) :
    ∃ L : ℂ → ℂ, DifferentiableOn ℂ L (ball x₀ R) ∧ ∀ z ∈ ball x₀ R, Complex.exp (L z) = g z := by
  have hq : DifferentiableOn ℂ (fun z => deriv g z / g z) (ball x₀ R) :=
    (hg.deriv isOpen_ball).div hg hnz
  obtain ⟨F, hF0, hFder⟩ := holo_primitive hq
  let L : ℂ → ℂ := fun z => Complex.log (g x₀) + F z
  have hLder : ∀ z ∈ ball x₀ R, HasDerivAt L (deriv g z / g z) z := fun z hz =>
    (hFder z hz).const_add _
  have hLdiff : DifferentiableOn ℂ L (ball x₀ R) := fun z hz =>
    (hLder z hz).differentiableAt.differentiableWithinAt
  have hconst_der : ∀ z ∈ ball x₀ R, HasDerivAt (fun w => g w * Complex.exp (-L w)) 0 z := by
    intro z hz
    have hgz := (hg.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt
    have hexp := ((hLder z hz).neg).cexp
    have hmul := hgz.mul hexp
    change HasDerivAt (fun w => g w * Complex.exp (-L w))
      (deriv g z * Complex.exp (-L z) + g z * (Complex.exp (-L z) * -(deriv g z / g z))) z at hmul
    have hzero : deriv g z * Complex.exp (-L z) + g z * (Complex.exp (-L z) * -(deriv g z / g z)) = 0 := by
      have hnz' := hnz z hz
      field_simp [hnz']
      ring
    rwa [hzero] at hmul
  have hconst : ∀ z ∈ ball x₀ R, g z * Complex.exp (-L z) = g x₀ * Complex.exp (-L x₀) := by
    intro z hz
    exact (convex_ball x₀ R).is_const_of_fderivWithin_eq_zero
      (fun w hw => (hconst_der w hw).differentiableAt.differentiableWithinAt)
      (fun w hw => by
        rw [(hconst_der w hw).hasFDerivAt.hasFDerivWithinAt.fderivWithin (isOpen_ball.uniqueDiffOn w hw)]
        ext
        simp only [ContinuousLinearMap.toSpanSingleton_apply, smul_zero]
        rfl)
      hz (mem_ball_self hR)
  refine ⟨L, hLdiff, fun z hz => ?_⟩
  have h1 := hconst z hz
  have hLx0 : g x₀ * Complex.exp (-L x₀) = 1 := by
    dsimp only [L]
    rw [hF0, add_zero, Complex.exp_neg, Complex.exp_log (hnz x₀ (mem_ball_self hR)),
      mul_inv_cancel₀ (hnz x₀ (mem_ball_self hR))]
  rw [hLx0, Complex.exp_neg] at h1
  have hexp_ne : Complex.exp (L z) ≠ 0 := Complex.exp_ne_zero _
  calc Complex.exp (L z) = (g z * (Complex.exp (L z))⁻¹) * Complex.exp (L z) := by rw [h1, one_mul]
    _ = g z := by rw [mul_assoc, inv_mul_cancel₀ hexp_ne, mul_one]

-- Section 2: Two-net of integer cosh-squared points in ℂ

private lemma half_exp_sq_step (t : ℝ) (ht : 0 ≤ t) :
    1 < ((Real.exp (t + 1) + Real.exp (-(t + 1))) / 2) ^ 2 -
      ((Real.exp t + Real.exp (-t)) / 2) ^ 2 := by
  have he1 : (5 / 2 : ℝ) ≤ Real.exp 1 := by
    have h := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 1) 3
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h
    norm_num at h
    linarith
  have he2 : (25 / 4 : ℝ) ≤ Real.exp 2 := by
    rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
    nlinarith
  have hpos : 1 ≤ Real.exp (2 * t) := Real.one_le_exp (by linarith)
  have hinv : Real.exp (-(2 * t)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hinv_pos : 0 < Real.exp (-(2 * t)) := Real.exp_pos _
  have hinv2_pos : 0 < Real.exp (-2) := Real.exp_pos _
  have hid : ((Real.exp (t + 1) + Real.exp (-(t + 1))) / 2) ^ 2 -
      ((Real.exp t + Real.exp (-t)) / 2) ^ 2 =
      (Real.exp (2 * t) * (Real.exp 2 - 1) - Real.exp (-(2 * t)) * (1 - Real.exp (-2))) / 4 := by
    have h1 : Real.exp (t + 1) ^ 2 = Real.exp (2 * t) * Real.exp 2 := by
      rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; ring
    have h2 : Real.exp (-(t + 1)) ^ 2 = Real.exp (-(2 * t)) * Real.exp (-2) := by
      rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; ring
    have h3 : Real.exp t ^ 2 = Real.exp (2 * t) := by rw [← Real.exp_nat_mul]; push_cast; rfl
    have h4 : Real.exp (-t) ^ 2 = Real.exp (-(2 * t)) := by rw [← Real.exp_nat_mul]; push_cast; congr 1; ring
    have h5 : Real.exp (t + 1) * Real.exp (-(t + 1)) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have h6 : Real.exp t * Real.exp (-t) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    linear_combination (h1 + h2 + 2 * h5 - h3 - h4 - 2 * h6) / 4
  rw [hid]
  have hbig : (21 / 4 : ℝ) ≤ Real.exp (2 * t) * (Real.exp 2 - 1) := by nlinarith
  have hsmall : Real.exp (-(2 * t)) * (1 - Real.exp (-2)) ≤ 1 := by nlinarith
  linarith

private lemma exists_real_cosh_sq_int (x : ℝ) :
    ∃ (x₀ : ℝ) (m : ℕ), |x₀ - x| ≤ 1 ∧ ((Real.exp x₀ + Real.exp (-x₀)) / 2) ^ 2 = (m : ℝ) := by
  let f : ℝ → ℝ := fun t => ((Real.exp t + Real.exp (-t)) / 2) ^ 2
  have hf_cont : Continuous f := by
    dsimp only [f]
    fun_prop
  set t : ℝ := |x|
  have ht0 : 0 ≤ t := abs_nonneg x
  have hstep : f t + 1 < f (t + 1) := by
    have h := half_exp_sq_step t ht0
    dsimp only [f]
    linarith
  set m : ℕ := ⌈f t⌉₊
  have hm1 : f t ≤ (m : ℝ) := Nat.le_ceil (f t)
  have hm2 : (m : ℝ) ≤ f (t + 1) := by
    have hf0 : 0 ≤ f t := sq_nonneg _
    have hceil : (m : ℝ) < f t + 1 := Nat.ceil_lt_add_one hf0
    linarith
  obtain ⟨u, hu_mem, hu_eq⟩ := intermediate_value_Icc (by linarith : t ≤ t + 1)
    hf_cont.continuousOn ⟨hm1, hm2⟩
  by_cases hx : 0 ≤ x
  · refine ⟨u, m, ?_, hu_eq⟩
    have ht_eq : t = x := abs_of_nonneg hx
    rw [abs_le]
    constructor <;> linarith [hu_mem.1, hu_mem.2]
  · refine ⟨-u, m, ?_, ?_⟩
    · have ht_eq : t = -x := abs_of_neg (lt_of_not_ge hx)
      rw [abs_le]
      constructor <;> linarith [hu_mem.1, hu_mem.2]
    · have : f (-u) = f u := by dsimp only [f]; rw [neg_neg, add_comm]
      exact this.trans hu_eq

private lemma exists_real_sinh_sq_int (x : ℝ) :
    ∃ (x₀ : ℝ) (m : ℕ), |x₀ - x| ≤ 1 ∧ ((Real.exp x₀ - Real.exp (-x₀)) / 2) ^ 2 = (m : ℝ) := by
  let g : ℝ → ℝ := fun t => ((Real.exp t - Real.exp (-t)) / 2) ^ 2
  have hg_cont : Continuous g := by
    dsimp only [g]
    fun_prop
  have hdiff : ∀ s : ℝ, ((Real.exp s + Real.exp (-s)) / 2) ^ 2 - g s = 1 := by
    intro s
    have h1 : Real.exp s * Real.exp (-s) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    dsimp only [g]
    linear_combination h1
  set t : ℝ := |x|
  have ht0 : 0 ≤ t := abs_nonneg x
  have hstep : g t + 1 < g (t + 1) := by
    have h := half_exp_sq_step t ht0
    have h1 := hdiff t
    have h2 := hdiff (t + 1)
    linarith
  set m : ℕ := ⌈g t⌉₊
  have hm1 : g t ≤ (m : ℝ) := Nat.le_ceil (g t)
  have hm2 : (m : ℝ) ≤ g (t + 1) := by
    have hg0 : 0 ≤ g t := sq_nonneg _
    have hceil : (m : ℝ) < g t + 1 := Nat.ceil_lt_add_one hg0
    linarith
  obtain ⟨u, hu_mem, hu_eq⟩ := intermediate_value_Icc (by linarith : t ≤ t + 1)
    hg_cont.continuousOn ⟨hm1, hm2⟩
  by_cases hx : 0 ≤ x
  · refine ⟨u, m, ?_, hu_eq⟩
    have ht_eq : t = x := abs_of_nonneg hx
    rw [abs_le]
    constructor <;> linarith [hu_mem.1, hu_mem.2]
  · refine ⟨-u, m, ?_, ?_⟩
    · have ht_eq : t = -x := abs_of_neg (lt_of_not_ge hx)
      rw [abs_le]
      constructor <;> linarith [hu_mem.1, hu_mem.2]
    · have : g (-u) = g u := by dsimp only [g]; rw [neg_neg]; ring
      exact this.trans hu_eq

private lemma exists_int_cosh_sq_near (z : ℂ) :
    ∃ p : ℂ, dist p z < 2 ∧ ∃ m : ℤ, ((Complex.exp p + Complex.exp (-p)) / 2) ^ 2 = (m : ℂ) := by
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hpi_le : Real.pi ≤ 4 := Real.pi_le_four
  set k : ℤ := ⌊z.im / (Real.pi / 2) + 1 / 2⌋
  have hk_dist : |k * (Real.pi / 2) - z.im| ≤ Real.pi / 4 := by
    have h1 : (k : ℝ) ≤ z.im / (Real.pi / 2) + 1 / 2 := Int.floor_le _
    have h2 : z.im / (Real.pi / 2) + 1 / 2 < (k : ℝ) + 1 := Int.lt_floor_add_one _
    have hpi2 : 0 < Real.pi / 2 := by linarith
    have h1' : (k : ℝ) * (Real.pi / 2) ≤ z.im + Real.pi / 4 := by
      have := (mul_le_mul_of_nonneg_right h1 hpi2.le)
      rw [add_mul, div_mul_cancel₀ _ hpi2.ne'] at this
      linarith
    have h2' : z.im - Real.pi / 4 < (k : ℝ) * (Real.pi / 2) := by
      have := (mul_lt_mul_of_pos_right h2 hpi2)
      rw [add_mul, div_mul_cancel₀ _ hpi2.ne'] at this
      linarith
    rw [abs_le]
    constructor <;> linarith
  have hdist_of_coords : ∀ x₀ : ℝ, |x₀ - z.re| ≤ 1 →
      dist (⟨x₀, k * (Real.pi / 2)⟩ : ℂ) z < 2 := by
    intro x₀ hx₀
    rw [Complex.dist_eq, Complex.norm_def]
    have hsq : Complex.normSq (⟨x₀, (k : ℝ) * (Real.pi / 2)⟩ - z) < 4 := by
      rw [Complex.normSq_apply]
      simp only [Complex.sub_re, Complex.sub_im]
      have h1 : (x₀ - z.re) ^ 2 ≤ 1 := by
        rw [← sq_abs]; nlinarith [abs_nonneg (x₀ - z.re)]
      have h2 : ((k : ℝ) * (Real.pi / 2) - z.im) ^ 2 ≤ 1 := by
        rw [← sq_abs]
        have hle : |(k : ℝ) * (Real.pi / 2) - z.im| ≤ 1 := le_trans hk_dist (by linarith)
        nlinarith [abs_nonneg ((k : ℝ) * (Real.pi / 2) - z.im)]
      nlinarith
    calc Real.sqrt (Complex.normSq (⟨x₀, (k : ℝ) * (Real.pi / 2)⟩ - z))
        < Real.sqrt 4 := Real.sqrt_lt_sqrt (Complex.normSq_nonneg _) hsq
      _ = 2 := by norm_num
  rcases Int.even_or_odd k with ⟨q, hq⟩ | ⟨q, hq⟩
  · obtain ⟨x₀, m, hx₀, hm⟩ := exists_real_cosh_sq_int z.re
    refine ⟨⟨x₀, k * (Real.pi / 2)⟩, hdist_of_coords x₀ hx₀, (m : ℤ), ?_⟩
    have hp : (⟨x₀, (k : ℝ) * (Real.pi / 2)⟩ : ℂ) = (x₀ : ℂ) + (q : ℂ) * (Real.pi : ℂ) * I := by
      apply Complex.ext
      · simp only [Complex.add_re, Complex.ofReal_re, Complex.ofReal_im, Complex.mul_re,
          Complex.mul_im, Complex.intCast_re, Complex.intCast_im, Complex.I_re, Complex.I_im]
        ring
      · simp only [Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.mul_re,
          Complex.mul_im, Complex.intCast_re, Complex.intCast_im, Complex.I_re, Complex.I_im, hq]
        push_cast; ring
    rw [hp, neg_add, Complex.exp_add, Complex.exp_add]
    have hqi : Complex.exp ((q : ℂ) * (Real.pi : ℂ) * I) ^ 2 = 1 := by
      rw [← Complex.exp_nat_mul]
      have : (2 : ℕ) * ((q : ℂ) * (Real.pi : ℂ) * I) = (q : ℂ) * (2 * Real.pi * I) := by
        push_cast; ring
      rw [this, Complex.exp_int_mul_two_pi_mul_I]
    have hqneg : Complex.exp (-((q : ℂ) * (Real.pi : ℂ) * I)) =
        Complex.exp ((q : ℂ) * (Real.pi : ℂ) * I) := by
      rw [Complex.exp_neg]
      apply inv_eq_of_mul_eq_one_right
      simpa only [sq] using hqi
    rw [hqneg]
    have hfac : ((Complex.exp (x₀ : ℂ) * Complex.exp ((q : ℂ) * (Real.pi : ℂ) * I) +
        Complex.exp (-(x₀ : ℂ)) * Complex.exp ((q : ℂ) * (Real.pi : ℂ) * I)) / 2) ^ 2 =
        Complex.exp ((q : ℂ) * (Real.pi : ℂ) * I) ^ 2 *
          ((Complex.exp (x₀ : ℂ) + Complex.exp (-(x₀ : ℂ))) / 2) ^ 2 := by ring
    rw [hfac, hqi, one_mul, ← Complex.ofReal_neg, ← Complex.ofReal_exp, ← Complex.ofReal_exp,
      ← Complex.ofReal_add, ← Complex.ofReal_ofNat, ← Complex.ofReal_div, ← Complex.ofReal_pow, hm]
    simp only [Complex.ofReal_natCast, Int.cast_natCast]
  · obtain ⟨x₀, m, hx₀, hm⟩ := exists_real_sinh_sq_int z.re
    refine ⟨⟨x₀, k * (Real.pi / 2)⟩, hdist_of_coords x₀ hx₀, -(m : ℤ), ?_⟩
    have hp : (⟨x₀, (k : ℝ) * (Real.pi / 2)⟩ : ℂ) =
        (x₀ : ℂ) + ((q : ℂ) * (Real.pi : ℂ) * I + (Real.pi / 2 : ℂ) * I) := by
      apply Complex.ext
      · simp only [Complex.add_re, Complex.ofReal_re, Complex.ofReal_im, Complex.mul_re,
          Complex.mul_im, Complex.intCast_re, Complex.intCast_im, Complex.div_ofNat_re,
          Complex.div_ofNat_im, Complex.I_re, Complex.I_im]
        ring
      · simp only [Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.mul_re,
          Complex.mul_im, Complex.intCast_re, Complex.intCast_im, Complex.div_ofNat_re,
          Complex.div_ofNat_im, Complex.I_re, Complex.I_im, hq]
        push_cast; ring
    have hqi : Complex.exp ((q : ℂ) * (Real.pi : ℂ) * I) ^ 2 = 1 := by
      rw [← Complex.exp_nat_mul]
      have : (2 : ℕ) * ((q : ℂ) * (Real.pi : ℂ) * I) = (q : ℂ) * (2 * Real.pi * I) := by
        push_cast; ring
      rw [this, Complex.exp_int_mul_two_pi_mul_I]
    have hpi2 : Complex.exp ((Real.pi / 2 : ℂ) * I) = I := Complex.exp_pi_div_two_mul_I
    have hq_exp : Complex.exp ((q : ℂ) * (Real.pi : ℂ) * I + (Real.pi / 2 : ℂ) * I) =
        Complex.exp ((q : ℂ) * (Real.pi : ℂ) * I) * I := by rw [Complex.exp_add, hpi2]
    have hq_neg : Complex.exp (-((q : ℂ) * (Real.pi : ℂ) * I + (Real.pi / 2 : ℂ) * I)) =
        -(Complex.exp ((q : ℂ) * (Real.pi : ℂ) * I) * I) := by
      rw [Complex.exp_neg, hq_exp, mul_inv]
      have hqinv : (Complex.exp ((q : ℂ) * (Real.pi : ℂ) * I))⁻¹ =
          Complex.exp ((q : ℂ) * (Real.pi : ℂ) * I) :=
        inv_eq_of_mul_eq_one_right (by simpa only [sq] using hqi)
      rw [hqinv, Complex.inv_I]
      ring
    rw [hp, neg_add, Complex.exp_add (x₀ : ℂ), Complex.exp_add (-(x₀ : ℂ)), hq_exp, hq_neg]
    have hfac : ((Complex.exp (x₀ : ℂ) * (Complex.exp ((q : ℂ) * (Real.pi : ℂ) * I) * I) +
        Complex.exp (-(x₀ : ℂ)) * -(Complex.exp ((q : ℂ) * (Real.pi : ℂ) * I) * I)) / 2) ^ 2 =
        Complex.exp ((q : ℂ) * (Real.pi : ℂ) * I) ^ 2 * I ^ 2 *
          ((Complex.exp (x₀ : ℂ) - Complex.exp (-(x₀ : ℂ))) / 2) ^ 2 := by ring
    rw [hfac, hqi, Complex.I_sq, one_mul, neg_one_mul, ← Complex.ofReal_neg, ← Complex.ofReal_exp,
      ← Complex.ofReal_exp, ← Complex.ofReal_sub, ← Complex.ofReal_ofNat, ← Complex.ofReal_div,
      ← Complex.ofReal_pow, hm]
    simp only [Complex.ofReal_natCast, Int.cast_neg, Int.cast_natCast]

-- Section 3: Elementary Bloch derivative bound via Cauchy + Banach fixed-point theorem

private lemma bloch_deriv_bound {w : ℂ → ℂ} {z₀ : ℂ} {R : ℝ} (hR : 0 < R)
    (hw : DifferentiableOn ℂ w (ball z₀ R))
    (homit : ∀ c : ℂ, ∃ p ∈ ball c 2, p ∉ w '' ball z₀ R) :
    ‖deriv w z₀‖ ≤ 128 / R := by
  by_contra! hgt
  set R₁ : ℝ := R / 2
  have hR1 : 0 < R₁ := half_pos hR
  have hsub1 : closedBall z₀ R₁ ⊆ ball z₀ R := closedBall_subset_ball (by dsimp only [R₁]; linarith)
  have hw'_diff : DifferentiableOn ℂ (deriv w) (ball z₀ R) := hw.deriv isOpen_ball
  have hw'_cont : ContinuousOn (deriv w) (closedBall z₀ R₁) := hw'_diff.continuousOn.mono hsub1
  let K : ℂ → ℝ := fun z => (R₁ - ‖z - z₀‖) * ‖deriv w z‖
  have hK_cont : ContinuousOn K (closedBall z₀ R₁) :=
    (continuousOn_const.sub (continuous_norm.comp (continuous_id.sub continuous_const)).continuousOn).mul
      hw'_cont.norm
  obtain ⟨ζ, hζ_mem, hζ_max⟩ := (isCompact_closedBall z₀ R₁).exists_isMaxOn
    (nonempty_closedBall.mpr hR1.le) hK_cont
  set M : ℝ := K ζ
  have hM_gt : 64 < M := by
    have h0 : K z₀ ≤ M := hζ_max (mem_closedBall_self hR1.le)
    have hKz0 : K z₀ = R₁ * ‖deriv w z₀‖ := by simp only [K, sub_self, norm_zero, sub_zero]
    have h64 : 64 < R₁ * ‖deriv w z₀‖ := by
      dsimp only [R₁]
      have := mul_lt_mul_of_pos_left hgt hR
      rw [mul_div_cancel₀ _ hR.ne'] at this
      linarith
    linarith
  have hζ_norm_lt : ‖ζ - z₀‖ < R₁ := by
    by_contra! hge
    have hle : R₁ - ‖ζ - z₀‖ ≤ 0 := by linarith
    have hK_le : K ζ ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hle (norm_nonneg _)
    linarith
  set ρ : ℝ := (R₁ - ‖ζ - z₀‖) / 2
  have hρ : 0 < ρ := by dsimp only [ρ]; linarith
  have hdwζ_pos : 0 < ‖deriv w ζ‖ := by
    by_contra! hle
    have h0 : ‖deriv w ζ‖ = 0 := le_antisymm hle (norm_nonneg _)
    have hM0 : M = 0 := by dsimp only [M, K]; rw [h0, mul_zero]
    linarith
  have hM_eq : M = 2 * ρ * ‖deriv w ζ‖ := by dsimp only [M, K, ρ]; ring
  have hsub_ρ : closedBall ζ ρ ⊆ closedBall z₀ R₁ := by
    intro z hz
    rw [mem_closedBall, dist_eq_norm] at hz ⊢
    have htri : ‖z - z₀‖ ≤ ‖z - ζ‖ + ‖ζ - z₀‖ := by
      simpa only [sub_add_sub_cancel] using norm_add_le (z - ζ) (ζ - z₀)
    dsimp only [ρ] at hz
    linarith
  have hbound_ρ : ∀ z ∈ closedBall ζ ρ, ‖deriv w z‖ ≤ 2 * ‖deriv w ζ‖ := by
    intro z hz
    have hKz : K z ≤ M := hζ_max (hsub_ρ hz)
    have hz_dist : ‖z - z₀‖ ≤ ‖z - ζ‖ + ‖ζ - z₀‖ := by
      simpa only [sub_add_sub_cancel] using norm_add_le (z - ζ) (ζ - z₀)
    have hρ_le : ρ ≤ R₁ - ‖z - z₀‖ := by
      have hz' : ‖z - ζ‖ ≤ ρ := by simpa only [mem_closedBall, dist_eq_norm] using hz
      dsimp only [ρ] at hz' ⊢
      linarith
    have hmul : ρ * ‖deriv w z‖ ≤ 2 * ρ * ‖deriv w ζ‖ := by
      calc ρ * ‖deriv w z‖ ≤ (R₁ - ‖z - z₀‖) * ‖deriv w z‖ :=
            mul_le_mul_of_nonneg_right hρ_le (norm_nonneg _)
        _ = K z := rfl
        _ ≤ M := hKz
        _ = 2 * ρ * ‖deriv w ζ‖ := hM_eq
    nlinarith
  have hddw : ∀ z ∈ closedBall ζ (ρ / 4), ‖deriv (deriv w) z‖ ≤ 4 / ρ * ‖deriv w ζ‖ := by
    intro z hz
    have hball_sub : closedBall z (ρ / 2) ⊆ closedBall ζ ρ := by
      intro u hu
      rw [mem_closedBall] at hz hu ⊢
      linarith [dist_triangle u z ζ]
    have hdc : DiffContOnCl ℂ (deriv w) (ball z (ρ / 2)) :=
      ⟨hw'_diff.mono (ball_subset_closedBall.trans (hball_sub.trans (hsub_ρ.trans hsub1))),
        hw'_cont.mono (by
          rw [closure_ball z (half_pos hρ).ne']
          exact hball_sub.trans hsub_ρ)⟩
    have hcauchy := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (half_pos hρ) hdc
      (fun u hu => hbound_ρ u (hball_sub (sphere_subset_closedBall hu)))
    have hdiv : 2 * ‖deriv w ζ‖ / (ρ / 2) = 4 / ρ * ‖deriv w ζ‖ := by field_simp [hρ.ne']; ring
    rwa [hdiv] at hcauchy
  set r₂ : ℝ := ρ / 8
  have hr2 : 0 < r₂ := by dsimp only [r₂]; linarith
  have hlip_dw : ∀ z ∈ closedBall ζ r₂, ‖deriv w z - deriv w ζ‖ ≤ (1 / 2) * ‖deriv w ζ‖ := by
    intro z hz
    have hsub2 : closedBall ζ r₂ ⊆ closedBall ζ (ρ / 4) :=
      closedBall_subset_closedBall (by dsimp only [r₂]; linarith)
    have hmv := (convex_closedBall ζ r₂).norm_image_sub_le_of_norm_deriv_le
      (fun u hu => hw'_diff.differentiableAt (isOpen_ball.mem_nhds (hsub1 (hsub_ρ (closedBall_subset_closedBall (by dsimp only [r₂]; linarith) hu)))))
      (fun u hu => hddw u (hsub2 hu))
      (mem_closedBall_self hr2.le) hz
    have hdist : ‖z - ζ‖ ≤ r₂ := by simpa only [mem_closedBall, dist_eq_norm] using hz
    calc ‖deriv w z - deriv w ζ‖ ≤ (4 / ρ * ‖deriv w ζ‖) * ‖z - ζ‖ := hmv
      _ ≤ (4 / ρ * ‖deriv w ζ‖) * r₂ := mul_le_mul_of_nonneg_left hdist (by positivity)
      _ = (1 / 2) * ‖deriv w ζ‖ := by dsimp only [r₂]; field_simp [hρ.ne']; ring
  obtain ⟨y, hy_ball, hy_not⟩ := homit (w ζ)
  apply hy_not
  have hy_lt : ‖y - w ζ‖ < (1 / 2) * r₂ * ‖deriv w ζ‖ := by
    have hrad : 2 < (1 / 2) * r₂ * ‖deriv w ζ‖ := by
      have : (1 / 2) * r₂ * ‖deriv w ζ‖ = M / 32 := by rw [hM_eq]; dsimp only [r₂]; ring
      linarith
    exact lt_trans (by simpa only [mem_ball, dist_eq_norm] using hy_ball) hrad
  let T : ℂ → ℂ := fun z => z + (y - w z) / deriv w ζ
  have hdwζ_ne : deriv w ζ ≠ 0 := norm_ne_zero_iff.mp hdwζ_pos.ne'
  have hT_deriv : ∀ z ∈ closedBall ζ r₂, HasDerivAt T (1 - deriv w z / deriv w ζ) z := by
    intro z hz
    have hsub_ball : z ∈ ball z₀ R :=
      hsub1 (hsub_ρ (closedBall_subset_closedBall (by dsimp only [r₂]; linarith) hz))
    have hwz := (hw.differentiableAt (isOpen_ball.mem_nhds hsub_ball)).hasDerivAt
    have h1 : HasDerivAt (fun u => (y - w u) / deriv w ζ) (-(deriv w z) / deriv w ζ) z :=
      (hwz.const_sub y).div_const (deriv w ζ)
    have h2 := (hasDerivAt_id z).add h1
    change HasDerivAt T (1 + -(deriv w z) / deriv w ζ) z at h2
    convert h2 using 1
    ring
  have hT_lip : ∀ u ∈ closedBall ζ r₂, ∀ v ∈ closedBall ζ r₂,
      dist (T u) (T v) ≤ (1 / 2 : ℝ) * dist u v := by
    intro u hu v hv
    rw [dist_eq_norm, dist_eq_norm]
    have hmv := (convex_closedBall ζ r₂).norm_image_sub_le_of_norm_deriv_le
      (fun z hz => (hT_deriv z hz).differentiableAt)
      (fun z hz => by
        rw [(hT_deriv z hz).deriv]
        have heq : 1 - deriv w z / deriv w ζ = (deriv w ζ - deriv w z) / deriv w ζ := by
          field_simp [hdwζ_ne]
        rw [heq, norm_div, norm_sub_rev]
        exact (div_le_iff₀ hdwζ_pos).mpr (hlip_dw z hz))
      hv hu
    exact hmv
  have hT_maps : MapsTo T (closedBall ζ r₂) (closedBall ζ r₂) := by
    intro z hz
    rw [mem_closedBall] at hz ⊢
    have h1 := hT_lip z hz ζ (mem_closedBall_self hr2.le)
    have h2 : dist (T ζ) ζ < r₂ / 2 := by
      rw [dist_eq_norm]
      simp only [T, add_sub_cancel_left, norm_div]
      exact (div_lt_iff₀ hdwζ_pos).mpr (by linarith)
    have htri := dist_triangle (T z) (T ζ) ζ
    linarith
  have hcontr : ContractingWith (1 / 2 : NNReal) (hT_maps.restrict T _ _) := by
    refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun u v => ?_⟩
    change dist (T u.1) (T v.1) ≤ ((1 / 2 : NNReal) : ℝ) * dist u.1 v.1
    simpa only [NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat] using hT_lip u.1 u.2 v.1 v.2
  obtain ⟨z_star, hz_star_mem, hz_star_fix, _, _⟩ := hcontr.exists_fixedPoint'
    isClosed_closedBall.isComplete hT_maps (mem_closedBall_self hr2.le)
    (edist_ne_top _ _)
  have hwy : w z_star = y := by
    have hfix : z_star + (y - w z_star) / deriv w ζ = z_star := hz_star_fix
    have hdiv0 : (y - w z_star) / deriv w ζ = 0 := by linear_combination hfix
    have hsub0 : y - w z_star = 0 := (div_eq_zero_iff.mp hdiv0).resolve_right hdwζ_ne
    exact (sub_eq_zero.mp hsub0).symm
  exact ⟨z_star, hsub1 (hsub_ρ (closedBall_subset_closedBall (by dsimp only [r₂]; linarith)
    hz_star_mem)), hwy⟩

-- Section 4: Lifting `g : ball x₀ R → ℂ \ {0, 1}` to `w` with `cosh²(w) = u` and `e^(2πiu) = g`

private lemma holo_lift_unit_omit {g : ℂ → ℂ} {x₀ a₀ : ℂ} {R : ℝ} (hR : 0 < R)
    (hg : DifferentiableOn ℂ g (ball x₀ R))
    (hg0 : ∀ z ∈ ball x₀ R, g z ≠ 0) (hg1 : ∀ z ∈ ball x₀ R, g z ≠ 1) :
    ∃ (u w : ℂ → ℂ),
      DifferentiableOn ℂ w (ball x₀ R) ∧
      (∀ z ∈ ball x₀ R, Complex.exp (2 * Real.pi * I * u z) = g z) ∧
      (∀ z ∈ ball x₀ R, ((Complex.exp (w z) + Complex.exp (-w z)) / 2) ^ 2 = u z) ∧
      (0 ≤ (u a₀).re ∧ (u a₀).re < 1) ∧
      (0 ≤ (w a₀).im ∧ (w a₀).im < 2 * Real.pi) ∧
      (∀ z ∈ ball x₀ R, ∀ m : ℤ, ((Complex.exp (w z) + Complex.exp (-w z)) / 2) ^ 2 ≠ (m : ℂ)) := by
  obtain ⟨Lg, hLg_diff, hLg_exp⟩ := holo_log hR hg hg0
  have h2piI : (2 * (Real.pi : ℂ) * I) ≠ 0 := by
    exact mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) I_ne_zero
  let u₀ : ℂ → ℂ := fun z => Lg z / (2 * Real.pi * I)
  set k : ℤ := ⌊(u₀ a₀).re⌋
  let u : ℂ → ℂ := fun z => u₀ z - (k : ℂ)
  have hu_diff : DifferentiableOn ℂ u (ball x₀ R) :=
    (hLg_diff.div_const _).sub (differentiableOn_const _)
  have hu_exp : ∀ z ∈ ball x₀ R, Complex.exp (2 * Real.pi * I * u z) = g z := by
    intro z hz
    have h1 : 2 * (Real.pi : ℂ) * I * u z = Lg z + (-k : ℤ) * (2 * Real.pi * I) := by
      dsimp only [u, u₀]
      push_cast
      field_simp [h2piI]
      ring
    rw [h1, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one, hLg_exp z hz]
  have hu_not_int : ∀ z ∈ ball x₀ R, ∀ m : ℤ, u z ≠ (m : ℂ) := by
    intro z hz m hm
    apply hg1 z hz
    rw [← hu_exp z hz, hm, mul_comm, Complex.exp_int_mul_two_pi_mul_I]
  have hu_re : 0 ≤ (u a₀).re ∧ (u a₀).re < 1 := by
    have hre : (u a₀).re = (u₀ a₀).re - (k : ℝ) := by
      simp only [u, Complex.sub_re, Complex.intCast_re]
    rw [hre]
    exact ⟨sub_nonneg.mpr (Int.floor_le _), sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one _)⟩
  have hu0 : ∀ z ∈ ball x₀ R, u z ≠ 0 := fun z hz => by
    simpa only [Int.cast_zero] using hu_not_int z hz 0
  have hu1 : ∀ z ∈ ball x₀ R, u z - 1 ≠ 0 := fun z hz h =>
    hu_not_int z hz 1 (by simpa only [Int.cast_one] using sub_eq_zero.mp h)
  obtain ⟨L₁, hL1_diff, hL1_exp⟩ := holo_log hR hu_diff hu0
  obtain ⟨L₂, hL2_diff, hL2_exp⟩ := holo_log hR
    (show DifferentiableOn ℂ (fun z => u z - 1) (ball x₀ R) from hu_diff.sub (differentiableOn_const 1)) hu1
  let s₁ : ℂ → ℂ := fun z => Complex.exp (L₁ z / 2)
  let s₂ : ℂ → ℂ := fun z => Complex.exp (L₂ z / 2)
  have hs1_sq : ∀ z ∈ ball x₀ R, s₁ z ^ 2 = u z := fun z hz => by
    dsimp only [s₁]; rw [← Complex.exp_nat_mul]; push_cast; rw [mul_div_cancel₀ _ two_ne_zero, hL1_exp z hz]
  have hs2_sq : ∀ z ∈ ball x₀ R, s₂ z ^ 2 = u z - 1 := fun z hz => by
    dsimp only [s₂]; rw [← Complex.exp_nat_mul]; push_cast; rw [mul_div_cancel₀ _ two_ne_zero, hL2_exp z hz]
  let h : ℂ → ℂ := fun z => s₁ z + s₂ z
  have hh_diff : DifferentiableOn ℂ h (ball x₀ R) :=
    (hL1_diff.div_const 2).cexp.add (hL2_diff.div_const 2).cexp
  have hh_prod : ∀ z ∈ ball x₀ R, h z * (s₁ z - s₂ z) = 1 := fun z hz => by
    dsimp only [h]
    linear_combination hs1_sq z hz - hs2_sq z hz
  have hh_nz : ∀ z ∈ ball x₀ R, h z ≠ 0 := fun z hz h0 => by
    have := hh_prod z hz; rw [h0, zero_mul] at this; exact zero_ne_one this
  obtain ⟨L₃, hL3_diff, hL3_exp⟩ := holo_log hR hh_diff hh_nz
  set q : ℤ := ⌊(L₃ a₀).im / (2 * Real.pi)⌋
  let w : ℂ → ℂ := fun z => L₃ z - (q : ℂ) * (2 * Real.pi * I)
  have hw_diff : DifferentiableOn ℂ w (ball x₀ R) := hL3_diff.sub (differentiableOn_const _)
  have hw_exp : ∀ z ∈ ball x₀ R, Complex.exp (w z) = h z := fun z hz => by
    dsimp only [w]
    rw [sub_eq_add_neg, show -((q : ℂ) * (2 * Real.pi * I)) = (-q : ℤ) * (2 * Real.pi * I) by
      push_cast; ring, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one, hL3_exp z hz]
  have hw_cosh : ∀ z ∈ ball x₀ R, ((Complex.exp (w z) + Complex.exp (-w z)) / 2) ^ 2 = u z := by
    intro z hz
    rw [Complex.exp_neg, hw_exp z hz]
    have hinv : (h z)⁻¹ = s₁ z - s₂ z := inv_eq_of_mul_eq_one_right (hh_prod z hz)
    rw [hinv]
    have hsum : (h z + (s₁ z - s₂ z)) / 2 = s₁ z := by dsimp only [h]; ring
    rw [hsum, hs1_sq z hz]
  have hw_im : 0 ≤ (w a₀).im ∧ (w a₀).im < 2 * Real.pi := by
    have him : (w a₀).im = (L₃ a₀).im - (q : ℝ) * (2 * Real.pi) := by
      simp only [w, Complex.sub_im, Complex.mul_im, Complex.mul_re, Complex.intCast_re,
        Complex.intCast_im, Complex.ofReal_re, Complex.ofReal_im, Complex.re_ofNat,
        Complex.im_ofNat, Complex.I_re, Complex.I_im]
      ring
    have h2pi : 0 < 2 * Real.pi := by linarith [Real.pi_pos]
    rw [him]
    constructor
    · have h1 := mul_le_mul_of_nonneg_right (Int.floor_le ((L₃ a₀).im / (2 * Real.pi))) h2pi.le
      rw [div_mul_cancel₀ _ h2pi.ne'] at h1
      linarith
    · have h2 := mul_lt_mul_of_pos_right (Int.lt_floor_add_one ((L₃ a₀).im / (2 * Real.pi))) h2pi
      rw [div_mul_cancel₀ _ h2pi.ne', add_mul, one_mul] at h2
      linarith
  refine ⟨u, w, hw_diff, hu_exp, hw_cosh, hu_re, hw_im, fun z hz m => ?_⟩
  rw [hw_cosh z hz]
  exact hu_not_int z hz m

-- Section 5: Multibrot orbit bounds and density of superattracting parameters

private def P (n : ℕ) : ℕ → ℂ → ℂ
  | 0, _ => 0
  | k + 1, a => (P n k a) ^ n + a

private lemma P_eq_iterate (n k : ℕ) (a : ℂ) : P n k a = (fun z : ℂ => z ^ n + a)^[k] 0 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', ← ih]
    rfl

private lemma P_diff (n k : ℕ) : Differentiable ℂ (P n k) := by
  induction k with
  | zero => exact differentiable_const 0
  | succ k ih => exact (ih.pow n).add differentiable_id

private lemma zero_not_mem_frontier_multibrot {n : ℕ} (hn : 2 ≤ n) :
    (0 : ℂ) ∉ frontier (Mandelbrot.multibrotSet n) := by
  have hsub : ball (0 : ℂ) (1 / 4) ⊆ Mandelbrot.multibrotSet n := by
    intro a ha
    have ha' : ‖a‖ < 1 / 4 := by simpa only [mem_ball, dist_zero_right] using ha
    have hbd : ∀ k, ‖P n k a‖ ≤ 1 / 2 := by
      intro k
      induction k with
      | zero => simp only [P, norm_zero]; norm_num
      | succ k ih =>
        have hpow : ‖P n k a‖ ^ n ≤ 1 / 4 := by
          calc ‖P n k a‖ ^ n ≤ (1 / 2 : ℝ) ^ n := pow_le_pow_left₀ (norm_nonneg _) ih n
            _ ≤ (1 / 2 : ℝ) ^ 2 := pow_le_pow_of_le_one (by norm_num) (by norm_num) hn
            _ = 1 / 4 := by norm_num
        calc ‖P n (k + 1) a‖ = ‖P n k a ^ n + a‖ := rfl
          _ ≤ ‖P n k a ^ n‖ + ‖a‖ := norm_add_le _ _
          _ = ‖P n k a‖ ^ n + ‖a‖ := by rw [norm_pow]
          _ ≤ 1 / 4 + 1 / 4 := by linarith
          _ = 1 / 2 := by norm_num
    intro htend
    have hev := (tendsto_norm_atTop_iff_cobounded.mpr htend).eventually_gt_atTop (1 / 2 : ℝ)
    obtain ⟨k, hk⟩ := hev.exists
    rw [← P_eq_iterate] at hk
    linarith [hbd k]
  have hint : (0 : ℂ) ∈ interior (Mandelbrot.multibrotSet n) :=
    interior_maximal hsub isOpen_ball (mem_ball_self (by norm_num))
  exact fun hf => hf.2 hint

private lemma multibrot_orbit_le_two {n : ℕ} (hn : 2 ≤ n) {a : ℂ}
    (ha : a ∈ Mandelbrot.multibrotSet n) (k : ℕ) : ‖P n k a‖ ≤ 2 := by
  by_contra! hgt
  have hba : ∃ k₀, 2 < ‖P n k₀ a‖ ∧ ‖a‖ ≤ ‖P n k₀ a‖ := by
    by_cases h2 : ‖a‖ ≤ 2
    · exact ⟨k, hgt, by linarith⟩
    · refine ⟨1, ?_, ?_⟩
      · simp only [P, zero_pow (by omega : n ≠ 0), zero_add]; linarith
      · simp only [P, zero_pow (by omega : n ≠ 0), zero_add]; exact le_rfl
  obtain ⟨k₀, hk0, ha_le⟩ := hba
  set d : ℝ := ‖P n k₀ a‖ - 2
  have hd : 0 < d := by dsimp only [d]; linarith
  have hgrow : ∀ m : ℕ, 2 + (m + 1 : ℝ) * d ≤ ‖P n (k₀ + m) a‖ := by
    intro m
    induction m with
    | zero => dsimp only [d]; simp only [add_zero, Nat.cast_zero, zero_add, one_mul]; linarith
    | succ m ih =>
      have hge2 : 2 ≤ ‖P n (k₀ + m) a‖ := by
        have : 0 ≤ (m + 1 : ℝ) * d := by positivity
        linarith
      have ha_le' : ‖a‖ ≤ ‖P n (k₀ + m) a‖ := by
        have : 0 ≤ (m : ℝ) * d := by positivity
        dsimp only [d] at ih
        linarith
      have hpow : ‖P n (k₀ + m) a‖ ^ 2 ≤ ‖P n (k₀ + m) a‖ ^ n :=
        pow_le_pow_right₀ (by linarith) hn
      have hstep : ‖P n (k₀ + m) a‖ + d ≤ ‖P n (k₀ + (m + 1)) a‖ := by
        rw [← add_assoc]
        have htri := norm_sub_norm_le (P n (k₀ + m) a ^ n) (-a)
        rw [sub_neg_eq_add, norm_neg, norm_pow] at htri
        have hsq : 2 * ‖P n (k₀ + m) a‖ + d ≤ ‖P n (k₀ + m) a‖ ^ 2 := by
          have : 0 ≤ (m : ℝ) * d := by positivity
          nlinarith
        change ‖P n (k₀ + m) a‖ + d ≤ ‖P n (k₀ + m) a ^ n + a‖
        linarith
      push_cast
      linarith
  apply ha
  rw [← tendsto_norm_atTop_iff_cobounded]
  rw [Filter.tendsto_atTop_atTop]
  intro B
  obtain ⟨M, hM⟩ := exists_nat_gt ((max B 0) / d)
  refine ⟨k₀ + M, fun j hj => ?_⟩
  rw [← P_eq_iterate]
  have h1 := hgrow (j - k₀)
  rw [Nat.add_sub_cancel' (by omega)] at h1
  have h2 : (M : ℝ) ≤ ((j - k₀ : ℕ) : ℝ) := by exact_mod_cast (show M ≤ j - k₀ by omega)
  have h3 : max B 0 < (M : ℝ) * d := (div_lt_iff₀ hd).mp hM
  have h4 : (M : ℝ) * d ≤ ((j - k₀ : ℕ) + 1 : ℝ) * d :=
    mul_le_mul_of_nonneg_right (by linarith) hd.le
  linarith [le_max_left B 0]

private lemma exists_holo_nth_root_neg {n : ℕ} (hn : 1 ≤ n) {x : ℂ} (hx : x ≠ 0) :
    ∃ r : ℂ → ℂ, DifferentiableOn ℂ r (ball x (‖x‖ / 2)) ∧
      ∀ a ∈ ball x (‖x‖ / 2), r a ≠ 0 ∧ r a ^ n = -a := by
  have hx0 : 0 < ‖x‖ := norm_pos_iff.mpr hx
  let c₀ : ℂ := Complex.exp (Complex.log (-x) / (n : ℂ))
  let r : ℂ → ℂ := fun a => c₀ * Complex.exp (Complex.log (a / x) / (n : ℂ))
  have hslit : ∀ a ∈ ball x (‖x‖ / 2), a / x ∈ Complex.slitPlane := by
    intro a ha
    left
    have h1 : ‖a / x - 1‖ < 1 / 2 := by
      have hsub : a / x - 1 = (a - x) / x := by field_simp [hx]
      rw [hsub, norm_div]
      have hdist : ‖a - x‖ < ‖x‖ / 2 := by simpa only [mem_ball, dist_eq_norm] using ha
      exact (div_lt_iff₀ hx0).mpr (by linarith)
    have hre : |(a / x - 1).re| < 1 / 2 := lt_of_le_of_lt (Complex.abs_re_le_norm _) h1
    rw [Complex.sub_re, Complex.one_re, abs_lt] at hre
    linarith
  have hdiff : DifferentiableOn ℂ r (ball x (‖x‖ / 2)) := by
    intro a ha
    have hlog : DifferentiableAt ℂ (fun z => Complex.log (z / x)) a :=
      DifferentiableAt.comp (g := Complex.log) (f := fun z => z / x) a
        (Complex.differentiableAt_log (hslit a ha))
        ((differentiableAt_id : DifferentiableAt ℂ (fun z : ℂ => z) a).div_const x)
    exact ((hlog.div_const (n : ℂ)).cexp.const_mul c₀).differentiableWithinAt
  refine ⟨r, hdiff, fun a ha => ⟨mul_ne_zero (Complex.exp_ne_zero _) (Complex.exp_ne_zero _), ?_⟩⟩
  have hnC : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  dsimp only [r, c₀]
  rw [mul_pow, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul, mul_div_cancel₀ _ hnC,
    mul_div_cancel₀ _ hnC, Complex.exp_log (neg_ne_zero.mpr hx)]
  have haz : a / x ≠ 0 := Complex.slitPlane_ne_zero (hslit a ha)
  rw [Complex.exp_log haz]
  field_simp [hx]

private lemma norm_re_le_of_exp_sum {w : ℂ} {M : ℝ}
    (h : ‖Complex.exp w + Complex.exp (-w)‖ ≤ M) :
    |w.re| ≤ Real.log (M + 1) := by
  have htri : |Real.exp w.re - Real.exp (-w.re)| ≤ ‖Complex.exp w + Complex.exp (-w)‖ := by
    have h1 := abs_norm_sub_norm_le (Complex.exp w) (-Complex.exp (-w))
    simpa only [sub_neg_eq_add, norm_neg, Complex.norm_exp, Complex.neg_re] using h1
  have habs : Real.exp |w.re| - 1 ≤ |Real.exp w.re - Real.exp (-w.re)| := by
    rcases le_total 0 w.re with hw | hw
    · rw [abs_of_nonneg hw, abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr (by linarith)))]
      linarith [Real.exp_le_one_iff.mpr (show -w.re ≤ 0 by linarith)]
    · rw [abs_of_nonpos hw, abs_sub_comm,
        abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr (by linarith)))]
      linarith [Real.exp_le_one_iff.mpr hw]
  have hexp : Real.exp |w.re| ≤ M + 1 := by linarith
  rw [← Real.log_exp |w.re|]
  exact Real.log_le_log (Real.exp_pos _) hexp

private lemma orbit_bound_at_a1 {n : ℕ} (hn : 2 ≤ n) {x a₀ a₁ : ℂ} {R : ℝ}
    (hR : 0 < R) (hR2 : 2 * R ≤ ‖x‖ / 2) (ha₀ : a₀ ∈ ball x R) (ha₁ : a₁ ∈ ball x R)
    (ha₀_mb : a₀ ∈ Mandelbrot.multibrotSet n)
    (r : ℂ → ℂ) (hr_diff : DifferentiableOn ℂ r (ball x (2 * R)))
    (hr_prop : ∀ a ∈ ball x (2 * R), r a ≠ 0 ∧ r a ^ n = -a)
    (hno_zero : ∀ a ∈ ball x (2 * R), ∀ p : ℕ, 0 < p → P n p a ≠ 0) :
    ∃ B : ℝ, ∀ p : ℕ, 0 < p → min (‖x‖ / 4) 1 ≤ ‖P n p a₀‖ → ‖P n p a₁‖ ≤ B := by
  have hx0 : 0 < ‖x‖ := by linarith
  set δ₀ : ℝ := min (‖x‖ / 4) 1
  have hδ₀ : 0 < δ₀ := lt_min (by linarith) zero_lt_one
  have ha₀_2R : a₀ ∈ ball x (2 * R) := ball_subset_ball (by linarith) ha₀
  have ha₁_2R : a₁ ∈ ball x (2 * R) := ball_subset_ball (by linarith) ha₁
  have hra0_pos : 0 < ‖r a₀‖ := norm_pos_iff.mpr (hr_prop a₀ ha₀_2R).1
  have hra1_pos : 0 < ‖r a₁‖ := norm_pos_iff.mpr (hr_prop a₁ ha₁_2R).1
  set B₁ : ℝ := max (|Real.log (δ₀ / ‖r a₀‖)| / (2 * Real.pi)) (|Real.log (2 / ‖r a₀‖)| / (2 * Real.pi))
  have hB1 : 0 ≤ B₁ := le_trans (by positivity) (le_max_left _ _)
  set B₂ : ℝ := Real.log (2 * Real.sqrt (1 + B₁) + 1)
  have hB2 : 0 ≤ B₂ := Real.log_nonneg (by
    have : 0 ≤ 2 * Real.sqrt (1 + B₁) := by positivity
    linarith)
  set B₃ : ℝ := B₂ + 2 * Real.pi + 256
  have hB3 : 0 ≤ B₃ := by linarith [Real.pi_pos]
  refine ⟨‖r a₁‖ * Real.exp (2 * Real.pi * Real.exp (2 * B₃)), ?_⟩
  intro p hp hP_lo
  let g : ℂ → ℂ := fun a => P n p a / r a
  have hg_diff : DifferentiableOn ℂ g (ball x (2 * R)) :=
    (P_diff n p).differentiableOn.div hr_diff (fun a ha => (hr_prop a ha).1)
  have hg0 : ∀ a ∈ ball x (2 * R), g a ≠ 0 := fun a ha =>
    div_ne_zero (hno_zero a ha p hp) (hr_prop a ha).1
  have hg1 : ∀ a ∈ ball x (2 * R), g a ≠ 1 := by
    intro a ha h1
    have heq : P n p a = r a := (div_eq_one_iff_eq (hr_prop a ha).1).mp h1
    have hp1 : P n (p + 1) a = 0 := by
      show P n p a ^ n + a = 0
      rw [heq, (hr_prop a ha).2, neg_add_cancel]
    exact hno_zero a ha (p + 1) (Nat.succ_pos p) hp1
  obtain ⟨u, w, hw_diff, hu_exp, hw_cosh, hu_re, hw_im, hw_omit⟩ :=
    holo_lift_unit_omit (a₀ := a₀) (by linarith : 0 < 2 * R) hg_diff hg0 hg1
  have hderiv_bd : ∀ z ∈ closedBall x R, ‖deriv w z‖ ≤ 128 / R := by
    intro z hz
    have hsub : ball z R ⊆ ball x (2 * R) := by
      intro q hq
      rw [mem_ball] at hq ⊢
      rw [mem_closedBall] at hz
      linarith [dist_triangle q z x]
    exact bloch_deriv_bound hR (hw_diff.mono hsub) (fun c => by
      obtain ⟨q, hq_ball, m, hm⟩ := exists_int_cosh_sq_near c
      refine ⟨q, hq_ball, ?_⟩
      rintro ⟨z', hz', rfl⟩
      exact hw_omit z' (hsub hz') m hm)
  have hwa_diff : ‖w a₁ - w a₀‖ ≤ 256 := by
    have hmv := (convex_closedBall x R).norm_image_sub_le_of_norm_deriv_le
      (fun z hz => hw_diff.differentiableAt
        (isOpen_ball.mem_nhds (closedBall_subset_ball (by linarith : R < 2 * R) hz)))
      hderiv_bd (ball_subset_closedBall ha₀) (ball_subset_closedBall ha₁)
    have hdist : ‖a₁ - a₀‖ ≤ 2 * R := by
      rw [← dist_eq_norm]
      have h1 : dist a₁ x < R := mem_ball.mp ha₁
      have h2 : dist x a₀ < R := by rw [dist_comm]; exact mem_ball.mp ha₀
      linarith [dist_triangle a₁ x a₀]
    calc ‖w a₁ - w a₀‖ ≤ (128 / R) * ‖a₁ - a₀‖ := hmv
      _ ≤ (128 / R) * (2 * R) := mul_le_mul_of_nonneg_left hdist (by positivity)
      _ = 256 := by field_simp [hR.ne']; ring
  have hga0_lo : δ₀ / ‖r a₀‖ ≤ ‖g a₀‖ := by
    dsimp only [g]; rw [norm_div]
    exact div_le_div_of_nonneg_right hP_lo hra0_pos.le
  have hga0_hi : ‖g a₀‖ ≤ 2 / ‖r a₀‖ := by
    dsimp only [g]; rw [norm_div]
    exact div_le_div_of_nonneg_right (multibrot_orbit_le_two hn ha₀_mb p) hra0_pos.le
  have hga0_norm : ‖g a₀‖ = Real.exp (-(2 * Real.pi * (u a₀).im)) := by
    rw [← hu_exp a₀ ha₀_2R, Complex.norm_exp]
    congr 1
    simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.re_ofNat, Complex.im_ofNat, Complex.I_re, Complex.I_im]
    ring
  have hu_im_bd : |(u a₀).im| ≤ B₁ := by
    have hlog_lo : Real.log (δ₀ / ‖r a₀‖) ≤ -(2 * Real.pi * (u a₀).im) := by
      rw [← Real.log_exp (-(2 * Real.pi * (u a₀).im)), ← hga0_norm]
      exact Real.log_le_log (div_pos hδ₀ hra0_pos) hga0_lo
    have hlog_hi : -(2 * Real.pi * (u a₀).im) ≤ Real.log (2 / ‖r a₀‖) := by
      rw [← Real.log_exp (-(2 * Real.pi * (u a₀).im)), ← hga0_norm]
      exact Real.log_le_log (lt_of_lt_of_le (div_pos hδ₀ hra0_pos) hga0_lo) hga0_hi
    have h2pi : 0 < 2 * Real.pi := by linarith [Real.pi_pos]
    rw [abs_le]
    constructor
    · have hB1' : -B₁ ≤ -(Real.log (2 / ‖r a₀‖) / (2 * Real.pi)) := by
        have h1 : Real.log (2 / ‖r a₀‖) / (2 * Real.pi) ≤ |Real.log (2 / ‖r a₀‖)| / (2 * Real.pi) :=
          div_le_div_of_nonneg_right (le_abs_self _) h2pi.le
        linarith [le_max_right (|Real.log (δ₀ / ‖r a₀‖)| / (2 * Real.pi)) (|Real.log (2 / ‖r a₀‖)| / (2 * Real.pi))]
      have h2 : -(Real.log (2 / ‖r a₀‖) / (2 * Real.pi)) ≤ (u a₀).im := by
        rw [neg_le, le_div_iff₀ h2pi]
        linarith
      linarith
    · have : |Real.log (δ₀ / ‖r a₀‖)| / (2 * Real.pi) ≤ B₁ := le_max_left _ _
      have h1 : -Real.log (δ₀ / ‖r a₀‖) ≤ |Real.log (δ₀ / ‖r a₀‖)| := neg_le_abs _
      have h2 : (u a₀).im ≤ -Real.log (δ₀ / ‖r a₀‖) / (2 * Real.pi) := by
        rw [le_div_iff₀ h2pi]; linarith
      have h3 : -Real.log (δ₀ / ‖r a₀‖) / (2 * Real.pi) ≤ |Real.log (δ₀ / ‖r a₀‖)| / (2 * Real.pi) :=
        div_le_div_of_nonneg_right h1 h2pi.le
      linarith
  have hu_norm_bd : ‖u a₀‖ ≤ 1 + B₁ := by
    calc ‖u a₀‖ ≤ |(u a₀).re| + |(u a₀).im| := Complex.norm_le_abs_re_add_abs_im _
      _ = (u a₀).re + |(u a₀).im| := by rw [abs_of_nonneg hu_re.1]
      _ ≤ 1 + B₁ := by linarith [hu_re.2, hu_im_bd]
  have hwa0_re : |(w a₀).re| ≤ B₂ := by
    apply norm_re_le_of_exp_sum
    have hsq : ‖Complex.exp (w a₀) + Complex.exp (-w a₀)‖ ^ 2 ≤ 4 * (1 + B₁) := by
      have h1 := congrArg norm (hw_cosh a₀ ha₀_2R)
      rw [norm_pow, norm_div, Complex.norm_ofNat, div_pow] at h1
      have h2 : ‖Complex.exp (w a₀) + Complex.exp (-w a₀)‖ ^ 2 = 4 * ‖u a₀‖ := by linarith
      linarith
    have hsqrt : ‖Complex.exp (w a₀) + Complex.exp (-w a₀)‖ ≤ Real.sqrt (4 * (1 + B₁)) :=
      Real.le_sqrt_of_sq_le hsq
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4), show Real.sqrt 4 = 2 by norm_num] at hsqrt
    exact hsqrt
  have hwa0_norm : ‖w a₀‖ ≤ B₂ + 2 * Real.pi := by
    calc ‖w a₀‖ ≤ |(w a₀).re| + |(w a₀).im| := Complex.norm_le_abs_re_add_abs_im _
      _ = |(w a₀).re| + (w a₀).im := by rw [abs_of_nonneg hw_im.1]
      _ ≤ B₂ + 2 * Real.pi := by linarith [hwa0_re, hw_im.2]
  have hwa1_norm : ‖w a₁‖ ≤ B₃ := by
    have htri : ‖w a₁‖ ≤ ‖w a₁ - w a₀‖ + ‖w a₀‖ := by
      simpa only [sub_add_cancel] using norm_add_le (w a₁ - w a₀) (w a₀)
    dsimp only [B₃]
    linarith
  have hua1_norm : ‖u a₁‖ ≤ Real.exp (2 * B₃) := by
    rw [← hw_cosh a₁ ha₁_2R, norm_pow, norm_div, Complex.norm_ofNat]
    have hre1 : (w a₁).re ≤ B₃ := (Complex.re_le_norm _).trans hwa1_norm
    have hre2 : -(w a₁).re ≤ B₃ := by
      have := (Complex.abs_re_le_norm (w a₁)).trans hwa1_norm
      linarith [neg_le_abs (w a₁).re]
    have hsum : ‖Complex.exp (w a₁) + Complex.exp (-w a₁)‖ ≤ 2 * Real.exp B₃ := by
      calc ‖Complex.exp (w a₁) + Complex.exp (-w a₁)‖
          ≤ ‖Complex.exp (w a₁)‖ + ‖Complex.exp (-w a₁)‖ := norm_add_le _ _
        _ = Real.exp (w a₁).re + Real.exp (-(w a₁).re) := by
            rw [Complex.norm_exp, Complex.norm_exp, Complex.neg_re]
        _ ≤ Real.exp B₃ + Real.exp B₃ := add_le_add (Real.exp_le_exp.mpr hre1) (Real.exp_le_exp.mpr hre2)
        _ = 2 * Real.exp B₃ := by ring
    have hdiv : ‖Complex.exp (w a₁) + Complex.exp (-w a₁)‖ / 2 ≤ Real.exp B₃ := by linarith
    calc (‖Complex.exp (w a₁) + Complex.exp (-w a₁)‖ / 2) ^ 2
        ≤ (Real.exp B₃) ^ 2 := pow_le_pow_left₀ (by positivity) hdiv 2
      _ = Real.exp (2 * B₃) := by rw [← Real.exp_nat_mul]; push_cast; rfl
  have hga1_norm : ‖g a₁‖ ≤ Real.exp (2 * Real.pi * Real.exp (2 * B₃)) := by
    rw [← hu_exp a₁ ha₁_2R, Complex.norm_exp]
    apply Real.exp_le_exp.mpr
    have hre : (2 * (Real.pi : ℂ) * I * u a₁).re = -(2 * Real.pi * (u a₁).im) := by
      simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.re_ofNat, Complex.im_ofNat, Complex.I_re, Complex.I_im]
      ring
    rw [hre]
    have him : -(u a₁).im ≤ Real.exp (2 * B₃) :=
      (neg_le_abs _).trans ((Complex.abs_im_le_norm _).trans hua1_norm)
    have h2pi : 0 ≤ 2 * Real.pi := by linarith [Real.pi_pos]
    nlinarith
  have hPeq : P n p a₁ = r a₁ * g a₁ := by
    dsimp only [g]; rw [mul_div_cancel₀ _ (hr_prop a₁ ha₁_2R).1]
  rw [hPeq, norm_mul]
  exact mul_le_mul_of_nonneg_left hga1_norm (norm_nonneg _)

private theorem density_superattracting (n : ℕ) (hn : 2 ≤ n) (x : ℂ)
    (hx : x ∈ frontier (Mandelbrot.multibrotSet n)) (t : ℝ) (ht : 0 < t) :
    ∃ (a : ℂ) (p : ℕ), 0 < p ∧ (fun z : ℂ => z ^ n + a)^[p] 0 = 0 ∧ dist a x < t := by
  by_contra! hno
  have hx_ne : x ≠ 0 := fun h => zero_not_mem_frontier_multibrot hn (h ▸ hx)
  have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx_ne
  set R : ℝ := min t (‖x‖ / 2) / 2
  have hR : 0 < R := half_pos (lt_min ht (half_pos hx_pos))
  have hR_t : 2 * R ≤ t := by dsimp only [R]; linarith [min_le_left t (‖x‖ / 2)]
  have hR_x : 2 * R ≤ ‖x‖ / 2 := by dsimp only [R]; linarith [min_le_right t (‖x‖ / 2)]
  obtain ⟨a₀, ha₀_mb, ha₀_ball⟩ := Metric.mem_closure_iff.mp hx.1 R hR
  rw [dist_comm] at ha₀_ball
  have hnot_int : x ∈ closure (Mandelbrot.multibrotSet n)ᶜ := by
    rw [closure_compl]
    exact hx.2
  obtain ⟨a₁, ha₁_nmb, ha₁_ball⟩ := Metric.mem_closure_iff.mp hnot_int R hR
  rw [dist_comm] at ha₁_ball
  obtain ⟨r, hr_diff, hr_prop⟩ := exists_holo_nth_root_neg (by omega : 1 ≤ n) hx_ne
  have hsub_root : ball x (2 * R) ⊆ ball x (‖x‖ / 2) := ball_subset_ball hR_x
  have hno_ball : ∀ a ∈ ball x (2 * R), ∀ p : ℕ, 0 < p → P n p a ≠ 0 := by
    intro a ha p hp hzero
    rw [P_eq_iterate] at hzero
    exact (lt_of_lt_of_le (mem_ball.mp ha) hR_t).not_ge (hno a p hp hzero)
  obtain ⟨B, hB⟩ := orbit_bound_at_a1 hn hR hR_x (mem_ball.mpr ha₀_ball) (mem_ball.mpr ha₁_ball)
    ha₀_mb r (hr_diff.mono hsub_root) (fun a ha => hr_prop a (hsub_root ha)) hno_ball
  have ha₁_tend : Tendsto (fun k => ‖P n k a₁‖) atTop atTop := by
    have h1 : Tendsto (fun k => (fun z : ℂ => z ^ n + a₁)^[k] 0) atTop (Bornology.cobounded ℂ) :=
      not_not.mp ha₁_nmb
    have h2 := tendsto_norm_atTop_iff_cobounded.mpr h1
    simpa only [P_eq_iterate] using h2
  obtain ⟨K, hK⟩ := (ha₁_tend.eventually_gt_atTop B).exists_forall_of_atTop
  set p : ℕ := max K 1
  have hp_pos : 0 < p := lt_of_lt_of_le zero_lt_one (le_max_right K 1)
  have hp_K : K ≤ p := le_max_left K 1
  set δ₀ : ℝ := min (‖x‖ / 4) 1
  by_cases hlo : δ₀ ≤ ‖P n p a₀‖
  · linarith [hB p hp_pos hlo, hK p hp_K]
  · have ha0_norm : ‖x‖ / 2 ≤ ‖a₀‖ := by
      have hdist : ‖a₀ - x‖ < ‖x‖ / 2 := lt_of_lt_of_le (by simpa only [dist_eq_norm] using ha₀_ball)
        (by linarith)
      have htri := norm_sub_norm_le x a₀
      rw [norm_sub_rev] at htri
      linarith
    have hpow_le : ‖P n p a₀‖ ^ n ≤ ‖x‖ / 4 := by
      have hlt : ‖P n p a₀‖ < δ₀ := lt_of_not_ge hlo
      have hle1 : δ₀ ≤ 1 := min_le_right _ _
      have hle2 : δ₀ ≤ ‖x‖ / 4 := min_le_left _ _
      have hδ0 : 0 ≤ δ₀ := le_min (by linarith) zero_le_one
      calc ‖P n p a₀‖ ^ n ≤ δ₀ ^ n := pow_le_pow_left₀ (norm_nonneg _) hlt.le n
        _ ≤ δ₀ ^ 1 := pow_le_pow_of_le_one hδ0 hle1 (by omega)
        _ = δ₀ := pow_one _
        _ ≤ ‖x‖ / 4 := hle2
    have hp1_lo : δ₀ ≤ ‖P n (p + 1) a₀‖ := by
      have htri := norm_sub_norm_le a₀ (-P n p a₀ ^ n)
      rw [sub_neg_eq_add, norm_neg, norm_pow, add_comm] at htri
      have h1 : ‖x‖ / 4 ≤ ‖P n (p + 1) a₀‖ := by show ‖x‖ / 4 ≤ ‖P n p a₀ ^ n + a₀‖; linarith
      exact le_trans (min_le_left _ _) h1
    linarith [hB (p + 1) (Nat.succ_pos p) hp1_lo, hK (p + 1) (by omega)]

end MandelbrotDensityH2Aux

theorem OMA.solution :
    OMA.R_Mandelbrot_density_of_hyperbolicity_general_exponent_R1_H1_R1_H1_R1.H2 :=
  fun n hn x hx t ht => MandelbrotDensityH2Aux.density_superattracting n (by omega) x hx t ht
