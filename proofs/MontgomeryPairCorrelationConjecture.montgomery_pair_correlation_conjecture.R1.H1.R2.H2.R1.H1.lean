import OMAReductions.R_MontgomeryPairCorrelationConjecture_montgomery_pair_correlation_conjecture_R1_H1_R2_H2_R1
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.NumberTheory.LSeries.Nonvanishing
import Mathlib.NumberTheory.LSeries.ZetaZeros
import Mathlib.NumberTheory.Harmonic.ZetaAsymp
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.AbelSummation
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.BorelCaratheodory
import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Analysis.Complex.JensenFormula
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-
Proof of `MontgomeryPairCorrelationConjecture.montgomery_pair_correlation_conjecture.R1.H1.R2.H2.R1.H1`
(upper bound on normalized pair correlation count in `[0, 1]` under `RiemannHypothesis`):
  1. Exponential-decay upper bound on `‖Complex.Gamma w‖` via Cauchy's rectangle theorem
     in the logarithmic plane `u ↦ exp(-exp u + w u)`.
  2. Euler–Maclaurin analytic continuation of `riemannZeta` on `Re(s) > 0` and polynomial bound
     on `‖riemannZeta z‖` in the strip `-4 ≤ Re(z) ≤ 8, |Im(z)| ≥ 4`.
  3. Local zero-count bound (`AnalyticOnNhd.sum_divisor_le`) and local logarithmic derivative
     expansion (`MeromorphicOn.extract_zeros_poles` + `DifferentiableOn.isExactOn_ball` +
     `Complex.borelCaratheodory_zero` + Cauchy derivative estimate) on disks `closedBall (2 + iu) 3`.
  4. Selberg's explicit identity for `-ζ'/ζ(s)` via contour shift of `(-ζ'/ζ(s+w)) (X^{2w}-X^w)/(w^2 log X)`.
  5. Under RH, taking `X = T^{1/8}` and `η = 16 / log T` bounds the local Poisson zero sum `P(t)`
     pointwise by a short Dirichlet polynomial of length `T^{1/4}` plus `O(log T)`, whose `L^2`
     mean value over `[10, T+1]` is `O(T (log T)^2)` by direct term-by-term expansion, giving
     `zetaPairCorrelationCount T 0 1 ≤ C * (T / (2π)) * log T`.
Author: Xavier Butler (with AI research assistance)
-/

namespace MontgomeryPairBoundBSub2

open MeasureTheory Set Filter Topology Complex Real Metric

/- Section 1: Gamma Ray Bound and Polynomial Bound on Riemann Zeta -/

private lemma hasDerivAt_comp_real {f : ℂ → ℂ} {g : ℝ → ℂ} {f' g' : ℂ} {t : ℝ}
    (hf : HasDerivAt f f' (g t)) (hg : HasDerivAt g g' t) :
    HasDerivAt (fun x : ℝ => f (g x)) (f' * g') t := by
  simpa [Function.comp_def, smul_eq_mul, mul_comm] using hf.scomp t hg

private lemma hasDerivAt_ofReal_cpow_const {t : ℝ} (ht : 0 < t) (p : ℂ) :
    HasDerivAt (fun x : ℝ => (x : ℂ) ^ p) (p * (t : ℂ) ^ (p - 1)) t := by
  have hev : (fun x : ℝ => (x : ℂ) ^ p) =ᶠ[𝓝 t] fun x : ℝ => Complex.exp ((Real.log x : ℂ) * p) := by
    filter_upwards [Ioi_mem_nhds ht] with x hx
    rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (Set.mem_Ioi.mp hx).ne'),
      Complex.ofReal_log (Set.mem_Ioi.mp hx).le]
  have hlog : HasDerivAt (fun x : ℝ => (Real.log x : ℂ) * p) ((t⁻¹ : ℝ) * p) t := by
    have h1 : HasDerivAt (fun x : ℝ => (Real.log x : ℂ)) ((t⁻¹ : ℝ) : ℂ) t :=
      HasDerivAt.ofReal_comp (Real.hasDerivAt_log ht.ne')
    exact h1.mul_const p
  have hexp : HasDerivAt (fun x : ℝ => Complex.exp ((Real.log x : ℂ) * p))
      (Complex.exp ((Real.log t : ℂ) * p) * ((t⁻¹ : ℝ) * p)) t :=
    hasDerivAt_comp_real (Complex.hasDerivAt_exp _) hlog
  refine (hexp.congr_of_eventuallyEq hev).congr_deriv ?_
  have htC : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
  rw [Complex.ofReal_log ht.le, ← Complex.cpow_def_of_ne_zero htC,
    Complex.cpow_sub _ _ htC, Complex.cpow_one, Complex.ofReal_inv]
  ring

private lemma integral_comp_exp_univ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : ℝ → E) : (∫ x : ℝ, Real.exp x • g (Real.exp x)) = ∫ y in Ioi (0 : ℝ), g y := by
  have himg : Real.exp '' (univ : Set ℝ) = Ioi (0 : ℝ) := by
    rw [image_univ, Real.range_exp]
  rw [← setIntegral_univ, ← himg]
  simpa [abs_of_pos (Real.exp_pos _)] using
    (integral_image_eq_integral_abs_deriv_smul MeasurableSet.univ
      (fun x _ => (Real.hasDerivAt_exp x).hasDerivWithinAt)
      (fun x _ y _ h => Real.exp_injective h) g).symm

private lemma integrable_comp_exp_univ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : ℝ → E) :
    Integrable (fun x : ℝ => Real.exp x • g (Real.exp x)) volume ↔ IntegrableOn g (Ioi (0 : ℝ)) volume := by
  have himg : Real.exp '' (univ : Set ℝ) = Ioi (0 : ℝ) := by
    rw [image_univ, Real.range_exp]
  rw [← integrableOn_univ, ← himg]
  simpa [abs_of_pos (Real.exp_pos _)] using
    (integrableOn_image_iff_integrableOn_abs_deriv_smul MeasurableSet.univ
      (fun x _ => (Real.hasDerivAt_exp x).hasDerivWithinAt)
      (fun x _ y _ h => Real.exp_injective h) g).symm

private lemma integrableOn_comp_mul_left_Ioi_aux {f : ℝ → ℝ} {c : ℝ} (hc : 0 < c)
    (hf : IntegrableOn f (Ioi 0) volume) :
    IntegrableOn (fun r : ℝ => f (c * r)) (Ioi 0) volume := by
  have himg : (fun r : ℝ => c * r) '' Ioi (0 : ℝ) = Ioi (0 : ℝ) := by
    ext y; constructor
    · rintro ⟨r, hr, rfl⟩; exact mul_pos hc hr
    · intro hy; exact ⟨y / c, div_pos hy hc, mul_div_cancel₀ y hc.ne'⟩
  have hiff := integrableOn_image_iff_integrableOn_abs_deriv_smul (s := Ioi (0 : ℝ))
    (f := fun r : ℝ => c * r) (f' := fun _ => c) (g := f) measurableSet_Ioi
    (fun r _ => (((hasDerivAt_id r).const_mul c).congr_deriv (mul_one c)).hasDerivWithinAt)
    (fun x _ y _ h => mul_left_cancel₀ hc.ne' h)
  rw [himg] at hiff
  have h1 := hiff.mp hf
  have h2 : IntegrableOn (fun r : ℝ => c⁻¹ * (|c| • f (c * r))) (Ioi 0) volume := h1.const_mul c⁻¹
  exact IntegrableOn.congr_fun h2 (fun r _ => by
    rw [smul_eq_mul, abs_of_pos hc, inv_mul_cancel_left₀ hc.ne']) measurableSet_Ioi

private lemma real_gamma_le_26 {σ : ℝ} (hσ1 : 1 / 2 ≤ σ) (hσ2 : σ ≤ 5) :
    Real.Gamma σ ≤ 26 := by
  have hσ_pos : 0 < σ := by linarith
  rw [Real.Gamma_eq_integral hσ_pos]
  have hsplit : (∫ x in Ioi (0 : ℝ), Real.exp (-x) * x ^ (σ - 1)) =
      (∫ x in Ioc (0 : ℝ) 1, Real.exp (-x) * x ^ (σ - 1)) +
      (∫ x in Ioi (1 : ℝ), Real.exp (-x) * x ^ (σ - 1)) := by
    have hint : IntegrableOn (fun x : ℝ => Real.exp (-x) * x ^ (σ - 1)) (Ioi 0) volume :=
      Real.GammaIntegral_convergent hσ_pos
    have hu : Ioc (0 : ℝ) 1 ∪ Ioi (1 : ℝ) = Ioi (0 : ℝ) := Ioc_union_Ioi_eq_Ioi zero_le_one
    rw [← hu, setIntegral_union (Ioc_disjoint_Ioi_same) measurableSet_Ioi
      (hint.mono_set Ioc_subset_Ioi_self) (hint.mono_set (Ioi_subset_Ioi zero_le_one))]
  rw [hsplit]
  have h1 : (∫ x in Ioc (0 : ℝ) 1, Real.exp (-x) * x ^ (σ - 1)) ≤ 2 := by
    have hint1 : IntegrableOn (fun x : ℝ => Real.exp (-x) * x ^ (σ - 1)) (Ioc 0 1) volume :=
      (Real.GammaIntegral_convergent hσ_pos).mono_set Ioc_subset_Ioi_self
    have hint_up : IntegrableOn (fun x : ℝ => x ^ (-(1 / 2 : ℝ))) (Ioc 0 1) volume := by
      rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
      exact intervalIntegral.intervalIntegrable_rpow' (by norm_num)
    have hle : (∫ x in Ioc (0 : ℝ) 1, Real.exp (-x) * x ^ (σ - 1)) ≤
        ∫ x in Ioc (0 : ℝ) 1, x ^ (-(1 / 2 : ℝ)) := by
      refine setIntegral_mono_on hint1 hint_up measurableSet_Ioc fun x hx => ?_
      have he : Real.exp (-x) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [hx.1])
      have hp : x ^ (σ - 1) ≤ x ^ (-(1 / 2 : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_ge hx.1 hx.2 (by linarith)
      calc Real.exp (-x) * x ^ (σ - 1) ≤ 1 * x ^ (σ - 1) :=
            mul_le_mul_of_nonneg_right he (Real.rpow_nonneg hx.1.le _)
        _ = x ^ (σ - 1) := one_mul _
        _ ≤ x ^ (-(1 / 2 : ℝ)) := hp
    have heval : (∫ x in Ioc (0 : ℝ) 1, x ^ (-(1 / 2 : ℝ))) = 2 := by
      rw [← intervalIntegral.integral_of_le zero_le_one, integral_rpow (.inl (by norm_num))]
      norm_num
    linarith
  have h2 : (∫ x in Ioi (1 : ℝ), Real.exp (-x) * x ^ (σ - 1)) ≤ 24 := by
    have hint2 : IntegrableOn (fun x : ℝ => Real.exp (-x) * x ^ (σ - 1)) (Ioi 1) volume :=
      (Real.GammaIntegral_convergent hσ_pos).mono_set (Ioi_subset_Ioi zero_le_one)
    have hint5 : IntegrableOn (fun x : ℝ => Real.exp (-x) * x ^ ((5 : ℝ) - 1)) (Ioi 1) volume :=
      (Real.GammaIntegral_convergent (by norm_num : (0 : ℝ) < 5)).mono_set (Ioi_subset_Ioi zero_le_one)
    have hle : (∫ x in Ioi (1 : ℝ), Real.exp (-x) * x ^ (σ - 1)) ≤
        ∫ x in Ioi (1 : ℝ), Real.exp (-x) * x ^ ((5 : ℝ) - 1) := by
      refine setIntegral_mono_on hint2 hint5 measurableSet_Ioi fun x hx => ?_
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hx.le (by linarith))
        (Real.exp_pos _).le
    have hle_all : (∫ x in Ioi (1 : ℝ), Real.exp (-x) * x ^ ((5 : ℝ) - 1)) ≤
        ∫ x in Ioi (0 : ℝ), Real.exp (-x) * x ^ ((5 : ℝ) - 1) := by
      refine setIntegral_mono_set (Real.GammaIntegral_convergent (by norm_num)) ?_
        (Eventually.of_forall (Ioi_subset_Ioi zero_le_one))
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      exact mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg hx.le _)
    have hG5 : (∫ x in Ioi (0 : ℝ), Real.exp (-x) * x ^ ((5 : ℝ) - 1)) = 24 := by
      rw [← Real.Gamma_eq_integral (by norm_num : (0 : ℝ) < 5)]
      have h5 : (5 : ℝ) = ((4 : ℕ) : ℝ) + 1 := by norm_num
      rw [h5, Real.Gamma_nat_eq_factorial]; norm_num
    linarith
  linarith

private lemma gamma_rotated_integral {w : ℂ} (hw_re : 0 < w.re) {θ : ℝ}
    (hθ0 : 0 < θ) (hθ1 : θ < Real.pi / 2) (hw_im : 0 ≤ w.im) :
    Complex.Gamma w = ∫ x : ℝ, Complex.exp (-Complex.exp ((x : ℂ) + (θ : ℂ) * I) + w * ((x : ℂ) + (θ : ℂ) * I)) := by
  let F : ℂ → ℂ := fun u => Complex.exp (-Complex.exp u + w * u)
  have hF_diff : Differentiable ℂ F := by
    intro u
    exact (Complex.differentiableAt_exp.comp u
      ((Complex.differentiableAt_exp.neg).add (differentiableAt_id.const_mul w)))
  have hcos_pos : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hθ1⟩
  have hnormF : ∀ a b : ℝ, ‖F ((a : ℂ) + (b : ℂ) * I)‖ =
      Real.exp (-Real.exp a * Real.cos b + w.re * a - w.im * b) := fun a b => by
    dsimp only [F]
    rw [Complex.norm_exp]
    congr 1
    have he : (Complex.exp ((a : ℂ) + (b : ℂ) * I)).re = Real.exp a * Real.cos b := by
      rw [Complex.exp_add, Complex.mul_re, ← Complex.ofReal_exp, Complex.ofReal_re,
        Complex.ofReal_im, Complex.exp_ofReal_mul_I_re]; ring
    simp only [Complex.add_re, Complex.neg_re, he, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, sub_zero, add_zero, mul_one,
      Complex.add_im, Complex.mul_im]
    ring
  have htop_int : Integrable (fun x : ℝ => F ((x : ℂ) + (θ : ℂ) * I)) volume := by
    have hnorm_int : Integrable (fun x : ℝ => Real.exp (-Real.exp x * Real.cos θ + w.re * x - w.im * θ)) volume := by
      have hg : IntegrableOn (fun r : ℝ => Real.exp (-r * Real.cos θ) * r ^ (w.re - 1)) (Ioi 0) volume := by
        have hbase := Real.GammaIntegral_convergent hw_re
        have hcomp := integrableOn_comp_mul_left_Ioi_aux hcos_pos hbase
        have hscale : IntegrableOn (fun r : ℝ =>
            (Real.cos θ) ^ (-(w.re - 1)) * (Real.exp (-(Real.cos θ * r)) * (Real.cos θ * r) ^ (w.re - 1))) (Ioi 0) volume :=
          hcomp.const_mul ((Real.cos θ) ^ (-(w.re - 1)))
        refine IntegrableOn.congr_fun hscale (fun r hr => ?_) measurableSet_Ioi
        have hr_pos : 0 < r := hr
        rw [Real.mul_rpow hcos_pos.le hr_pos.le]
        have h1 : (Real.cos θ) ^ (-(w.re - 1)) * (Real.cos θ) ^ (w.re - 1) = 1 := by
          rw [← Real.rpow_add hcos_pos]; simp
        have hmul_c : -(Real.cos θ * r) = -r * Real.cos θ := by ring
        calc (Real.cos θ) ^ (-(w.re - 1)) * (Real.exp (-(Real.cos θ * r)) * ((Real.cos θ) ^ (w.re - 1) * r ^ (w.re - 1)))
            = ((Real.cos θ) ^ (-(w.re - 1)) * (Real.cos θ) ^ (w.re - 1)) * (Real.exp (-r * Real.cos θ) * r ^ (w.re - 1)) := by
              rw [hmul_c]; ring
          _ = Real.exp (-r * Real.cos θ) * r ^ (w.re - 1) := by rw [h1, one_mul]
      have hexp := (integrable_comp_exp_univ (fun r : ℝ => Real.exp (-r * Real.cos θ) * r ^ (w.re - 1))).mpr hg
      refine (hexp.const_mul (Real.exp (-w.im * θ))).congr (Eventually.of_forall fun x => ?_)
      dsimp only
      rw [smul_eq_mul, Real.rpow_def_of_pos (Real.exp_pos x), Real.log_exp]
      rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
    refine Integrable.mono' hnorm_int (hF_diff.continuous.comp (by fun_prop)).aestronglyMeasurable ?_
    exact Eventually.of_forall fun x => (hnormF x θ).le
  have hbot_int : Integrable (fun x : ℝ => F (x : ℂ)) volume := by
    have hbase := Complex.GammaIntegral_convergent hw_re
    have hexp := (integrable_comp_exp_univ (fun r : ℝ => ((Real.exp (-r) : ℝ) : ℂ) * (r : ℂ) ^ (w - 1))).mpr hbase
    refine hexp.congr (Eventually.of_forall fun x => ?_)
    dsimp only
    rw [Complex.real_smul, Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (Real.exp_pos x).ne'),
      ← Complex.ofReal_log (Real.exp_pos x).le, Real.log_exp, Complex.ofReal_exp, Complex.ofReal_exp,
      Complex.ofReal_neg, Complex.ofReal_exp]
    dsimp only [F]
    rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; ring
  have hbot_eq : (∫ x : ℝ, F (x : ℂ)) = Complex.Gamma w := by
    rw [Complex.Gamma_eq_integral hw_re, Complex.GammaIntegral,
      ← integral_comp_exp_univ (fun r : ℝ => ((Real.exp (-r) : ℝ) : ℂ) * (r : ℂ) ^ (w - 1))]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    dsimp only
    rw [Complex.real_smul, Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (Real.exp_pos x).ne'),
      ← Complex.ofReal_log (Real.exp_pos x).le, Real.log_exp, Complex.ofReal_exp, Complex.ofReal_exp,
      Complex.ofReal_neg, Complex.ofReal_exp]
    dsimp only [F]
    rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; ring
  have hrect : ∀ R : ℝ, 0 < R →
      (∫ x in (-R)..R, F (x : ℂ)) - (∫ x in (-R)..R, F ((x : ℂ) + (θ : ℂ) * I)) =
      I • (∫ y in (0 : ℝ)..θ, F ((-(R : ℝ) : ℂ) + (y : ℂ) * I)) -
      I • (∫ y in (0 : ℝ)..θ, F ((R : ℂ) + (y : ℂ) * I)) := by
    intro R _
    have h0 := Complex.integral_boundary_rect_eq_zero_of_differentiableOn F
      ((-(R : ℝ) : ℂ) + (0 : ℝ) * I) ((R : ℂ) + (θ : ℂ) * I) hF_diff.differentiableOn
    simp only [Complex.add_re, Complex.neg_re, Complex.ofReal_re, Complex.mul_re,
      Complex.I_re, Complex.ofReal_im, Complex.I_im, mul_zero, sub_zero, add_zero,
      Complex.add_im, Complex.neg_im, Complex.mul_im, mul_one, neg_zero, zero_add,
      Complex.ofReal_zero, zero_mul, Complex.ofReal_neg] at h0
    linear_combination h0
  have hleft_lim : Tendsto (fun R : ℝ => ∫ y in (0 : ℝ)..θ, F ((-(R : ℝ) : ℂ) + (y : ℂ) * I)) atTop (𝓝 0) := by
    have hup : Tendsto (fun R : ℝ => θ * Real.exp (-w.re * R)) atTop (𝓝 0) := by
      have h1 := Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by linarith : -w.re < 0))
      simpa using h1.const_mul θ
    refine squeeze_zero_norm' ?_ hup
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with R _
    have hmono := intervalIntegral.norm_integral_le_of_norm_le
      (f := fun y : ℝ => F ((-(R : ℝ) : ℂ) + (y : ℂ) * I))
      (g := fun _ : ℝ => Real.exp (-w.re * R)) hθ0.le
      (Eventually.of_forall fun y hy => by
        rw [show (-(R : ℝ) : ℂ) = ((-R : ℝ) : ℂ) by push_cast; ring, hnormF (-R) y]
        apply Real.exp_le_exp.mpr
        have hcos_nn : 0 ≤ Real.cos y := Real.cos_nonneg_of_mem_Icc ⟨by linarith [hy.1, Real.pi_pos], hy.2.trans hθ1.le⟩
        have h1 : 0 ≤ Real.exp (-R) * Real.cos y := mul_nonneg (Real.exp_pos _).le hcos_nn
        have h2 : 0 ≤ w.im * y := mul_nonneg hw_im hy.1.le
        linarith)
      (continuous_const.intervalIntegrable (μ := volume) 0 θ)
    rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hmono
    exact hmono
  have hright_lim : Tendsto (fun R : ℝ => ∫ y in (0 : ℝ)..θ, F ((R : ℂ) + (y : ℂ) * I)) atTop (𝓝 0) := by
    have hup : Tendsto (fun R : ℝ => θ * Real.exp (-Real.exp R * Real.cos θ + w.re * R)) atTop (𝓝 0) := by
      have hlin : Tendsto (fun R : ℝ => -Real.exp R * Real.cos θ + w.re * R) atTop atBot := by
        rw [tendsto_atBot]
        intro b
        have hdiv : Tendsto (fun R : ℝ => Real.exp R / R) atTop atTop := by
          simpa using Real.tendsto_exp_div_pow_atTop 1
        have hbig := (tendsto_atTop.mp hdiv) ((w.re + 1) / Real.cos θ)
        filter_upwards [hbig, eventually_gt_atTop (max 1 (-b))] with R hR1 hR2
        have hR_pos : 0 < R := lt_trans zero_lt_one (lt_of_le_of_lt (le_max_left 1 (-b)) hR2)
        have hRb : -b < R := lt_of_le_of_lt (le_max_right 1 (-b)) hR2
        have h1 : (w.re + 1) / Real.cos θ * R ≤ Real.exp R := by
          rwa [le_div_iff₀ hR_pos] at hR1
        have h2 : (w.re + 1) * R ≤ Real.exp R * Real.cos θ := by
          have := mul_le_mul_of_nonneg_right h1 hcos_pos.le
          have heq : (w.re + 1) / Real.cos θ * R * Real.cos θ = (w.re + 1) * R := by
            field_simp [hcos_pos.ne']
          linarith
        linarith
      simpa using (Real.tendsto_exp_atBot.comp hlin).const_mul θ
    refine squeeze_zero_norm' ?_ hup
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with R _
    have hmono := intervalIntegral.norm_integral_le_of_norm_le
      (f := fun y : ℝ => F ((R : ℂ) + (y : ℂ) * I))
      (g := fun _ : ℝ => Real.exp (-Real.exp R * Real.cos θ + w.re * R)) hθ0.le
      (Eventually.of_forall fun y hy => by
        rw [hnormF R y]
        apply Real.exp_le_exp.mpr
        have hcos_ge : Real.cos θ ≤ Real.cos y :=
          Real.strictAntiOn_cos.antitoneOn ⟨hy.1.le, hy.2.trans (hθ1.le.trans (by linarith [Real.pi_pos]))⟩
            ⟨hθ0.le, hθ1.le.trans (by linarith [Real.pi_pos])⟩ hy.2
        have h1 : Real.exp R * Real.cos θ ≤ Real.exp R * Real.cos y :=
          mul_le_mul_of_nonneg_left hcos_ge (Real.exp_pos _).le
        have h2 : 0 ≤ w.im * y := mul_nonneg hw_im hy.1.le
        linarith)
      (continuous_const.intervalIntegrable (μ := volume) 0 θ)
    rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hmono
    exact hmono
  have hlim_bot : Tendsto (fun R : ℝ => ∫ x in (-R)..R, F (x : ℂ)) atTop (𝓝 (∫ x : ℝ, F (x : ℂ))) :=
    intervalIntegral_tendsto_integral hbot_int tendsto_neg_atTop_atBot tendsto_id
  have hlim_top : Tendsto (fun R : ℝ => ∫ x in (-R)..R, F ((x : ℂ) + (θ : ℂ) * I)) atTop
      (𝓝 (∫ x : ℝ, F ((x : ℂ) + (θ : ℂ) * I))) :=
    intervalIntegral_tendsto_integral htop_int tendsto_neg_atTop_atBot tendsto_id
  have hlim_diff := hlim_bot.sub hlim_top
  have hlim_rhs : Tendsto (fun R : ℝ =>
      I • (∫ y in (0 : ℝ)..θ, F ((-(R : ℝ) : ℂ) + (y : ℂ) * I)) -
      I • (∫ y in (0 : ℝ)..θ, F ((R : ℂ) + (y : ℂ) * I))) atTop (𝓝 0) := by
    simpa using (hleft_lim.const_smul I).sub (hright_lim.const_smul I)
  have hev : ∀ᶠ R : ℝ in atTop,
      (∫ x in (-R)..R, F (x : ℂ)) - (∫ x in (-R)..R, F ((x : ℂ) + (θ : ℂ) * I)) =
      I • (∫ y in (0 : ℝ)..θ, F ((-(R : ℝ) : ℂ) + (y : ℂ) * I)) -
      I • (∫ y in (0 : ℝ)..θ, F ((R : ℂ) + (y : ℂ) * I)) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR using hrect R hR
  have hsub0 := tendsto_nhds_unique hlim_diff (hlim_rhs.congr' (hev.mono fun _ h => h.symm))
  rw [← hbot_eq]
  exact sub_eq_zero.mp hsub0

private lemma gamma_ray_bound {w : ℂ} (hre1 : 1 / 2 ≤ w.re) (hre2 : w.re ≤ 5) (him : 1 ≤ |w.im|) :
    ‖Complex.Gamma w‖ ≤ 26 * Real.exp 1 * (4 * |w.im|) ^ 5 * Real.exp (-(Real.pi / 2) * |w.im|) := by
  suffices hpos : ∀ z : ℂ, 1 / 2 ≤ z.re → z.re ≤ 5 → 1 ≤ z.im →
      ‖Complex.Gamma z‖ ≤ 26 * Real.exp 1 * (4 * z.im) ^ 5 * Real.exp (-(Real.pi / 2) * z.im) by
    rcases le_total 0 w.im with h0 | h0
    · rw [abs_of_nonneg h0] at him ⊢
      exact hpos w hre1 hre2 him
    · rw [abs_of_nonpos h0] at him ⊢
      have hconj : ‖Complex.Gamma w‖ = ‖Complex.Gamma (starRingEnd ℂ w)‖ := by
        rw [Complex.Gamma_conj, Complex.norm_conj]
      rw [hconj]
      exact hpos (starRingEnd ℂ w) (by simpa using hre1) (by simpa using hre2) (by simpa using him)
  intro z hz1 hz2 hzim
  let θ : ℝ := Real.pi / 2 - (2 * z.im)⁻¹
  have hpi2 : (1 : ℝ) ≤ Real.pi / 2 := by linarith [Real.two_le_pi]
  have hθ0 : 0 < θ := by
    have : (2 * z.im)⁻¹ ≤ 1 / 2 := by rw [inv_le_comm₀ (by positivity) (by norm_num : (0 : ℝ) < 1 / 2)]; linarith
    dsimp only [θ]; linarith
  have hθ1 : θ < Real.pi / 2 := by
    have : 0 < (2 * z.im)⁻¹ := inv_pos.mpr (by linarith)
    dsimp only [θ]; linarith
  have hcos_ge : (4 * z.im)⁻¹ ≤ Real.cos θ := by
    have hsin_eq : Real.cos θ = Real.sin ((2 * z.im)⁻¹) := by dsimp only [θ]; rw [Real.cos_pi_div_two_sub]
    rw [hsin_eq]
    have hx_pos : 0 < (2 * z.im)⁻¹ := inv_pos.mpr (by linarith)
    have hx_le1 : (2 * z.im)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
    have hcube := Real.sin_gt_sub_cube hx_pos
    have h1 : (2 * z.im)⁻¹ / 2 ≤ (2 * z.im)⁻¹ - ((2 * z.im)⁻¹) ^ 3 / 6 := by nlinarith [sq_nonneg ((2 * z.im)⁻¹)]
    have h2 : (4 * z.im)⁻¹ = (2 * z.im)⁻¹ / 2 := by field_simp [(by linarith : z.im ≠ 0)]; ring
    linarith
  have hcos_pos : 0 < Real.cos θ := lt_of_lt_of_le (by positivity) hcos_ge
  rw [gamma_rotated_integral (by linarith) hθ0 hθ1 (by linarith)]
  have hnorm_le : ‖∫ x : ℝ, Complex.exp (-Complex.exp ((x : ℂ) + (θ : ℂ) * I) + z * ((x : ℂ) + (θ : ℂ) * I))‖ ≤
      ∫ x : ℝ, Real.exp (-Real.exp x * Real.cos θ + z.re * x - z.im * θ) := by
    refine (norm_integral_le_integral_norm _).trans_eq ?_
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    dsimp only
    rw [Complex.norm_exp]
    congr 1
    have he : (Complex.exp ((x : ℂ) + (θ : ℂ) * I)).re = Real.exp x * Real.cos θ := by
      rw [Complex.exp_add, Complex.mul_re, ← Complex.ofReal_exp, Complex.ofReal_re,
        Complex.ofReal_im, Complex.exp_ofReal_mul_I_re]; ring
    simp only [Complex.add_re, Complex.neg_re, he, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, sub_zero, add_zero, mul_one,
      Complex.add_im, Complex.mul_im]
    ring
  have heval : (∫ x : ℝ, Real.exp (-Real.exp x * Real.cos θ + z.re * x - z.im * θ)) =
      Real.exp (-z.im * θ) * (Real.cos θ) ^ (-z.re) * Real.Gamma z.re := by
    rw [Real.Gamma_eq_integral (by linarith)]
    have hsub1 : (∫ x : ℝ, Real.exp (-Real.exp x * Real.cos θ + z.re * x - z.im * θ)) =
        Real.exp (-z.im * θ) * ∫ x : ℝ, Real.exp x • (Real.exp (-Real.exp x * Real.cos θ) * (Real.exp x) ^ (z.re - 1)) := by
      rw [← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      dsimp only
      rw [smul_eq_mul, Real.rpow_def_of_pos (Real.exp_pos x), Real.log_exp]
      rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
    rw [hsub1, integral_comp_exp_univ (fun r : ℝ => Real.exp (-r * Real.cos θ) * r ^ (z.re - 1))]
    have hsub2 := integral_comp_mul_left_Ioi (fun t : ℝ => Real.exp (-t) * t ^ (z.re - 1)) 0 hcos_pos
    rw [mul_zero] at hsub2
    have hrew : (∫ r in Ioi (0 : ℝ), Real.exp (-r * Real.cos θ) * r ^ (z.re - 1)) =
        (Real.cos θ) ^ (-z.re) * ∫ t in Ioi (0 : ℝ), Real.exp (-t) * t ^ (z.re - 1) := by
      have hmul : (∫ t in Ioi (0 : ℝ), Real.exp (-t) * t ^ (z.re - 1)) =
          Real.cos θ * ∫ r in Ioi (0 : ℝ), Real.exp (-(Real.cos θ * r)) * (Real.cos θ * r) ^ (z.re - 1) := by
        rw [hsub2, smul_eq_mul, mul_inv_cancel_left₀ hcos_pos.ne']
      rw [hmul, ← mul_assoc, ← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
      have hr_pos : 0 < r := hr
      rw [Real.mul_rpow hcos_pos.le hr_pos.le]
      have h1 : (Real.cos θ) ^ (-z.re) * Real.cos θ * (Real.cos θ) ^ (z.re - 1) = 1 := by
        rw [← Real.rpow_add_one hcos_pos.ne', ← Real.rpow_add hcos_pos]
        have he : -z.re + 1 + (z.re - 1) = 0 := by ring
        rw [he, Real.rpow_zero]
      calc Real.exp (-r * Real.cos θ) * r ^ (z.re - 1)
          = 1 * (Real.exp (-(Real.cos θ * r)) * r ^ (z.re - 1)) := by ring_nf
        _ = ((Real.cos θ) ^ (-z.re) * Real.cos θ * (Real.cos θ) ^ (z.re - 1)) *
            (Real.exp (-(Real.cos θ * r)) * r ^ (z.re - 1)) := by rw [h1]
        _ = (Real.cos θ) ^ (-z.re) * Real.cos θ *
            (Real.exp (-(Real.cos θ * r)) * ((Real.cos θ) ^ (z.re - 1) * r ^ (z.re - 1))) := by ring
    rw [hrew]; ring
  rw [heval] at hnorm_le
  have hexp_le : Real.exp (-z.im * θ) ≤ Real.exp 1 * Real.exp (-(Real.pi / 2) * z.im) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have heq : -z.im * θ = -(Real.pi / 2) * z.im + 1 / 2 := by
      dsimp only [θ]; field_simp [(by linarith : z.im ≠ 0)]; ring
    linarith
  have hcos_pow : (Real.cos θ) ^ (-z.re) ≤ (4 * z.im) ^ (5 : ℕ) := by
    have h1 : (Real.cos θ) ^ (-z.re) ≤ ((4 * z.im)⁻¹) ^ (-z.re) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) hcos_ge (by linarith)
    have h2 : ((4 * z.im)⁻¹) ^ (-z.re) = (4 * z.im) ^ z.re := by
      rw [Real.inv_rpow (by positivity), Real.rpow_neg (by positivity), inv_inv]
    have h3 : (4 * z.im) ^ z.re ≤ (4 * z.im) ^ ((5 : ℕ) : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by exact_mod_cast hz2)
    rw [Real.rpow_natCast] at h3
    linarith
  have hG_le : Real.Gamma z.re ≤ 26 := real_gamma_le_26 hz1 hz2
  have hG_nn : 0 ≤ Real.Gamma z.re := (Real.Gamma_pos_of_pos (by linarith)).le
  calc ‖∫ x : ℝ, Complex.exp (-Complex.exp ((x : ℂ) + (θ : ℂ) * I) + z * ((x : ℂ) + (θ : ℂ) * I))‖
      ≤ Real.exp (-z.im * θ) * (Real.cos θ) ^ (-z.re) * Real.Gamma z.re := hnorm_le
    _ ≤ (Real.exp 1 * Real.exp (-(Real.pi / 2) * z.im)) * (4 * z.im) ^ 5 * 26 := by
        have ha : Real.exp (-z.im * θ) * (Real.cos θ) ^ (-z.re) ≤
            (Real.exp 1 * Real.exp (-(Real.pi / 2) * z.im)) * (4 * z.im) ^ 5 :=
          mul_le_mul hexp_le hcos_pow (Real.rpow_nonneg hcos_pos.le _) (by positivity)
        exact mul_le_mul ha hG_le hG_nn (by positivity)
    _ = 26 * Real.exp 1 * (4 * z.im) ^ 5 * Real.exp (-(Real.pi / 2) * z.im) := by ring

private lemma zeta_euler_maclaurin_of_one_lt_re {s : ℂ} (hs : 1 < s.re) :
    riemannZeta s =
      s / (s - 1) - s * ∫ x in Ioi (1 : ℝ), ((Int.fract x : ℝ) : ℂ) * (x : ℂ) ^ (-s - 1) := by
  have hs_ne1 : s ≠ 1 := fun h => by rw [h] at hs; simp at hs
  have h1ms_ne : 1 - s ≠ 0 := sub_ne_zero.mpr hs_ne1.symm
  have habel : ∀ N : ℕ, 1 ≤ N →
      (∑ k ∈ Finset.Icc 1 N, (1 : ℂ) / (k : ℂ) ^ s) =
        s / (s - 1) - (N : ℂ) ^ (1 - s) / (s - 1) -
          s * ∫ x in Ioc (1 : ℝ) (N : ℝ), ((Int.fract x : ℝ) : ℂ) * (x : ℂ) ^ (-s - 1) := by
    intro N hN
    have hdiff : ∀ t ∈ Icc (1 : ℝ) (N : ℝ),
        DifferentiableAt ℝ (fun x : ℝ => (x : ℂ) ^ (-s)) t := fun t ht =>
      (hasDerivAt_ofReal_cpow_const (lt_of_lt_of_le zero_lt_one ht.1) (-s)).differentiableAt
    have hderiv_eq : ∀ t ∈ Icc (1 : ℝ) (N : ℝ),
        deriv (fun x : ℝ => (x : ℂ) ^ (-s)) t = (-s) * (t : ℂ) ^ (-s - 1) := fun t ht =>
      (hasDerivAt_ofReal_cpow_const (lt_of_lt_of_le zero_lt_one ht.1) (-s)).deriv
    have hint_d : IntegrableOn (deriv (fun x : ℝ => (x : ℂ) ^ (-s))) (Icc (1 : ℝ) (N : ℝ)) volume := by
      refine ContinuousOn.integrableOn_Icc ?_
      have hc : ContinuousOn (fun x : ℝ => (-s) * (x : ℂ) ^ (-s - 1)) (Icc (1 : ℝ) (N : ℝ)) := by
        intro x hx
        have h1 : ContinuousAt (fun u : ℝ => (u : ℂ) ^ (-s - 1)) x :=
          Complex.continuousAt_ofReal_cpow_const x (-s - 1) (Or.inr (lt_of_lt_of_le zero_lt_one hx.1).ne')
        exact (continuousAt_const.mul h1).continuousWithinAt
      exact hc.congr fun x hx => hderiv_eq x hx
    have hsum := sum_mul_eq_sub_sub_integral_mul (c := fun k : ℕ => if k = 0 then (0 : ℂ) else 1)
      (f := fun x : ℝ => (x : ℂ) ^ (-s)) zero_le_one (by exact_mod_cast hN : (1 : ℝ) ≤ (N : ℝ)) hdiff hint_d
    have hfloor_nat : ∀ k : ℕ, (∑ j ∈ Finset.Icc 0 k, if j = 0 then (0 : ℂ) else 1) = (k : ℂ) := fun k => by
      have heq : Finset.Icc 0 k = insert 0 (Finset.Icc 1 k) := by
        ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [heq, Finset.sum_insert (by simp), if_pos rfl, zero_add]
      have hc : (∑ j ∈ Finset.Icc 1 k, if j = 0 then (0 : ℂ) else 1) =
          ∑ _j ∈ Finset.Icc 1 k, (1 : ℂ) :=
        Finset.sum_congr rfl fun j hj => if_neg (by have := (Finset.mem_Icc.mp hj).1; omega)
      rw [hc, Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, mul_one]
    have hfloor_sum : ∀ t : ℝ, 0 ≤ t →
        (∑ k ∈ Finset.Icc 0 ⌊t⌋₊, if k = 0 then (0 : ℂ) else 1) = (⌊t⌋₊ : ℂ) := fun t _ => hfloor_nat ⌊t⌋₊
    have hIcc_Ioc : (∑ k ∈ Finset.Icc 1 N, (1 : ℂ) / (k : ℂ) ^ s) =
        1 + ∑ k ∈ Finset.Ioc 1 N, ((k : ℝ) : ℂ) ^ (-s) * (if k = 0 then (0 : ℂ) else 1) := by
      have heq : Finset.Icc 1 N = insert 1 (Finset.Ioc 1 N) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ioc]; omega
      rw [heq, Finset.sum_insert (by simp)]
      simp only [Nat.cast_one, Complex.one_cpow, div_one]
      congr 1
      refine Finset.sum_congr rfl fun k hk => ?_
      have hk0 : k ≠ 0 := by have := (Finset.mem_Ioc.mp hk).1; omega
      rw [if_neg hk0, mul_one, Complex.cpow_neg, Complex.ofReal_natCast, one_div]
    rw [Nat.floor_one, Nat.floor_natCast] at hsum
    rw [hIcc_Ioc, hsum, hfloor_nat N, hfloor_nat 1, Nat.cast_one, mul_one, Complex.ofReal_one,
      Complex.one_cpow, Complex.ofReal_natCast]
    have hint_split : (∫ t in Ioc (1 : ℝ) (N : ℝ), deriv (fun x : ℝ => (x : ℂ) ^ (-s)) t *
        ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, if k = 0 then (0 : ℂ) else 1) =
        (-s) * (∫ t in Ioc (1 : ℝ) (N : ℝ), (t : ℂ) ^ (-s)) -
        (-s) * (∫ t in Ioc (1 : ℝ) (N : ℝ), ((Int.fract t : ℝ) : ℂ) * (t : ℂ) ^ (-s - 1)) := by
      have hi1 : IntegrableOn (fun t : ℝ => (t : ℂ) ^ (-s)) (Ioc 1 N) volume := by
        refine (ContinuousOn.integrableOn_Icc fun t ht => ?_).mono_set Ioc_subset_Icc_self
        exact (Complex.continuousAt_ofReal_cpow_const t (-s) (Or.inr (zero_lt_one.trans_le ht.1).ne')).continuousWithinAt
      have hi2 : IntegrableOn (fun t : ℝ => ((Int.fract t : ℝ) : ℂ) * (t : ℂ) ^ (-s - 1)) (Ioc 1 N) volume := by
        refine Integrable.mono' ((continuous_const : Continuous fun _ : ℝ => (1 : ℝ)).integrableOn_Icc.mono_set Ioc_subset_Icc_self) ?_ ?_
        · have hm1 : Measurable (fun t : ℝ => ((Int.fract t : ℝ) : ℂ)) :=
            Complex.continuous_ofReal.measurable.comp measurable_fract
          have hm2 : AEStronglyMeasurable (fun t : ℝ => (t : ℂ) ^ (-s - 1)) (volume.restrict (Ioc 1 N)) := by
            refine ContinuousOn.aestronglyMeasurable (fun t ht => ?_) measurableSet_Ioc
            exact (Complex.continuousAt_ofReal_cpow_const t (-s - 1) (Or.inr (zero_lt_one.trans ht.1).ne')).continuousWithinAt
          exact hm1.aestronglyMeasurable.mul hm2
        · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
          have ht_gt1 : 1 < t := ht.1
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Int.fract_nonneg t),
            Complex.norm_cpow_eq_rpow_re_of_pos (zero_lt_one.trans ht_gt1)]
          have hre : (-s - 1).re = -s.re - 1 := by simp
          rw [hre]
          have hp : t ^ (-s.re - 1) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos ht_gt1.le (by linarith)
          exact (mul_le_mul (Int.fract_lt_one t).le hp (Real.rpow_nonneg (zero_lt_one.trans ht_gt1).le _) zero_le_one).trans_eq (mul_one 1)
      rw [← integral_const_mul, ← integral_const_mul, ← integral_sub (hi1.const_mul (-s)) (hi2.const_mul (-s))]
      refine setIntegral_congr_fun measurableSet_Ioc fun t ht => ?_
      have ht_pos : 0 < t := zero_lt_one.trans ht.1
      rw [hderiv_eq t (Ioc_subset_Icc_self ht), hfloor_sum t ht_pos.le]
      have hfl_eq : (⌊t⌋₊ : ℝ) = t - Int.fract t := by
        rw [Int.fract, Int.floor_eq_iff.mpr ⟨by exact_mod_cast Nat.floor_le ht_pos.le,
          by exact_mod_cast Nat.lt_floor_add_one t⟩]
        simp only [Int.cast_natCast]; ring
      have hflC : (⌊t⌋₊ : ℂ) = (t : ℂ) - ((Int.fract t : ℝ) : ℂ) := by exact_mod_cast hfl_eq
      have hpow : (t : ℂ) ^ (-s - 1) * (t : ℂ) = (t : ℂ) ^ (-s) := by
        rw [Complex.cpow_sub _ _ (Complex.ofReal_ne_zero.mpr ht_pos.ne'), Complex.cpow_one,
          div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr ht_pos.ne')]
      rw [hflC]
      linear_combination (-s) * hpow
    have hpow_int : (∫ t in Ioc (1 : ℝ) (N : ℝ), (t : ℂ) ^ (-s)) = ((N : ℂ) ^ (1 - s) - 1) / (1 - s) := by
      rw [← intervalIntegral.integral_of_le (by exact_mod_cast hN : (1 : ℝ) ≤ (N : ℝ))]
      have hd : ∀ t ∈ uIcc (1 : ℝ) (N : ℝ),
          HasDerivAt (fun x : ℝ => (x : ℂ) ^ (1 - s) / (1 - s)) ((t : ℂ) ^ (-s)) t := fun t ht => by
        rw [uIcc_of_le (by exact_mod_cast hN)] at ht
        have h1 := (hasDerivAt_ofReal_cpow_const (zero_lt_one.trans_le ht.1) (1 - s)).div_const (1 - s)
        refine h1.congr_deriv ?_
        have hsub : 1 - s - 1 = -s := by ring
        rw [hsub, mul_div_cancel_left₀ _ h1ms_ne]
      have hc : ContinuousOn (fun t : ℝ => (t : ℂ) ^ (-s)) (uIcc (1 : ℝ) (N : ℝ)) := by
        rw [uIcc_of_le (by exact_mod_cast hN)]
        intro t ht
        exact (Complex.continuousAt_ofReal_cpow_const t (-s) (Or.inr (zero_lt_one.trans_le ht.1).ne')).continuousWithinAt
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hc.intervalIntegrable,
        Complex.ofReal_natCast, Complex.ofReal_one, Complex.one_cpow, sub_div]
    rw [hint_split, hpow_int]
    have hN_pow : (N : ℂ) ^ (-s) * (N : ℂ) = (N : ℂ) ^ (1 - s) := by
      have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      rw [show (1 - s : ℂ) = -s + 1 by ring, Complex.cpow_add _ _ hN0, Complex.cpow_one]
    have h1ms : (1 - s : ℂ) = -(s - 1) := by ring
    rw [hN_pow, h1ms]
    field_simp [hs_ne1]; ring
  have hint_fract : IntegrableOn (fun x : ℝ => ((Int.fract x : ℝ) : ℂ) * (x : ℂ) ^ (-s - 1)) (Ioi 1) volume := by
    refine Integrable.mono' (integrableOn_Ioi_rpow_of_lt (by linarith : -s.re - 1 < -1) zero_lt_one) ?_ ?_
    · have hm1 : Measurable (fun x : ℝ => ((Int.fract x : ℝ) : ℂ)) :=
        Complex.continuous_ofReal.measurable.comp measurable_fract
      have hm2 : AEStronglyMeasurable (fun x : ℝ => (x : ℂ) ^ (-s - 1)) (volume.restrict (Ioi 1)) := by
        refine ContinuousOn.aestronglyMeasurable (fun x hx => ?_) measurableSet_Ioi
        exact (Complex.continuousAt_ofReal_cpow_const x (-s - 1) (Or.inr (zero_lt_one.trans hx).ne')).continuousWithinAt
      exact hm1.aestronglyMeasurable.mul hm2
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Int.fract_nonneg x),
        Complex.norm_cpow_eq_rpow_re_of_pos (zero_lt_one.trans hx)]
      have hre : (-s - 1).re = -s.re - 1 := by simp
      rw [hre]
      exact (mul_le_mul_of_nonneg_right (Int.fract_lt_one x).le
        (Real.rpow_nonneg (zero_lt_one.trans hx).le _)).trans_eq (one_mul _)
  have hlim_lhs : Tendsto (fun N : ℕ => ∑ k ∈ Finset.Icc 1 N, (1 : ℂ) / (k : ℂ) ^ s)
      atTop (𝓝 (riemannZeta s)) := by
    rw [zeta_eq_tsum_one_div_nat_cpow hs]
    have hsum : Summable (fun k : ℕ => (1 : ℂ) / (k : ℂ) ^ s) := by
      rwa [Complex.summable_one_div_nat_cpow]
    have h1 := hsum.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
    refine h1.congr fun N => ?_
    dsimp only [Function.comp_def]
    have hr : Finset.range (N + 1) = insert 0 (Finset.Icc 1 N) := by
      ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
    rw [hr, Finset.sum_insert (by simp), Nat.cast_zero,
      Complex.zero_cpow (Complex.ne_zero_of_one_lt_re hs), div_zero, zero_add]
  have hlim_rhs : Tendsto (fun N : ℕ =>
      s / (s - 1) - (N : ℂ) ^ (1 - s) / (s - 1) -
        s * ∫ x in Ioc (1 : ℝ) (N : ℝ), ((Int.fract x : ℝ) : ℂ) * (x : ℂ) ^ (-s - 1))
      atTop (𝓝 (s / (s - 1) - s * ∫ x in Ioi (1 : ℝ), ((Int.fract x : ℝ) : ℂ) * (x : ℂ) ^ (-s - 1))) := by
    have hN0 : Tendsto (fun N : ℕ => (N : ℂ) ^ (1 - s) / (s - 1)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun N : ℕ => (N : ℂ) ^ (1 - s)) atTop (𝓝 0) := by
        refine squeeze_zero_norm' (a := fun N : ℕ => (N : ℝ) ^ (-(s.re - 1))) ?_
          ((tendsto_rpow_neg_atTop (by linarith : 0 < s.re - 1)).comp tendsto_natCast_atTop_atTop)
        filter_upwards [eventually_ge_atTop 1] with N hN
        have hNp : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
        rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hNp]
        have hre : (1 - s).re = -(s.re - 1) := by simp
        rw [hre]
      simpa using h1.div_const (s - 1)
    have hI : Tendsto (fun N : ℕ => ∫ x in Ioc (1 : ℝ) (N : ℝ), ((Int.fract x : ℝ) : ℂ) * (x : ℂ) ^ (-s - 1))
        atTop (𝓝 (∫ x in Ioi (1 : ℝ), ((Int.fract x : ℝ) : ℂ) * (x : ℂ) ^ (-s - 1))) := by
      have h := intervalIntegral_tendsto_integral_Ioi (a := (1 : ℝ)) hint_fract tendsto_natCast_atTop_atTop
      refine h.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with N hN
      exact intervalIntegral.integral_of_le (by exact_mod_cast hN)
    simpa using ((tendsto_const_nhds.sub hN0).sub (hI.const_mul s))
  have hev : ∀ᶠ N : ℕ in atTop,
      (∑ k ∈ Finset.Icc 1 N, (1 : ℂ) / (k : ℂ) ^ s) =
      s / (s - 1) - (N : ℂ) ^ (1 - s) / (s - 1) -
        s * ∫ x in Ioc (1 : ℝ) (N : ℝ), ((Int.fract x : ℝ) : ℂ) * (x : ℂ) ^ (-s - 1) := by
    filter_upwards [eventually_ge_atTop 1] with N hN using habel N hN
  exact tendsto_nhds_unique hlim_lhs (hlim_rhs.congr' (hev.mono fun _ h => h.symm))

private lemma differentiableOn_fract_integral :
    DifferentiableOn ℂ
      (fun s : ℂ => ∫ x in Ioi (1 : ℝ), ((Int.fract x : ℝ) : ℂ) * (x : ℂ) ^ (-s - 1))
      {s : ℂ | 0 < s.re} := by
  intro s₀ hs₀
  have hs₀_pos : 0 < s₀.re := hs₀
  let ε : ℝ := s₀.re / 2
  have hε_pos : 0 < ε := by positivity
  let F : ℂ → ℝ → ℂ := fun s x => ((Int.fract x : ℝ) : ℂ) * (x : ℂ) ^ (-s - 1)
  let F' : ℂ → ℝ → ℂ := fun s x =>
    ((Int.fract x : ℝ) : ℂ) * ((x : ℂ) ^ (-s - 1) * (-((Real.log x : ℝ) : ℂ)))
  let bound : ℝ → ℝ := fun x => (4 / s₀.re) * x ^ (-1 - s₀.re / 4)
  have hF_meas : ∀ᶠ s in 𝓝 s₀, AEStronglyMeasurable (F s) (volume.restrict (Ioi 1)) := by
    refine Eventually.of_forall fun s => ?_
    have hm1 : Measurable (fun x : ℝ => ((Int.fract x : ℝ) : ℂ)) :=
      Complex.continuous_ofReal.measurable.comp measurable_fract
    have hm2 : AEStronglyMeasurable (fun x : ℝ => (x : ℂ) ^ (-s - 1)) (volume.restrict (Ioi 1)) := by
      refine ContinuousOn.aestronglyMeasurable (fun x hx => ?_) measurableSet_Ioi
      exact (Complex.continuousAt_ofReal_cpow_const x (-s - 1) (Or.inr (zero_lt_one.trans hx).ne')).continuousWithinAt
    exact hm1.aestronglyMeasurable.mul hm2
  have hF_int : Integrable (F s₀) (volume.restrict (Ioi 1)) := by
    refine Integrable.mono' (integrableOn_Ioi_rpow_of_lt (by linarith : -s₀.re - 1 < -1) zero_lt_one)
      (hF_meas.self_of_nhds) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    dsimp only [F]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Int.fract_nonneg x),
      Complex.norm_cpow_eq_rpow_re_of_pos (zero_lt_one.trans hx)]
    have hre : (-s₀ - 1).re = -s₀.re - 1 := by simp
    rw [hre]
    exact (mul_le_mul_of_nonneg_right (Int.fract_lt_one x).le
      (Real.rpow_nonneg (zero_lt_one.trans hx).le _)).trans_eq (one_mul _)
  have hF'_meas : AEStronglyMeasurable (F' s₀) (volume.restrict (Ioi 1)) := by
    have hm1 : Measurable (fun x : ℝ => ((Int.fract x : ℝ) : ℂ)) :=
      Complex.continuous_ofReal.measurable.comp measurable_fract
    have hm2 : AEStronglyMeasurable (fun x : ℝ => (x : ℂ) ^ (-s₀ - 1)) (volume.restrict (Ioi 1)) := by
      refine ContinuousOn.aestronglyMeasurable (fun x hx => ?_) measurableSet_Ioi
      exact (Complex.continuousAt_ofReal_cpow_const x (-s₀ - 1) (Or.inr (zero_lt_one.trans hx).ne')).continuousWithinAt
    have hm3 : Measurable (fun x : ℝ => -((Real.log x : ℝ) : ℂ)) :=
      (Complex.continuous_ofReal.measurable.comp Real.measurable_log).neg
    exact hm1.aestronglyMeasurable.mul (hm2.mul hm3.aestronglyMeasurable)
  have hbound_int : Integrable bound (volume.restrict (Ioi 1)) :=
    (integrableOn_Ioi_rpow_of_lt (by linarith : -1 - s₀.re / 4 < -1) zero_lt_one).const_mul (4 / s₀.re)
  have hbound : ∀ᵐ x ∂(volume.restrict (Ioi 1)), ∀ s ∈ Metric.ball s₀ ε, ‖F' s x‖ ≤ bound x := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx s hs
    have hx_gt1 : 1 < x := hx
    have hx_pos : 0 < x := zero_lt_one.trans hx_gt1
    have hs_re : s₀.re / 2 < s.re := by
      have h1 : ‖s - s₀‖ < ε := by simpa [dist_eq_norm] using Metric.mem_ball.mp hs
      have h2 := (Complex.abs_re_le_norm (s - s₀)).trans_lt h1
      rw [Complex.sub_re, abs_lt] at h2
      dsimp only [ε] at h2; linarith
    dsimp only [F', bound]
    rw [norm_mul, norm_mul, norm_neg, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs, abs_of_nonneg (Int.fract_nonneg x), abs_of_nonneg (Real.log_nonneg hx_gt1.le),
      Complex.norm_cpow_eq_rpow_re_of_pos hx_pos]
    have hre : (-s - 1).re = -s.re - 1 := by simp
    rw [hre]
    have hlog : Real.log x ≤ x ^ (s₀.re / 4) / (s₀.re / 4) :=
      Real.log_le_rpow_div hx_pos.le (by positivity)
    have hpow : x ^ (-s.re - 1) ≤ x ^ (-s₀.re / 2 - 1) :=
      Real.rpow_le_rpow_of_exponent_le hx_gt1.le (by linarith)
    calc Int.fract x * (x ^ (-s.re - 1) * Real.log x)
        ≤ 1 * (x ^ (-s₀.re / 2 - 1) * (x ^ (s₀.re / 4) / (s₀.re / 4))) := by
          refine mul_le_mul (Int.fract_lt_one x).le
            (mul_le_mul hpow hlog (Real.log_nonneg hx_gt1.le) (Real.rpow_nonneg hx_pos.le _))
            (mul_nonneg (Real.rpow_nonneg hx_pos.le _) (Real.log_nonneg hx_gt1.le)) zero_le_one
      _ = (4 / s₀.re) * (x ^ (-s₀.re / 2 - 1) * x ^ (s₀.re / 4)) := by field_simp [hs₀_pos.ne']
      _ = (4 / s₀.re) * x ^ (-1 - s₀.re / 4) := by
          rw [← Real.rpow_add hx_pos]; congr 2; ring
  have hderiv : ∀ᵐ x ∂(volume.restrict (Ioi 1)), ∀ s ∈ Metric.ball s₀ ε,
      HasDerivAt (fun w => F w x) (F' s x) s := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx s _
    have hx_pos : 0 < x := zero_lt_one.trans hx
    have hxC : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx_pos.ne'
    have h1 : HasDerivAt (fun w : ℂ => -w - 1) (-1) s := (hasDerivAt_id s).neg.sub_const 1
    have h2 : HasDerivAt (fun w : ℂ => (x : ℂ) ^ (-w - 1))
        ((x : ℂ) ^ (-s - 1) * Complex.log (x : ℂ) * (-1)) s :=
      h1.const_cpow (.inl hxC)
    refine (h2.const_mul ((Int.fract x : ℝ) : ℂ)).congr_deriv ?_
    dsimp only [F']
    rw [← Complex.ofReal_log hx_pos.le]; ring
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds s₀ hε_pos)
    hF_meas hF_int hF'_meas hbound hbound_int hderiv).2.differentiableAt.differentiableWithinAt

private lemma zeta_euler_maclaurin_im_ne_zero {s : ℂ} (hs_re : 0 < s.re) (hs_im : s.im ≠ 0) :
    riemannZeta s =
      s / (s - 1) - s * ∫ x in Ioi (1 : ℝ), ((Int.fract x : ℝ) : ℂ) * (x : ℂ) ^ (-s - 1) := by
  let R : ℂ → ℂ := fun z =>
    z / (z - 1) - z * ∫ x in Ioi (1 : ℝ), ((Int.fract x : ℝ) : ℂ) * (x : ℂ) ^ (-z - 1)
  have hcheck : ∀ (sgn : ℝ), (sgn = 1 ∨ sgn = -1) → ∀ z : ℂ, 0 < z.re → 0 < sgn * z.im →
      riemannZeta z = R z := by
    intro sgn hsgn z hz_re hz_im
    let Q : Set ℂ := {w : ℂ | 0 < w.re ∧ 0 < sgn * w.im}
    have hQ_open : IsOpen Q :=
      (isOpen_lt continuous_const Complex.continuous_re).inter
        (isOpen_lt continuous_const (continuous_const.mul Complex.continuous_im))
    have hQ_conv : Convex ℝ Q := by
      intro x hx y hy a b ha hb hab
      refine ⟨?_, ?_⟩
      · simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, sub_zero]
        rcases eq_or_lt_of_le ha with rfl | ha_pos
        · simp only [zero_mul, zero_add]; nlinarith [hy.1]
        · nlinarith [hx.1, hy.1]
      · simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, add_zero]
        rcases eq_or_lt_of_le ha with rfl | ha_pos
        · simp only [zero_mul, zero_add]; nlinarith [hy.2]
        · nlinarith [hx.2, hy.2]
    have hQ_ne1 : ∀ w ∈ Q, w ≠ 1 := fun w hw h1 => by
      rw [h1] at hw; dsimp only [Q] at hw; simp at hw
    have hζ_an : AnalyticOnNhd ℂ riemannZeta Q :=
      (DifferentiableOn.analyticOnNhd (fun w hw => (differentiableAt_riemannZeta (hQ_ne1 w hw)).differentiableWithinAt) hQ_open)
    have hR_an : AnalyticOnNhd ℂ R Q := by
      refine DifferentiableOn.analyticOnNhd ?_ hQ_open
      intro w hw
      have h1 : DifferentiableAt ℂ (fun u : ℂ => u / (u - 1)) w :=
        differentiableAt_id.div (differentiableAt_id.sub_const 1) (sub_ne_zero.mpr (hQ_ne1 w hw))
      have h2 : DifferentiableAt ℂ
          (fun u : ℂ => ∫ x in Ioi (1 : ℝ), ((Int.fract x : ℝ) : ℂ) * (x : ℂ) ^ (-u - 1)) w :=
        differentiableOn_fract_integral.differentiableAt
          ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds hw.1)
      exact (h1.sub (differentiableAt_id.mul h2)).differentiableWithinAt
    let w₀ : ℂ := (2 : ℂ) + (sgn : ℂ) * I
    have hw₀_Q : w₀ ∈ Q := by
      refine ⟨by simp [w₀], ?_⟩
      simp only [w₀, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
        Complex.I_im, Complex.I_re, mul_one, mul_zero, add_zero]
      rcases hsgn with rfl | rfl <;> norm_num
    have hev : riemannZeta =ᶠ[𝓝 w₀] R := by
      have hopen : IsOpen {w : ℂ | 1 < w.re} := isOpen_lt continuous_const Complex.continuous_re
      filter_upwards [hopen.mem_nhds (by simp [w₀] : 1 < w₀.re)] with w hw
      exact zeta_euler_maclaurin_of_one_lt_re hw
    exact hζ_an.eqOn_of_preconnected_of_eventuallyEq hR_an hQ_conv.isPreconnected hw₀_Q hev ⟨hz_re, hz_im⟩
  rcases lt_or_gt_of_ne hs_im with hneg | hpos
  · exact hcheck (-1) (.inr rfl) s hs_re (by linarith)
  · exact hcheck 1 (.inl rfl) s hs_re (by linarith)

private lemma zeta_re_half_bound {s : ℂ} (hre1 : 1 / 2 ≤ s.re) (hre2 : s.re ≤ 8) (him : 4 ≤ |s.im|) :
    ‖riemannZeta s‖ ≤ 10 * (|s.im| + 2) := by
  have hs_im_ne : s.im ≠ 0 := fun h => by rw [h, abs_zero] at him; linarith
  rw [zeta_euler_maclaurin_im_ne_zero (by linarith) hs_im_ne]
  have hs_norm : ‖s‖ ≤ |s.im| + 8 := by
    calc ‖s‖ ≤ |s.re| + |s.im| := Complex.norm_le_abs_re_add_abs_im s
      _ = s.re + |s.im| := by rw [abs_of_nonneg (by linarith)]
      _ ≤ |s.im| + 8 := by linarith
  have hs1_ge : 4 ≤ ‖s - 1‖ := by
    have h1 : |s.im| = |(s - 1).im| := by simp
    exact him.trans (h1.le.trans (Complex.abs_im_le_norm (s - 1)))
  have hterm1 : ‖s / (s - 1)‖ ≤ (|s.im| + 8) / 4 := by
    rw [norm_div]
    exact div_le_div₀ (by positivity) hs_norm (by norm_num) hs1_ge
  have hint_le : ‖∫ x in Ioi (1 : ℝ), ((Int.fract x : ℝ) : ℂ) * (x : ℂ) ^ (-s - 1)‖ ≤ 2 := by
    have hdom : IntegrableOn (fun x : ℝ => x ^ (-(3 / 2 : ℝ))) (Ioi 1) volume :=
      integrableOn_Ioi_rpow_of_lt (by norm_num) zero_lt_one
    have hnorm : ‖∫ x in Ioi (1 : ℝ), ((Int.fract x : ℝ) : ℂ) * (x : ℂ) ^ (-s - 1)‖ ≤
        ∫ x in Ioi (1 : ℝ), x ^ (-(3 / 2 : ℝ)) := by
      refine (norm_integral_le_integral_norm _).trans ?_
      refine setIntegral_mono_on ?_ hdom measurableSet_Ioi fun x hx => ?_
      · refine (Integrable.mono' hdom ?_ ?_).norm
        · have hm1 : Measurable (fun x : ℝ => ((Int.fract x : ℝ) : ℂ)) :=
            Complex.continuous_ofReal.measurable.comp measurable_fract
          have hm2 : AEStronglyMeasurable (fun x : ℝ => (x : ℂ) ^ (-s - 1)) (volume.restrict (Ioi 1)) := by
            refine ContinuousOn.aestronglyMeasurable (fun x hx => ?_) measurableSet_Ioi
            exact (Complex.continuousAt_ofReal_cpow_const x (-s - 1) (Or.inr (zero_lt_one.trans hx).ne')).continuousWithinAt
          exact hm1.aestronglyMeasurable.mul hm2
        · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
          have hx_gt1 : 1 < x := hx
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Int.fract_nonneg x),
            Complex.norm_cpow_eq_rpow_re_of_pos (zero_lt_one.trans hx_gt1)]
          have hre : (-s - 1).re = -s.re - 1 := by simp
          rw [hre]
          have hp : x ^ (-s.re - 1) ≤ x ^ (-(3 / 2 : ℝ)) :=
            Real.rpow_le_rpow_of_exponent_le hx_gt1.le (by linarith)
          exact (mul_le_mul (Int.fract_lt_one x).le hp (Real.rpow_nonneg (zero_lt_one.trans hx_gt1).le _) zero_le_one).trans_eq (one_mul _)
      · have hx_gt1 : 1 < x := hx
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Int.fract_nonneg x),
          Complex.norm_cpow_eq_rpow_re_of_pos (zero_lt_one.trans hx_gt1)]
        have hre : (-s - 1).re = -s.re - 1 := by simp
        rw [hre]
        have hp : x ^ (-s.re - 1) ≤ x ^ (-(3 / 2 : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le hx_gt1.le (by linarith)
        exact (mul_le_mul (Int.fract_lt_one x).le hp (Real.rpow_nonneg (zero_lt_one.trans hx_gt1).le _) zero_le_one).trans_eq (one_mul _)
    have heval : (∫ x in Ioi (1 : ℝ), x ^ (-(3 / 2 : ℝ))) = 2 := by
      rw [integral_Ioi_rpow_of_lt (by norm_num : -(3 / 2 : ℝ) < -1) zero_lt_one]
      norm_num
    linarith
  calc ‖s / (s - 1) - s * ∫ x in Ioi (1 : ℝ), ((Int.fract x : ℝ) : ℂ) * (x : ℂ) ^ (-s - 1)‖
      ≤ ‖s / (s - 1)‖ + ‖s‖ * ‖∫ x in Ioi (1 : ℝ), ((Int.fract x : ℝ) : ℂ) * (x : ℂ) ^ (-s - 1)‖ := by
        simpa [norm_mul] using norm_sub_le (s / (s - 1))
          (s * ∫ x in Ioi (1 : ℝ), ((Int.fract x : ℝ) : ℂ) * (x : ℂ) ^ (-s - 1))
    _ ≤ (|s.im| + 8) / 4 + (|s.im| + 8) * 2 := by
        have h2 : ‖s‖ * ‖∫ x in Ioi (1 : ℝ), ((Int.fract x : ℝ) : ℂ) * (x : ℂ) ^ (-s - 1)‖ ≤
            (|s.im| + 8) * 2 :=
          mul_le_mul hs_norm hint_le (norm_nonneg _) (by positivity)
        linarith
    _ ≤ 10 * (|s.im| + 2) := by linarith

private lemma zeta_poly_bound {z : ℂ} (hre1 : -4 ≤ z.re) (hre2 : z.re ≤ 8) (him : 4 ≤ |z.im|) :
    ‖riemannZeta z‖ ≤ 2000000 * (|z.im| + 2) ^ 6 := by
  by_cases hhalf : 1 / 2 ≤ z.re
  · have h1 := zeta_re_half_bound hhalf hre2 him
    have hpow : |z.im| + 2 ≤ (|z.im| + 2) ^ 6 := by
      have hg1 : 1 ≤ |z.im| + 2 := by linarith
      calc |z.im| + 2 = (|z.im| + 2) ^ 1 := (pow_one _).symm
        _ ≤ (|z.im| + 2) ^ 6 := pow_le_pow_right₀ hg1 (by norm_num)
    nlinarith
  · push Not at hhalf
    let w : ℂ := 1 - z
    have hw_re1 : 1 / 2 ≤ w.re := by simp [w]; linarith
    have hw_re2 : w.re ≤ 5 := by simp [w]; linarith
    have hw_im : |w.im| = |z.im| := by simp [w]
    have hw_ne_neg : ∀ n : ℕ, w ≠ -(n : ℂ) := fun n h => by
      have := congrArg Complex.re h; simp [w] at this; linarith
    have hw_ne1 : w ≠ 1 := fun h => by
      have := congrArg Complex.im h; simp [w] at this; rw [this, abs_zero] at him; linarith
    have hfe := riemannZeta_one_sub hw_ne_neg hw_ne1
    have h1mw : 1 - w = z := by dsimp only [w]; ring
    rw [h1mw] at hfe
    rw [hfe, norm_mul, norm_mul, norm_mul]
    have h2pi_le : ‖(2 : ℂ) * ((2 * Real.pi : ℂ) ^ (-w))‖ ≤ 2 := by
      rw [norm_mul, Complex.norm_ofNat]
      have hpos : 0 < 2 * Real.pi := by positivity
      rw [show (2 * Real.pi : ℂ) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; rfl,
        Complex.norm_cpow_eq_rpow_re_of_pos hpos, Complex.neg_re]
      have hle1 : (2 * Real.pi) ^ (-w.re) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos (by linarith [Real.two_le_pi]) (by linarith)
      linarith
    have hcos_le : ‖Complex.cos ((Real.pi : ℂ) * w / 2)‖ ≤ Real.exp ((Real.pi / 2) * |z.im|) := by
      rw [Complex.cos]
      have hneg_arg : -((Real.pi : ℂ) * w / 2) * I = -((Real.pi : ℂ) * w / 2 * I) := by ring
      rw [hneg_arg]
      have h1 : ‖Complex.exp ((Real.pi : ℂ) * w / 2 * I)‖ = Real.exp (-(Real.pi / 2) * w.im) := by
        rw [Complex.norm_exp]; congr 1
        simp only [Complex.mul_re, Complex.div_ofNat_re, Complex.ofReal_re, Complex.ofReal_im,
          Complex.I_re, Complex.I_im, mul_zero, sub_zero, zero_mul, add_zero, mul_one,
          Complex.div_ofNat_im, Complex.mul_im]; ring
      have h2 : ‖Complex.exp (-((Real.pi : ℂ) * w / 2 * I))‖ = Real.exp ((Real.pi / 2) * w.im) := by
        rw [Complex.norm_exp]; congr 1
        simp only [Complex.neg_re, Complex.mul_re, Complex.div_ofNat_re, Complex.ofReal_re,
          Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, sub_zero, zero_mul, add_zero,
          mul_one, Complex.div_ofNat_im, Complex.mul_im]; ring
      have he1 : Real.exp (-(Real.pi / 2) * w.im) ≤ Real.exp ((Real.pi / 2) * |z.im|) := by
        apply Real.exp_le_exp.mpr; rw [← hw_im]; nlinarith [Real.pi_pos, neg_le_abs w.im]
      have he2 : Real.exp ((Real.pi / 2) * w.im) ≤ Real.exp ((Real.pi / 2) * |z.im|) := by
        apply Real.exp_le_exp.mpr; rw [← hw_im]; nlinarith [Real.pi_pos, le_abs_self w.im]
      calc ‖(Complex.exp ((Real.pi : ℂ) * w / 2 * I) + Complex.exp (-((Real.pi : ℂ) * w / 2 * I))) / 2‖
          ≤ (‖Complex.exp ((Real.pi : ℂ) * w / 2 * I)‖ + ‖Complex.exp (-((Real.pi : ℂ) * w / 2 * I))‖) / 2 := by
            rw [norm_div, Complex.norm_ofNat]; gcongr; exact norm_add_le _ _
        _ = (Real.exp (-(Real.pi / 2) * w.im) + Real.exp ((Real.pi / 2) * w.im)) / 2 := by rw [h1, h2]
        _ ≤ (Real.exp ((Real.pi / 2) * |z.im|) + Real.exp ((Real.pi / 2) * |z.im|)) / 2 := by linarith
        _ = Real.exp ((Real.pi / 2) * |z.im|) := by ring
    have hG_le : ‖Complex.Gamma w‖ ≤ 26 * Real.exp 1 * (4 * |z.im|) ^ 5 * Real.exp (-(Real.pi / 2) * |z.im|) := by
      rw [← hw_im]; exact gamma_ray_bound hw_re1 hw_re2 (by linarith)
    have hζ_le : ‖riemannZeta w‖ ≤ 10 * (|z.im| + 2) := by
      rw [← hw_im]; exact zeta_re_half_bound hw_re1 (by linarith) (by linarith)
    have he1 : Real.exp 1 ≤ 3 := Real.exp_one_lt_d9.le.trans (by norm_num)
    have hprod : ‖(2 : ℂ) * (2 * Real.pi : ℂ) ^ (-w)‖ * ‖Complex.Gamma w‖ *
        ‖Complex.cos ((Real.pi : ℂ) * w / 2)‖ * ‖riemannZeta w‖ ≤
        2 * (26 * Real.exp 1 * (4 * |z.im|) ^ 5 * Real.exp (-(Real.pi / 2) * |z.im|)) *
        Real.exp ((Real.pi / 2) * |z.im|) * (10 * (|z.im| + 2)) := by
      gcongr
    have hcancel : Real.exp (-(Real.pi / 2) * |z.im|) * Real.exp ((Real.pi / 2) * |z.im|) = 1 := by
      rw [← Real.exp_add]; simp
    have h5 : (4 * |z.im|) ^ 5 ≤ 1024 * (|z.im| + 2) ^ 5 := by
      have : |z.im| ^ 5 ≤ (|z.im| + 2) ^ 5 := pow_le_pow_left₀ (abs_nonneg _) (by linarith) 5
      nlinarith
    calc ‖(2 : ℂ) * (2 * Real.pi : ℂ) ^ (-w)‖ * ‖Complex.Gamma w‖ *
            ‖Complex.cos ((Real.pi : ℂ) * w / 2)‖ * ‖riemannZeta w‖
        ≤ 2 * (26 * Real.exp 1 * (4 * |z.im|) ^ 5 * Real.exp (-(Real.pi / 2) * |z.im|)) *
            Real.exp ((Real.pi / 2) * |z.im|) * (10 * (|z.im| + 2)) := hprod
      _ = 520 * Real.exp 1 * (4 * |z.im|) ^ 5 * (|z.im| + 2) *
            (Real.exp (-(Real.pi / 2) * |z.im|) * Real.exp ((Real.pi / 2) * |z.im|)) := by ring
      _ = 520 * Real.exp 1 * (4 * |z.im|) ^ 5 * (|z.im| + 2) := by rw [hcancel, mul_one]
      _ ≤ 520 * 3 * (1024 * (|z.im| + 2) ^ 5) * (|z.im| + 2) := by gcongr
      _ = 1597440 * (|z.im| + 2) ^ 6 := by ring
      _ ≤ 2000000 * (|z.im| + 2) ^ 6 := by gcongr; norm_num

private lemma zeta_re_two_lower (t : ℝ) :
    (1 / 4 : ℝ) ≤ ‖riemannZeta (2 + (t : ℂ) * I)‖ := by
  let s : ℂ := 2 + (t : ℂ) * I
  have hs_re : s.re = 2 := by simp [s]
  have hs_gt1 : 1 < s.re := by linarith
  rw [zeta_eq_tsum_one_div_nat_add_one_cpow hs_gt1]
  have hsum0 : Summable (fun n : ℕ => (1 : ℂ) / ((n : ℂ) ^ s)) :=
    Complex.summable_one_div_nat_cpow.mpr hs_gt1
  have hsum : Summable (fun n : ℕ => (1 : ℂ) / ((n + 1 : ℂ) ^ s)) := by
    have h := (summable_nat_add_iff 1).mpr hsum0
    exact h.congr fun n => by push_cast; rfl
  rw [hsum.tsum_eq_zero_add]
  simp only [Nat.cast_zero, zero_add, Complex.one_cpow, div_one]
  have htail_le : ‖∑' n : ℕ, (1 : ℂ) / ((n + 1 + 1 : ℂ) ^ s)‖ ≤ 3 / 4 := by
    have hsum_tail : Summable (fun n : ℕ => (1 : ℂ) / ((n + 1 + 1 : ℂ) ^ s)) := by
      have h := (summable_nat_add_iff 1).mpr hsum
      exact h.congr fun n => by push_cast; ring_nf
    have hsum_r0 : Summable (fun n : ℕ => (1 : ℝ) / ((n : ℝ) ^ 2)) :=
      Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 2)
    have hsum_r : Summable (fun n : ℕ => (1 : ℝ) / ((n + 2 : ℝ) ^ 2)) := by
      have h := (summable_nat_add_iff 2).mpr hsum_r0
      exact h.congr fun n => by push_cast; rfl
    have hle1 : ‖∑' n : ℕ, (1 : ℂ) / ((n + 1 + 1 : ℂ) ^ s)‖ ≤ ∑' n : ℕ, (1 : ℝ) / ((n + 2 : ℝ) ^ 2) := by
      refine (norm_tsum_le_tsum_norm hsum_tail.norm).trans_eq ?_
      refine tsum_congr fun n => ?_
      have hn_pos : (0 : ℝ) < (n + 2 : ℝ) := by positivity
      rw [norm_div, norm_one, show ((n : ℂ) + 1 + 1) = ((n + 2 : ℝ) : ℂ) by push_cast; ring,
        Complex.norm_cpow_eq_rpow_re_of_pos hn_pos, hs_re, Real.rpow_two]
    have hle2 : (∑' n : ℕ, (1 : ℝ) / ((n + 2 : ℝ) ^ 2)) ≤ 3 / 4 := by
      rw [hsum_r.tsum_eq_zero_add]
      have htele_eq : ∀ n : ℕ, (1 : ℝ) / (n + 2 : ℝ) - 1 / (n + 3 : ℝ) =
          1 / ((n + 2 : ℝ) * (n + 3 : ℝ)) := fun n => by
        have h1 : (n : ℝ) + 2 ≠ 0 := by positivity
        have h2 : (n : ℝ) + 3 ≠ 0 := by positivity
        field_simp [h1, h2]; ring
      have htele : Summable (fun n : ℕ => (1 : ℝ) / (n + 2 : ℝ) - 1 / (n + 3 : ℝ)) := by
        refine Summable.of_nonneg_of_le (fun n => ?_) (fun n => ?_) hsum_r
        · rw [htele_eq n]; positivity
        · rw [htele_eq n]; exact one_div_le_one_div_of_le (by positivity) (by nlinarith)
      have htel_sum : (∑' n : ℕ, ((1 : ℝ) / (n + 2 : ℝ) - 1 / (n + 3 : ℝ))) = 1 / 2 := by
        have hpart : ∀ N : ℕ, (∑ n ∈ Finset.range N, ((1 : ℝ) / (n + 2 : ℝ) - 1 / (n + 3 : ℝ))) =
            1 / 2 - 1 / (N + 2 : ℝ) := by
          intro N
          induction N with
          | zero => norm_num
          | succ k ih => rw [Finset.sum_range_succ, ih]; push_cast; ring
        have hlim : Tendsto (fun N : ℕ => ∑ n ∈ Finset.range N, ((1 : ℝ) / (n + 2 : ℝ) - 1 / (n + 3 : ℝ)))
            atTop (𝓝 (1 / 2 : ℝ)) := by
          simp_rw [hpart]
          have h0 : Tendsto (fun N : ℕ => (1 : ℝ) / (N + 2 : ℝ)) atTop (𝓝 0) :=
            tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
          simpa using tendsto_const_nhds.sub h0
        exact tendsto_nhds_unique htele.hasSum.tendsto_sum_nat hlim
      have hsum_r1 : Summable (fun n : ℕ => (1 : ℝ) / (((n + 1 : ℕ) : ℝ) + 2) ^ 2) :=
        hsum_r.comp_injective (add_left_injective 1)
      have hcmp : (∑' n : ℕ, (1 : ℝ) / (((n + 1 : ℕ) : ℝ) + 2) ^ 2) ≤
          ∑' n : ℕ, ((1 : ℝ) / (n + 2 : ℝ) - 1 / (n + 3 : ℝ)) := by
        refine Summable.tsum_le_tsum (fun n => ?_) hsum_r1 htele
        rw [htele_eq n, Nat.cast_add, Nat.cast_one]
        have hle_den : ((n : ℝ) + 2) * ((n : ℝ) + 3) ≤ ((n : ℝ) + 1 + 2) ^ 2 := by
          have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
          nlinarith
        exact one_div_le_one_div_of_le (by positivity) hle_den
      have h0 : (1 : ℝ) / (((0 : ℕ) : ℝ) + 2) ^ 2 = 1 / 4 := by norm_num
      linarith
    linarith
  have htri := norm_sub_norm_le (1 : ℂ) (-(∑' n : ℕ, (1 : ℂ) / ((n + 1 + 1 : ℂ) ^ s)))
  rw [sub_neg_eq_add, norm_one, norm_neg] at htri
  simp only [Nat.cast_add, Nat.cast_one]
  linarith

/- Section 2: Local Zero Count and Logarithmic Derivative Representation (Jensen + Borel–Carathéodory) -/

private lemma extract_single_zero {U : Set ℂ} {f : ℂ → ℂ} (hf : AnalyticOnNhd ℂ f U)
    {ρ : ℂ} (hρ : ρ ∈ U) (hne : analyticOrderAt f ρ ≠ ⊤) :
    ∃ g : ℂ → ℂ, AnalyticOnNhd ℂ g U ∧ g ρ ≠ 0 ∧
      (∀ z ∈ U, f z = ((z - ρ) / 3) ^ (analyticOrderNatAt f ρ) * g z) := by
  let m : ℕ := analyticOrderNatAt f ρ
  have hm : analyticOrderAt f ρ = (m : ℕ∞) := by
    dsimp only [m, analyticOrderNatAt]
    cases h : analyticOrderAt f ρ with
    | top => exact (hne h).elim
    | coe k => rfl
  obtain ⟨q, hq_an, hq_ne, hq_eq⟩ := (hf ρ hρ).analyticOrderAt_eq_natCast.mp hm
  let g : ℂ → ℂ := fun z => if z = ρ then (3 : ℂ) ^ m * q ρ else f z / ((z - ρ) / 3) ^ m
  have h3_ne : (3 : ℂ) ≠ 0 := by norm_num
  have hg_near_ρ : g =ᶠ[𝓝 ρ] fun z => (3 : ℂ) ^ m * q z := by
    filter_upwards [hq_eq] with z hz
    by_cases hzr : z = ρ
    · simp [g, hzr]
    · simp only [g, if_neg hzr]
      rw [hz, smul_eq_mul, div_pow]
      have hne_z : (z - ρ) ^ m ≠ 0 := pow_ne_zero m (sub_ne_zero.mpr hzr)
      field_simp [hne_z, pow_ne_zero m h3_ne]
  refine ⟨g, ?_, ?_, ?_⟩
  · intro z hz
    by_cases hzr : z = ρ
    · rw [hzr]
      exact (analyticAt_const.mul hq_an).congr hg_near_ρ.symm
    · have hne_open : IsOpen {w : ℂ | w ≠ ρ} := isOpen_ne
      have hnear : g =ᶠ[𝓝 z] fun w => f w / ((w - ρ) / 3) ^ m := by
        filter_upwards [hne_open.mem_nhds hzr] with w hw
        simp [g, hw]
      have hden_an : AnalyticAt ℂ (fun w : ℂ => ((w - ρ) / 3) ^ m) z :=
        ((analyticAt_id.sub analyticAt_const).div analyticAt_const h3_ne).pow m
      have hden_ne : ((z - ρ) / 3) ^ m ≠ 0 := pow_ne_zero m (div_ne_zero (sub_ne_zero.mpr hzr) h3_ne)
      exact ((hf z hz).div hden_an hden_ne).congr hnear.symm
  · simp only [g, if_pos rfl]
    exact mul_ne_zero (pow_ne_zero m h3_ne) hq_ne
  · intro z _
    by_cases hzr : z = ρ
    · subst hzr
      rcases eq_or_ne m 0 with hm0 | hm0
      · have hfz : f z = q z := by
          have := hq_eq.self_of_nhds
          simpa [hm0] using this
        dsimp only [m] at hm0
        simp [g, m, hm0, hfz]
      · have hfz : f z = 0 := by
          have := hq_eq.self_of_nhds
          simpa [zero_pow hm0] using this
        dsimp only [m] at hm0
        simp [hfz, hm0]
    · simp only [g, if_neg hzr]
      have hden_ne : ((z - ρ) / 3) ^ m ≠ 0 := pow_ne_zero m (div_ne_zero (sub_ne_zero.mpr hzr) h3_ne)
      rw [mul_div_cancel₀ _ hden_ne]

private lemma extract_finset_zeros {U : Set ℂ} (hU : IsOpen U) {f : ℂ → ℂ} (hf : AnalyticOnNhd ℂ f U)
    (Z : Finset ℂ) (hZU : ∀ ρ ∈ Z, ρ ∈ U) (hne : ∀ ρ ∈ Z, analyticOrderAt f ρ ≠ ⊤) :
    ∃ g : ℂ → ℂ, AnalyticOnNhd ℂ g U ∧ (∀ ρ ∈ Z, g ρ ≠ 0) ∧
      (∀ z ∈ U, f z = (∏ ρ ∈ Z, ((z - ρ) / 3) ^ (analyticOrderNatAt f ρ)) * g z) := by
  classical
  induction Z using Finset.induction_on generalizing f with
  | empty => exact ⟨f, hf, by simp, fun z _ => by simp⟩
  | @insert ρ₀ S hρ₀S ih =>
    have hρ₀U : ρ₀ ∈ U := hZU ρ₀ (Finset.mem_insert_self _ _)
    obtain ⟨g₁, hg₁_an, hg₁_ne, hg₁_eq⟩ := extract_single_zero hf hρ₀U (hne ρ₀ (Finset.mem_insert_self _ _))
    have hord_eq : ∀ ρ ∈ S, analyticOrderAt g₁ ρ = analyticOrderAt f ρ := by
      intro ρ hρ
      have hρU : ρ ∈ U := hZU ρ (Finset.mem_insert_of_mem hρ)
      have hρ_ne : ρ ≠ ρ₀ := fun h => hρ₀S (h ▸ hρ)
      have hev : f =ᶠ[𝓝 ρ] fun z => ((z - ρ₀) / 3) ^ (analyticOrderNatAt f ρ₀) * g₁ z := by
        filter_upwards [hU.mem_nhds hρU] with z hz using hg₁_eq z hz
      have hfac_an : AnalyticAt ℂ (fun z : ℂ => ((z - ρ₀) / 3) ^ (analyticOrderNatAt f ρ₀)) ρ :=
        ((analyticAt_id.sub analyticAt_const).div analyticAt_const (by norm_num)).pow _
      have hfac_ne : ((ρ - ρ₀) / 3) ^ (analyticOrderNatAt f ρ₀) ≠ 0 :=
        pow_ne_zero _ (div_ne_zero (sub_ne_zero.mpr hρ_ne) (by norm_num))
      have hmul_ord := analyticOrderAt_mul hfac_an (hg₁_an ρ hρU)
      rw [hfac_an.analyticOrderAt_eq_zero.mpr hfac_ne, zero_add] at hmul_ord
      rw [analyticOrderAt_congr hev]
      exact hmul_ord.symm
    have hnat_eq : ∀ ρ ∈ S, analyticOrderNatAt g₁ ρ = analyticOrderNatAt f ρ := fun ρ hρ => by
      simp only [analyticOrderNatAt, hord_eq ρ hρ]
    obtain ⟨g₂, hg₂_an, hg₂_ne, hg₂_eq⟩ := ih hg₁_an
      (fun ρ hρ => hZU ρ (Finset.mem_insert_of_mem hρ))
      (fun ρ hρ => by rw [hord_eq ρ hρ]; exact hne ρ (Finset.mem_insert_of_mem hρ))
    refine ⟨g₂, hg₂_an, ?_, ?_⟩
    · intro ρ hρ
      rcases Finset.mem_insert.mp hρ with rfl | hρS
      · intro h0
        have heq := hg₂_eq ρ hρ₀U
        rw [h0, mul_zero] at heq
        exact hg₁_ne heq
      · exact hg₂_ne ρ hρS
    · intro z hz
      rw [hg₁_eq z hz, hg₂_eq z hz, Finset.prod_insert hρ₀S]
      have hprod_eq : (∏ ρ ∈ S, ((z - ρ) / 3) ^ (analyticOrderNatAt g₁ ρ)) =
          ∏ ρ ∈ S, ((z - ρ) / 3) ^ (analyticOrderNatAt f ρ) :=
        Finset.prod_congr rfl fun ρ hρ => by rw [hnat_eq ρ hρ]
      rw [hprod_eq]; ring

private lemma cauchy_deriv_bound {c : ℂ} {r M : ℝ} (hr : 0 < r)
    {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (closedBall c r))
    (hbdd : ∀ z ∈ sphere c r, ‖f z‖ ≤ M) :
    ‖deriv f c‖ ≤ M / r := by
  have hdiffcl : DiffContOnCl ℂ f (ball c r) :=
    (hf.mono closure_ball_subset_closedBall).diffContOnCl
  have hci := hdiffcl.circleIntegral_one_div_sub_center_pow_smul hr 1
  simp only [Nat.factorial_one, Nat.cast_one, div_one, iteratedDeriv_one, smul_eq_mul,
    one_add_one_eq_two] at hci
  have hnorm_ci : ‖∮ z in C(c, r), (1 / (z - c) ^ 2) * f z‖ ≤ 2 * Real.pi * r * (M / r ^ 2) := by
    refine circleIntegral.norm_integral_le_of_norm_le_const hr.le fun z hz => ?_
    have hz_dist : ‖z - c‖ = r := by simpa [mem_sphere, dist_eq_norm] using hz
    rw [norm_mul, norm_div, norm_one, norm_pow, hz_dist]
    have h1 : 1 / r ^ 2 * ‖f z‖ ≤ 1 / r ^ 2 * M :=
      mul_le_mul_of_nonneg_left (hbdd z hz) (by positivity)
    exact h1.trans_eq (by ring)
  rw [hci, norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
    Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one] at hnorm_ci
  have h2pi_pos : 0 < 2 * Real.pi := by positivity
  have hrew : 2 * Real.pi * r * (M / r ^ 2) = 2 * Real.pi * (M / r) := by
    field_simp [hr.ne']
  rw [hrew] at hnorm_ci
  exact le_of_mul_le_mul_left hnorm_ci h2pi_pos

private lemma log_four_mul_bound {u : ℝ} (hu : 10 ≤ |u|) :
    Real.log (4 * (2000000 * (|u| + 8) ^ 6)) ≤ 30 * Real.log (|u| + 2) := by
  have hu2_gt1 : 1 < |u| + 2 := by linarith
  have hlog_ge2 : (2 : ℝ) ≤ Real.log (|u| + 2) := by
    have he2 : Real.exp 2 ≤ |u| + 2 := by
      have he1 : Real.exp 1 ≤ 3 := Real.exp_one_lt_d9.le.trans (by norm_num)
      have hsq : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
      nlinarith [Real.exp_pos 1]
    have := Real.log_le_log (Real.exp_pos 2) he2
    rwa [Real.log_exp] at this
  have h8_le : |u| + 8 ≤ 2 * (|u| + 2) := by linarith
  have hlog8 : Real.log (|u| + 8) ≤ 2 * Real.log (|u| + 2) := by
    have h1 : Real.log (|u| + 8) ≤ Real.log (2 * (|u| + 2)) :=
      Real.log_le_log (by linarith) h8_le
    rw [Real.log_mul two_ne_zero (by linarith)] at h1
    have hlog2 : Real.log 2 ≤ 1 := by
      have := Real.log_lt_sub_one_of_pos (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) ≠ 1)
      linarith
    linarith
  have hlogC : Real.log (8000000 : ℝ) ≤ 18 := by
    have hpow : (8000000 : ℝ) ≤ Real.exp 18 := by
      have h2 : (2.7 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      have h18 : (2.7 : ℝ) ^ 18 ≤ Real.exp 18 := by
        rw [show Real.exp 18 = (Real.exp 1) ^ 18 by rw [← Real.exp_nat_mul]; norm_num]
        exact pow_le_pow_left₀ (by norm_num) h2 18
      norm_num at h18; linarith
    have := Real.log_le_log (by norm_num : (0 : ℝ) < 8000000) hpow
    rwa [Real.log_exp] at this
  have heq : 4 * (2000000 * (|u| + 8) ^ 6) = 8000000 * (|u| + 8) ^ 6 := by ring
  rw [heq, Real.log_mul (by norm_num) (pow_ne_zero 6 (by linarith)), Real.log_pow]
  push_cast
  linarith

private lemma zeta_analyticOnNhd_disk {u : ℝ} (hu : 10 ≤ |u|) :
    AnalyticOnNhd ℂ riemannZeta (ball (2 + (u : ℂ) * I) (13 / 2)) := by
  refine DifferentiableOn.analyticOnNhd (fun z hz => ?_) isOpen_ball
  have hne1 : z ≠ 1 := by
    intro h1
    rw [h1, mem_ball, dist_eq_norm] at hz
    have him : |u| = |(1 - (2 + (u : ℂ) * I)).im| := by simp
    have hle := him.le.trans ((Complex.abs_im_le_norm _).trans hz.le)
    linarith
  exact (differentiableAt_riemannZeta hne1).differentiableWithinAt

private lemma zeta_disk_bound {u : ℝ} (hu : 10 ≤ |u|) {z : ℂ}
    (hz : z ∈ closedBall (2 + (u : ℂ) * I) 6) :
    ‖riemannZeta z‖ ≤ 2000000 * (|u| + 8) ^ 6 := by
  rw [mem_closedBall, dist_eq_norm] at hz
  have hre_diff : |z.re - 2| ≤ 6 := by
    have h := (Complex.abs_re_le_norm (z - (2 + (u : ℂ) * I))).trans hz
    simpa using h
  have him_diff : |z.im - u| ≤ 6 := by
    have h := (Complex.abs_im_le_norm (z - (2 + (u : ℂ) * I))).trans hz
    simpa using h
  rw [abs_le] at hre_diff him_diff
  have him_lo : 4 ≤ |z.im| := by
    have : |u| - |z.im| ≤ |u - z.im| := abs_sub_abs_le_abs_sub u z.im
    rw [abs_sub_comm] at this
    have : |z.im - u| ≤ 6 := abs_le.mpr him_diff
    linarith
  have him_hi : |z.im| ≤ |u| + 6 := by
    have : |z.im| - |u| ≤ |z.im - u| := abs_sub_abs_le_abs_sub z.im u
    have : |z.im - u| ≤ 6 := abs_le.mpr him_diff
    linarith
  have hpoly := zeta_poly_bound (by linarith) (by linarith) him_lo
  have hpow : (|z.im| + 2) ^ 6 ≤ (|u| + 8) ^ 6 :=
    pow_le_pow_left₀ (by positivity) (by linarith) 6
  nlinarith

private lemma zeroCountOn_riemannZeta_eq_sum {S : Set ℂ}
    (hfin : (S ∩ riemannZetaZeros).Finite) :
    Complex.zeroCountOn riemannZeta S =
      ∑ ρ ∈ hfin.toFinset, analyticOrderNatAt riemannZeta ρ := by
  have heq : {s ∈ S | riemannZeta s = 0} = (hfin.toFinset : Set ℂ) := by
    ext s; simp [riemannZetaZeros]
  rw [← Complex.zeroCountOn_sep_eq_zero, heq, Complex.zeroCountOn, finsum_mem_coe_finset]

private lemma zeta_zero_count_disk_le {u : ℝ} (hu : 10 ≤ |u|) :
    (Complex.zeroCountOn riemannZeta (closedBall (2 + (u : ℂ) * I) 3) : ℝ) ≤
      60 * Real.log (|u| + 2) := by
  classical
  let s₀ : ℂ := 2 + (u : ℂ) * I
  let M : ℝ := 2000000 * (|u| + 8) ^ 6
  have hM1 : 1 ≤ M := by
    have : (1 : ℝ) ≤ (|u| + 8) ^ 6 := one_le_pow₀ (by linarith)
    dsimp only [M]; linarith
  have han6 : AnalyticOnNhd ℂ riemannZeta (closedBall s₀ |(6 : ℝ)|) := by
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 6)]
    exact (zeta_analyticOnNhd_disk hu).mono (closedBall_subset_ball (by norm_num))
  have hs₀_ne : riemannZeta s₀ ≠ 0 := by
    intro h0; have := zeta_re_two_lower u; rw [h0, norm_zero] at this; linarith
  have hjensen := han6.sum_divisor_le (r := (3 : ℝ)) (R := (6 : ℝ)) (M := M)
    (by norm_num) (by norm_num) hM1 hs₀_ne (fun z hz => zeta_disk_bound hu (sphere_subset_closedBall (by simpa using hz)))
  have hdiv_eq : (Complex.zeroCountOn riemannZeta (closedBall s₀ 3) : ℝ) =
      ((∑ᶠ ρ, MeromorphicOn.divisor riemannZeta (closedBall s₀ |(3 : ℝ)|) ρ : ℤ) : ℝ) := by
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 3)]
    have han3 : AnalyticOnNhd ℂ riemannZeta (closedBall s₀ 3) :=
      (zeta_analyticOnNhd_disk hu).mono (closedBall_subset_ball (by norm_num))
    have hfin : (closedBall s₀ 3 ∩ riemannZetaZeros).Finite :=
      (isCompact_closedBall s₀ 3).inter_riemannZetaZeros_finite
    rw [zeroCountOn_riemannZeta_eq_sum hfin]
    have hpt : ∀ ρ : ℂ, MeromorphicOn.divisor riemannZeta (closedBall s₀ 3) ρ =
        ((if ρ ∈ closedBall s₀ 3 then analyticOrderNatAt riemannZeta ρ else 0 : ℕ) : ℤ) := by
      intro ρ
      by_cases hρ : ρ ∈ closedBall s₀ 3
      · rw [if_pos hρ, MeromorphicOn.divisor_apply han3.meromorphicOn hρ,
          (han3 ρ hρ).meromorphicOrderAt_eq]
        have hne_top : analyticOrderAt riemannZeta ρ ≠ ⊤ := by
          intro htop
          have hzero : riemannZeta =ᶠ[𝓝 ρ] 0 := analyticOrderAt_eq_top.mp htop
          have heq0 : ∀ z ∈ ball s₀ (13 / 2), riemannZeta z = 0 :=
            (zeta_analyticOnNhd_disk hu).eqOn_zero_of_preconnected_of_eventuallyEq_zero
              (convex_ball s₀ (13 / 2)).isPreconnected (closedBall_subset_ball (by norm_num) hρ) hzero
          exact hs₀_ne (heq0 s₀ (mem_ball_self (by norm_num)))
        dsimp only [analyticOrderNatAt]
        cases hord : analyticOrderAt riemannZeta ρ with
        | top => exact (hne_top hord).elim
        | coe k =>
          dsimp only [WithTop.untop₀, WithTop.untopD]
          rfl
      · rw [if_neg hρ, Function.locallyFinsuppWithin.apply_eq_zero_of_notMem _ hρ]; simp
    have hsupp_sub : Function.support (MeromorphicOn.divisor riemannZeta (closedBall s₀ 3)) ⊆ hfin.toFinset := by
      intro ρ hρ
      simp only [Function.mem_support, ne_eq, hpt ρ] at hρ
      rw [Finset.mem_coe, Set.Finite.mem_toFinset]
      by_cases hmem : ρ ∈ closedBall s₀ 3
      · refine ⟨hmem, ?_⟩
        by_contra hnz
        rw [if_pos hmem, Complex.analyticOrderNatAt_eq_zero_of_ne_zero hnz] at hρ
        simp at hρ
      · rw [if_neg hmem] at hρ; simp at hρ
    rw [finsum_eq_sum_of_support_subset _ hsupp_sub, ← Int.cast_natCast, Nat.cast_sum]
    congr 1
    refine Finset.sum_congr rfl fun ρ hρ => ?_
    have hmem : ρ ∈ closedBall s₀ 3 := ((Set.Finite.mem_toFinset _).mp hρ).1
    rw [hpt ρ, if_pos hmem]
  rw [hdiv_eq]
  have hlog2_ge : (1 / 2 : ℝ) ≤ Real.log (6 / 3) := by
    have : (6 : ℝ) / 3 = 2 := by norm_num
    rw [this]; linarith [Real.log_two_gt_d9]
  have hdiv_M : M / ‖riemannZeta s₀‖ ≤ 4 * M := by
    have hlow : (1 / 4 : ℝ) ≤ ‖riemannZeta s₀‖ := zeta_re_two_lower u
    have hpos : 0 < ‖riemannZeta s₀‖ := lt_of_lt_of_le (by norm_num) hlow
    rw [div_le_iff₀ hpos]; nlinarith
  have hlogM : Real.log (M / ‖riemannZeta s₀‖) ≤ 30 * Real.log (|u| + 2) :=
    (Real.log_le_log (div_pos (by linarith) (lt_of_lt_of_le (by norm_num) (zeta_re_two_lower u))) hdiv_M).trans
      (log_four_mul_bound hu)
  have hquot : Real.log (M / ‖riemannZeta s₀‖) / Real.log (6 / 3) ≤ 60 * Real.log (|u| + 2) := by
    have hpos2 : 0 < Real.log (6 / 3) := lt_of_lt_of_le (by norm_num) hlog2_ge
    rw [div_le_iff₀ hpos2]
    have hlog_nn : 0 ≤ Real.log (|u| + 2) := Real.log_nonneg (by linarith)
    nlinarith
  exact hjensen.trans hquot

private lemma zeta_logDeriv_local {u : ℝ} (hu : 10 ≤ |u|)
    {z : ℂ} (hz : z ∈ closedBall (2 + (u : ℂ) * I) (11 / 4)) (hζz : riemannZeta z ≠ 0) :
    let Z := ((isCompact_closedBall (2 + (u : ℂ) * I) 3).inter_riemannZetaZeros_finite).toFinset
    ‖logDeriv riemannZeta z - ∑ ρ ∈ Z, (analyticOrderNatAt riemannZeta ρ : ℂ) / (z - ρ)‖ ≤
      12000 * Real.log (|u| + 2) := by
  dsimp only
  let s₀ : ℂ := 2 + (u : ℂ) * I
  let M : ℝ := 2000000 * (|u| + 8) ^ 6
  let U : Set ℂ := ball s₀ (13 / 2)
  let Z : Finset ℂ := ((isCompact_closedBall s₀ 3).inter_riemannZetaZeros_finite).toFinset
  have hanU : AnalyticOnNhd ℂ riemannZeta U := zeta_analyticOnNhd_disk hu
  have hs₀_ne : riemannZeta s₀ ≠ 0 := by
    intro h0; have := zeta_re_two_lower u; rw [h0, norm_zero] at this; linarith
  have hZU : ∀ ρ ∈ Z, ρ ∈ U := fun ρ hρ => by
    have hmem : ρ ∈ closedBall s₀ 3 := ((Set.Finite.mem_toFinset _).mp hρ).1
    exact closedBall_subset_ball (by norm_num) hmem
  have hne_top : ∀ ρ ∈ Z, analyticOrderAt riemannZeta ρ ≠ ⊤ := fun ρ hρ htop => by
    have hzero : riemannZeta =ᶠ[𝓝 ρ] 0 := analyticOrderAt_eq_top.mp htop
    have heq0 : ∀ w ∈ U, riemannZeta w = 0 :=
      hanU.eqOn_zero_of_preconnected_of_eventuallyEq_zero (convex_ball s₀ (13 / 2)).isPreconnected
        (hZU ρ hρ) hzero
    exact hs₀_ne (heq0 s₀ (mem_ball_self (by norm_num)))
  obtain ⟨g, hg_an, hg_neZ, hg_eq⟩ := extract_finset_zeros isOpen_ball hanU Z hZU hne_top
  let P : ℂ → ℂ := fun w => ∏ ρ ∈ Z, ((w - ρ) / 3) ^ (analyticOrderNatAt riemannZeta ρ)
  have hg_ne3 : ∀ w ∈ closedBall s₀ 3, g w ≠ 0 := by
    intro w hw
    by_cases hwZ : w ∈ Z
    · exact hg_neZ w hwZ
    · intro hg0
      have hζ0 : riemannZeta w = 0 := by
        rw [hg_eq w (closedBall_subset_ball (by norm_num) hw), hg0, mul_zero]
      exact hwZ ((Set.Finite.mem_toFinset _).mpr ⟨hw, hζ0⟩)
  have hg_bdd6 : ∀ w ∈ closedBall s₀ 6, ‖g w‖ ≤ M := by
    have hg_diff6 : DiffContOnCl ℂ g (ball s₀ 6) :=
      ((hg_an.differentiableOn.mono (closedBall_subset_ball (by norm_num))).mono closure_ball_subset_closedBall).diffContOnCl
    have hfront : ∀ w ∈ frontier (ball s₀ 6), ‖g w‖ ≤ M := by
      intro w hw
      rw [frontier_ball s₀ (by norm_num : (6 : ℝ) ≠ 0)] at hw
      have hw6 : w ∈ closedBall s₀ 6 := sphere_subset_closedBall hw
      have hP_ge1 : (1 : ℝ) ≤ ‖P w‖ := by
        dsimp only [P]
        rw [norm_prod]
        have h1_prod : ∀ S : Finset ℂ, (∀ ρ ∈ S, (1 : ℝ) ≤ ‖((w - ρ) / 3) ^ (analyticOrderNatAt riemannZeta ρ)‖) →
            (1 : ℝ) ≤ ∏ ρ ∈ S, ‖((w - ρ) / 3) ^ (analyticOrderNatAt riemannZeta ρ)‖ := by
          intro S hS
          classical
          induction S using Finset.induction_on with
          | empty => simp
          | @insert a s has ih =>
            rw [Finset.prod_insert has]
            have ha := hS a (Finset.mem_insert_self _ _)
            have hs := ih fun ρ hρ => hS ρ (Finset.mem_insert_of_mem hρ)
            nlinarith
        refine h1_prod Z fun ρ hρ => ?_
        rw [norm_pow, norm_div, Complex.norm_ofNat]
        refine one_le_pow₀ ?_
        rw [one_le_div (by norm_num)]
        have hws : ‖w - s₀‖ = 6 := by simpa [mem_sphere, dist_eq_norm] using hw
        have hρs : ‖ρ - s₀‖ ≤ 3 := by
          simpa [mem_closedBall, dist_eq_norm] using ((Set.Finite.mem_toFinset _).mp hρ).1
        have htri : ‖w - s₀‖ - ‖ρ - s₀‖ ≤ ‖(w - s₀) - (ρ - s₀)‖ := norm_sub_norm_le _ _
        rw [show (w - s₀) - (ρ - s₀) = w - ρ by ring] at htri
        linarith
      have hζ_eq := hg_eq w (closedBall_subset_ball (by norm_num) hw6)
      have hζ_le := zeta_disk_bound hu hw6
      have hprod_norm : ‖riemannZeta w‖ = ‖P w‖ * ‖g w‖ := by rw [hζ_eq, norm_mul]
      nlinarith [norm_nonneg (g w)]
    intro w hw
    rw [← closure_ball s₀ (by norm_num : (6 : ℝ) ≠ 0)] at hw
    exact Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball hg_diff6 hfront hw
  have hgs₀_ge : (1 / 4 : ℝ) ≤ ‖g s₀‖ := by
    have hP_le1 : ‖P s₀‖ ≤ 1 := by
      dsimp only [P]
      rw [norm_prod]
      refine Finset.prod_le_one (fun ρ _ => norm_nonneg _) fun ρ hρ => ?_
      rw [norm_pow, norm_div, Complex.norm_ofNat]
      refine pow_le_one₀ (by positivity) ?_
      rw [div_le_one (by norm_num)]
      have hρs : ‖ρ - s₀‖ ≤ 3 := by
        simpa [mem_closedBall, dist_eq_norm] using ((Set.Finite.mem_toFinset _).mp hρ).1
      rwa [norm_sub_rev]
    have hζ_eq := hg_eq s₀ (mem_ball_self (by norm_num))
    have hlow := zeta_re_two_lower u
    have hprod_norm : ‖riemannZeta s₀‖ = ‖P s₀‖ * ‖g s₀‖ := by rw [hζ_eq, norm_mul]
    nlinarith [norm_nonneg (g s₀), norm_nonneg (P s₀)]
  -- Holomorphic logarithm `h` of `g / g s₀` on `ball s₀ 3`
  have hlogg_diff : DifferentiableOn ℂ (fun w : ℂ => deriv g w / g w) (ball s₀ 3) := by
    intro w hw
    have hg_at : DifferentiableAt ℂ g w := (hg_an w (ball_subset_ball (by norm_num) hw)).differentiableAt
    have hdg_at : DifferentiableAt ℂ (deriv g) w :=
      ((hg_an.differentiableOn.deriv isOpen_ball) w (ball_subset_ball (by norm_num) hw)).differentiableAt
        (isOpen_ball.mem_nhds (ball_subset_ball (by norm_num) hw))
    exact (hdg_at.div hg_at (hg_ne3 w (ball_subset_closedBall hw))).differentiableWithinAt
  obtain ⟨h, hh0, hh_deriv⟩ := (hlogg_diff.isExactOn_ball).with_val_at s₀ 0
  have hh_exp : ∀ w ∈ ball s₀ 3, g w = g s₀ * Complex.exp (h w) := by
    let Q : ℂ → ℂ := fun w => g w * Complex.exp (-h w)
    have hQ_deriv : ∀ w ∈ ball s₀ 3, HasDerivAt Q 0 w := fun w hw => by
      have hg_at : HasDerivAt g (deriv g w) w :=
        (hg_an w (ball_subset_ball (by norm_num) hw)).differentiableAt.hasDerivAt
      have he_at : HasDerivAt (fun x : ℂ => Complex.exp (-h x))
          (Complex.exp (-h w) * (-(deriv g w / g w))) w :=
        (Complex.hasDerivAt_exp _).comp w (hh_deriv w hw).neg
      refine (hg_at.mul he_at).congr_deriv ?_
      have hgw_ne := hg_ne3 w (ball_subset_closedBall hw)
      field_simp [hgw_ne]; ring
    have hQ_const : ∀ w ∈ ball s₀ 3, Q w = Q s₀ := fun w hw =>
      isOpen_ball.is_const_of_deriv_eq_zero (convex_ball s₀ 3).isPreconnected
        (fun x hx => (hQ_deriv x hx).differentiableAt.differentiableWithinAt)
        (fun x hx => (hQ_deriv x hx).deriv) hw (mem_ball_self (by norm_num))
    intro w hw
    have hq := hQ_const w hw
    dsimp only [Q] at hq
    rw [hh0, neg_zero, Complex.exp_zero, mul_one] at hq
    calc g w = g w * Complex.exp (-h w) * Complex.exp (h w) := by
          rw [mul_assoc, ← Complex.exp_add]; simp
      _ = g s₀ * Complex.exp (h w) := by rw [hq]
  have hh_re_le : ∀ w ∈ ball s₀ 3, (h w).re ≤ Real.log (4 * M) := by
    intro w hw
    have h1 := hh_exp w hw
    have hnorm : ‖g w‖ = ‖g s₀‖ * Real.exp (h w).re := by rw [h1, norm_mul, Complex.norm_exp]
    have hgw_le : ‖g w‖ ≤ M := hg_bdd6 w (closedBall_subset_closedBall (by norm_num) (ball_subset_closedBall hw))
    have hgs₀_pos : 0 < ‖g s₀‖ := lt_of_lt_of_le (by norm_num) hgs₀_ge
    have hexp_le : Real.exp (h w).re ≤ 4 * M := by
      have : ‖g s₀‖ * Real.exp (h w).re ≤ M := by linarith
      nlinarith [Real.exp_pos (h w).re]
    have := Real.log_le_log (Real.exp_pos _) hexp_le
    rwa [Real.log_exp] at this
  have hlog4M_pos : 0 < Real.log (4 * M) := by
    apply Real.log_pos
    have : (1 : ℝ) ≤ (|u| + 8) ^ 6 := one_le_pow₀ (by linarith)
    dsimp only [M]; linarith
  -- Apply Borel–Carathéodory to `w ↦ h (s₀ + w)` on `ball 0 3`
  have hh_bdd : ∀ w ∈ closedBall s₀ (57 / 20), ‖h w‖ ≤ 38 * Real.log (4 * M) := by
    intro w hw
    let h₁ : ℂ → ℂ := fun ζ => h (s₀ + ζ)
    have hh₁_diff : DifferentiableOn ℂ h₁ (ball 0 3) := by
      intro ζ hζ
      have hmem : s₀ + ζ ∈ ball s₀ 3 := by simpa [mem_ball, dist_eq_norm] using hζ
      exact ((hh_deriv _ hmem).differentiableAt.comp ζ (differentiableAt_id.const_add s₀)).differentiableWithinAt
    have hbc := Complex.borelCaratheodory_zero hlog4M_pos hh₁_diff
      (fun ζ hζ => hh_re_le (s₀ + ζ) (by simpa [mem_ball, dist_eq_norm] using hζ))
      (by norm_num : (0 : ℝ) < 3)
      (by
        rw [mem_ball_zero_iff]
        have hdist : ‖w - s₀‖ ≤ 57 / 20 := by simpa [mem_closedBall, dist_eq_norm] using hw
        linarith : w - s₀ ∈ ball (0 : ℂ) 3)
      (by simp [h₁, hh0])
    have hdist : ‖w - s₀‖ ≤ 57 / 20 := by simpa [mem_closedBall, dist_eq_norm] using hw
    have hrew : h₁ (w - s₀) = h w := by simp [h₁]
    rw [hrew] at hbc
    have hden_ge : (3 / 20 : ℝ) ≤ 3 - ‖w - s₀‖ := by linarith
    calc ‖h w‖ ≤ 2 * Real.log (4 * M) * ‖w - s₀‖ / (3 - ‖w - s₀‖) := hbc
      _ ≤ 2 * Real.log (4 * M) * (57 / 20) / (3 / 20) :=
          div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hdist (by positivity)) (by norm_num) hden_ge
      _ = 38 * Real.log (4 * M) := by ring
  -- Apply Cauchy derivative bound to `h` on `closedBall z (1 / 10) ⊆ closedBall s₀ (57 / 20)`
  have hdh_le : ‖deriv h z‖ ≤ 380 * Real.log (4 * M) := by
    have hsub : closedBall z (1 / 10) ⊆ closedBall s₀ (57 / 20) := by
      intro w hw
      rw [mem_closedBall, dist_eq_norm] at hw hz ⊢
      have htri : ‖w - s₀‖ ≤ ‖w - z‖ + ‖z - s₀‖ := by
        simpa [sub_add_sub_cancel] using norm_add_le (w - z) (z - s₀)
      linarith
    have hh_diff_z : DifferentiableOn ℂ h (closedBall z (1 / 10)) := fun w hw =>
      (hh_deriv w (closedBall_subset_ball (by norm_num) (hsub hw))).differentiableAt.differentiableWithinAt
    have hcauchy := cauchy_deriv_bound (r := (1 / 10 : ℝ)) (M := 38 * Real.log (4 * M))
      (by norm_num) hh_diff_z (fun w hw => hh_bdd w (hsub (sphere_subset_closedBall hw)))
    linarith
  -- Identify `deriv h z = logDeriv riemannZeta z - ∑ ρ ∈ Z, m(ρ) / (z - ρ)`
  have hz3 : z ∈ ball s₀ 3 := closedBall_subset_ball (by norm_num) hz
  have hdh_eq : deriv h z = logDeriv riemannZeta z -
      ∑ ρ ∈ Z, (analyticOrderNatAt riemannZeta ρ : ℂ) / (z - ρ) := by
    have h1 : deriv h z = logDeriv g z := by
      rw [(hh_deriv z hz3).deriv, logDeriv_apply]
    have hPz_ne : P z ≠ 0 := by
      intro h0
      have hzeq := hg_eq z (ball_subset_ball (by norm_num : (3 : ℝ) ≤ 13 / 2) hz3)
      dsimp only [P] at h0
      rw [h0, zero_mul] at hzeq
      exact hζz hzeq
    have hgz_ne : g z ≠ 0 := hg_ne3 z (ball_subset_closedBall hz3)
    have hP_diff : DifferentiableAt ℂ P z := by
      dsimp only [P]
      refine DifferentiableAt.fun_finsetProd fun ρ _ => ?_
      exact (((differentiableAt_id.sub_const ρ).div_const 3).pow _)
    have hg_diff : DifferentiableAt ℂ g z := (hg_an z (ball_subset_ball (by norm_num : (3 : ℝ) ≤ 13 / 2) hz3)).differentiableAt
    have hld_eq : logDeriv riemannZeta z = logDeriv P z + logDeriv g z := by
      have hev : riemannZeta =ᶠ[𝓝 z] fun w => P w * g w := by
        filter_upwards [isOpen_ball.mem_nhds (ball_subset_ball (by norm_num : (3 : ℝ) ≤ 13 / 2) hz3)] with w hw using hg_eq w hw
      have hev_ld : logDeriv riemannZeta z = logDeriv (fun w => P w * g w) z := by
        rw [logDeriv_apply, logDeriv_apply, hev.deriv_eq, hev.self_of_nhds]
      rw [hev_ld]
      exact logDeriv_mul z hPz_ne hgz_ne hP_diff hg_diff
    have hld_P : logDeriv P z = ∑ ρ ∈ Z, (analyticOrderNatAt riemannZeta ρ : ℂ) / (z - ρ) := by
      have hfac_ne : ∀ ρ ∈ Z, ((z - ρ) / 3) ^ (analyticOrderNatAt riemannZeta ρ) ≠ 0 := by
        intro ρ hρ h0
        apply hPz_ne
        exact Finset.prod_eq_zero hρ h0
      have hfac_diff : ∀ ρ ∈ Z, DifferentiableAt ℂ (fun w : ℂ => ((w - ρ) / 3) ^ (analyticOrderNatAt riemannZeta ρ)) z :=
        fun ρ _ => ((differentiableAt_id.sub_const ρ).div_const 3).pow _
      dsimp only [P]
      rw [logDeriv_prod hfac_ne hfac_diff]
      refine Finset.sum_congr rfl fun ρ hρ => ?_
      have hzρ : z - ρ ≠ 0 := by
        intro h0
        have hζ0 : riemannZeta z = 0 := by
          have := ((Set.Finite.mem_toFinset _).mp hρ).2
          rwa [sub_eq_zero.mp h0]
        exact hζz hζ0
      have hder : HasDerivAt (fun w : ℂ => ((w - ρ) / 3) ^ (analyticOrderNatAt riemannZeta ρ))
          ((analyticOrderNatAt riemannZeta ρ : ℂ) * ((z - ρ) / 3) ^ (analyticOrderNatAt riemannZeta ρ - 1) * (1 / 3)) z := by
        have hlin : HasDerivAt (fun w : ℂ => (w - ρ) / 3) (1 / 3) z :=
          ((hasDerivAt_id z).sub_const ρ).div_const 3
        simpa using hlin.fun_pow (analyticOrderNatAt riemannZeta ρ)
      rw [logDeriv_apply, hder.deriv]
      cases hm : analyticOrderNatAt riemannZeta ρ with
      | zero => simp
      | succ k =>
        simp only [Nat.succ_sub_one, pow_succ]
        have hne1 : ((z - ρ) / 3) ^ k ≠ 0 := pow_ne_zero k (div_ne_zero hzρ (by norm_num))
        field_simp [hzρ, hne1]
    rw [h1, hld_eq, hld_P]; ring
  rw [← hdh_eq]
  have hlog_b := log_four_mul_bound hu
  linarith

private lemma zeta_logDeriv_left_edge (hRH : RiemannHypothesis) {u : ℝ} (hu : 10 ≤ |u|) :
    ‖logDeriv riemannZeta (-(1 / 2 : ℂ) + (u : ℂ) * I)‖ ≤ 12120 * Real.log (|u| + 2) := by
  let s₀ : ℂ := 2 + (u : ℂ) * I
  let z : ℂ := -(1 / 2 : ℂ) + (u : ℂ) * I
  let Z : Finset ℂ := ((isCompact_closedBall s₀ 3).inter_riemannZetaZeros_finite).toFinset
  have hz_ball : z ∈ closedBall s₀ (11 / 4) := by
    rw [mem_closedBall, dist_eq_norm]
    have heq : z - s₀ = -((5 / 2 : ℝ) : ℂ) := by dsimp only [z, s₀]; push_cast; ring
    rw [heq, norm_neg, Complex.norm_real, Real.norm_eq_abs]; norm_num
  have hζz : riemannZeta z ≠ 0 := by
    intro h0
    have hnottriv : ¬∃ n : ℕ, z = -2 * (n + 1) := by
      rintro ⟨n, hn⟩
      have := congrArg Complex.im hn; simp [z] at this; rw [this, abs_zero] at hu; linarith
    have hne1 : z ≠ 1 := by
      intro h1; have := congrArg Complex.im h1; simp [z] at this; rw [this, abs_zero] at hu; linarith
    have hre := hRH z h0 hnottriv hne1
    simp [z] at hre; norm_num at hre
  have hloc := zeta_logDeriv_local hu hz_ball hζz
  have hsum_le : ‖∑ ρ ∈ Z, (analyticOrderNatAt riemannZeta ρ : ℂ) / (z - ρ)‖ ≤
      120 * Real.log (|u| + 2) := by
    have hterm : ∀ ρ ∈ Z, ‖(analyticOrderNatAt riemannZeta ρ : ℂ) / (z - ρ)‖ ≤
        (analyticOrderNatAt riemannZeta ρ : ℝ) := by
      intro ρ hρ
      have hρ_mem := (Set.Finite.mem_toFinset _).mp hρ
      have hρ_im : 7 ≤ |ρ.im| := by
        have hd : ‖ρ - s₀‖ ≤ 3 := by simpa [mem_closedBall, dist_eq_norm] using hρ_mem.1
        have him_d : |ρ.im - u| ≤ 3 := by
          have := (Complex.abs_im_le_norm (ρ - s₀)).trans hd; simpa [s₀] using this
        have : |u| - |ρ.im| ≤ |u - ρ.im| := abs_sub_abs_le_abs_sub u ρ.im
        rw [abs_sub_comm] at this; linarith
      have hnottriv : ¬∃ n : ℕ, ρ = -2 * (n + 1) := by
        rintro ⟨n, hn⟩; have := congrArg Complex.im hn; simp at this; rw [this, abs_zero] at hρ_im; linarith
      have hne1 : ρ ≠ 1 := by
        intro h1; have := congrArg Complex.im h1; simp at this; rw [this, abs_zero] at hρ_im; linarith
      have hρ_re : ρ.re = 1 / 2 := hRH ρ hρ_mem.2 hnottriv hne1
      have hge1 : 1 ≤ ‖z - ρ‖ := by
        have h1 : |(z - ρ).re| ≤ ‖z - ρ‖ := Complex.abs_re_le_norm _
        have hre : (z - ρ).re = -1 := by simp [z, hρ_re]; norm_num
        rw [hre] at h1; norm_num at h1; exact h1
      rw [norm_div, Complex.norm_natCast]
      exact div_le_self (Nat.cast_nonneg _) hge1
    have h1 : ‖∑ ρ ∈ Z, (analyticOrderNatAt riemannZeta ρ : ℂ) / (z - ρ)‖ ≤
        ∑ ρ ∈ Z, (analyticOrderNatAt riemannZeta ρ : ℝ) :=
      (norm_sum_le _ _).trans (Finset.sum_le_sum hterm)
    have hcount : (∑ ρ ∈ Z, (analyticOrderNatAt riemannZeta ρ : ℝ)) =
        (Complex.zeroCountOn riemannZeta (closedBall s₀ 3) : ℝ) := by
      rw [← Nat.cast_sum, zeroCountOn_riemannZeta_eq_sum ((isCompact_closedBall s₀ 3).inter_riemannZetaZeros_finite)]
    rw [hcount] at h1
    have hcnt := zeta_zero_count_disk_le hu
    linarith
  have htri := norm_le_norm_sub_add (logDeriv riemannZeta z)
    (∑ ρ ∈ Z, (analyticOrderNatAt riemannZeta ρ : ℂ) / (z - ρ))
  linarith

/- Section 3: Good Horizontal Heights, Rectangle Cauchy/Perron Integrals, and Selberg's Identity -/

private lemma zeta_logDeriv_good_height {H₀ : ℝ} (hH₀ : 11 ≤ |H₀|) :
    ∃ H ∈ Icc H₀ (H₀ + 1), ∀ x ∈ Icc (-(1 / 2 : ℝ)) 2,
      riemannZeta ((x : ℂ) + (H : ℂ) * I) ≠ 0 ∧
      ‖logDeriv riemannZeta ((x : ℂ) + (H : ℂ) * I)‖ ≤
        12000 * Real.log (|H₀| + 3) + 8000 * (Real.log (|H₀| + 3)) ^ 2 := by
  classical
  let u : ℝ := H₀ + 1 / 2
  have hu : 10 ≤ |u| := by
    have h1 : |H₀| - |u| ≤ |H₀ - u| := abs_sub_abs_le_abs_sub H₀ u
    have h2 : |H₀ - u| = 1 / 2 := by dsimp only [u]; rw [show H₀ - (H₀ + 1 / 2) = -(1 / 2) by ring, abs_neg]; norm_num
    linarith
  have hu_le : |u| + 2 ≤ |H₀| + 3 := by
    have h1 : |u| - |H₀| ≤ |u - H₀| := abs_sub_abs_le_abs_sub u H₀
    have h2 : |u - H₀| = 1 / 2 := by dsimp only [u]; rw [show H₀ + 1 / 2 - H₀ = 1 / 2 by ring]; norm_num
    linarith
  let s₀ : ℂ := 2 + (u : ℂ) * I
  let Z : Finset ℂ := ((isCompact_closedBall s₀ 3).inter_riemannZetaZeros_finite).toFinset
  let N : ℕ := Z.card
  have hN_le_cnt : (N : ℝ) ≤ (Complex.zeroCountOn riemannZeta (closedBall s₀ 3) : ℝ) := by
    rw [zeroCountOn_riemannZeta_eq_sum ((isCompact_closedBall s₀ 3).inter_riemannZetaZeros_finite),
      Nat.cast_sum]
    have hcard : (N : ℝ) = ∑ _ρ ∈ Z, (1 : ℝ) := by simp [N]
    rw [hcard]
    refine Finset.sum_le_sum fun ρ hρ => ?_
    have hρ_mem := (Set.Finite.mem_toFinset _).mp hρ
    have hord_pos : 1 ≤ analyticOrderNatAt riemannZeta ρ := by
      have han : AnalyticAt ℂ riemannZeta ρ :=
        (zeta_analyticOnNhd_disk hu) ρ (closedBall_subset_ball (by norm_num) hρ_mem.1)
      have hne_top : analyticOrderAt riemannZeta ρ ≠ ⊤ := by
        intro htop
        have heq0 := (zeta_analyticOnNhd_disk hu).eqOn_zero_of_preconnected_of_eventuallyEq_zero
          (convex_ball s₀ (13 / 2)).isPreconnected (closedBall_subset_ball (by norm_num) hρ_mem.1)
          (analyticOrderAt_eq_top.mp htop)
        have hlow := zeta_re_two_lower u
        have hz0 : riemannZeta s₀ = 0 := heq0 (mem_ball_self (by norm_num))
        rw [hz0, norm_zero] at hlow; linarith
      have hne0 : analyticOrderAt riemannZeta ρ ≠ 0 := by
        rw [ne_eq, han.analyticOrderAt_eq_zero, not_not]; exact hρ_mem.2
      dsimp only [analyticOrderNatAt]
      cases hord : analyticOrderAt riemannZeta ρ with
      | top => exact (hne_top hord).elim
      | coe k =>
        rw [hord] at hne0
        have hk : k ≠ 0 := by simpa using hne0
        simp only [ENat.toNat_natCast]; omega
    exact_mod_cast hord_pos
  have hcnt_le : (Complex.zeroCountOn riemannZeta (closedBall s₀ 3) : ℝ) ≤ 60 * Real.log (|H₀| + 3) :=
    (zeta_zero_count_disk_le hu).trans
      (mul_le_mul_of_nonneg_left (Real.log_le_log (by linarith) hu_le) (by norm_num))
  -- Pigeonhole on `N + 1` midpoints in `[H₀, H₀ + 1]`
  let pts : ℕ → ℝ := fun k => H₀ + ((k : ℝ) + 1 / 2) / ((N : ℝ) + 1)
  have hbad_uniq : ∀ ρ ∈ Z, ∀ k₁ k₂ : ℕ,
      |pts k₁ - ρ.im| < 1 / (2 * ((N : ℝ) + 1)) →
      |pts k₂ - ρ.im| < 1 / (2 * ((N : ℝ) + 1)) → k₁ = k₂ := by
    intro ρ _ k₁ k₂ h1 h2
    have hdiff : |pts k₁ - pts k₂| < 1 / ((N : ℝ) + 1) := by
      have htri : |pts k₁ - pts k₂| ≤ |pts k₁ - ρ.im| + |pts k₂ - ρ.im| := by
        simpa [abs_sub_comm (pts k₂) ρ.im] using abs_sub_le (pts k₁) ρ.im (pts k₂)
      have hhalf : 1 / (2 * ((N : ℝ) + 1)) + 1 / (2 * ((N : ℝ) + 1)) = 1 / ((N : ℝ) + 1) := by
        field_simp [(by positivity : (N : ℝ) + 1 ≠ 0)]; ring
      linarith
    have hpts_diff : |pts k₁ - pts k₂| = |(k₁ : ℝ) - (k₂ : ℝ)| / ((N : ℝ) + 1) := by
      dsimp only [pts]
      have hrew : H₀ + ((k₁ : ℝ) + 1 / 2) / ((N : ℝ) + 1) - (H₀ + ((k₂ : ℝ) + 1 / 2) / ((N : ℝ) + 1)) =
          ((k₁ : ℝ) - (k₂ : ℝ)) / ((N : ℝ) + 1) := by ring
      rw [hrew, abs_div, abs_of_pos (by positivity : (0 : ℝ) < (N : ℝ) + 1)]
    rw [hpts_diff, div_lt_div_iff_of_pos_right (by positivity : (0 : ℝ) < (N : ℝ) + 1)] at hdiff
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : (1 : ℝ) ≤ (k₂ : ℝ) - (k₁ : ℝ) := by
        have : k₁ + 1 ≤ k₂ := hlt
        have : (k₁ : ℝ) + 1 ≤ (k₂ : ℝ) := by exact_mod_cast this
        linarith
      rw [abs_of_neg (by linarith)] at hdiff; linarith
    · have : (1 : ℝ) ≤ (k₁ : ℝ) - (k₂ : ℝ) := by
        have : k₂ + 1 ≤ k₁ := hgt
        have : (k₂ : ℝ) + 1 ≤ (k₁ : ℝ) := by exact_mod_cast this
        linarith
      rw [abs_of_pos (by linarith)] at hdiff; linarith
  let bad : Finset ℕ := (Finset.range (N + 1)).filter fun k =>
    ∃ ρ ∈ Z, |pts k - ρ.im| < 1 / (2 * ((N : ℝ) + 1))
  have hbad_card : bad.card ≤ N := by
    let f : ℕ → ℂ := fun k =>
      if h : ∃ ρ ∈ Z, |pts k - ρ.im| < 1 / (2 * ((N : ℝ) + 1)) then h.choose else 0
    have hf_maps : Set.MapsTo f bad Z := by
      intro k hk
      have hcond : ∃ ρ ∈ Z, |pts k - ρ.im| < 1 / (2 * ((N : ℝ) + 1)) := (Finset.mem_filter.mp hk).2
      dsimp only [f]; rw [dif_pos hcond]; exact hcond.choose_spec.1
    have hf_inj : Set.InjOn f bad := by
      intro k₁ hk₁ k₂ hk₂ heq
      have hc1 := (Finset.mem_filter.mp hk₁).2
      have hc2 := (Finset.mem_filter.mp hk₂).2
      dsimp only [f] at heq
      rw [dif_pos hc1, dif_pos hc2] at heq
      exact hbad_uniq hc1.choose hc1.choose_spec.1 k₁ k₂ hc1.choose_spec.2 (heq ▸ hc2.choose_spec.2)
    exact Finset.card_le_card_of_injOn f hf_maps hf_inj
  have hlt_card : bad.card < (Finset.range (N + 1)).card := by
    rw [Finset.card_range]; omega
  obtain ⟨k, hk_range, hk_notbad⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt_card
  have hk_lt : k < N + 1 := Finset.mem_range.mp hk_range
  have hH_mem : pts k ∈ Icc H₀ (H₀ + 1) := by
    dsimp only [pts]; constructor
    · have : 0 ≤ ((k : ℝ) + 1 / 2) / ((N : ℝ) + 1) := by positivity
      linarith
    · have hk_le : (k : ℝ) + 1 / 2 ≤ (N : ℝ) + 1 := by
        have : (k : ℝ) + 1 ≤ (N : ℝ) + 1 := by exact_mod_cast hk_lt
        linarith
      have : ((k : ℝ) + 1 / 2) / ((N : ℝ) + 1) ≤ 1 := (div_le_one (by positivity)).mpr hk_le
      linarith
  have hH_far : ∀ ρ ∈ Z, 1 / (2 * ((N : ℝ) + 1)) ≤ |pts k - ρ.im| := by
    intro ρ hρ
    by_contra hlt
    push Not at hlt
    exact hk_notbad (Finset.mem_filter.mpr ⟨hk_range, ρ, hρ, hlt⟩)
  refine ⟨pts k, hH_mem, fun x hx => ?_⟩
  let z : ℂ := (x : ℂ) + (pts k : ℂ) * I
  have hz_ball : z ∈ closedBall s₀ (11 / 4) := by
    rw [mem_closedBall, dist_eq_norm]
    have hsq : ‖z - s₀‖ ^ 2 ≤ (11 / 4 : ℝ) ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      have hre : (z - s₀).re = x - 2 := by simp [z, s₀]
      have him : (z - s₀).im = pts k - (H₀ + 1 / 2) := by simp [z, s₀, u]
      rw [hre, him]
      have hx_sq : (x - 2) ^ 2 ≤ (5 / 2 : ℝ) ^ 2 := by nlinarith [hx.1, hx.2]
      have hy_sq : (pts k - (H₀ + 1 / 2)) ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by nlinarith [hH_mem.1, hH_mem.2]
      nlinarith
    exact le_of_sq_le_sq hsq (by norm_num)
  have hζz : riemannZeta z ≠ 0 := by
    intro h0
    have hzZ : z ∈ Z := (Set.Finite.mem_toFinset _).mpr ⟨closedBall_subset_closedBall (by norm_num) hz_ball, h0⟩
    have hfar := hH_far z hzZ
    simp only [z, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
      Complex.I_im, Complex.I_re, mul_one, mul_zero, add_zero, zero_add, sub_self, abs_zero] at hfar
    have hpos : (0 : ℝ) < 1 / (2 * ((N : ℝ) + 1)) := by positivity
    linarith
  refine ⟨hζz, ?_⟩
  have hloc := zeta_logDeriv_local hu hz_ball hζz
  have hsum_le : ‖∑ ρ ∈ Z, (analyticOrderNatAt riemannZeta ρ : ℂ) / (z - ρ)‖ ≤
      8000 * (Real.log (|H₀| + 3)) ^ 2 := by
    have hterm : ∀ ρ ∈ Z, ‖(analyticOrderNatAt riemannZeta ρ : ℂ) / (z - ρ)‖ ≤
        (2 * ((N : ℝ) + 1)) * (analyticOrderNatAt riemannZeta ρ : ℝ) := by
      intro ρ hρ
      have hfar := hH_far ρ hρ
      have hdist : 1 / (2 * ((N : ℝ) + 1)) ≤ ‖z - ρ‖ := by
        have h1 : |(z - ρ).im| ≤ ‖z - ρ‖ := Complex.abs_im_le_norm _
        have him : (z - ρ).im = pts k - ρ.im := by simp [z]
        rw [him] at h1; linarith
      rw [norm_div, Complex.norm_natCast]
      calc (analyticOrderNatAt riemannZeta ρ : ℝ) / ‖z - ρ‖
          ≤ (analyticOrderNatAt riemannZeta ρ : ℝ) / (1 / (2 * ((N : ℝ) + 1))) :=
            div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity) hdist
        _ = (2 * ((N : ℝ) + 1)) * (analyticOrderNatAt riemannZeta ρ : ℝ) := by
            field_simp
    have h1 : ‖∑ ρ ∈ Z, (analyticOrderNatAt riemannZeta ρ : ℂ) / (z - ρ)‖ ≤
        (2 * ((N : ℝ) + 1)) * (Complex.zeroCountOn riemannZeta (closedBall s₀ 3) : ℝ) := by
      calc _ ≤ ∑ ρ ∈ Z, (2 * ((N : ℝ) + 1)) * (analyticOrderNatAt riemannZeta ρ : ℝ) :=
            (norm_sum_le _ _).trans (Finset.sum_le_sum hterm)
        _ = (2 * ((N : ℝ) + 1)) * ∑ ρ ∈ Z, (analyticOrderNatAt riemannZeta ρ : ℝ) := by rw [← Finset.mul_sum]
        _ = (2 * ((N : ℝ) + 1)) * (Complex.zeroCountOn riemannZeta (closedBall s₀ 3) : ℝ) := by
            rw [← Nat.cast_sum, zeroCountOn_riemannZeta_eq_sum ((isCompact_closedBall s₀ 3).inter_riemannZetaZeros_finite)]
    have hlog_ge1 : (1 : ℝ) ≤ Real.log (|H₀| + 3) := by
      have he1 : Real.exp 1 ≤ |H₀| + 3 := by linarith [Real.exp_one_lt_d9]
      have := Real.log_le_log (Real.exp_pos 1) he1
      rwa [Real.log_exp] at this
    have hN1 : 2 * ((N : ℝ) + 1) ≤ 122 * Real.log (|H₀| + 3) := by linarith
    have hcnt_nn : 0 ≤ (Complex.zeroCountOn riemannZeta (closedBall s₀ 3) : ℝ) := Nat.cast_nonneg _
    calc _ ≤ (2 * ((N : ℝ) + 1)) * (Complex.zeroCountOn riemannZeta (closedBall s₀ 3) : ℝ) := h1
      _ ≤ (122 * Real.log (|H₀| + 3)) * (60 * Real.log (|H₀| + 3)) :=
          mul_le_mul hN1 hcnt_le hcnt_nn (by positivity)
      _ = 7320 * (Real.log (|H₀| + 3)) ^ 2 := by ring
      _ ≤ 8000 * (Real.log (|H₀| + 3)) ^ 2 := by nlinarith [sq_nonneg (Real.log (|H₀| + 3))]
  have hlog_mono : 12000 * Real.log (|u| + 2) ≤ 12000 * Real.log (|H₀| + 3) :=
    mul_le_mul_of_nonneg_left (Real.log_le_log (by linarith) hu_le) (by norm_num)
  have htri := norm_le_norm_sub_add (logDeriv riemannZeta z)
    (∑ ρ ∈ Z, (analyticOrderNatAt riemannZeta ρ : ℂ) / (z - ρ))
  linarith

private lemma horiz_inv_integral {a b y : ℝ} (hy : y ≠ 0) :
    (∫ x in a..b, ((x : ℂ) + (y : ℂ) * I)⁻¹) =
      (((Real.log (b ^ 2 + y ^ 2) - Real.log (a ^ 2 + y ^ 2)) / 2 : ℝ) : ℂ) -
      (((Real.arctan (b / y) - Real.arctan (a / y) : ℝ) : ℂ) * I) := by
  have hsplit : ∀ x : ℝ, ((x : ℂ) + (y : ℂ) * I)⁻¹ =
      ((x / (x ^ 2 + y ^ 2) : ℝ) : ℂ) - ((y / (x ^ 2 + y ^ 2) : ℝ) : ℂ) * I := fun x => by
    have hpos : 0 < x ^ 2 + y ^ 2 := by positivity
    have hne : (x : ℂ) + (y : ℂ) * I ≠ 0 := fun h => by
      have := congrArg Complex.im h; simp at this; exact hy this
    apply inv_eq_of_mul_eq_one_right
    apply Complex.ext
    · simp only [Complex.mul_re, Complex.add_re, Complex.sub_re, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, sub_zero, add_zero, mul_one,
        Complex.add_im, Complex.sub_im, Complex.mul_im, Complex.one_re]
      field_simp [hpos.ne']; ring
    · simp only [Complex.mul_im, Complex.add_re, Complex.sub_re, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, sub_zero, add_zero, mul_one,
        Complex.add_im, Complex.sub_im, Complex.mul_re, Complex.one_im]
      field_simp [hpos.ne']; ring
  simp_rw [hsplit]
  have hc1 : Continuous (fun x : ℝ => ((x / (x ^ 2 + y ^ 2) : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.comp (continuous_id.div ((continuous_pow 2).add continuous_const)
      fun x => (by positivity : x ^ 2 + y ^ 2 ≠ 0))
  have hc2 : Continuous (fun x : ℝ => ((y / (x ^ 2 + y ^ 2) : ℝ) : ℂ) * I) :=
    (Complex.continuous_ofReal.comp (continuous_const.div ((continuous_pow 2).add continuous_const)
      fun x => (by positivity : x ^ 2 + y ^ 2 ≠ 0))).mul continuous_const
  rw [intervalIntegral.integral_sub (hc1.intervalIntegrable a b) (hc2.intervalIntegrable a b),
    intervalIntegral.integral_ofReal, intervalIntegral.integral_mul_const, intervalIntegral.integral_ofReal]
  have hint1 : (∫ x in a..b, x / (x ^ 2 + y ^ 2)) = (Real.log (b ^ 2 + y ^ 2) - Real.log (a ^ 2 + y ^ 2)) / 2 := by
    have hd : ∀ x ∈ uIcc a b, HasDerivAt (fun t : ℝ => Real.log (t ^ 2 + y ^ 2) / 2) (x / (x ^ 2 + y ^ 2)) x := fun x _ => by
      have hpos : 0 < x ^ 2 + y ^ 2 := by positivity
      have h1 := ((hasDerivAt_pow 2 x).add_const (y ^ 2)).log hpos.ne'
      refine (h1.div_const 2).congr_deriv ?_; field_simp [hpos.ne']; ring
    have hc : Continuous (fun x : ℝ => x / (x ^ 2 + y ^ 2)) :=
      continuous_id.div ((continuous_pow 2).add continuous_const) fun x => by positivity
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable a b)]; ring
  have hint2 : (∫ x in a..b, y / (x ^ 2 + y ^ 2)) = Real.arctan (b / y) - Real.arctan (a / y) := by
    have hd : ∀ x ∈ uIcc a b, HasDerivAt (fun t : ℝ => Real.arctan (t / y)) (y / (x ^ 2 + y ^ 2)) x := fun x _ => by
      have hpos : 0 < x ^ 2 + y ^ 2 := by positivity
      have h1 := (Real.hasDerivAt_arctan (x / y)).comp x ((hasDerivAt_id x).div_const y)
      refine h1.congr_deriv ?_; field_simp [hy, hpos.ne']; ring
    have hc : Continuous (fun x : ℝ => y / (x ^ 2 + y ^ 2)) :=
      continuous_const.div ((continuous_pow 2).add continuous_const) fun x => by positivity
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable a b)
  rw [hint1, hint2]

private lemma vert_inv_integral {c d x : ℝ} (hx : x ≠ 0) :
    I * (∫ y in c..d, ((x : ℂ) + (y : ℂ) * I)⁻¹) =
      (((Real.log (x ^ 2 + d ^ 2) - Real.log (x ^ 2 + c ^ 2)) / 2 : ℝ) : ℂ) +
      (((Real.arctan (d / x) - Real.arctan (c / x) : ℝ) : ℂ) * I) := by
  have hsplit : ∀ y : ℝ, ((x : ℂ) + (y : ℂ) * I)⁻¹ =
      ((x / (x ^ 2 + y ^ 2) : ℝ) : ℂ) - ((y / (x ^ 2 + y ^ 2) : ℝ) : ℂ) * I := fun y => by
    have hpos : 0 < x ^ 2 + y ^ 2 := by positivity
    have hne : (x : ℂ) + (y : ℂ) * I ≠ 0 := fun h => by
      have := congrArg Complex.re h; simp at this; exact hx this
    apply inv_eq_of_mul_eq_one_right
    apply Complex.ext
    · simp only [Complex.mul_re, Complex.add_re, Complex.sub_re, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, sub_zero, add_zero, mul_one,
        Complex.add_im, Complex.sub_im, Complex.mul_im, Complex.one_re]
      field_simp [hpos.ne']; ring
    · simp only [Complex.mul_im, Complex.add_re, Complex.sub_re, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, sub_zero, add_zero, mul_one,
        Complex.add_im, Complex.sub_im, Complex.mul_re, Complex.one_im]
      field_simp [hpos.ne']; ring
  simp_rw [hsplit]
  have hc1 : Continuous (fun y : ℝ => ((x / (x ^ 2 + y ^ 2) : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.comp (continuous_const.div (continuous_const.add (continuous_pow 2))
      fun y => (by positivity : x ^ 2 + y ^ 2 ≠ 0))
  have hc2 : Continuous (fun y : ℝ => ((y / (x ^ 2 + y ^ 2) : ℝ) : ℂ) * I) :=
    (Complex.continuous_ofReal.comp (continuous_id.div (continuous_const.add (continuous_pow 2))
      fun y => (by positivity : x ^ 2 + y ^ 2 ≠ 0))).mul continuous_const
  rw [intervalIntegral.integral_sub (hc1.intervalIntegrable c d) (hc2.intervalIntegrable c d),
    intervalIntegral.integral_ofReal, intervalIntegral.integral_mul_const, intervalIntegral.integral_ofReal]
  have hint1 : (∫ y in c..d, x / (x ^ 2 + y ^ 2)) = Real.arctan (d / x) - Real.arctan (c / x) := by
    have hd : ∀ y ∈ uIcc c d, HasDerivAt (fun t : ℝ => Real.arctan (t / x)) (x / (x ^ 2 + y ^ 2)) y := fun y _ => by
      have hpos : 0 < x ^ 2 + y ^ 2 := by positivity
      have h1 := (Real.hasDerivAt_arctan (y / x)).comp y ((hasDerivAt_id y).div_const x)
      refine h1.congr_deriv ?_; field_simp [hx, hpos.ne']
    have hc : Continuous (fun y : ℝ => x / (x ^ 2 + y ^ 2)) :=
      continuous_const.div (continuous_const.add (continuous_pow 2)) fun y => by positivity
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable c d)
  have hint2 : (∫ y in c..d, y / (x ^ 2 + y ^ 2)) = (Real.log (x ^ 2 + d ^ 2) - Real.log (x ^ 2 + c ^ 2)) / 2 := by
    have hd : ∀ y ∈ uIcc c d, HasDerivAt (fun t : ℝ => Real.log (x ^ 2 + t ^ 2) / 2) (y / (x ^ 2 + y ^ 2)) y := fun y _ => by
      have hpos : 0 < x ^ 2 + y ^ 2 := by positivity
      have h1 := ((hasDerivAt_pow 2 y).const_add (x ^ 2)).log hpos.ne'
      refine (h1.div_const 2).congr_deriv ?_; field_simp [hpos.ne']; ring
    have hc : Continuous (fun y : ℝ => y / (x ^ 2 + y ^ 2)) :=
      continuous_id.div (continuous_const.add (continuous_pow 2)) fun y => by positivity
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable c d)]; ring
  rw [hint1, hint2]
  have hI2 : I * I = -1 := Complex.I_mul_I
  linear_combination -(((Real.log (x ^ 2 + d ^ 2) - Real.log (x ^ 2 + c ^ 2)) / 2 : ℝ) : ℂ) * hI2

private lemma arctan_add_arctan_inv_of_pos {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    Real.arctan (u / v) + Real.arctan (v / u) = Real.pi / 2 := by
  have h := Real.arctan_inv_of_pos (div_pos hu hv)
  rw [inv_div] at h
  linarith

private lemma rect_integral_inv_sub {a b c d : ℝ} {p : ℂ}
    (ha : a < p.re) (hb : p.re < b) (hc : c < p.im) (hd : p.im < d) :
    (∫ x in a..b, ((x : ℂ) + (c : ℂ) * I - p)⁻¹) -
    (∫ x in a..b, ((x : ℂ) + (d : ℂ) * I - p)⁻¹) +
    I * (∫ y in c..d, ((b : ℂ) + (y : ℂ) * I - p)⁻¹) -
    I * (∫ y in c..d, ((a : ℂ) + (y : ℂ) * I - p)⁻¹) = 2 * (Real.pi : ℂ) * I := by
  let a' := a - p.re; let b' := b - p.re; let c' := c - p.im; let d' := d - p.im
  have ha' : a' < 0 := sub_neg.mpr ha
  have hb' : 0 < b' := sub_pos.mpr hb
  have hc' : c' < 0 := sub_neg.mpr hc
  have hd' : 0 < d' := sub_pos.mpr hd
  have hsh_h : ∀ y : ℝ, (∫ x in a..b, ((x : ℂ) + (y : ℂ) * I - p)⁻¹) =
      ∫ x in a'..b', ((x : ℂ) + ((y - p.im : ℝ) : ℂ) * I)⁻¹ := fun y => by
    have h1 := intervalIntegral.integral_comp_sub_right
      (fun x : ℝ => ((x : ℂ) + ((y - p.im : ℝ) : ℂ) * I)⁻¹) p.re (a := a) (b := b)
    rw [← h1]
    refine intervalIntegral.integral_congr fun x _ => ?_
    congr 1; apply Complex.ext <;> simp
  have hsh_v : ∀ x : ℝ, (∫ y in c..d, ((x : ℂ) + (y : ℂ) * I - p)⁻¹) =
      ∫ y in c'..d', (((x - p.re : ℝ) : ℂ) + (y : ℂ) * I)⁻¹ := fun x => by
    have h1 := intervalIntegral.integral_comp_sub_right
      (fun y : ℝ => (((x - p.re : ℝ) : ℂ) + (y : ℂ) * I)⁻¹) p.im (a := c) (b := d)
    rw [← h1]
    refine intervalIntegral.integral_congr fun y _ => ?_
    congr 1; apply Complex.ext <;> simp
  rw [hsh_h c, hsh_h d, hsh_v b, hsh_v a]
  change (∫ x in a'..b', ((x : ℂ) + (c' : ℂ) * I)⁻¹) -
      (∫ x in a'..b', ((x : ℂ) + (d' : ℂ) * I)⁻¹) +
      I * (∫ y in c'..d', ((b' : ℂ) + (y : ℂ) * I)⁻¹) -
      I * (∫ y in c'..d', ((a' : ℂ) + (y : ℂ) * I)⁻¹) = 2 * (Real.pi : ℂ) * I
  rw [horiz_inv_integral hc'.ne, horiz_inv_integral hd'.ne',
    vert_inv_integral hb'.ne', vert_inv_integral ha'.ne]
  have hpair1 := arctan_add_arctan_inv_of_pos hb' (neg_pos.mpr hc')
  have hpair2 := arctan_add_arctan_inv_of_pos hb' hd'
  have hpair3 := arctan_add_arctan_inv_of_pos (neg_pos.mpr ha') (neg_pos.mpr hc')
  have hpair4 := arctan_add_arctan_inv_of_pos (neg_pos.mpr ha') hd'
  have hneg1 : Real.arctan (b' / c') = -Real.arctan (b' / -c') := by
    rw [← Real.arctan_neg, div_neg, neg_neg]
  have hneg2 : Real.arctan (a' / c') = Real.arctan (-a' / -c') := by
    rw [neg_div_neg_eq]
  have hneg3 : Real.arctan (a' / d') = -Real.arctan (-a' / d') := by
    rw [← Real.arctan_neg, neg_div, neg_neg]
  have hneg4 : Real.arctan (c' / b') = -Real.arctan (-c' / b') := by
    rw [← Real.arctan_neg, neg_div, neg_neg]
  have hneg5 : Real.arctan (d' / a') = -Real.arctan (d' / -a') := by
    rw [← Real.arctan_neg, div_neg, neg_neg]
  have hneg6 : Real.arctan (c' / a') = Real.arctan (-c' / -a') := by
    rw [neg_div_neg_eq]
  have hangles : -(Real.arctan (b' / c') - Real.arctan (a' / c')) +
      (Real.arctan (b' / d') - Real.arctan (a' / d')) +
      (Real.arctan (d' / b') - Real.arctan (c' / b')) -
      (Real.arctan (d' / a') - Real.arctan (c' / a')) = 2 * Real.pi := by
    rw [hneg1, hneg2, hneg3, hneg4, hneg5, hneg6]
    linarith
  apply Complex.ext
  · simp only [Complex.sub_re, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, sub_zero, add_zero, mul_one,
      Complex.mul_im, Complex.re_ofNat, Complex.im_ofNat]; ring
  · simp only [Complex.sub_im, Complex.add_im, Complex.ofReal_im, Complex.mul_im,
      Complex.ofReal_re, Complex.I_im, Complex.I_re, mul_one, mul_zero, add_zero, zero_add,
      Complex.mul_re, Complex.im_ofNat, Complex.re_ofNat]
    linarith

private lemma rect_integral_inv_sq_zero {a b c d : ℝ}
    (ha : a < 0) (hb : 0 < b) (hc : c < 0) (hd : 0 < d) :
    (∫ x in a..b, ((x : ℂ) + (c : ℂ) * I)⁻¹ ^ 2) -
    (∫ x in a..b, ((x : ℂ) + (d : ℂ) * I)⁻¹ ^ 2) +
    I * (∫ y in c..d, ((b : ℂ) + (y : ℂ) * I)⁻¹ ^ 2) -
    I * (∫ y in c..d, ((a : ℂ) + (y : ℂ) * I)⁻¹ ^ 2) = 0 := by
  have hhoriz : ∀ y : ℝ, y ≠ 0 →
      (∫ x in a..b, ((x : ℂ) + (y : ℂ) * I)⁻¹ ^ 2) =
        -((b : ℂ) + (y : ℂ) * I)⁻¹ - (-((a : ℂ) + (y : ℂ) * I)⁻¹) := fun y hy => by
    have hne : ∀ x : ℝ, (x : ℂ) + (y : ℂ) * I ≠ 0 := fun x h => by
      have := congrArg Complex.im h; simp at this; exact hy this
    have hder : ∀ x ∈ uIcc a b,
        HasDerivAt (fun t : ℝ => -((t : ℂ) + (y : ℂ) * I)⁻¹) (((x : ℂ) + (y : ℂ) * I)⁻¹ ^ 2) x := fun x _ => by
      have h1 : HasDerivAt (fun t : ℝ => (t : ℂ) + (y : ℂ) * I) 1 x :=
        Complex.ofRealCLM.hasDerivAt.add_const ((y : ℂ) * I)
      have h2 := (hasDerivAt_comp_real (g := fun t : ℝ => (t : ℂ) + (y : ℂ) * I)
        (hasDerivAt_inv (hne x)) h1).neg
      refine h2.congr_deriv ?_; rw [inv_pow]; ring
    have hcont : Continuous (fun x : ℝ => ((x : ℂ) + (y : ℂ) * I)⁻¹ ^ 2) :=
      ((Complex.continuous_ofReal.add continuous_const).inv₀ hne).pow 2
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt hder (hcont.intervalIntegrable a b)
  have hvert : ∀ x : ℝ, x ≠ 0 →
      I * (∫ y in c..d, ((x : ℂ) + (y : ℂ) * I)⁻¹ ^ 2) =
        -((x : ℂ) + (d : ℂ) * I)⁻¹ - (-((x : ℂ) + (c : ℂ) * I)⁻¹) := fun x hx => by
    have hne : ∀ y : ℝ, (x : ℂ) + (y : ℂ) * I ≠ 0 := fun y h => by
      have := congrArg Complex.re h; simp at this; exact hx this
    rw [← intervalIntegral.integral_const_mul]
    have hder : ∀ y ∈ uIcc c d,
        HasDerivAt (fun t : ℝ => -((x : ℂ) + (t : ℂ) * I)⁻¹) (I * ((x : ℂ) + (y : ℂ) * I)⁻¹ ^ 2) y := fun y _ => by
      have h1 : HasDerivAt (fun t : ℝ => (x : ℂ) + (t : ℂ) * I) I y := by
        simpa using (Complex.ofRealCLM.hasDerivAt.mul_const I).const_add (x : ℂ)
      have h2 := (hasDerivAt_comp_real (g := fun t : ℝ => (x : ℂ) + (t : ℂ) * I)
        (hasDerivAt_inv (hne y)) h1).neg
      refine h2.congr_deriv ?_; rw [inv_pow]; ring
    have hcont : Continuous (fun y : ℝ => I * ((x : ℂ) + (y : ℂ) * I)⁻¹ ^ 2) :=
      continuous_const.mul (((continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).inv₀ hne).pow 2)
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt hder (hcont.intervalIntegrable c d)
  rw [hhoriz c hc.ne, hhoriz d hd.ne', hvert b hb.ne', hvert a ha.ne]
  ring

private lemma integral_inv_add_sq_le {A H : ℝ} (hA : 0 < A) (_hH : 0 ≤ H) :
    (∫ y in (-H)..H, (A ^ 2 + y ^ 2)⁻¹) ≤ Real.pi / A := by
  have hd : ∀ y ∈ uIcc (-H) H, HasDerivAt (fun t : ℝ => Real.arctan (t / A) / A) ((A ^ 2 + y ^ 2)⁻¹) y := fun y _ => by
    have hpos : 0 < A ^ 2 + y ^ 2 := by positivity
    have h1 := ((Real.hasDerivAt_arctan (y / A)).comp y ((hasDerivAt_id y).div_const A)).div_const A
    refine h1.congr_deriv ?_; field_simp [hA.ne', hpos.ne']
  have hc : Continuous (fun y : ℝ => (A ^ 2 + y ^ 2)⁻¹) :=
    (continuous_const.add (continuous_pow 2)).inv₀ fun y => (by positivity : A ^ 2 + y ^ 2 ≠ 0)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable (-H) H),
    neg_div, Real.arctan_neg]
  have hat : Real.arctan (H / A) < Real.pi / 2 := Real.arctan_lt_pi_div_two _
  have hrew : Real.arctan (H / A) / A - -Real.arctan (H / A) / A = 2 * Real.arctan (H / A) / A := by ring
  rw [hrew]
  exact div_le_div_of_nonneg_right (by linarith) hA.le

private lemma perron_inv_sq {c u : ℝ} (hc : 0 < c) (hu : 0 < u) :
    (2 * (Real.pi : ℂ))⁻¹ *
      ∫ y : ℝ, (u : ℂ) ^ ((c : ℂ) + (y : ℂ) * I) / ((c : ℂ) + (y : ℂ) * I) ^ 2 =
      ((max (Real.log u) 0 : ℝ) : ℂ) := by
  let L : ℂ := (Real.log u : ℂ)
  let F : ℂ → ℂ := fun w => Complex.exp (L * w) / w ^ 2
  have hcpow : ∀ w : ℂ, (u : ℂ) ^ w = Complex.exp (L * w) := fun w => by
    rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hu.ne'),
      ← Complex.ofReal_log hu.le, mul_comm]
  have hnormF : ∀ x y : ℝ, (x : ℂ) + (y : ℂ) * I ≠ 0 →
      ‖F ((x : ℂ) + (y : ℂ) * I)‖ = u ^ x / (x ^ 2 + y ^ 2) := fun x y _ => by
    dsimp only [F]
    rw [norm_div, norm_pow, Complex.norm_exp]
    have hre : (L * ((x : ℂ) + (y : ℂ) * I)).re = Real.log u * x := by
      simp [L]
    have hsq : ‖(x : ℂ) + (y : ℂ) * I‖ ^ 2 = x ^ 2 + y ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp [sq]
    rw [hre, hsq, Real.rpow_def_of_pos hu]
  have hint_c : Integrable (fun y : ℝ => F ((c : ℂ) + (y : ℂ) * I)) volume := by
    have hdom : Integrable (fun y : ℝ => u ^ c * (c ^ 2 + y ^ 2)⁻¹) volume := by
      have h1 : Integrable (fun y : ℝ => (1 + (y / c) ^ 2)⁻¹) volume :=
        integrable_inv_one_add_sq.comp_div hc.ne'
      have h2 := h1.const_mul (u ^ c / c ^ 2)
      refine h2.congr (Eventually.of_forall fun y => ?_)
      dsimp only
      have hpos : 0 < c ^ 2 + y ^ 2 := by positivity
      field_simp [hc.ne', hpos.ne']
    have hcont : Continuous (fun y : ℝ => F ((c : ℂ) + (y : ℂ) * I)) := by
      have hne : ∀ y : ℝ, (c : ℂ) + (y : ℂ) * I ≠ 0 := fun y h => by
        have := congrArg Complex.re h; simp at this; linarith
      exact (Complex.continuous_exp.comp (continuous_const.mul (by fun_prop))).div
        ((by fun_prop : Continuous fun y : ℝ => ((c : ℂ) + (y : ℂ) * I) ^ 2)) (fun y => pow_ne_zero 2 (hne y))
    refine Integrable.mono' hdom hcont.aestronglyMeasurable (Eventually.of_forall fun y => ?_)
    have hne : (c : ℂ) + (y : ℂ) * I ≠ 0 := fun h => by
      have := congrArg Complex.re h; simp at this; linarith
    rw [hnormF c y hne, div_eq_mul_inv]
  have hmain : I * (∫ y : ℝ, F ((c : ℂ) + (y : ℂ) * I)) = 2 * (Real.pi : ℂ) * I * ((max (Real.log u) 0 : ℝ) : ℂ) := by
    rcases le_or_gt u 1 with hu1 | hu1
    · rw [max_eq_right (Real.log_nonpos hu.le hu1), Complex.ofReal_zero, mul_zero]
      have hlim_left : Tendsto (fun B : ℝ => I * ∫ y in (-(B ^ 2))..(B ^ 2), F ((c : ℂ) + (y : ℂ) * I))
          atTop (𝓝 (I * ∫ y : ℝ, F ((c : ℂ) + (y : ℂ) * I))) := by
        have hB2 : Tendsto (fun B : ℝ => B ^ 2) atTop atTop := tendsto_pow_atTop (by norm_num)
        exact (intervalIntegral_tendsto_integral hint_c (tendsto_neg_atTop_atBot.comp hB2) hB2).const_mul I
      have hlim_zero : Tendsto (fun B : ℝ => I * ∫ y in (-(B ^ 2))..(B ^ 2), F ((c : ℂ) + (y : ℂ) * I))
          atTop (𝓝 0) := by
        have hup : Tendsto (fun B : ℝ => Real.pi / B + 2 * B / B ^ 4) atTop (𝓝 0) := by
          have h1 : Tendsto (fun B : ℝ => Real.pi / B) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
          have h2 : Tendsto (fun B : ℝ => 2 * B / B ^ 4) atTop (𝓝 0) := by
            have h3 : Tendsto (fun B : ℝ => 2 / B ^ 3) atTop (𝓝 0) :=
              tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by norm_num))
            refine h3.congr' ?_
            filter_upwards [eventually_gt_atTop (0 : ℝ)] with B hB
            field_simp [hB.ne']
          simpa using h1.add h2
        refine squeeze_zero_norm' ?_ hup
        filter_upwards [eventually_ge_atTop (max (c + 1) 1)] with B hB
        have hBc : c < B := by linarith [le_max_left (c + 1) 1]
        have hB1 : 1 ≤ B := (le_max_right (c + 1) 1).trans hB
        have hB_pos : 0 < B := by linarith
        have hF_diff : DifferentiableOn ℂ F
            (uIcc ((c : ℂ) + (-(B ^ 2) : ℝ) * I).re ((B : ℂ) + (B ^ 2 : ℝ) * I).re ×ℂ
             uIcc ((c : ℂ) + (-(B ^ 2) : ℝ) * I).im ((B : ℂ) + (B ^ 2 : ℝ) * I).im) := by
          intro w hw
          have hw_re : c ≤ w.re := by
            have h1 := hw.1
            simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
              Complex.ofReal_im, Complex.I_im, mul_zero, mul_one, sub_zero, add_zero] at h1
            rw [uIcc_of_le hBc.le] at h1; exact h1.1
          have hw0 : w ≠ 0 := fun h => by rw [h] at hw_re; simp at hw_re; linarith
          exact ((Complex.differentiableAt_exp.comp w (differentiableAt_id.const_mul L)).div
            (differentiableAt_id.pow 2) (pow_ne_zero 2 hw0)).differentiableWithinAt
        have hrect := Complex.integral_boundary_rect_eq_zero_of_differentiableOn F
          ((c : ℂ) + (-(B ^ 2) : ℝ) * I) ((B : ℂ) + (B ^ 2 : ℝ) * I) hF_diff
        simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.ofReal_im,
          Complex.I_im, mul_zero, sub_zero, add_zero, Complex.add_im, Complex.mul_im, mul_one,
          zero_add, smul_eq_mul] at hrect
        have heq : I * (∫ y in (-(B ^ 2))..(B ^ 2), F ((c : ℂ) + (y : ℂ) * I)) =
            I * (∫ y in (-(B ^ 2))..(B ^ 2), F ((B : ℂ) + (y : ℂ) * I)) +
            (∫ x in c..B, F ((x : ℂ) + (-(B ^ 2) : ℝ) * I)) -
            (∫ x in c..B, F ((x : ℂ) + (B ^ 2 : ℝ) * I)) := by
          linear_combination -hrect
        rw [heq]
        have hR_le : ‖I * ∫ y in (-(B ^ 2))..(B ^ 2), F ((B : ℂ) + (y : ℂ) * I)‖ ≤ Real.pi / B := by
          rw [norm_mul, Complex.norm_I, one_mul]
          have hm := intervalIntegral.norm_integral_le_of_norm_le
            (f := fun y : ℝ => F ((B : ℂ) + (y : ℂ) * I)) (g := fun y : ℝ => (B ^ 2 + y ^ 2)⁻¹)
            (by nlinarith : -(B ^ 2) ≤ B ^ 2)
            (Eventually.of_forall fun y _ => by
              have hne : (B : ℂ) + (y : ℂ) * I ≠ 0 := fun h => by
                have := congrArg Complex.re h; simp at this; linarith
              rw [hnormF B y hne, div_eq_mul_inv]
              have huB : u ^ B ≤ 1 := Real.rpow_le_one hu.le hu1 hB_pos.le
              exact (mul_le_mul_of_nonneg_right huB (by positivity)).trans_eq (one_mul _))
            (((continuous_const.add (continuous_pow 2)).inv₀ fun y =>
              (by positivity : B ^ 2 + y ^ 2 ≠ 0)).intervalIntegrable (μ := volume) _ _)
          exact hm.trans (integral_inv_add_sq_le hB_pos (by positivity))
        have hH_le : ∀ sgn : ℝ, (sgn = 1 ∨ sgn = -1) →
            ‖∫ x in c..B, F ((x : ℂ) + (sgn * B ^ 2 : ℝ) * I)‖ ≤ B / B ^ 4 := by
          intro sgn hsgn
          have hm := intervalIntegral.norm_integral_le_of_norm_le
            (f := fun x : ℝ => F ((x : ℂ) + (sgn * B ^ 2 : ℝ) * I)) (g := fun _ : ℝ => 1 / B ^ 4)
            hBc.le
            (Eventually.of_forall fun x hx => by
              have hx_pos : 0 < x := hc.trans hx.1
              have hne : (x : ℂ) + (sgn * B ^ 2 : ℝ) * I ≠ 0 := fun h => by
                have := congrArg Complex.re h
                simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
                  Complex.ofReal_im, Complex.I_im, mul_zero, Complex.zero_re] at this
                linarith
              rw [hnormF x (sgn * B ^ 2) hne]
              have hux : u ^ x ≤ 1 := Real.rpow_le_one hu.le hu1 hx_pos.le
              have hsgn2 : (sgn * B ^ 2) ^ 2 = B ^ 4 := by rcases hsgn with rfl | rfl <;> ring
              have hden : B ^ 4 ≤ x ^ 2 + (sgn * B ^ 2) ^ 2 := by rw [hsgn2]; nlinarith
              exact div_le_div₀ zero_le_one hux (by positivity) hden)
            (continuous_const.intervalIntegrable (μ := volume) c B)
          rw [intervalIntegral.integral_const, smul_eq_mul] at hm
          have h1 : (B - c) * (1 / B ^ 4) ≤ B / B ^ 4 := by
            have : B - c ≤ B := by linarith
            calc (B - c) * (1 / B ^ 4) ≤ B * (1 / B ^ 4) := mul_le_mul_of_nonneg_right this (by positivity)
              _ = B / B ^ 4 := by ring
          exact hm.trans h1
        have hbot := hH_le (-1) (.inr rfl)
        have htop := hH_le 1 (.inl rfl)
        simp only [neg_one_mul, one_mul] at hbot htop
        have htri1 := norm_sub_le (I * (∫ y in (-(B ^ 2))..(B ^ 2), F ((B : ℂ) + (y : ℂ) * I)) +
          ∫ x in c..B, F ((x : ℂ) + (-(B ^ 2) : ℝ) * I)) (∫ x in c..B, F ((x : ℂ) + (B ^ 2 : ℝ) * I))
        have htri2 := norm_add_le (I * ∫ y in (-(B ^ 2))..(B ^ 2), F ((B : ℂ) + (y : ℂ) * I))
          (∫ x in c..B, F ((x : ℂ) + (-(B ^ 2) : ℝ) * I))
        have hsumB : B / B ^ 4 + B / B ^ 4 = 2 * B / B ^ 4 := by ring
        linarith
      exact tendsto_nhds_unique hlim_left hlim_zero
    · rw [max_eq_left (Real.log_pos hu1).le]
      let G : ℂ → ℂ := dslope (dslope (fun w => Complex.exp (L * w)) 0) 0
      have hG_diff : Differentiable ℂ G := by
        have h0 : Differentiable ℂ (fun w : ℂ => Complex.exp (L * w)) :=
          Complex.differentiable_exp.comp (differentiable_id.const_mul L)
        have h1 : Differentiable ℂ (dslope (fun w : ℂ => Complex.exp (L * w)) 0) :=
          differentiableOn_univ.mp ((Complex.differentiableOn_dslope Filter.univ_mem).mpr h0.differentiableOn)
        exact differentiableOn_univ.mp ((Complex.differentiableOn_dslope Filter.univ_mem).mpr h1.differentiableOn)
      have hG_eq : ∀ w : ℂ, w ≠ 0 → G w = F w - w⁻¹ ^ 2 - L * w⁻¹ := fun w hw => by
        have hd0 : deriv (fun z : ℂ => Complex.exp (L * z)) 0 = L := by
          have h1 : HasDerivAt (fun z : ℂ => Complex.exp (L * z)) (Complex.exp (L * 0) * L) 0 := by
            have hl : HasDerivAt (fun z : ℂ => L * z) L 0 := by simpa using (hasDerivAt_id 0).const_mul L
            exact (Complex.hasDerivAt_exp _).comp 0 hl
          simpa using h1.deriv
        dsimp only [G, F]
        rw [dslope_of_ne _ hw, slope_def_field, dslope_of_ne _ hw, slope_def_field, dslope_same, hd0]
        simp only [mul_zero, Complex.exp_zero, sub_zero]
        field_simp [hw]
      have hlim_right : Tendsto (fun A : ℝ => I * ∫ y in (-(A ^ 2))..(A ^ 2), F ((c : ℂ) + (y : ℂ) * I))
          atTop (𝓝 (I * ∫ y : ℝ, F ((c : ℂ) + (y : ℂ) * I))) := by
        have hA2 : Tendsto (fun A : ℝ => A ^ 2) atTop atTop := tendsto_pow_atTop (by norm_num)
        exact (intervalIntegral_tendsto_integral hint_c (tendsto_neg_atTop_atBot.comp hA2) hA2).const_mul I
      have hlim_val : Tendsto (fun A : ℝ =>
          I * (∫ y in (-(A ^ 2))..(A ^ 2), F ((c : ℂ) + (y : ℂ) * I)) - 2 * (Real.pi : ℂ) * I * L)
          atTop (𝓝 0) := by
        have hup : Tendsto (fun A : ℝ => Real.pi / A + 2 * (c + A) * u ^ c / A ^ 4) atTop (𝓝 0) := by
          have h1 : Tendsto (fun A : ℝ => Real.pi / A) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
          have h2 : Tendsto (fun A : ℝ => 2 * (c + A) * u ^ c / A ^ 4) atTop (𝓝 0) := by
            have ha : Tendsto (fun A : ℝ => 2 * c * u ^ c / A ^ 4) atTop (𝓝 0) :=
              tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by norm_num))
            have hb : Tendsto (fun A : ℝ => 2 * u ^ c / A ^ 3) atTop (𝓝 0) :=
              tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by norm_num))
            have hab : Tendsto (fun A : ℝ => 2 * c * u ^ c / A ^ 4 + 2 * u ^ c / A ^ 3) atTop (𝓝 0) := by
              simpa using ha.add hb
            refine hab.congr' ?_
            filter_upwards [eventually_gt_atTop (0 : ℝ)] with A hA
            field_simp [hA.ne']
          simpa using h1.add h2
        refine squeeze_zero_norm' ?_ hup
        filter_upwards [eventually_ge_atTop (1 : ℝ)] with A hA
        have hA_pos : 0 < A := by linarith
        have hA2_pos : 0 < A ^ 2 := by positivity
        have hG_rect := Complex.integral_boundary_rect_eq_zero_of_differentiableOn G
          ((-(A : ℝ) : ℂ) + (-(A ^ 2) : ℝ) * I) ((c : ℂ) + (A ^ 2 : ℝ) * I) hG_diff.differentiableOn
        simp only [Complex.add_re, Complex.neg_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
          Complex.ofReal_im, Complex.I_im, mul_zero, sub_zero, add_zero, Complex.add_im,
          Complex.neg_im, Complex.mul_im, mul_one, neg_zero, zero_add, Complex.ofReal_neg, smul_eq_mul] at hG_rect
        have hinv := rect_integral_inv_sub (a := -A) (b := c) (c := -(A ^ 2)) (d := A ^ 2) (p := 0)
          (by simpa using neg_lt_zero.mpr hA_pos) (by simpa using hc)
          (by simpa using neg_lt_zero.mpr hA2_pos) (by simpa using hA2_pos)
        simp only [sub_zero] at hinv
        have hinv2 := rect_integral_inv_sq_zero (neg_lt_zero.mpr hA_pos) hc
          (neg_lt_zero.mpr hA2_pos) hA2_pos
        have hF_rect : (∫ x in (-A)..c, F ((x : ℂ) + (-(A ^ 2) : ℝ) * I)) -
            (∫ x in (-A)..c, F ((x : ℂ) + (A ^ 2 : ℝ) * I)) +
            I * (∫ y in (-(A ^ 2))..(A ^ 2), F ((c : ℂ) + (y : ℂ) * I)) -
            I * (∫ y in (-(A ^ 2))..(A ^ 2), F ((-(A : ℝ) : ℂ) + (y : ℂ) * I)) =
            2 * (Real.pi : ℂ) * I * L := by
          have hsplit_h : ∀ y : ℝ, y ≠ 0 →
              (∫ x in (-A)..c, G ((x : ℂ) + (y : ℂ) * I)) =
              (∫ x in (-A)..c, F ((x : ℂ) + (y : ℂ) * I)) -
              (∫ x in (-A)..c, ((x : ℂ) + (y : ℂ) * I)⁻¹ ^ 2) -
              L * (∫ x in (-A)..c, ((x : ℂ) + (y : ℂ) * I)⁻¹) := fun y hy => by
            have hne : ∀ x : ℝ, (x : ℂ) + (y : ℂ) * I ≠ 0 := fun x h => by
              have := congrArg Complex.im h; simp at this; exact hy this
            have hcF : Continuous (fun x : ℝ => F ((x : ℂ) + (y : ℂ) * I)) :=
              (Complex.continuous_exp.comp (continuous_const.mul (by fun_prop))).div
                (by fun_prop) fun x => pow_ne_zero 2 (hne x)
            have hc2 : Continuous (fun x : ℝ => ((x : ℂ) + (y : ℂ) * I)⁻¹ ^ 2) :=
              ((Complex.continuous_ofReal.add continuous_const).inv₀ hne).pow 2
            have hc1 : Continuous (fun x : ℝ => L * ((x : ℂ) + (y : ℂ) * I)⁻¹) :=
              continuous_const.mul ((Complex.continuous_ofReal.add continuous_const).inv₀ hne)
            have hiF := hcF.intervalIntegrable (μ := volume) (-A) c
            have hi2 := hc2.intervalIntegrable (μ := volume) (-A) c
            have hi1 := hc1.intervalIntegrable (μ := volume) (-A) c
            have hcongr : (∫ x in (-A)..c, G ((x : ℂ) + (y : ℂ) * I)) =
                ∫ x in (-A)..c, ((F ((x : ℂ) + (y : ℂ) * I) - ((x : ℂ) + (y : ℂ) * I)⁻¹ ^ 2) -
                  L * ((x : ℂ) + (y : ℂ) * I)⁻¹) :=
              intervalIntegral.integral_congr fun x _ => hG_eq _ (hne x)
            rw [hcongr, intervalIntegral.integral_sub (hiF.sub hi2) hi1,
              intervalIntegral.integral_sub hiF hi2, intervalIntegral.integral_const_mul]
          have hsplit_v : ∀ x : ℝ, x ≠ 0 →
              (∫ y in (-(A ^ 2))..(A ^ 2), G ((x : ℂ) + (y : ℂ) * I)) =
              (∫ y in (-(A ^ 2))..(A ^ 2), F ((x : ℂ) + (y : ℂ) * I)) -
              (∫ y in (-(A ^ 2))..(A ^ 2), ((x : ℂ) + (y : ℂ) * I)⁻¹ ^ 2) -
              L * (∫ y in (-(A ^ 2))..(A ^ 2), ((x : ℂ) + (y : ℂ) * I)⁻¹) := fun x hx => by
            have hne : ∀ y : ℝ, (x : ℂ) + (y : ℂ) * I ≠ 0 := fun y h => by
              have := congrArg Complex.re h; simp at this; exact hx this
            have hcF : Continuous (fun y : ℝ => F ((x : ℂ) + (y : ℂ) * I)) :=
              (Complex.continuous_exp.comp (continuous_const.mul (by fun_prop))).div
                (by fun_prop) fun y => pow_ne_zero 2 (hne y)
            have hc2 : Continuous (fun y : ℝ => ((x : ℂ) + (y : ℂ) * I)⁻¹ ^ 2) :=
              ((continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).inv₀ hne).pow 2
            have hc1 : Continuous (fun y : ℝ => L * ((x : ℂ) + (y : ℂ) * I)⁻¹) :=
              continuous_const.mul ((continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).inv₀ hne)
            have hiF := hcF.intervalIntegrable (μ := volume) (-(A ^ 2)) (A ^ 2)
            have hi2 := hc2.intervalIntegrable (μ := volume) (-(A ^ 2)) (A ^ 2)
            have hi1 := hc1.intervalIntegrable (μ := volume) (-(A ^ 2)) (A ^ 2)
            have hcongr : (∫ y in (-(A ^ 2))..(A ^ 2), G ((x : ℂ) + (y : ℂ) * I)) =
                ∫ y in (-(A ^ 2))..(A ^ 2), ((F ((x : ℂ) + (y : ℂ) * I) - ((x : ℂ) + (y : ℂ) * I)⁻¹ ^ 2) -
                  L * ((x : ℂ) + (y : ℂ) * I)⁻¹) :=
              intervalIntegral.integral_congr fun y _ => hG_eq _ (hne y)
            rw [hcongr, intervalIntegral.integral_sub (hiF.sub hi2) hi1,
              intervalIntegral.integral_sub hiF hi2, intervalIntegral.integral_const_mul]
          have hG_a := hsplit_v (-A) (neg_ne_zero.mpr hA_pos.ne')
          have hG_bot := hsplit_h (-(A ^ 2)) (neg_ne_zero.mpr hA2_pos.ne')
          simp only [Complex.ofReal_neg] at hG_a hG_bot
          rw [hG_bot, hsplit_h (A ^ 2) hA2_pos.ne', hsplit_v c hc.ne', hG_a] at hG_rect
          simp only [Complex.ofReal_neg] at hinv hinv2 ⊢
          linear_combination hG_rect + hinv2 + L * hinv
        have hdiff_eq : I * (∫ y in (-(A ^ 2))..(A ^ 2), F ((c : ℂ) + (y : ℂ) * I)) - 2 * (Real.pi : ℂ) * I * L =
            I * (∫ y in (-(A ^ 2))..(A ^ 2), F ((-(A : ℝ) : ℂ) + (y : ℂ) * I)) +
            (∫ x in (-A)..c, F ((x : ℂ) + (A ^ 2 : ℝ) * I)) -
            (∫ x in (-A)..c, F ((x : ℂ) + (-(A ^ 2) : ℝ) * I)) := by
          linear_combination hF_rect
        rw [hdiff_eq]
        have hL_le : ‖I * ∫ y in (-(A ^ 2))..(A ^ 2), F ((-(A : ℝ) : ℂ) + (y : ℂ) * I)‖ ≤ Real.pi / A := by
          rw [norm_mul, Complex.norm_I, one_mul]
          have hm := intervalIntegral.norm_integral_le_of_norm_le
            (f := fun y : ℝ => F ((-(A : ℝ) : ℂ) + (y : ℂ) * I)) (g := fun y : ℝ => (A ^ 2 + y ^ 2)⁻¹)
            (by nlinarith : -(A ^ 2) ≤ A ^ 2)
            (Eventually.of_forall fun y _ => by
              have hne : ((-A : ℝ) : ℂ) + (y : ℂ) * I ≠ 0 := fun h => by
                have := congrArg Complex.re h; simp at this; linarith
              rw [show (-(A : ℝ) : ℂ) = ((-A : ℝ) : ℂ) by push_cast; ring, hnormF (-A) y hne,
                neg_sq, div_eq_mul_inv]
              have huA : u ^ (-A) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hu1.le (by linarith)
              exact (mul_le_mul_of_nonneg_right huA (by positivity)).trans_eq (one_mul _))
            (((continuous_const.add (continuous_pow 2)).inv₀ fun y =>
              (by positivity : A ^ 2 + y ^ 2 ≠ 0)).intervalIntegrable (μ := volume) _ _)
          exact hm.trans (integral_inv_add_sq_le hA_pos (by positivity))
        have hH_le : ∀ sgn : ℝ, (sgn = 1 ∨ sgn = -1) →
            ‖∫ x in (-A)..c, F ((x : ℂ) + (sgn * A ^ 2 : ℝ) * I)‖ ≤ (c + A) * u ^ c / A ^ 4 := by
          intro sgn hsgn
          have hm := intervalIntegral.norm_integral_le_of_norm_le
            (f := fun x : ℝ => F ((x : ℂ) + (sgn * A ^ 2 : ℝ) * I)) (g := fun _ : ℝ => u ^ c / A ^ 4)
            (by linarith : -A ≤ c)
            (Eventually.of_forall fun x hx => by
              have hne : (x : ℂ) + (sgn * A ^ 2 : ℝ) * I ≠ 0 := fun h => by
                have := congrArg Complex.im h
                simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
                  Complex.I_im, Complex.I_re, mul_one, mul_zero, add_zero, zero_add, Complex.zero_im] at this
                rcases hsgn with rfl | rfl <;> nlinarith
              rw [hnormF x (sgn * A ^ 2) hne]
              have hux : u ^ x ≤ u ^ c := Real.rpow_le_rpow_of_exponent_le hu1.le hx.2
              have hsgn2 : (sgn * A ^ 2) ^ 2 = A ^ 4 := by rcases hsgn with rfl | rfl <;> ring
              have hden : A ^ 4 ≤ x ^ 2 + (sgn * A ^ 2) ^ 2 := by rw [hsgn2]; nlinarith
              exact div_le_div₀ (Real.rpow_nonneg hu.le c) hux (by positivity) hden)
            (continuous_const.intervalIntegrable (μ := volume) (-A) c)
          rw [intervalIntegral.integral_const, smul_eq_mul] at hm
          exact hm.trans_eq (by ring)
        have htop := hH_le 1 (.inl rfl)
        have hbot := hH_le (-1) (.inr rfl)
        simp only [one_mul, neg_one_mul] at htop hbot
        have htri1 := norm_sub_le (I * (∫ y in (-(A ^ 2))..(A ^ 2), F ((-(A : ℝ) : ℂ) + (y : ℂ) * I)) +
          ∫ x in (-A)..c, F ((x : ℂ) + (A ^ 2 : ℝ) * I)) (∫ x in (-A)..c, F ((x : ℂ) + (-(A ^ 2) : ℝ) * I))
        have htri2 := norm_add_le (I * ∫ y in (-(A ^ 2))..(A ^ 2), F ((-(A : ℝ) : ℂ) + (y : ℂ) * I))
          (∫ x in (-A)..c, F ((x : ℂ) + (A ^ 2 : ℝ) * I))
        have hsumA : (c + A) * u ^ c / A ^ 4 + (c + A) * u ^ c / A ^ 4 = 2 * (c + A) * u ^ c / A ^ 4 := by ring
        linarith
      have hsub := tendsto_nhds_unique (hlim_right.sub_const (2 * (Real.pi : ℂ) * I * L)) hlim_val
      exact sub_eq_zero.mp hsub
  have hint_eq : (∫ y : ℝ, (u : ℂ) ^ ((c : ℂ) + (y : ℂ) * I) / ((c : ℂ) + (y : ℂ) * I) ^ 2) =
      ∫ y : ℝ, F ((c : ℂ) + (y : ℂ) * I) :=
    integral_congr_ae (Eventually.of_forall fun y => by dsimp only [F]; rw [hcpow])
  rw [hint_eq]
  have h2pi_ne : (2 * (Real.pi : ℂ)) ≠ 0 := mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  have hI_ne : (I : ℂ) ≠ 0 := Complex.I_ne_zero
  have hcancel : (∫ y : ℝ, F ((c : ℂ) + (y : ℂ) * I)) = 2 * (Real.pi : ℂ) * ((max (Real.log u) 0 : ℝ) : ℂ) := by
    apply mul_left_cancel₀ hI_ne
    linear_combination hmain
  rw [hcancel, inv_mul_cancel_left₀ h2pi_ne]

private noncomputable def selbergKernel (X : ℝ) (w : ℂ) : ℂ :=
  ((X : ℂ) ^ (2 * w) - (X : ℂ) ^ w) / (w ^ 2 * (Real.log X : ℂ))

private noncomputable def selbergWeight (X : ℝ) (n : ℕ) : ℝ :=
  ArithmeticFunction.vonMangoldt n *
    ((max (Real.log (X ^ 2 / (n : ℝ))) 0 - max (Real.log (X / (n : ℝ))) 0) / Real.log X)

private lemma selbergWeight_bounds {X : ℝ} (hX : 1 < X) (n : ℕ) :
    0 ≤ selbergWeight X n ∧ selbergWeight X n ≤ ArithmeticFunction.vonMangoldt n := by
  have hlogX : 0 < Real.log X := Real.log_pos hX
  dsimp only [selbergWeight]
  rcases eq_or_ne n 0 with rfl | hn
  · simp [ArithmeticFunction.map_zero]
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  have hX_pos : 0 < X := zero_lt_one.trans hX
  have hdiff_log : Real.log (X ^ 2 / (n : ℝ)) - Real.log (X / (n : ℝ)) = Real.log X := by
    rw [Real.log_div (pow_ne_zero 2 hX_pos.ne') hn_pos.ne', Real.log_div hX_pos.ne' hn_pos.ne',
      Real.log_pow]; push_cast; ring
  have hfrac_nn : 0 ≤ (max (Real.log (X ^ 2 / (n : ℝ))) 0 - max (Real.log (X / (n : ℝ))) 0) / Real.log X := by
    refine div_nonneg ?_ hlogX.le
    have hle : Real.log (X / (n : ℝ)) ≤ Real.log (X ^ 2 / (n : ℝ)) := by linarith
    exact sub_nonneg.mpr (max_le_max hle le_rfl)
  have hfrac_le1 : (max (Real.log (X ^ 2 / (n : ℝ))) 0 - max (Real.log (X / (n : ℝ))) 0) / Real.log X ≤ 1 := by
    rw [div_le_one hlogX]
    rcases le_total (Real.log (X ^ 2 / (n : ℝ))) 0 with h1 | h1
    · rw [max_eq_right h1]; linarith [le_max_right (Real.log (X / (n : ℝ))) 0]
    · rw [max_eq_left h1]; linarith [le_max_left (Real.log (X / (n : ℝ))) 0]
  exact ⟨mul_nonneg ArithmeticFunction.vonMangoldt_nonneg hfrac_nn,
    (mul_le_mul_of_nonneg_left hfrac_le1 ArithmeticFunction.vonMangoldt_nonneg).trans_eq (mul_one _)⟩

private lemma selbergWeight_eq_zero_of_gt {X : ℝ} (hX : 1 < X) {n : ℕ} (hn : X ^ 2 < (n : ℝ)) :
    selbergWeight X n = 0 := by
  have hX_pos : 0 < X := zero_lt_one.trans hX
  have hn_pos : (0 : ℝ) < (n : ℝ) := lt_trans (by positivity) hn
  have h1 : Real.log (X ^ 2 / (n : ℝ)) ≤ 0 := Real.log_nonpos (by positivity) ((div_le_one hn_pos).mpr hn.le)
  have h2 : Real.log (X / (n : ℝ)) ≤ 0 := by
    refine Real.log_nonpos (by positivity) ((div_le_one hn_pos).mpr ?_)
    have : X ≤ X ^ 2 := by nlinarith
    linarith
  simp [selbergWeight, max_eq_right h1, max_eq_right h2]

private lemma selberg_right_edge {X : ℝ} (hX : 1 < X) {s : ℂ} (_hs1 : 1 / 2 < s.re) (hs2 : s.re < 2) :
    let c : ℝ := 2 - s.re
    (2 * (Real.pi : ℂ))⁻¹ *
      ∫ y : ℝ, (-logDeriv riemannZeta (s + (c : ℂ) + (y : ℂ) * I)) *
        selbergKernel X ((c : ℂ) + (y : ℂ) * I) =
      ∑ n ∈ Finset.Icc 1 ⌊X ^ 2⌋₊, (selbergWeight X n : ℂ) * (n : ℂ) ^ (-s) := by
  dsimp only
  set c : ℝ := 2 - s.re
  have hc_pos : 0 < c := by dsimp only [c]; linarith
  have hX_pos : 0 < X := zero_lt_one.trans hX
  have hlogX_pos : 0 < Real.log X := Real.log_pos hX
  have hlogX_ne : (Real.log X : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hlogX_pos.ne'
  have hterm_eq : ∀ y : ℝ,
      (-logDeriv riemannZeta (s + (c : ℂ) + (y : ℂ) * I)) * selbergKernel X ((c : ℂ) + (y : ℂ) * I) =
      ∑' n : ℕ, LSeries.term (fun k => (ArithmeticFunction.vonMangoldt k : ℂ)) (s + (c : ℂ) + (y : ℂ) * I) n *
        selbergKernel X ((c : ℂ) + (y : ℂ) * I) := fun y => by
    have hre : 1 < (s + (c : ℂ) + (y : ℂ) * I).re := by
      simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
        Complex.ofReal_im, Complex.I_im, mul_zero, c]; linarith
    have hL := ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hre
    rw [logDeriv_apply, ← neg_div, ← hL, LSeries, ← tsum_mul_right]
  simp_rw [hterm_eq]
  have hK_norm : ∀ y : ℝ, ‖selbergKernel X ((c : ℂ) + (y : ℂ) * I)‖ ≤
      ((X ^ (2 * c) + X ^ c) / Real.log X) * (c ^ 2 + y ^ 2)⁻¹ := fun y => by
    dsimp only [selbergKernel]
    rw [norm_div, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hlogX_pos]
    have hnum : ‖(X : ℂ) ^ (2 * ((c : ℂ) + (y : ℂ) * I)) - (X : ℂ) ^ ((c : ℂ) + (y : ℂ) * I)‖ ≤
        X ^ (2 * c) + X ^ c := by
      refine (norm_sub_le _ _).trans_eq ?_
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hX_pos, Complex.norm_cpow_eq_rpow_re_of_pos hX_pos]
      simp [mul_add]
    have hsq : ‖(c : ℂ) + (y : ℂ) * I‖ ^ 2 = c ^ 2 + y ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp [sq]
    rw [hsq]
    calc _ ≤ (X ^ (2 * c) + X ^ c) / ((c ^ 2 + y ^ 2) * Real.log X) :=
          div_le_div_of_nonneg_right hnum (by positivity)
      _ = ((X ^ (2 * c) + X ^ c) / Real.log X) * (c ^ 2 + y ^ 2)⁻¹ := by
          rw [div_eq_mul_inv, mul_inv, div_eq_mul_inv]; ring
  have hinv_int : Integrable (fun y : ℝ => (c ^ 2 + y ^ 2)⁻¹) volume := by
    have h1 : Integrable (fun y : ℝ => (1 + (y / c) ^ 2)⁻¹) volume :=
      integrable_inv_one_add_sq.comp_div hc_pos.ne'
    refine (h1.const_mul (c ^ 2)⁻¹).congr (Eventually.of_forall fun y => ?_)
    dsimp only; have hpos : 0 < c ^ 2 + y ^ 2 := by positivity
    field_simp [hc_pos.ne', hpos.ne']
  have hΛ_sum : Summable (fun n : ℕ => ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ 2) := by
    have h := (ArithmeticFunction.LSeriesSummable_vonMangoldt (s := (2 : ℂ)) (by norm_num)).norm
    refine h.congr fun n => ?_
    rcases eq_or_ne n 0 with rfl | hn
    · simp [LSeries.term_zero, ArithmeticFunction.map_zero]
    · simp only [LSeries.term_of_ne_zero hn, norm_div, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg, ← Complex.ofReal_natCast,
        Complex.norm_cpow_eq_rpow_re_of_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)),
        Complex.re_ofNat, Real.rpow_two]
  have hfn_int : ∀ n : ℕ, Integrable (fun y : ℝ =>
      LSeries.term (fun k => (ArithmeticFunction.vonMangoldt k : ℂ)) (s + (c : ℂ) + (y : ℂ) * I) n *
        selbergKernel X ((c : ℂ) + (y : ℂ) * I)) volume := by
    intro n
    rcases eq_or_ne n 0 with rfl | hn
    · simp [LSeries.term_zero]
    have hne_c : ∀ y : ℝ, (c : ℂ) + (y : ℂ) * I ≠ 0 := fun y h => by
      have := congrArg Complex.re h; simp at this; linarith
    have hcont : Continuous (fun y : ℝ =>
        LSeries.term (fun k => (ArithmeticFunction.vonMangoldt k : ℂ)) (s + (c : ℂ) + (y : ℂ) * I) n *
          selbergKernel X ((c : ℂ) + (y : ℂ) * I)) := by
      simp_rw [LSeries.term_of_ne_zero hn]
      have hnC : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
      have h1 : Continuous (fun y : ℝ => (ArithmeticFunction.vonMangoldt n : ℂ) /
          (n : ℂ) ^ (s + (c : ℂ) + (y : ℂ) * I)) :=
        continuous_const.div (continuous_const.cpow (by fun_prop) (fun _ => Or.inl (by simp; positivity)))
          (fun y => by rw [Complex.cpow_def_of_ne_zero hnC]; exact Complex.exp_ne_zero _)
      have h2 : Continuous (fun y : ℝ => selbergKernel X ((c : ℂ) + (y : ℂ) * I)) := by
        dsimp only [selbergKernel]
        exact ((continuous_const.cpow (by fun_prop) (fun _ => Or.inl (by simp [hX_pos]))).sub
          (continuous_const.cpow (by fun_prop) (fun _ => Or.inl (by simp [hX_pos])))).div
          ((by fun_prop : Continuous fun y : ℝ => ((c : ℂ) + (y : ℂ) * I) ^ 2 * (Real.log X : ℂ)))
          (fun y => mul_ne_zero (pow_ne_zero 2 (hne_c y)) hlogX_ne)
      exact h1.mul h2
    refine Integrable.mono' (hinv_int.const_mul
        ((ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ 2) * ((X ^ (2 * c) + X ^ c) / Real.log X)))
      hcont.aestronglyMeasurable (Eventually.of_forall fun y => ?_)
    rw [LSeries.term_of_ne_zero hn, norm_mul, norm_div, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg, ← Complex.ofReal_natCast,
      Complex.norm_cpow_eq_rpow_re_of_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn))]
    have hre2 : (s + (c : ℂ) + (y : ℂ) * I).re = 2 := by simp [c]
    rw [hre2, Real.rpow_two, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hK_norm y) (by positivity)
  have hsum_int : Summable (fun n : ℕ => ∫ y : ℝ,
      ‖LSeries.term (fun k => (ArithmeticFunction.vonMangoldt k : ℂ)) (s + (c : ℂ) + (y : ℂ) * I) n *
        selbergKernel X ((c : ℂ) + (y : ℂ) * I)‖) := by
    have hdom_sum : Summable (fun n : ℕ =>
        (ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ 2) *
          (((X ^ (2 * c) + X ^ c) / Real.log X) * ∫ y : ℝ, (c ^ 2 + y ^ 2)⁻¹)) :=
      hΛ_sum.mul_right _
    refine Summable.of_nonneg_of_le (fun n => integral_nonneg fun _ => norm_nonneg _) (fun n => ?_) hdom_sum
    rcases eq_or_ne n 0 with rfl | hn
    · simp only [LSeries.term_zero, zero_mul, norm_zero, integral_zero, ArithmeticFunction.map_zero,
        zero_div, zero_mul, le_rfl]
    have hle : (∫ y : ℝ, ‖LSeries.term (fun k => (ArithmeticFunction.vonMangoldt k : ℂ)) (s + (c : ℂ) + (y : ℂ) * I) n *
          selbergKernel X ((c : ℂ) + (y : ℂ) * I)‖) ≤
        ∫ y : ℝ, ((ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ 2) * ((X ^ (2 * c) + X ^ c) / Real.log X)) *
          (c ^ 2 + y ^ 2)⁻¹ := by
      refine integral_mono (hfn_int n).norm (hinv_int.const_mul _) fun y => ?_
      rw [LSeries.term_of_ne_zero hn, norm_mul, norm_div, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg, ← Complex.ofReal_natCast,
        Complex.norm_cpow_eq_rpow_re_of_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn))]
      have hre2 : (s + (c : ℂ) + (y : ℂ) * I).re = 2 := by simp [c]
      rw [hre2, Real.rpow_two, mul_assoc]
      exact mul_le_mul_of_nonneg_left (hK_norm y) (by positivity)
    rw [integral_const_mul] at hle
    exact hle.trans_eq (by ring)
  rw [integral_tsum (fun n => (hfn_int n).aestronglyMeasurable) (by
    have heq : (∑' n : ℕ, ∫⁻ y : ℝ,
        ‖LSeries.term (fun k => (ArithmeticFunction.vonMangoldt k : ℂ)) (s + (c : ℂ) + (y : ℂ) * I) n *
          selbergKernel X ((c : ℂ) + (y : ℂ) * I)‖ₑ) =
        ENNReal.ofReal (∑' n : ℕ, ∫ y : ℝ,
          ‖LSeries.term (fun k => (ArithmeticFunction.vonMangoldt k : ℂ)) (s + (c : ℂ) + (y : ℂ) * I) n *
            selbergKernel X ((c : ℂ) + (y : ℂ) * I)‖) := by
      rw [ENNReal.ofReal_tsum_of_nonneg (fun _ => integral_nonneg fun _ => norm_nonneg _) hsum_int]
      refine tsum_congr fun n => (ofReal_integral_norm_eq_lintegral_enorm (hfn_int n)).symm
    rw [heq]; exact ENNReal.ofReal_ne_top),
    ← tsum_mul_left]
  have heval_term : ∀ n : ℕ,
      (2 * (Real.pi : ℂ))⁻¹ * (∫ y : ℝ,
        LSeries.term (fun k => (ArithmeticFunction.vonMangoldt k : ℂ)) (s + (c : ℂ) + (y : ℂ) * I) n *
          selbergKernel X ((c : ℂ) + (y : ℂ) * I)) =
      (selbergWeight X n : ℂ) * (n : ℂ) ^ (-s) := by
    intro n
    rcases eq_or_ne n 0 with rfl | hn
    · simp [LSeries.term_zero, selbergWeight, ArithmeticFunction.map_zero]
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    have hnC : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
    have hsplit_int : (∫ y : ℝ,
        LSeries.term (fun k => (ArithmeticFunction.vonMangoldt k : ℂ)) (s + (c : ℂ) + (y : ℂ) * I) n *
          selbergKernel X ((c : ℂ) + (y : ℂ) * I)) =
        ((ArithmeticFunction.vonMangoldt n : ℂ) * (n : ℂ) ^ (-s) / (Real.log X : ℂ)) *
          ((∫ y : ℝ, ((X ^ 2 / (n : ℝ) : ℝ) : ℂ) ^ ((c : ℂ) + (y : ℂ) * I) / ((c : ℂ) + (y : ℂ) * I) ^ 2) -
           (∫ y : ℝ, ((X / (n : ℝ) : ℝ) : ℂ) ^ ((c : ℂ) + (y : ℂ) * I) / ((c : ℂ) + (y : ℂ) * I) ^ 2)) := by
      have hi_u : ∀ u : ℝ, 0 < u → Integrable (fun y : ℝ =>
          (u : ℂ) ^ ((c : ℂ) + (y : ℂ) * I) / ((c : ℂ) + (y : ℂ) * I) ^ 2) volume := fun u hu => by
        have hne : ∀ y : ℝ, (c : ℂ) + (y : ℂ) * I ≠ 0 := fun y h => by
          have := congrArg Complex.re h; simp at this; linarith
        have hc_u : Continuous (fun y : ℝ => (u : ℂ) ^ ((c : ℂ) + (y : ℂ) * I) / ((c : ℂ) + (y : ℂ) * I) ^ 2) :=
          (continuous_const.cpow (by fun_prop) (fun _ => Or.inl (by simp [hu]))).div
            (by fun_prop) fun y => pow_ne_zero 2 (hne y)
        refine Integrable.mono' (hinv_int.const_mul (u ^ c)) hc_u.aestronglyMeasurable
          (Eventually.of_forall fun y => ?_)
        rw [norm_div, norm_pow, Complex.norm_cpow_eq_rpow_re_of_pos hu]
        have hsq : ‖(c : ℂ) + (y : ℂ) * I‖ ^ 2 = c ^ 2 + y ^ 2 := by
          rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp [sq]
        rw [hsq]; simp [div_eq_mul_inv]
      rw [← integral_sub (hi_u (X ^ 2 / n) (by positivity)) (hi_u (X / n) (by positivity)),
        ← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun y => ?_)
      let w : ℂ := (c : ℂ) + (y : ℂ) * I
      have h1 : (n : ℂ) ^ (s + w) = (n : ℂ) ^ s * (n : ℂ) ^ w := Complex.cpow_add s w hnC
      have h2 : ((X ^ 2 / (n : ℝ) : ℝ) : ℂ) ^ w = (X : ℂ) ^ (2 * w) / (n : ℂ) ^ w := by
        rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (by positivity : X ^ 2 / (n : ℝ) ≠ 0)),
          Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hX_pos.ne'),
          Complex.cpow_def_of_ne_zero hnC, ← Complex.exp_sub,
          ← Complex.ofReal_log (by positivity : 0 ≤ X ^ 2 / (n : ℝ)),
          Real.log_div (pow_ne_zero 2 hX_pos.ne') hn_pos.ne', Real.log_pow,
          ← Complex.ofReal_log hX_pos.le, ← Complex.ofReal_natCast, ← Complex.ofReal_log hn_pos.le]
        congr 1; push_cast; ring
      have h3 : ((X / (n : ℝ) : ℝ) : ℂ) ^ w = (X : ℂ) ^ w / (n : ℂ) ^ w := by
        rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (by positivity : X / (n : ℝ) ≠ 0)),
          Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hX_pos.ne'),
          Complex.cpow_def_of_ne_zero hnC, ← Complex.exp_sub,
          ← Complex.ofReal_log (by positivity : 0 ≤ X / (n : ℝ)),
          Real.log_div hX_pos.ne' hn_pos.ne',
          ← Complex.ofReal_log hX_pos.le, ← Complex.ofReal_natCast, ← Complex.ofReal_log hn_pos.le]
        congr 1; push_cast; ring
      have hneg : (n : ℂ) ^ (-s) = ((n : ℂ) ^ s)⁻¹ := Complex.cpow_neg (n : ℂ) s
      simp only [LSeries.term_of_ne_zero hn, selbergKernel]
      rw [add_assoc s (c : ℂ) ((y : ℂ) * I)]
      change (ArithmeticFunction.vonMangoldt n : ℂ) / (n : ℂ) ^ (s + w) *
          (((X : ℂ) ^ (2 * w) - (X : ℂ) ^ w) / (w ^ 2 * (Real.log X : ℂ))) =
        (ArithmeticFunction.vonMangoldt n : ℂ) * (n : ℂ) ^ (-s) / (Real.log X : ℂ) *
          (((X ^ 2 / (n : ℝ) : ℝ) : ℂ) ^ w / w ^ 2 - ((X / (n : ℝ) : ℝ) : ℂ) ^ w / w ^ 2)
      rw [h1, h2, h3, hneg]
      have hnw : (n : ℂ) ^ w ≠ 0 := by rw [Complex.cpow_def_of_ne_zero hnC]; exact Complex.exp_ne_zero _
      have hns : (n : ℂ) ^ s ≠ 0 := by rw [Complex.cpow_def_of_ne_zero hnC]; exact Complex.exp_ne_zero _
      have hw : w ≠ 0 := fun h => by have := congrArg Complex.re h; simp [w] at this; linarith
      field_simp [hnw, hns, hw, hlogX_ne]
    rw [hsplit_int]
    have hp1 := perron_inv_sq hc_pos (by positivity : 0 < X ^ 2 / (n : ℝ))
    have hp2 := perron_inv_sq hc_pos (by positivity : 0 < X / (n : ℝ))
    have hmul : (2 * (Real.pi : ℂ))⁻¹ *
        ((ArithmeticFunction.vonMangoldt n : ℂ) * (n : ℂ) ^ (-s) / (Real.log X : ℂ) *
          ((∫ y : ℝ, ((X ^ 2 / (n : ℝ) : ℝ) : ℂ) ^ ((c : ℂ) + (y : ℂ) * I) / ((c : ℂ) + (y : ℂ) * I) ^ 2) -
           (∫ y : ℝ, ((X / (n : ℝ) : ℝ) : ℂ) ^ ((c : ℂ) + (y : ℂ) * I) / ((c : ℂ) + (y : ℂ) * I) ^ 2))) =
        ((ArithmeticFunction.vonMangoldt n : ℂ) * (n : ℂ) ^ (-s) / (Real.log X : ℂ)) *
          ((2 * (Real.pi : ℂ))⁻¹ * (∫ y : ℝ, ((X ^ 2 / (n : ℝ) : ℝ) : ℂ) ^ ((c : ℂ) + (y : ℂ) * I) / ((c : ℂ) + (y : ℂ) * I) ^ 2) -
           (2 * (Real.pi : ℂ))⁻¹ * (∫ y : ℝ, ((X / (n : ℝ) : ℝ) : ℂ) ^ ((c : ℂ) + (y : ℂ) * I) / ((c : ℂ) + (y : ℂ) * I) ^ 2)) := by ring
    rw [hmul, hp1, hp2]
    dsimp only [selbergWeight]
    push_cast; ring
  simp_rw [heval_term]
  rw [tsum_eq_sum (s := Finset.Icc 1 ⌊X ^ 2⌋₊)]
  intro n hn
  rw [Finset.mem_Icc] at hn
  rcases eq_or_ne n 0 with rfl | hn0
  · simp [selbergWeight, ArithmeticFunction.map_zero]
  have hgt : ⌊X ^ 2⌋₊ < n := by omega
  have hgtR : X ^ 2 < (n : ℝ) := (Nat.lt_floor_add_one (X ^ 2)).trans_le (by exact_mod_cast hgt)
  rw [selbergWeight_eq_zero_of_gt hX hgtR, Complex.ofReal_zero, zero_mul]

/- Section 3B: Selberg's Explicit Bound on the Logarithmic Derivative of Zeta -/

private lemma deriv_riemannZeta_conj {z : ℂ} (hz : z ≠ 1) :
    deriv riemannZeta (starRingEnd ℂ z) = starRingEnd ℂ (deriv riemannZeta z) := by
  have hd : HasDerivAt riemannZeta (deriv riemannZeta z) z :=
    (differentiableAt_riemannZeta hz).hasDerivAt
  have hd_conj : HasDerivAt riemannZeta (starRingEnd ℂ (deriv riemannZeta z)) (starRingEnd ℂ z) := by
    rw [hasDerivAt_iff_tendsto_slope_zero] at hd ⊢
    have hconj_tend : Tendsto (fun t : ℂ => starRingEnd ℂ t) (𝓝[≠] (0 : ℂ)) (𝓝[≠] (0 : ℂ)) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · have hc := (Complex.continuous_conj.continuousAt (x := (0 : ℂ))).tendsto
        rw [map_zero] at hc; exact hc.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with t ht
        exact (map_ne_zero (starRingEnd ℂ)).mpr ht
    have hcomp := (Complex.continuous_conj.tendsto (deriv riemannZeta z)).comp (hd.comp hconj_tend)
    refine hcomp.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t _
    dsimp only [Function.comp_def]
    rw [smul_eq_mul, smul_eq_mul, map_mul, map_inv₀, map_sub, ← riemannZeta_conj,
      ← riemannZeta_conj, map_add, Complex.conj_conj]
  exact hd_conj.deriv

private lemma norm_logDeriv_riemannZeta_conj {z : ℂ} (hz : z ≠ 1) :
    ‖logDeriv riemannZeta (starRingEnd ℂ z)‖ = ‖logDeriv riemannZeta z‖ := by
  rw [logDeriv_apply, logDeriv_apply, deriv_riemannZeta_conj hz, riemannZeta_conj,
    ← map_div₀ (starRingEnd ℂ), Complex.norm_conj]

private lemma selbergKernel_sub_inv_entire {X : ℝ} (hX : 1 < X) :
    ∃ G : ℂ → ℂ, Differentiable ℂ G ∧ ∀ w : ℂ, w ≠ 0 → selbergKernel X w - w⁻¹ = G w := by
  have hX_pos : 0 < X := zero_lt_one.trans hX
  have hlogX_ne : (Real.log X : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.log_pos hX).ne'
  let L : ℂ := (Real.log X : ℂ)
  let G1 : ℂ → ℂ := dslope (dslope (fun z => Complex.exp (2 * L * z)) 0) 0
  let G2 : ℂ → ℂ := dslope (dslope (fun z => Complex.exp (L * z)) 0) 0
  refine ⟨fun w => (G1 w - G2 w) / L, ?_, ?_⟩
  · have hdiff : ∀ a : ℂ, Differentiable ℂ (dslope (dslope (fun z => Complex.exp (a * z)) 0) 0) := fun a => by
      have h0 : Differentiable ℂ (fun z : ℂ => Complex.exp (a * z)) :=
        Complex.differentiable_exp.comp (differentiable_id.const_mul a)
      have h1 : Differentiable ℂ (dslope (fun z : ℂ => Complex.exp (a * z)) 0) :=
        differentiableOn_univ.mp ((Complex.differentiableOn_dslope Filter.univ_mem).mpr h0.differentiableOn)
      exact differentiableOn_univ.mp ((Complex.differentiableOn_dslope Filter.univ_mem).mpr h1.differentiableOn)
    exact ((hdiff (2 * L)).sub (hdiff L)).div_const L
  · intro w hw
    have hd_exp : ∀ a : ℂ, deriv (fun z : ℂ => Complex.exp (a * z)) 0 = a := fun a => by
      have h1 : HasDerivAt (fun z : ℂ => Complex.exp (a * z)) (Complex.exp (a * 0) * a) 0 := by
        have hl : HasDerivAt (fun z : ℂ => a * z) a 0 := by simpa using (hasDerivAt_id 0).const_mul a
        exact (Complex.hasDerivAt_exp _).comp 0 hl
      simpa using h1.deriv
    have hval : ∀ a : ℂ, dslope (dslope (fun z => Complex.exp (a * z)) 0) 0 w =
        (Complex.exp (a * w) - 1 - a * w) / w ^ 2 := fun a => by
      rw [dslope_of_ne _ hw, slope_def_field, dslope_of_ne _ hw, slope_def_field, dslope_same, hd_exp a]
      simp only [mul_zero, Complex.exp_zero, sub_zero]
      field_simp [hw]
    have hcp1 : (X : ℂ) ^ (2 * w) = Complex.exp (2 * L * w) := by
      rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hX_pos.ne'),
        ← Complex.ofReal_log hX_pos.le]
      congr 1; ring
    have hcp2 : (X : ℂ) ^ w = Complex.exp (L * w) := by
      rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hX_pos.ne'),
        ← Complex.ofReal_log hX_pos.le]
    dsimp only [selbergKernel, G1, G2]
    rw [hval (2 * L), hval L, hcp1, hcp2]
    have hL_ne : L ≠ 0 := hlogX_ne
    change (Complex.exp (2 * L * w) - Complex.exp (L * w)) / (w ^ 2 * L) - w⁻¹ =
      ((Complex.exp (2 * L * w) - 1 - 2 * L * w) / w ^ 2 -
       (Complex.exp (L * w) - 1 - L * w) / w ^ 2) / L
    field_simp [hw, hL_ne]; ring

private lemma rh_zero_re_eq_half (hRH : RiemannHypothesis) {ρ : ℂ}
    (hρ : riemannZeta ρ = 0) (hre : -(3 / 2 : ℝ) ≤ ρ.re) : ρ.re = 1 / 2 := by
  refine hRH ρ hρ ?_ ?_
  · rintro ⟨n, rfl⟩
    have h1 : ((-2 * ((n : ℂ) + 1)).re : ℝ) = -2 * ((n : ℝ) + 1) := by
      simp [Complex.mul_re]
    linarith [Nat.cast_nonneg (α := ℝ) n]
  · intro h1; rw [h1] at hρ; exact riemannZeta_one_ne_zero hρ

private lemma zeta_logDeriv_low_left_bound (hRH : RiemannHypothesis) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ y ∈ Set.Icc (-10 : ℝ) 10,
      ‖logDeriv riemannZeta (-(1 / 2 : ℂ) + (y : ℂ) * I)‖ ≤ M := by
  have hcont : ContinuousOn (fun y : ℝ => logDeriv riemannZeta (-(1 / 2 : ℂ) + (y : ℂ) * I))
      (Set.Icc (-10) 10) := by
    intro y _
    let z : ℂ := -(1 / 2 : ℂ) + (y : ℂ) * I
    have hz_re : z.re = -(1 / 2 : ℝ) := by simp [z]
    have hz1 : z ≠ 1 := fun h => by rw [h] at hz_re; simp at hz_re; linarith
    have hz0 : riemannZeta z ≠ 0 := fun h => by
      have := rh_zero_re_eq_half hRH h (by linarith); linarith
    have hd_on : DifferentiableOn ℂ riemannZeta ({(1 : ℂ)}ᶜ) :=
      fun w hw => (differentiableAt_riemannZeta hw).differentiableWithinAt
    have hd_open : IsOpen ({(1 : ℂ)}ᶜ : Set ℂ) := isClosed_singleton.isOpen_compl
    have hd_deriv : ContinuousAt (deriv riemannZeta) z :=
      ((hd_on.deriv hd_open).differentiableAt (hd_open.mem_nhds hz1)).continuousAt
    have hd_val : ContinuousAt riemannZeta z := (differentiableAt_riemannZeta hz1).continuousAt
    have hld : ContinuousAt (logDeriv riemannZeta) z := by
      have heq : logDeriv riemannZeta = fun w => deriv riemannZeta w / riemannZeta w := rfl
      rw [heq]; exact hd_deriv.div hd_val hz0
    have hline : Continuous (fun t : ℝ => -(1 / 2 : ℂ) + (t : ℂ) * I) := by fun_prop
    exact (ContinuousAt.comp (g := logDeriv riemannZeta) (f := fun t : ℝ => -(1 / 2 : ℂ) + (t : ℂ) * I)
      hld hline.continuousAt).continuousWithinAt
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
  exact ⟨max M 0, le_max_right M 0, fun y hy => (hM y hy).trans (le_max_left M 0)⟩

private lemma log_add_two_le_two_sqrt {x : ℝ} (hx : 1 ≤ x) :
    Real.log (x + 2) ≤ 2 * Real.sqrt x := by
  have hx2 : 0 < x + 2 := by linarith
  have hs_pos : 0 < Real.sqrt (x + 2) := Real.sqrt_pos.mpr hx2
  have hlog : Real.log (x + 2) = 2 * Real.log (Real.sqrt (x + 2)) := by
    have h1 : Real.log (Real.sqrt (x + 2) ^ 2) = 2 * Real.log (Real.sqrt (x + 2)) := by
      rw [Real.log_pow]; push_cast; ring
    rw [← h1, Real.sq_sqrt hx2.le]
  rw [hlog]
  have h1 : Real.log (Real.sqrt (x + 2)) ≤ Real.sqrt (x + 2) - 1 := Real.log_le_sub_one_of_pos hs_pos
  have h2 : Real.sqrt (x + 2) - 1 ≤ Real.sqrt x := by
    have hsq : x + 2 ≤ (Real.sqrt x + 1) ^ 2 := by
      have hge1 : 1 ≤ Real.sqrt x := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hx
      nlinarith [Real.sq_sqrt (by linarith : 0 ≤ x)]
    have hle : Real.sqrt (x + 2) ≤ Real.sqrt x + 1 := by
      rw [← Real.sqrt_sq (by positivity : 0 ≤ Real.sqrt x + 1)]
      exact Real.sqrt_le_sqrt hsq
    linarith
  linarith

private lemma integral_log_add_two_div_one_add_sq {H : ℝ} (hH : 0 ≤ H) :
    (∫ y in (-H)..H, Real.log (|y| + 2) / (1 + y ^ 2)) ≤ 12 := by
  have hcont : Continuous (fun y : ℝ => Real.log (|y| + 2) / (1 + y ^ 2)) :=
    ((continuous_abs.add continuous_const).log fun y => by change |y| + 2 ≠ 0; linarith [abs_nonneg y]).div
      (continuous_const.add (continuous_pow 2)) fun y => (by positivity : 1 + y ^ 2 ≠ 0)
  rcases le_or_gt H 1 with hH1 | hH1
  · have hm := intervalIntegral.integral_mono_on (by linarith : -H ≤ H)
      (hcont.intervalIntegrable (-H) H) (continuous_const.intervalIntegrable (μ := volume) (-H) H)
      (fun y hy => by
        have habs : |y| ≤ 1 := abs_le.mpr ⟨by linarith [hy.1], by linarith [hy.2]⟩
        have hlog : Real.log (|y| + 2) ≤ 2 := by
          have h1 : Real.log (|y| + 2) ≤ (|y| + 2) - 1 := Real.log_le_sub_one_of_pos (by linarith [abs_nonneg y])
          linarith
        have hden : 1 ≤ 1 + y ^ 2 := by nlinarith
        exact (div_le_div₀ (by positivity) hlog zero_lt_one hden).trans_eq (div_one 2))
    rw [intervalIntegral.integral_const, smul_eq_mul] at hm
    linarith
  · have hsplit1 := (intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable (μ := volume) (-H) (-1)) (hcont.intervalIntegrable (μ := volume) (-1) H)).symm
    have hsplit2 := (intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable (μ := volume) (-1) 1) (hcont.intervalIntegrable (μ := volume) 1 H)).symm
    rw [hsplit1, hsplit2]
    have hmid : (∫ y in (-1 : ℝ)..1, Real.log (|y| + 2) / (1 + y ^ 2)) ≤ 4 := by
      have hm := intervalIntegral.integral_mono_on (by norm_num : (-1 : ℝ) ≤ 1)
        (hcont.intervalIntegrable (-1) 1) (continuous_const.intervalIntegrable (μ := volume) (-1) 1)
        (fun y hy => by
          have habs : |y| ≤ 1 := abs_le.mpr ⟨hy.1, hy.2⟩
          have hlog : Real.log (|y| + 2) ≤ 2 := by
            have h1 : Real.log (|y| + 2) ≤ (|y| + 2) - 1 := Real.log_le_sub_one_of_pos (by linarith [abs_nonneg y])
            linarith
          have hden : 1 ≤ 1 + y ^ 2 := by nlinarith
          exact (div_le_div₀ (by positivity) hlog zero_lt_one hden).trans_eq (div_one 2))
      rw [intervalIntegral.integral_const, smul_eq_mul] at hm
      linarith
    have htail_pos : (∫ y in (1 : ℝ)..H, Real.log (|y| + 2) / (1 + y ^ 2)) ≤ 4 := by
      have hg_cont : ContinuousOn (fun y : ℝ => 2 / (y * Real.sqrt y)) (uIcc 1 H) := by
        intro y hy
        rw [uIcc_of_le hH1.le] at hy
        have hy_pos : 0 < y := by linarith [hy.1]
        have hs_pos : 0 < Real.sqrt y := Real.sqrt_pos.mpr hy_pos
        exact (continuousAt_const.div (continuousAt_id.mul (Real.continuous_sqrt.continuousAt))
          (mul_ne_zero hy_pos.ne' hs_pos.ne')).continuousWithinAt
      have hder : ∀ y ∈ uIcc 1 H,
          HasDerivAt (fun t : ℝ => -4 / Real.sqrt t) (2 / (y * Real.sqrt y)) y := fun y hy => by
        rw [uIcc_of_le hH1.le] at hy
        have hy_pos : 0 < y := by linarith [hy.1]
        have hs_pos : 0 < Real.sqrt y := Real.sqrt_pos.mpr hy_pos
        have h1 := ((Real.hasDerivAt_sqrt hy_pos.ne').inv hs_pos.ne').const_mul (-4 : ℝ)
        have h2 : (fun t : ℝ => -4 / Real.sqrt t) = (fun t : ℝ => (-4 : ℝ) * (fun x => Real.sqrt x)⁻¹ t) := by
          ext t; simp [div_eq_mul_inv]
        rw [h2]
        refine h1.congr_deriv ?_
        have hsqy : Real.sqrt y ^ 2 = y := Real.sq_sqrt hy_pos.le
        field_simp [hy_pos.ne', hs_pos.ne']; rw [hsqy]; ring
      have hm := intervalIntegral.integral_mono_on hH1.le (hcont.intervalIntegrable (μ := volume) 1 H)
        (hg_cont.intervalIntegrable (μ := volume)) (fun y hy => by
          have hy1 : 1 ≤ y := hy.1
          have hy_pos : 0 < y := by linarith
          rw [abs_of_pos hy_pos]
          have hlog := log_add_two_le_two_sqrt hy1
          have hden : y ^ 2 ≤ 1 + y ^ 2 := by linarith
          calc Real.log (y + 2) / (1 + y ^ 2)
              ≤ (2 * Real.sqrt y) / y ^ 2 := div_le_div₀ (by positivity) hlog (by positivity) hden
            _ = 2 / (y * Real.sqrt y) := by
              have hsqy : Real.sqrt y ^ 2 = y := Real.sq_sqrt hy_pos.le
              have hs_pos : 0 < Real.sqrt y := Real.sqrt_pos.mpr hy_pos
              field_simp [hy_pos.ne', hs_pos.ne']; nlinarith [hsqy])
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hder hg_cont.intervalIntegrable] at hm
      have hsH : 0 ≤ 4 / Real.sqrt H := by positivity
      rw [Real.sqrt_one, div_one, neg_div] at hm
      linarith
    have htail_neg : (∫ y in (-H)..(-1 : ℝ), Real.log (|y| + 2) / (1 + y ^ 2)) ≤ 4 := by
      have hcomp := intervalIntegral.integral_comp_neg (a := -H) (b := (-1 : ℝ))
        (f := fun y : ℝ => Real.log (|y| + 2) / (1 + y ^ 2))
      simp only [neg_neg, abs_neg, neg_sq] at hcomp
      rw [hcomp]; exact htail_pos
    linarith

private lemma sum_inv_sq_le (K : ℕ) :
    (∑ k ∈ Finset.Icc 2 K, ((k : ℝ) ^ 2)⁻¹) ≤ 1 := by
  have hle : (∑ k ∈ Finset.Icc 2 K, ((k : ℝ) ^ 2)⁻¹) ≤
      ∑ k ∈ Finset.Icc 2 K, (((k - 1 : ℕ) : ℝ)⁻¹ - (k : ℝ)⁻¹) := by
    refine Finset.sum_le_sum fun k hk => ?_
    rw [Finset.mem_Icc] at hk
    have hk2 : 2 ≤ k := hk.1
    have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
    have hkm1_pos : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : 0 < k - 1)
    have hcast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
    rw [hcast]
    have hdiff : ((k : ℝ) - 1)⁻¹ - (k : ℝ)⁻¹ = (((k : ℝ) - 1) * (k : ℝ))⁻¹ := by
      have hkm : (k : ℝ) - 1 ≠ 0 := by linarith [hcast]
      field_simp [hk_pos.ne', hkm]; ring
    rw [hdiff]
    have hprod : ((k : ℝ) - 1) * (k : ℝ) ≤ (k : ℝ) ^ 2 := by nlinarith
    have hprod_pos : 0 < ((k : ℝ) - 1) * (k : ℝ) := by rw [← hcast]; positivity
    exact inv_anti₀ hprod_pos hprod
  refine hle.trans ?_
  induction K with
  | zero => simp
  | succ m ih =>
    rcases lt_or_ge m 1 with hm | hm
    · interval_cases m; simp
    · rcases eq_or_lt_of_le hm with rfl | hm2
      · simp [Finset.Icc_self]
      · have hsplit : Finset.Icc 2 (m + 1) = insert (m + 1) (Finset.Icc 2 m) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        have hnotmem : m + 1 ∉ Finset.Icc 2 m := by simp
        -- Instead of induction on the upper bound alone, prove exact telescoping formula!
        have htel : ∀ N : ℕ, 1 ≤ N →
            (∑ k ∈ Finset.Icc 2 N, (((k - 1 : ℕ) : ℝ)⁻¹ - (k : ℝ)⁻¹)) = 1 - (N : ℝ)⁻¹ := by
          intro N hN
          induction N with
          | zero => omega
          | succ n ihn =>
            rcases eq_or_lt_of_le hN with h0 | h0
            · have hn0 : n = 0 := by omega
              subst hn0; simp
            · have hn1 : 1 ≤ n := by omega
              have hs : Finset.Icc 2 (n + 1) = insert (n + 1) (Finset.Icc 2 n) := by
                ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
              rw [hs, Finset.sum_insert (by simp), ihn hn1]
              simp only [Nat.add_sub_cancel]; ring
        rw [htel (m + 1) (by omega)]
        have hpos : (0 : ℝ) ≤ ((m + 1 : ℕ) : ℝ)⁻¹ := by positivity
        linarith

private lemma sum_log_add_two_div_sq_le (K : ℕ) :
    (∑ k ∈ Finset.Icc 2 K, Real.log ((k : ℝ) + 2) / (k : ℝ) ^ 2) ≤ 4 := by
  have hle : (∑ k ∈ Finset.Icc 2 K, Real.log ((k : ℝ) + 2) / (k : ℝ) ^ 2) ≤
      ∑ k ∈ Finset.Icc 2 K, (4 / Real.sqrt ((k - 1 : ℕ) : ℝ) - 4 / Real.sqrt (k : ℝ)) := by
    refine Finset.sum_le_sum fun k hk => ?_
    rw [Finset.mem_Icc] at hk
    have hk2 : 2 ≤ k := hk.1
    have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 1 ≤ k)
    have hkm1_pos : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < k - 1)
    have hcast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
    have hsk : 0 < Real.sqrt (k : ℝ) := Real.sqrt_pos.mpr hk_pos
    have hskm : 0 < Real.sqrt ((k - 1 : ℕ) : ℝ) := Real.sqrt_pos.mpr hkm1_pos
    have hlog := log_add_two_le_two_sqrt hk1
    have h1 : Real.log ((k : ℝ) + 2) / (k : ℝ) ^ 2 ≤ 2 / ((k : ℝ) * Real.sqrt (k : ℝ)) := by
      calc Real.log ((k : ℝ) + 2) / (k : ℝ) ^ 2
          ≤ (2 * Real.sqrt (k : ℝ)) / (k : ℝ) ^ 2 := div_le_div_of_nonneg_right hlog (by positivity)
        _ = 2 / ((k : ℝ) * Real.sqrt (k : ℝ)) := by
          have hsq := Real.sq_sqrt hk_pos.le
          field_simp [hk_pos.ne', hsk.ne']; nlinarith [hsq]
    have h2 : 2 / ((k : ℝ) * Real.sqrt (k : ℝ)) ≤ 4 / Real.sqrt ((k - 1 : ℕ) : ℝ) - 4 / Real.sqrt (k : ℝ) := by
      have hdiff : Real.sqrt (k : ℝ) - Real.sqrt ((k - 1 : ℕ) : ℝ) =
          1 / (Real.sqrt (k : ℝ) + Real.sqrt ((k - 1 : ℕ) : ℝ)) := by
        have hsum_pos : 0 < Real.sqrt (k : ℝ) + Real.sqrt ((k - 1 : ℕ) : ℝ) := by positivity
        rw [eq_div_iff hsum_pos.ne']
        have hsq1 := Real.sq_sqrt hk_pos.le
        have hsq2 := Real.sq_sqrt hkm1_pos.le
        nlinarith [hcast]
      have hden_le : Real.sqrt (k : ℝ) + Real.sqrt ((k - 1 : ℕ) : ℝ) ≤ 2 * Real.sqrt (k : ℝ) := by
        have : Real.sqrt ((k - 1 : ℕ) : ℝ) ≤ Real.sqrt (k : ℝ) := Real.sqrt_le_sqrt (by linarith [hcast])
        linarith
      have hdiff_ge : 1 / (2 * Real.sqrt (k : ℝ)) ≤ Real.sqrt (k : ℝ) - Real.sqrt ((k - 1 : ℕ) : ℝ) := by
        rw [hdiff]; exact one_div_le_one_div_of_le (by positivity) hden_le
      have hprod_le : Real.sqrt ((k - 1 : ℕ) : ℝ) * Real.sqrt (k : ℝ) ≤ (k : ℝ) := by
        have : Real.sqrt ((k - 1 : ℕ) : ℝ) ≤ Real.sqrt (k : ℝ) := Real.sqrt_le_sqrt (by linarith [hcast])
        nlinarith [Real.sq_sqrt hk_pos.le]
      have hlhs : 4 / Real.sqrt ((k - 1 : ℕ) : ℝ) - 4 / Real.sqrt (k : ℝ) =
          4 * (Real.sqrt (k : ℝ) - Real.sqrt ((k - 1 : ℕ) : ℝ)) /
            (Real.sqrt ((k - 1 : ℕ) : ℝ) * Real.sqrt (k : ℝ)) := by
        field_simp [hsk.ne', hskm.ne']
      rw [hlhs]
      have h0 : (0 : ℝ) < 1 / (2 * Real.sqrt (k : ℝ)) := by positivity
      calc 2 / ((k : ℝ) * Real.sqrt (k : ℝ))
          = (4 * (1 / (2 * Real.sqrt (k : ℝ)))) / (k : ℝ) := by field_simp [hk_pos.ne', hsk.ne']; ring
        _ ≤ (4 * (Real.sqrt (k : ℝ) - Real.sqrt ((k - 1 : ℕ) : ℝ))) /
            (Real.sqrt ((k - 1 : ℕ) : ℝ) * Real.sqrt (k : ℝ)) :=
          div_le_div₀ (by linarith) (by linarith) (by positivity) hprod_le
    exact h1.trans h2
  refine hle.trans ?_
  rcases eq_or_ne K 0 with rfl | hK
  · simp
  have htel : ∀ N : ℕ, 1 ≤ N →
      (∑ k ∈ Finset.Icc 2 N, (4 / Real.sqrt ((k - 1 : ℕ) : ℝ) - 4 / Real.sqrt (k : ℝ))) =
      4 - 4 / Real.sqrt (N : ℝ) := by
    intro N hN
    induction N with
    | zero => omega
    | succ n ihn =>
      rcases eq_or_lt_of_le hN with h0 | h0
      · have hn0 : n = 0 := by omega
        subst hn0; simp
      · have hn1 : 1 ≤ n := by omega
        have hs : Finset.Icc 2 (n + 1) = insert (n + 1) (Finset.Icc 2 n) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hs, Finset.sum_insert (by simp), ihn hn1]
        simp only [Nat.add_sub_cancel]; ring
  rw [htel K (Nat.pos_of_ne_zero hK)]
  have hpos : 0 ≤ 4 / Real.sqrt (K : ℝ) := div_nonneg (by norm_num) (Real.sqrt_nonneg _)
  linarith

private noncomputable def localPoissonSum (t η : ℝ) : ℝ :=
  ∑ ρ ∈ (isCompact_closedBall ((2 : ℂ) + (t : ℂ) * I) 3).inter_riemannZetaZeros_finite.toFinset,
    (analyticOrderNatAt riemannZeta ρ : ℝ) * (η / (η ^ 2 + (t - ρ.im) ^ 2))

private lemma localPoissonSum_nonneg {t η : ℝ} (hη : 0 < η) :
    0 ≤ localPoissonSum t η :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (Nat.cast_nonneg _) (div_nonneg hη.le (by positivity))

private lemma localPoissonSum_le (hRH : RiemannHypothesis) {t η : ℝ}
    (ht : 10 ≤ t) (hη0 : 0 < η) (hη1 : η ≤ 1 / 2) :
    localPoissonSum t η ≤
      ‖logDeriv riemannZeta (((1 / 2 + η : ℝ) : ℂ) + (t : ℂ) * I)‖ + 12000 * Real.log (t + 2) := by
  let z : ℂ := ((1 / 2 + η : ℝ) : ℂ) + (t : ℂ) * I
  have hz_mem : z ∈ closedBall ((2 : ℂ) + (t : ℂ) * I) (11 / 4) := by
    rw [Metric.mem_closedBall, Complex.dist_eq]
    have hsub : z - ((2 : ℂ) + (t : ℂ) * I) = ((-(3 / 2) + η : ℝ) : ℂ) := by
      dsimp only [z]; push_cast; ring
    rw [hsub, Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos (by linarith)]
    linarith
  have hz_ne : riemannZeta z ≠ 0 := fun h => by
    have hre : z.re = 1 / 2 + η := by simp [z]
    have := rh_zero_re_eq_half hRH h (by linarith)
    linarith
  have hloc := zeta_logDeriv_local (u := t) (by rw [abs_of_pos (by linarith)]; exact ht) hz_mem hz_ne
  rw [abs_of_pos (by linarith)] at hloc
  let S := (isCompact_closedBall ((2 : ℂ) + (t : ℂ) * I) 3).inter_riemannZetaZeros_finite.toFinset
  have hre_sum : (∑ ρ ∈ S, (analyticOrderNatAt riemannZeta ρ : ℂ) / (z - ρ)).re = localPoissonSum t η := by
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun ρ hρ => ?_
    have hρ_mem : ρ ∈ closedBall ((2 : ℂ) + (t : ℂ) * I) 3 ∧ riemannZeta ρ = 0 := by
      have h := (Set.Finite.mem_toFinset (isCompact_closedBall ((2 : ℂ) + (t : ℂ) * I) 3).inter_riemannZetaZeros_finite).mp hρ
      exact ⟨h.1, h.2⟩
    have hρ_re_lb : -(3 / 2 : ℝ) ≤ ρ.re := by
      have hd := Metric.mem_closedBall.mp hρ_mem.1
      rw [Complex.dist_eq] at hd
      have hre1 : |ρ.re - 2| ≤ 3 := by
        have := Complex.abs_re_le_norm (ρ - ((2 : ℂ) + (t : ℂ) * I))
        simp only [Complex.sub_re, Complex.add_re, Complex.re_ofNat, Complex.mul_re,
          Complex.ofReal_re, Complex.I_re, Complex.ofReal_im, Complex.I_im, mul_zero, mul_one,
          sub_zero, add_zero] at this
        linarith
      linarith [(abs_le.mp hre1).1]
    have hρ_re : ρ.re = 1 / 2 := rh_zero_re_eq_half hRH hρ_mem.2 hρ_re_lb
    have hzρ_re : (z - ρ).re = η := by simp [z, hρ_re]
    have hzρ_im : (z - ρ).im = t - ρ.im := by simp [z]
    rw [div_eq_mul_inv, Complex.mul_re, Complex.natCast_re, Complex.natCast_im, zero_mul, sub_zero,
      Complex.inv_re, Complex.normSq_apply, hzρ_re, hzρ_im]
    ring
  have h1 : localPoissonSum t η ≤ ‖∑ ρ ∈ S, (analyticOrderNatAt riemannZeta ρ : ℂ) / (z - ρ)‖ := by
    rw [← hre_sum]; exact Complex.re_le_norm _
  have h2 : ‖∑ ρ ∈ S, (analyticOrderNatAt riemannZeta ρ : ℂ) / (z - ρ)‖ ≤
      ‖logDeriv riemannZeta z‖ + ‖logDeriv riemannZeta z - ∑ ρ ∈ S, (analyticOrderNatAt riemannZeta ρ : ℂ) / (z - ρ)‖ := by
    have h := norm_sub_le (logDeriv riemannZeta z)
      (logDeriv riemannZeta z - ∑ ρ ∈ S, (analyticOrderNatAt riemannZeta ρ : ℂ) / (z - ρ))
    simpa only [sub_sub_cancel] using h
  linarith

private lemma zero_tail_sum_bound (hRH : RiemannHypothesis) :
    ∃ N₀ : ℝ, 0 ≤ N₀ ∧ ∀ t η H : ℝ, 10 ≤ t → 0 < η → t + 11 ≤ H →
      let R := (Set.Icc (-(1 / 2 : ℝ)) 2) ×ℂ (Set.Icc (-H) H)
      have hR : IsCompact R := isCompact_Icc.reProdIm isCompact_Icc
      let S_R := hR.inter_riemannZetaZeros_finite.toFinset
      let Z_loc := (isCompact_closedBall ((2 : ℂ) + (t : ℂ) * I) 3).inter_riemannZetaZeros_finite.toFinset
      (∑ ρ ∈ S_R \ Z_loc, (analyticOrderNatAt riemannZeta ρ : ℝ) * (η ^ 2 + (t - ρ.im) ^ 2)⁻¹) ≤
        N₀ + 120 * Real.log (t + 2) := by
  let Z_low := (isCompact_closedBall (2 : ℂ) 13).inter_riemannZetaZeros_finite.toFinset
  refine ⟨(∑ ρ ∈ Z_low, (analyticOrderNatAt riemannZeta ρ : ℝ)) + 480, by positivity, ?_⟩
  intro t η H ht hη hH
  dsimp only
  let R := (Set.Icc (-(1 / 2 : ℝ)) 2) ×ℂ (Set.Icc (-H) H)
  have hR : IsCompact R := isCompact_Icc.reProdIm isCompact_Icc
  let S_R := hR.inter_riemannZetaZeros_finite.toFinset
  let Z_loc := (isCompact_closedBall ((2 : ℂ) + (t : ℂ) * I) 3).inter_riemannZetaZeros_finite.toFinset
  have hρ_gap : ∀ ρ ∈ S_R \ Z_loc, ρ.re = 1 / 2 ∧ 2 < |ρ.im - t| := fun ρ hρ => by
    rw [Finset.mem_sdiff] at hρ
    have hmem : ρ ∈ R ∧ riemannZeta ρ = 0 := by
      have h := (Set.Finite.mem_toFinset hR.inter_riemannZetaZeros_finite).mp hρ.1
      exact ⟨h.1, h.2⟩
    have hre : ρ.re = 1 / 2 := rh_zero_re_eq_half hRH hmem.2 (by linarith [hmem.1.1.1])
    have hnot : ρ ∉ closedBall ((2 : ℂ) + (t : ℂ) * I) 3 := fun hc =>
      hρ.2 ((Set.Finite.mem_toFinset (isCompact_closedBall ((2 : ℂ) + (t : ℂ) * I) 3).inter_riemannZetaZeros_finite).mpr
        ⟨hc, hmem.2⟩)
    rw [Metric.mem_closedBall, not_le, Complex.dist_eq] at hnot
    have hsq : 9 < ‖ρ - ((2 : ℂ) + (t : ℂ) * I)‖ ^ 2 := by nlinarith
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply] at hsq
    simp only [Complex.sub_re, Complex.add_re, Complex.re_ofNat, Complex.mul_re, Complex.ofReal_re,
      Complex.I_re, Complex.ofReal_im, Complex.I_im, mul_zero, sub_zero, add_zero, Complex.sub_im,
      Complex.add_im, Complex.im_ofNat, Complex.mul_im, mul_one, zero_add, hre] at hsq
    have him2 : 4 < (ρ.im - t) ^ 2 := by nlinarith
    have habs : 2 < |ρ.im - t| := by
      rw [← sq_abs] at him2; nlinarith [abs_nonneg (ρ.im - t)]
    exact ⟨hre, habs⟩
  -- Partition `S_R \ Z_loc` into `Z_low`, above slabs `k ≥ 2`, and below slabs `k ≥ 2`.
  let K : ℕ := ⌈H + t⌉₊ + 2
  let S_low := (S_R \ Z_loc).filter (fun ρ => |ρ.im| ≤ 11)
  let S_hi := (S_R \ Z_loc).filter (fun ρ => ¬(|ρ.im| ≤ 11))
  have hpart : (∑ ρ ∈ S_R \ Z_loc, (analyticOrderNatAt riemannZeta ρ : ℝ) * (η ^ 2 + (t - ρ.im) ^ 2)⁻¹) =
      (∑ ρ ∈ S_low, (analyticOrderNatAt riemannZeta ρ : ℝ) * (η ^ 2 + (t - ρ.im) ^ 2)⁻¹) +
      (∑ ρ ∈ S_hi, (analyticOrderNatAt riemannZeta ρ : ℝ) * (η ^ 2 + (t - ρ.im) ^ 2)⁻¹) :=
    (Finset.sum_filter_add_sum_filter_not (S_R \ Z_loc) (fun ρ => |ρ.im| ≤ 11) _).symm
  rw [hpart]
  -- Bound `S_low`: every element lies in `Z_low` and has `(η^2 + (t - ρ.im)^2)⁻¹ ≤ 1`.
  have hlow_le : (∑ ρ ∈ S_low, (analyticOrderNatAt riemannZeta ρ : ℝ) * (η ^ 2 + (t - ρ.im) ^ 2)⁻¹) ≤
      ∑ ρ ∈ Z_low, (analyticOrderNatAt riemannZeta ρ : ℝ) := by
    have hsub : S_low ⊆ Z_low := fun ρ hρ => by
      rw [Finset.mem_filter] at hρ
      have h1 := hρ_gap ρ hρ.1
      have hmem : ρ ∈ R ∧ ρ ∈ riemannZetaZeros :=
        (Set.Finite.mem_toFinset hR.inter_riemannZetaZeros_finite).mp (Finset.mem_sdiff.mp hρ.1).1
      have hdist : dist ρ (2 : ℂ) ≤ 13 := by
        rw [Complex.dist_eq]
        have hsq : ‖ρ - (2 : ℂ)‖ ^ 2 ≤ 13 ^ 2 := by
          rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
          simp only [Complex.sub_re, Complex.re_ofNat, Complex.sub_im, Complex.im_ofNat, sub_zero, h1.1]
          have h2 : ρ.im ^ 2 ≤ 121 := by
            have := hρ.2; rw [← sq_abs]; nlinarith [abs_nonneg ρ.im]
          nlinarith
        nlinarith [norm_nonneg (ρ - (2 : ℂ))]
      exact (Set.Finite.mem_toFinset (isCompact_closedBall (2 : ℂ) 13).inter_riemannZetaZeros_finite).mpr
        ⟨Metric.mem_closedBall.mpr hdist, hmem.2⟩
    refine (Finset.sum_le_sum fun ρ hρ => ?_).trans
      (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => Nat.cast_nonneg _)
    have hgap := (hρ_gap ρ (Finset.mem_filter.mp hρ).1).2
    have hden : 1 ≤ η ^ 2 + (t - ρ.im) ^ 2 := by
      have : 4 < (t - ρ.im) ^ 2 := by rw [← sq_abs, abs_sub_comm]; nlinarith [abs_nonneg (ρ.im - t)]
      nlinarith
    have hinv : (η ^ 2 + (t - ρ.im) ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hden
    exact (mul_le_mul_of_nonneg_left hinv (Nat.cast_nonneg _)).trans_eq (mul_one _)
  -- Split `S_hi` into `S_above` (`t < ρ.im`) and `S_below` (`ρ.im ≤ t`).
  let S_above := S_hi.filter (fun ρ => t < ρ.im)
  let S_below := S_hi.filter (fun ρ => ¬(t < ρ.im))
  have hhi_eq : (∑ ρ ∈ S_hi, (analyticOrderNatAt riemannZeta ρ : ℝ) * (η ^ 2 + (t - ρ.im) ^ 2)⁻¹) =
      (∑ ρ ∈ S_above, (analyticOrderNatAt riemannZeta ρ : ℝ) * (η ^ 2 + (t - ρ.im) ^ 2)⁻¹) +
      (∑ ρ ∈ S_below, (analyticOrderNatAt riemannZeta ρ : ℝ) * (η ^ 2 + (t - ρ.im) ^ 2)⁻¹) :=
    (Finset.sum_filter_add_sum_filter_not S_hi (fun ρ => t < ρ.im) _).symm
  -- Helper: slab sum bound for `S_slab` indexed by `k ∈ Icc 2 K`.
  have hslab_bound : ∀ (S_sub : Finset ℂ) (sgn : ℝ), (sgn = 1 ∨ sgn = -1) →
      (∀ ρ ∈ S_sub, ρ ∈ S_hi ∧ 2 < sgn * (ρ.im - t)) →
      (∑ ρ ∈ S_sub, (analyticOrderNatAt riemannZeta ρ : ℝ) * (η ^ 2 + (t - ρ.im) ^ 2)⁻¹) ≤
        60 * Real.log (t + 2) + 240 := by
    intro S_sub sgn hsgn hsub
    have hmaps : ∀ ρ ∈ S_sub, ⌊sgn * (ρ.im - t)⌋₊ ∈ Finset.Icc 2 K := fun ρ hρ => by
      have h1 := hsub ρ hρ
      have hmem : ρ ∈ R ∧ ρ ∈ riemannZetaZeros :=
        (Set.Finite.mem_toFinset hR.inter_riemannZetaZeros_finite).mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp h1.1).1).1
      rw [Finset.mem_Icc]
      refine ⟨Nat.le_floor (by norm_num; linarith [h1.2]), ?_⟩
      have hbd : sgn * (ρ.im - t) ≤ H + t := by
        rcases hsgn with rfl | rfl
        · linarith [hmem.1.2.2]
        · linarith [hmem.1.2.1]
      have hfl : ⌊sgn * (ρ.im - t)⌋₊ ≤ ⌈H + t⌉₊ :=
        Nat.floor_le_of_le (hbd.trans (Nat.le_ceil _))
      dsimp only [K]; omega
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    have hterm : ∀ k ∈ Finset.Icc 2 K,
        (∑ ρ ∈ S_sub.filter (fun ρ => ⌊sgn * (ρ.im - t)⌋₊ = k),
          (analyticOrderNatAt riemannZeta ρ : ℝ) * (η ^ 2 + (t - ρ.im) ^ 2)⁻¹) ≤
        60 * (Real.log (t + 2) + Real.log ((k : ℝ) + 2)) / (k : ℝ) ^ 2 := by
      intro k hk
      rw [Finset.mem_Icc] at hk
      have hk2 : 2 ≤ k := hk.1
      have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
      let u : ℝ := t + sgn * (k : ℝ)
      let Z_u := (isCompact_closedBall ((2 : ℂ) + (u : ℂ) * I) 3).inter_riemannZetaZeros_finite.toFinset
      have hfib_sub : S_sub.filter (fun ρ => ⌊sgn * (ρ.im - t)⌋₊ = k) ⊆ Z_u := fun ρ hρ => by
        rw [Finset.mem_filter] at hρ
        have h1 := hsub ρ hρ.1
        have hgap := hρ_gap ρ (Finset.mem_filter.mp h1.1).1
        have hmem : ρ ∈ R ∧ ρ ∈ riemannZetaZeros :=
          (Set.Finite.mem_toFinset hR.inter_riemannZetaZeros_finite).mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp h1.1).1).1
        have hfl_ge : (k : ℝ) ≤ sgn * (ρ.im - t) := by
          rw [← hρ.2]; exact Nat.floor_le (by linarith [h1.2])
        have hfl_lt : sgn * (ρ.im - t) < (k : ℝ) + 1 := by
          rw [← hρ.2]; exact Nat.lt_floor_add_one _
        have hdiff_im : |ρ.im - u| ≤ 1 := by
          dsimp only [u]
          rcases hsgn with rfl | rfl
          · rw [abs_le]; constructor <;> linarith
          · rw [abs_le]; constructor <;> linarith
        have hdist : dist ρ ((2 : ℂ) + (u : ℂ) * I) ≤ 3 := by
          rw [Complex.dist_eq]
          have hsq : ‖ρ - ((2 : ℂ) + (u : ℂ) * I)‖ ^ 2 ≤ 3 ^ 2 := by
            rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
            simp only [Complex.sub_re, Complex.add_re, Complex.re_ofNat, Complex.mul_re,
              Complex.ofReal_re, Complex.I_re, Complex.ofReal_im, Complex.I_im, mul_zero, sub_zero,
              add_zero, Complex.sub_im, Complex.add_im, Complex.im_ofNat, Complex.mul_im, mul_one,
              zero_add, hgap.1]
            have h2 : (ρ.im - u) ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith [abs_nonneg (ρ.im - u)]
            nlinarith
          nlinarith [norm_nonneg (ρ - ((2 : ℂ) + (u : ℂ) * I))]
        exact (Set.Finite.mem_toFinset (isCompact_closedBall ((2 : ℂ) + (u : ℂ) * I) 3).inter_riemannZetaZeros_finite).mpr
          ⟨Metric.mem_closedBall.mpr hdist, hmem.2⟩
      have hterm1 : (∑ ρ ∈ S_sub.filter (fun ρ => ⌊sgn * (ρ.im - t)⌋₊ = k),
            (analyticOrderNatAt riemannZeta ρ : ℝ) * (η ^ 2 + (t - ρ.im) ^ 2)⁻¹) ≤
          (∑ ρ ∈ S_sub.filter (fun ρ => ⌊sgn * (ρ.im - t)⌋₊ = k),
            (analyticOrderNatAt riemannZeta ρ : ℝ)) / (k : ℝ) ^ 2 := by
        rw [Finset.sum_div]
        refine Finset.sum_le_sum fun ρ hρ => ?_
        rw [Finset.mem_filter] at hρ
        have hfl_ge : (k : ℝ) ≤ sgn * (ρ.im - t) := by
          rw [← hρ.2]; exact Nat.floor_le (by linarith [(hsub ρ hρ.1).2])
        have hden : (k : ℝ) ^ 2 ≤ η ^ 2 + (t - ρ.im) ^ 2 := by
          have hsq : (k : ℝ) ^ 2 ≤ (sgn * (ρ.im - t)) ^ 2 := by nlinarith
          have hsgn2 : (sgn * (ρ.im - t)) ^ 2 = (t - ρ.im) ^ 2 := by rcases hsgn with rfl | rfl <;> ring
          nlinarith
        rw [div_eq_mul_inv]
        exact mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) hden) (Nat.cast_nonneg _)
      rcases (S_sub.filter (fun ρ => ⌊sgn * (ρ.im - t)⌋₊ = k)).eq_empty_or_nonempty with hemp | ⟨ρ₀, hρ₀⟩
      · rw [hemp, Finset.sum_empty]
        have hlog1 : 0 ≤ Real.log (t + 2) := Real.log_nonneg (by linarith)
        have hlog2 : 0 ≤ Real.log ((k : ℝ) + 2) := Real.log_nonneg (by linarith)
        positivity
      · have hu10 : 10 ≤ |u| := by
          rw [Finset.mem_filter] at hρ₀
          have h1 := hsub ρ₀ hρ₀.1
          have hgt11 : 11 < |ρ₀.im| := not_le.mp (Finset.mem_filter.mp h1.1).2
          have hfl_ge : (k : ℝ) ≤ sgn * (ρ₀.im - t) := by
            rw [← hρ₀.2]; exact Nat.floor_le (by linarith [h1.2])
          have hfl_lt : sgn * (ρ₀.im - t) < (k : ℝ) + 1 := by
            rw [← hρ₀.2]; exact Nat.lt_floor_add_one _
          have hdiff : |ρ₀.im - u| ≤ 1 := by
            dsimp only [u]; rcases hsgn with rfl | rfl <;> rw [abs_le] <;> constructor <;> linarith
          have htri : |ρ₀.im| - |u| ≤ |ρ₀.im - u| := abs_sub_abs_le_abs_sub ρ₀.im u
          linarith
        have hzc := zeta_zero_count_disk_le hu10
        rw [zeroCountOn_riemannZeta_eq_sum (isCompact_closedBall ((2 : ℂ) + (u : ℂ) * I) 3).inter_riemannZetaZeros_finite] at hzc
        have hzcR : (∑ ρ ∈ Z_u, (analyticOrderNatAt riemannZeta ρ : ℝ)) ≤ 60 * Real.log (|u| + 2) := by
          simpa [Z_u, Nat.cast_sum] using hzc
        have hu_le : |u| + 2 ≤ (t + 2) * ((k : ℝ) + 2) := by
          have habs_u : |u| ≤ t + (k : ℝ) := by
            dsimp only [u]; rcases hsgn with rfl | rfl
            · rw [abs_of_nonneg (by linarith)]; linarith
            · rw [abs_le]; constructor <;> linarith
          nlinarith
        have hlog_u : Real.log (|u| + 2) ≤ Real.log (t + 2) + Real.log ((k : ℝ) + 2) := by
          calc Real.log (|u| + 2) ≤ Real.log ((t + 2) * ((k : ℝ) + 2)) :=
                Real.log_le_log (by linarith [abs_nonneg u]) hu_le
            _ = Real.log (t + 2) + Real.log ((k : ℝ) + 2) :=
                Real.log_mul (by linarith) (by linarith)
        have hsum_le : (∑ ρ ∈ S_sub.filter (fun ρ => ⌊sgn * (ρ.im - t)⌋₊ = k),
              (analyticOrderNatAt riemannZeta ρ : ℝ)) ≤ 60 * (Real.log (t + 2) + Real.log ((k : ℝ) + 2)) :=
          (Finset.sum_le_sum_of_subset_of_nonneg hfib_sub fun _ _ _ => Nat.cast_nonneg _).trans
            (hzcR.trans (by linarith))
        exact hterm1.trans (div_le_div_of_nonneg_right hsum_le (by positivity))
    calc (∑ k ∈ Finset.Icc 2 K, ∑ ρ ∈ S_sub.filter (fun ρ => ⌊sgn * (ρ.im - t)⌋₊ = k),
            (analyticOrderNatAt riemannZeta ρ : ℝ) * (η ^ 2 + (t - ρ.im) ^ 2)⁻¹)
        ≤ ∑ k ∈ Finset.Icc 2 K, 60 * (Real.log (t + 2) + Real.log ((k : ℝ) + 2)) / (k : ℝ) ^ 2 :=
          Finset.sum_le_sum hterm
      _ = 60 * Real.log (t + 2) * (∑ k ∈ Finset.Icc 2 K, ((k : ℝ) ^ 2)⁻¹) +
          60 * (∑ k ∈ Finset.Icc 2 K, Real.log ((k : ℝ) + 2) / (k : ℝ) ^ 2) := by
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun k _ => by ring
      _ ≤ 60 * Real.log (t + 2) * 1 + 60 * 4 := by
          have h1 := sum_inv_sq_le K
          have h2 := sum_log_add_two_div_sq_le K
          have hlog_nn : 0 ≤ Real.log (t + 2) := Real.log_nonneg (by linarith)
          nlinarith
      _ = 60 * Real.log (t + 2) + 240 := by ring
  have habove := hslab_bound S_above 1 (.inl rfl) fun ρ hρ => by
    rw [Finset.mem_filter] at hρ
    have hgap := (hρ_gap ρ (Finset.mem_filter.mp hρ.1).1).2
    rw [abs_of_pos (by linarith [hρ.2])] at hgap
    exact ⟨hρ.1, by linarith⟩
  have hbelow := hslab_bound S_below (-1) (.inr rfl) fun ρ hρ => by
    rw [Finset.mem_filter] at hρ
    have hgap := (hρ_gap ρ (Finset.mem_filter.mp hρ.1).1).2
    rw [abs_of_nonpos (by linarith [not_lt.mp hρ.2])] at hgap
    exact ⟨hρ.1, by linarith⟩
  rw [hhi_eq]; linarith

private lemma intervalIntegrable_finset_sum {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : Finset ι) (f : ι → ℝ → E) {a b : ℝ}
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    IntervalIntegrable (fun x => ∑ i ∈ s, f i x) volume a b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [intervalIntegrable_const]
  | insert i s hi ih =>
    have h1 : (fun x => ∑ j ∈ insert i s, f j x) = fun x => f i x + ∑ j ∈ s, f j x := by
      ext x; rw [Finset.sum_insert hi]
    rw [h1]
    exact (hf i (Finset.mem_insert_self i s)).add (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

private lemma selberg_contour_identity (hRH : RiemannHypothesis) {X t η H : ℝ}
    (hX : 1 < X) (ht : 10 ≤ t) (hη0 : 0 < η) (hη1 : η ≤ 1 / 2) (hH : t + 11 ≤ H)
    (hno_top : ∀ x ∈ Set.Icc (-(1 / 2 : ℝ)) 2, riemannZeta ((x : ℂ) + (H : ℂ) * I) ≠ 0) :
    let s : ℂ := ((1 / 2 + η : ℝ) : ℂ) + (t : ℂ) * I
    let a : ℝ := -(1 + η)
    let b : ℝ := 3 / 2 - η
    let c : ℝ := -H - t
    let d : ℝ := H - t
    let F : ℂ → ℂ := fun w => (-logDeriv riemannZeta (s + w)) * selbergKernel X w
    let R := (Set.Icc (-(1 / 2 : ℝ)) 2) ×ℂ (Set.Icc (-H) H)
    have hR : IsCompact R := isCompact_Icc.reProdIm isCompact_Icc
    let S_R := hR.inter_riemannZetaZeros_finite.toFinset
    (∫ x in a..b, F ((x : ℂ) + (c : ℂ) * I)) - (∫ x in a..b, F ((x : ℂ) + (d : ℂ) * I)) +
      I * (∫ y in c..d, F ((b : ℂ) + (y : ℂ) * I)) - I * (∫ y in c..d, F ((a : ℂ) + (y : ℂ) * I)) =
      2 * (Real.pi : ℂ) * I * (-logDeriv riemannZeta s + selbergKernel X (1 - s) -
        ∑ ρ ∈ S_R, (analyticOrderNatAt riemannZeta ρ : ℂ) * selbergKernel X (ρ - s)) := by
  dsimp only
  let s : ℂ := ((1 / 2 + η : ℝ) : ℂ) + (t : ℂ) * I
  let a : ℝ := -(1 + η)
  let b : ℝ := 3 / 2 - η
  let c : ℝ := -H - t
  let d : ℝ := H - t
  let F : ℂ → ℂ := fun w => (-logDeriv riemannZeta (s + w)) * selbergKernel X w
  let R := (Set.Icc (-(1 / 2 : ℝ)) 2) ×ℂ (Set.Icc (-H) H)
  have hR : IsCompact R := isCompact_Icc.reProdIm isCompact_Icc
  let S_R := hR.inter_riemannZetaZeros_finite.toFinset
  have hX_pos : 0 < X := zero_lt_one.trans hX
  have hlogX_ne : (Real.log X : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.log_pos hX).ne'
  have hs_re : s.re = 1 / 2 + η := by simp [s]
  have hs_im : s.im = t := by simp [s]
  have hab : a < b := by dsimp only [a, b]; linarith
  have hcd : c < d := by dsimp only [c, d]; linarith
  have hno_bot : ∀ x ∈ Set.Icc (-(1 / 2 : ℝ)) 2, riemannZeta ((x : ℂ) + (-H : ℝ) * I) ≠ 0 := by
    intro x hx
    have hconj : (x : ℂ) + (-H : ℝ) * I = starRingEnd ℂ ((x : ℂ) + (H : ℂ) * I) := by
      apply Complex.ext <;> simp
    rw [hconj, riemannZeta_conj]
    exact (map_ne_zero (starRingEnd ℂ)).mpr (hno_top x hx)
  have hρ_int : ∀ ρ ∈ S_R, ρ.re = 1 / 2 ∧ -H < ρ.im ∧ ρ.im < H := fun ρ hρ => by
    have hmem : ρ ∈ R ∧ riemannZeta ρ = 0 := by
      have h := (Set.Finite.mem_toFinset hR.inter_riemannZetaZeros_finite).mp hρ
      exact ⟨h.1, h.2⟩
    have hre : ρ.re = 1 / 2 := rh_zero_re_eq_half hRH hmem.2 (by linarith [hmem.1.1.1])
    have hlt : ρ.im < H := lt_of_le_of_ne hmem.1.2.2 fun heq => by
      have hρeq : ρ = ((1 / 2 : ℝ) : ℂ) + (H : ℂ) * I := by apply Complex.ext <;> simp [hre, heq]
      rw [hρeq] at hmem
      exact hno_top (1 / 2) (by constructor <;> norm_num) hmem.2
    have hgt : -H < ρ.im := lt_of_le_of_ne hmem.1.2.1 fun heq => by
      have hρeq : ρ = ((1 / 2 : ℝ) : ℂ) + (-H : ℝ) * I := by apply Complex.ext <;> simp [hre, ← heq]
      rw [hρeq] at hmem
      exact hno_bot (1 / 2) (by constructor <;> norm_num) hmem.2
    exact ⟨hre, hgt, hlt⟩
  let Hfun : ℂ → ℂ := fun w =>
    F w + logDeriv riemannZeta s * w⁻¹ - selbergKernel X (1 - s) * (w - (1 - s))⁻¹ +
      ∑ ρ ∈ S_R, (analyticOrderNatAt riemannZeta ρ : ℂ) * selbergKernel X (ρ - s) * (w - (ρ - s))⁻¹
  let Rw := (Set.Icc a b) ×ℂ (Set.Icc c d)
  have hRw_shift : ∀ w ∈ Rw, s + w ∈ R := fun w hw => by
    dsimp only [Rw, R, a, b, c, d] at hw ⊢
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> simp only [Complex.add_re, Complex.add_im, hs_re, hs_im]
    · linarith [hw.1.1]
    · linarith [hw.1.2]
    · linarith [hw.2.1]
    · linarith [hw.2.2]
  have hK_diff : ∀ w : ℂ, w ≠ 0 → DifferentiableAt ℂ (selbergKernel X) w := fun w hw => by
    have hXC : (X : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hX_pos.ne'
    have hcp : ∀ r : ℂ, DifferentiableAt ℂ (fun z : ℂ => (X : ℂ) ^ (r * z)) w := fun r => by
      have heq : (fun z : ℂ => (X : ℂ) ^ (r * z)) = fun z : ℂ => Complex.exp (Complex.log (X : ℂ) * (r * z)) := by
        ext z; rw [Complex.cpow_def_of_ne_zero hXC]
      rw [heq]; exact Complex.differentiableAt_exp.comp w ((differentiableAt_id.const_mul r).const_mul _)
    have h1 : DifferentiableAt ℂ (fun z : ℂ => (X : ℂ) ^ (2 * z)) w := hcp 2
    have h2 : DifferentiableAt ℂ (fun z : ℂ => (X : ℂ) ^ z) w := by simpa using hcp 1
    exact (h1.sub h2).div ((differentiableAt_id.pow 2).mul_const _) (mul_ne_zero (pow_ne_zero 2 hw) hlogX_ne)
  have hld_diff : ∀ z : ℂ, z ≠ 1 → riemannZeta z ≠ 0 → DifferentiableAt ℂ (logDeriv riemannZeta) z := fun z hz1 hz0 => by
    have hd_on : DifferentiableOn ℂ riemannZeta ({(1 : ℂ)}ᶜ) :=
      fun w hw => (differentiableAt_riemannZeta hw).differentiableWithinAt
    have hd_open : IsOpen ({(1 : ℂ)}ᶜ : Set ℂ) := isClosed_singleton.isOpen_compl
    exact ((hd_on.deriv hd_open).differentiableAt (hd_open.mem_nhds hz1)).div
      (differentiableAt_riemannZeta hz1) hz0
  have hinv_sub_diff : ∀ (p w : ℂ), w ≠ p → DifferentiableAt ℂ (fun z : ℂ => (z - p)⁻¹) w := fun p w hne =>
    (differentiableAt_id.sub (differentiableAt_const p)).inv (sub_ne_zero.mpr hne)
  have hpoles_disj : (0 : ℂ) ≠ 1 - s ∧ (∀ ρ ∈ S_R, ρ - s ≠ 0 ∧ ρ - s ≠ 1 - s) := by
    refine ⟨fun h => by have := congrArg Complex.im h; simp [s] at this; linarith, fun ρ hρ => ?_⟩
    have hre := (hρ_int ρ hρ).1
    refine ⟨fun h => by have := congrArg Complex.re h; simp [s, hre] at this; linarith,
      fun h => by have := congrArg Complex.re h; simp [s, hre] at this; linarith⟩
  have hlocal : ∀ w₀ ∈ Rw, ∃ g : ℂ → ℂ, DifferentiableAt ℂ g w₀ ∧ Hfun =ᶠ[𝓝[≠] w₀] g := by
    intro w₀ hw₀
    by_cases h0 : w₀ = 0
    · subst h0
      obtain ⟨G, hG_diff, hG_eq⟩ := selbergKernel_sub_inv_entire hX
      have hs1 : s ≠ 1 := fun h => by have := congrArg Complex.im h; simp [s] at this; linarith
      have hs0 : riemannZeta s ≠ 0 := fun h => by
        have := rh_zero_re_eq_half hRH h (by linarith); linarith
      have hld_s : DifferentiableAt ℂ (fun w : ℂ => logDeriv riemannZeta (s + w)) 0 := by
        have hcomp := DifferentiableAt.comp (g := logDeriv riemannZeta) (f := fun w : ℂ => s + w) 0
          (by simpa using hld_diff s hs1 hs0) (differentiableAt_id.const_add s)
        exact hcomp
      let g : ℂ → ℂ := fun w =>
        -dslope (fun z => logDeriv riemannZeta (s + z)) 0 w +
        (-logDeriv riemannZeta (s + w)) * G w -
        selbergKernel X (1 - s) * (w - (1 - s))⁻¹ +
        ∑ ρ ∈ S_R, (analyticOrderNatAt riemannZeta ρ : ℂ) * selbergKernel X (ρ - s) * (w - (ρ - s))⁻¹
      refine ⟨g, ?_, ?_⟩
      · have hopen : IsOpen {w : ℂ | s + w ≠ 1 ∧ riemannZeta (s + w) ≠ 0} := by
          have h1 : IsOpen {z : ℂ | z ≠ 1} := isClosed_singleton.isOpen_compl
          have h2 : ContinuousOn riemannZeta {z : ℂ | z ≠ 1} :=
            fun z hz => (differentiableAt_riemannZeta hz).continuousAt.continuousWithinAt
          have h3 : IsOpen ({z : ℂ | z ≠ 1} ∩ {z : ℂ | riemannZeta z ≠ 0}) :=
            h2.isOpen_inter_preimage h1 isClosed_singleton.isOpen_compl
          exact h3.preimage (continuous_const.add continuous_id)
        have hmem0 : (0 : ℂ) ∈ {w : ℂ | s + w ≠ 1 ∧ riemannZeta (s + w) ≠ 0} := by simpa using ⟨hs1, hs0⟩
        have hd_dslope : DifferentiableAt ℂ (dslope (fun z => logDeriv riemannZeta (s + z)) 0) 0 :=
          (Complex.differentiableOn_dslope (hopen.mem_nhds hmem0)).mpr
            (fun w hw => (DifferentiableAt.comp (g := logDeriv riemannZeta) (f := fun z : ℂ => s + z) w
              (hld_diff (s + w) hw.1 hw.2) (differentiableAt_id.const_add s)).differentiableWithinAt)
            0 hmem0 |>.differentiableAt (hopen.mem_nhds hmem0)
        have h1 : DifferentiableAt ℂ (fun w => -dslope (fun z => logDeriv riemannZeta (s + z)) 0 w +
            (-logDeriv riemannZeta (s + w)) * G w) 0 :=
          hd_dslope.neg.add (hld_s.neg.mul (hG_diff 0))
        have h2 : DifferentiableAt ℂ (fun w => selbergKernel X (1 - s) * (w - (1 - s))⁻¹) 0 :=
          (hinv_sub_diff (1 - s) 0 hpoles_disj.1).const_mul _
        have h3 : DifferentiableAt ℂ (fun w => ∑ ρ ∈ S_R,
            (analyticOrderNatAt riemannZeta ρ : ℂ) * selbergKernel X (ρ - s) * (w - (ρ - s))⁻¹) 0 :=
          DifferentiableAt.fun_sum fun ρ hρ =>
            (hinv_sub_diff (ρ - s) 0 (hpoles_disj.2 ρ hρ).1.symm).const_mul _
        exact (h1.sub h2).add h3
      · filter_upwards [self_mem_nhdsWithin] with w hw
        have hw0 : w ≠ 0 := hw
        dsimp only [Hfun, F, g]
        rw [dslope_of_ne _ hw0, slope_def_field, sub_zero, add_zero]
        have hK : selbergKernel X w = w⁻¹ + G w := eq_add_of_sub_eq' (hG_eq w hw0)
        rw [hK]; ring
    · by_cases h1 : w₀ = 1 - s
      · subst h1
        have h1s_ne : (1 - s : ℂ) ≠ 0 := hpoles_disj.1.symm
        let g : ℂ → ℂ := fun w =>
          dslope (selbergKernel X) (1 - s) w -
          logDeriv riemannZeta₁ (s + w) * selbergKernel X w +
          logDeriv riemannZeta s * w⁻¹ +
          ∑ ρ ∈ S_R, (analyticOrderNatAt riemannZeta ρ : ℂ) * selbergKernel X (ρ - s) * (w - (ρ - s))⁻¹
        refine ⟨g, ?_, ?_⟩
        · have hopen0 : IsOpen ({(0 : ℂ)}ᶜ : Set ℂ) := isClosed_singleton.isOpen_compl
          have hd_K_on : DifferentiableOn ℂ (selbergKernel X) ({(0 : ℂ)}ᶜ) :=
            fun w hw => (hK_diff w hw).differentiableWithinAt
          have hd_ds : DifferentiableAt ℂ (dslope (selbergKernel X) (1 - s)) (1 - s) :=
            ((Complex.differentiableOn_dslope (hopen0.mem_nhds h1s_ne)).mpr hd_K_on (1 - s) h1s_ne).differentiableAt
              (hopen0.mem_nhds h1s_ne)
          have hld1 : DifferentiableAt ℂ (fun w => logDeriv riemannZeta₁ (s + w)) (1 - s) := by
            have hd1 : DifferentiableAt ℂ (logDeriv riemannZeta₁) 1 := by
              have hder : DifferentiableAt ℂ (deriv riemannZeta₁) 1 :=
                (differentiable_riemannZeta₁.deriv 1)
              exact hder.div (differentiable_riemannZeta₁ 1) (by rw [riemannZeta₁_one]; exact one_ne_zero)
            have hsw : s + (1 - s) = 1 := by ring
            exact DifferentiableAt.comp (g := logDeriv riemannZeta₁) (f := fun w : ℂ => s + w) (1 - s)
              (by rwa [hsw]) (differentiableAt_id.const_add s)
          have hinv0 : DifferentiableAt ℂ (fun w => logDeriv riemannZeta s * w⁻¹) (1 - s) := by
            have h := hinv_sub_diff 0 (1 - s) h1s_ne
            simp only [sub_zero] at h
            exact h.const_mul _
          have hsum : DifferentiableAt ℂ (fun w => ∑ ρ ∈ S_R,
              (analyticOrderNatAt riemannZeta ρ : ℂ) * selbergKernel X (ρ - s) * (w - (ρ - s))⁻¹) (1 - s) :=
            DifferentiableAt.fun_sum fun ρ hρ =>
              (hinv_sub_diff (ρ - s) (1 - s) (hpoles_disj.2 ρ hρ).2.symm).const_mul _
          exact ((hd_ds.sub (hld1.mul (hK_diff (1 - s) h1s_ne))).add hinv0).add hsum
        · have hne_z1 : ∀ᶠ w in 𝓝 (1 - s), riemannZeta₁ (s + w) ≠ 0 := by
            have hcont : ContinuousAt (fun w : ℂ => s + w) (1 - s) := (continuous_const.add continuous_id).continuousAt
            have hsw : s + (1 - s) = 1 := by ring
            have hrz1 := riemannZeta₁_ne_zero_of_near_one
            rw [← hsw] at hrz1
            exact hcont.tendsto.eventually hrz1
          filter_upwards [nhdsWithin_le_nhds hne_z1, self_mem_nhdsWithin] with w hw1 hne
          have hne' : w ≠ 1 - s := hne
          have hsw1 : s + w ≠ 1 := fun heq => hne' (by linear_combination heq)
          have hld_eq : logDeriv riemannZeta (s + w) = -(s + w - 1)⁻¹ + logDeriv riemannZeta₁ (s + w) := by
            have hev : riemannZeta =ᶠ[𝓝 (s + w)] fun z => (z - 1)⁻¹ * riemannZeta₁ z := by
              filter_upwards [isClosed_singleton.isOpen_compl.mem_nhds hsw1] with z hz
              exact riemannZeta_eq_inv_sub_mul hz
            have hder : deriv riemannZeta (s + w) = deriv (fun z => (z - 1)⁻¹ * riemannZeta₁ z) (s + w) :=
              hev.deriv_eq
            have hd_inv : HasDerivAt (fun z : ℂ => (z - 1)⁻¹) (-1 / (s + w - 1) ^ 2) (s + w) := by
              have h := ((hasDerivAt_id (s + w)).sub_const 1).inv (sub_ne_zero.mpr hsw1)
              simpa [Pi.inv_def] using h
            have hd_prod : HasDerivAt (fun z : ℂ => (z - 1)⁻¹ * riemannZeta₁ z)
                ((-1 / (s + w - 1) ^ 2) * riemannZeta₁ (s + w) + (s + w - 1)⁻¹ * deriv riemannZeta₁ (s + w)) (s + w) :=
              hd_inv.mul (differentiable_riemannZeta₁ (s + w)).hasDerivAt
            rw [logDeriv_apply, logDeriv_apply, hder, hd_prod.deriv, riemannZeta_eq_inv_sub_mul hsw1]
            have hsw_sub : s + w - 1 ≠ 0 := sub_ne_zero.mpr hsw1
            field_simp [hsw_sub, hw1]
          dsimp only [Hfun, F, g]
          rw [hld_eq, dslope_of_ne _ hne', slope_def_field]
          have hsub : s + w - 1 = w - (1 - s) := by ring
          rw [hsub]
          field_simp [sub_ne_zero.mpr hne']; ring
      · by_cases hρ : ∃ ρ ∈ S_R, w₀ = ρ - s
        · rcases hρ with ⟨ρ, hρ_mem, rfl⟩
          have hρs_ne : ρ - s ≠ 0 := (hpoles_disj.2 ρ hρ_mem).1
          have hρ_re : ρ.re = 1 / 2 := (hρ_int ρ hρ_mem).1
          have hρ1 : ρ ≠ 1 := fun heq => by rw [heq] at hρ_re; simp at hρ_re
          have hd_on : DifferentiableOn ℂ riemannZeta ({(1 : ℂ)}ᶜ) :=
            fun z hz => (differentiableAt_riemannZeta hz).differentiableWithinAt
          have hζ_an : AnalyticAt ℂ riemannZeta ρ :=
            hd_on.analyticAt (isClosed_singleton.isOpen_compl.mem_nhds hρ1)
          have h0_ne : ¬∀ᶠ z in 𝓝 ρ, riemannZeta z = 0 := fun h0 => by
            let U : Set ℂ := {z : ℂ | z.re < 1}
            have hU_open : IsOpen U := isOpen_lt Complex.continuous_re continuous_const
            have hU_sub : U ⊆ ({(1 : ℂ)}ᶜ : Set ℂ) := fun z hz heq => by
              rw [heq] at hz; simp [U] at hz
            have han_on : AnalyticOnNhd ℂ riemannZeta U := fun z hz =>
              hd_on.analyticAt (isClosed_singleton.isOpen_compl.mem_nhds (hU_sub hz))
            have hU_conv : Convex ℝ U := by
              intro x hx y hy a b ha hb hab
              change (a • x + b • y).re < 1
              simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
                Complex.ofReal_im, zero_mul, sub_zero]
              have hx' : x.re < 1 := hx
              have hy' : y.re < 1 := hy
              rcases eq_or_lt_of_le ha with rfl | ha' <;> nlinarith
            have hzero := han_on.eqOn_zero_of_preconnected_of_eventuallyEq_zero
              hU_conv.isPreconnected (by change ρ.re < 1; linarith : ρ ∈ U) h0
            have h0_eq : riemannZeta 0 = 0 := hzero (by change (0 : ℂ).re < 1; simp)
            rw [riemannZeta_zero] at h0_eq; norm_num at h0_eq
          have hord_ne_top : analyticOrderAt riemannZeta ρ ≠ ⊤ := by
            rw [ne_eq, analyticOrderAt_eq_top]; exact h0_ne
          obtain ⟨m', g₀, hg₀_an, hg₀_ne, hg₀_eq⟩ :=
            hζ_an.exists_eventuallyEq_pow_smul_nonzero_iff.mpr h0_ne
          set m : ℕ := analyticOrderNatAt riemannZeta ρ
          have hm'_eq : m' = m := by
            have hord1 : analyticOrderAt riemannZeta ρ = m' :=
              hζ_an.analyticOrderAt_eq_natCast.mpr ⟨g₀, hg₀_an, hg₀_ne, hg₀_eq⟩
            have hord2 : (m : ℕ∞) = analyticOrderAt riemannZeta ρ := ENat.natCast_toNat hord_ne_top
            exact_mod_cast (hord1.symm.trans hord2.symm)
          subst hm'_eq
          let S_other := S_R.erase ρ
          let g : ℂ → ℂ := fun w =>
            -(m : ℂ) * dslope (selbergKernel X) (ρ - s) w -
            logDeriv g₀ (s + w) * selbergKernel X w +
            logDeriv riemannZeta s * w⁻¹ -
            selbergKernel X (1 - s) * (w - (1 - s))⁻¹ +
            ∑ ρ' ∈ S_other, (analyticOrderNatAt riemannZeta ρ' : ℂ) * selbergKernel X (ρ' - s) * (w - (ρ' - s))⁻¹
          refine ⟨g, ?_, ?_⟩
          · have hopen0 : IsOpen ({(0 : ℂ)}ᶜ : Set ℂ) := isClosed_singleton.isOpen_compl
            have hd_K_on : DifferentiableOn ℂ (selbergKernel X) ({(0 : ℂ)}ᶜ) :=
              fun w hw => (hK_diff w hw).differentiableWithinAt
            have hd_ds : DifferentiableAt ℂ (dslope (selbergKernel X) (ρ - s)) (ρ - s) :=
              ((Complex.differentiableOn_dslope (hopen0.mem_nhds hρs_ne)).mpr hd_K_on (ρ - s) hρs_ne).differentiableAt
                (hopen0.mem_nhds hρs_ne)
            have hld_g0 : DifferentiableAt ℂ (fun w => logDeriv g₀ (s + w)) (ρ - s) := by
              have hdg : DifferentiableAt ℂ (logDeriv g₀) ρ :=
                hg₀_an.deriv.differentiableAt.div hg₀_an.differentiableAt hg₀_ne
              have hsw : s + (ρ - s) = ρ := by ring
              exact DifferentiableAt.comp (g := logDeriv g₀) (f := fun w : ℂ => s + w) (ρ - s)
                (by rwa [hsw]) (differentiableAt_id.const_add s)
            have hinv0 : DifferentiableAt ℂ (fun w => logDeriv riemannZeta s * w⁻¹) (ρ - s) := by
              have h := hinv_sub_diff 0 (ρ - s) hρs_ne
              simp only [sub_zero] at h
              exact h.const_mul _
            have hinv1 : DifferentiableAt ℂ (fun w => selbergKernel X (1 - s) * (w - (1 - s))⁻¹) (ρ - s) :=
              (hinv_sub_diff (1 - s) (ρ - s) (hpoles_disj.2 ρ hρ_mem).2).const_mul _
            have hsum : DifferentiableAt ℂ (fun w => ∑ ρ' ∈ S_other,
                (analyticOrderNatAt riemannZeta ρ' : ℂ) * selbergKernel X (ρ' - s) * (w - (ρ' - s))⁻¹) (ρ - s) :=
              DifferentiableAt.fun_sum fun ρ' hρ' => by
                have hne' : ρ - s ≠ ρ' - s := fun heq =>
                  (Finset.mem_erase.mp hρ').1 (by linear_combination -heq)
                exact (hinv_sub_diff (ρ' - s) (ρ - s) hne').const_mul _
            exact ((((hd_ds.const_mul _).sub (hld_g0.mul (hK_diff (ρ - s) hρs_ne))).add hinv0).sub hinv1).add hsum
          · have hcont_sw : ContinuousAt (fun w : ℂ => s + w) (ρ - s) := (continuous_const.add continuous_id).continuousAt
            have hsw : s + (ρ - s) = ρ := by ring
            have hmem_eq : ∀ᶠ w in 𝓝 (ρ - s),
                (∀ᶠ z in 𝓝 (s + w), riemannZeta z = (z - ρ) ^ m * g₀ z) ∧
                DifferentiableAt ℂ g₀ (s + w) ∧ g₀ (s + w) ≠ 0 := by
              have h1 : ∀ᶠ z in 𝓝 ρ, riemannZeta z = (z - ρ) ^ m * g₀ z := by
                filter_upwards [hg₀_eq] with z hz
                simpa [smul_eq_mul] using hz
              have h2 : ∀ᶠ z in 𝓝 ρ, ∀ᶠ u in 𝓝 z, riemannZeta u = (u - ρ) ^ m * g₀ u :=
                eventually_eventually_nhds.mpr h1
              have h3 : ∀ᶠ z in 𝓝 ρ, DifferentiableAt ℂ g₀ z :=
                hg₀_an.eventually_analyticAt.mono fun _ h => h.differentiableAt
              have h4 : ∀ᶠ z in 𝓝 ρ, g₀ z ≠ 0 := hg₀_an.continuousAt.eventually_ne hg₀_ne
              have hall := h2.and (h3.and h4)
              have htend : Tendsto (fun w : ℂ => s + w) (𝓝 (ρ - s)) (𝓝 ρ) := by
                simpa [hsw] using hcont_sw.tendsto
              exact htend.eventually hall
            filter_upwards [nhdsWithin_le_nhds hmem_eq, self_mem_nhdsWithin] with w ⟨hev, hdg, hng⟩ hne
            have hne' : w ≠ ρ - s := hne
            have hsw_ne : s + w - ρ ≠ 0 := fun heq => hne' (by linear_combination heq)
            have hld_eq : logDeriv riemannZeta (s + w) = (m : ℂ) * (s + w - ρ)⁻¹ + logDeriv g₀ (s + w) := by
              have hder : deriv riemannZeta (s + w) = deriv (fun z => (z - ρ) ^ m * g₀ z) (s + w) :=
                Filter.EventuallyEq.deriv_eq hev
              have hd_pow : HasDerivAt (fun z : ℂ => (z - ρ) ^ m) ((m : ℂ) * (s + w - ρ) ^ (m - 1)) (s + w) := by
                have h := ((hasDerivAt_id (s + w)).sub_const ρ).pow m
                refine h.congr_deriv ?_; dsimp only [id_eq]; ring
              have hd_prod : HasDerivAt (fun z : ℂ => (z - ρ) ^ m * g₀ z)
                  (((m : ℂ) * (s + w - ρ) ^ (m - 1)) * g₀ (s + w) + (s + w - ρ) ^ m * deriv g₀ (s + w)) (s + w) :=
                hd_pow.mul hdg.hasDerivAt
              rw [logDeriv_apply, logDeriv_apply, hder, hd_prod.deriv, Filter.Eventually.self_of_nhds hev]
              rcases eq_or_ne m 0 with hm0 | hm0
              · simp [hm0]
              · have hpow : (s + w - ρ) ^ m = (s + w - ρ) ^ (m - 1) * (s + w - ρ) := by
                  conv_lhs => rw [← Nat.sub_add_cancel (Nat.pos_of_ne_zero hm0), pow_succ]
                rw [hpow]
                have hpm1 : (s + w - ρ) ^ (m - 1) ≠ 0 := pow_ne_zero _ hsw_ne
                field_simp [hpm1, hsw_ne, hng]
            dsimp only [Hfun, F, g]
            rw [← Finset.add_sum_erase _ _ hρ_mem, hld_eq, dslope_of_ne _ hne', slope_def_field]
            have hsub : s + w - ρ = w - (ρ - s) := by ring
            rw [hsub]; ring
        · have hsw1 : s + w₀ ≠ 1 := fun heq => h1 (by linear_combination heq)
          have hsw0 : riemannZeta (s + w₀) ≠ 0 := fun hζ =>
            hρ ⟨s + w₀, (Set.Finite.mem_toFinset _).mpr ⟨hRw_shift w₀ hw₀, hζ⟩, by ring⟩
          refine ⟨Hfun, ?_, EventuallyEq.rfl⟩
          have hF_d : DifferentiableAt ℂ F w₀ :=
            (DifferentiableAt.comp (g := logDeriv riemannZeta) (f := fun z : ℂ => s + z) w₀
              (hld_diff (s + w₀) hsw1 hsw0) (differentiableAt_id.const_add s)).neg.mul (hK_diff w₀ h0)
          have hinv0 : DifferentiableAt ℂ (fun w => logDeriv riemannZeta s * w⁻¹) w₀ := by
            have h := hinv_sub_diff 0 w₀ h0; simp only [sub_zero] at h; exact h.const_mul _
          have hinv1 : DifferentiableAt ℂ (fun w => selbergKernel X (1 - s) * (w - (1 - s))⁻¹) w₀ :=
            (hinv_sub_diff (1 - s) w₀ h1).const_mul _
          have hsum : DifferentiableAt ℂ (fun w => ∑ ρ ∈ S_R,
              (analyticOrderNatAt riemannZeta ρ : ℂ) * selbergKernel X (ρ - s) * (w - (ρ - s))⁻¹) w₀ :=
            DifferentiableAt.fun_sum fun ρ hρ_m =>
              (hinv_sub_diff (ρ - s) w₀ fun heq => hρ ⟨ρ, hρ_m, heq⟩).const_mul _
          exact ((hF_d.add hinv0).sub hinv1).add hsum
  let P : Finset ℂ := insert 0 (insert (1 - s) (S_R.image (fun ρ => ρ - s)))
  let Hext : ℂ → ℂ := fun w => if w ∈ P then limUnder (𝓝[≠] w) Hfun else Hfun w
  have hHext_diff : DifferentiableOn ℂ Hext
      (uIcc ((a : ℂ) + (c : ℂ) * I).re ((b : ℂ) + (d : ℂ) * I).re ×ℂ
       uIcc ((a : ℂ) + (c : ℂ) * I).im ((b : ℂ) + (d : ℂ) * I).im) := by
    intro w₀ hw₀
    have hw₀_Rw : w₀ ∈ Rw := by
      have h1 := hw₀.1; have h2 := hw₀.2
      simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.ofReal_im,
        Complex.I_im, mul_zero, sub_zero, add_zero, Complex.add_im, Complex.mul_im, mul_one,
        zero_add] at h1 h2
      rw [uIcc_of_le hab.le] at h1; rw [uIcc_of_le hcd.le] at h2
      exact ⟨h1, h2⟩
    obtain ⟨g, hg_diff, hg_eq⟩ := hlocal w₀ hw₀_Rw
    have hP_other : ((P.erase w₀ : Finset ℂ) : Set ℂ)ᶜ ∈ 𝓝 w₀ :=
      (Finset.finite_toSet _).isClosed.isOpen_compl.mem_nhds (by simp)
    have hHext_near : Hext =ᶠ[𝓝 w₀] g := by
      filter_upwards [eventually_nhdsWithin_iff.mp hg_eq, hP_other] with z hz_eq hz_not
      by_cases hzw : z = w₀
      · subst hzw
        dsimp only [Hext]
        by_cases hmemP : z ∈ P
        · rw [if_pos hmemP]
          have htend : Tendsto Hfun (𝓝[≠] z) (𝓝 (g z)) :=
            (hg_diff.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' hg_eq.symm
          exact htend.limUnder_eq
        · rw [if_neg hmemP]
          have h0 : z ≠ 0 := fun h => hmemP (by simp [P, h])
          have h1 : z ≠ 1 - s := fun h => hmemP (by simp [P, h])
          have hρ : ¬∃ ρ ∈ S_R, z = ρ - s := by
            rintro ⟨ρ, hρm, rfl⟩
            exact hmemP (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hρm)))
          have hsw1 : s + z ≠ 1 := fun heq => h1 (by linear_combination heq)
          have hsw0 : riemannZeta (s + z) ≠ 0 := fun hζ =>
            hρ ⟨s + z, (Set.Finite.mem_toFinset _).mpr ⟨hRw_shift z hw₀_Rw, hζ⟩, by ring⟩
          have hF_d : DifferentiableAt ℂ F z :=
            (DifferentiableAt.comp (g := logDeriv riemannZeta) (f := fun u : ℂ => s + u) z
              (hld_diff (s + z) hsw1 hsw0) (differentiableAt_id.const_add s)).neg.mul (hK_diff z h0)
          have hH_d : DifferentiableAt ℂ Hfun z := by
            have hi0 : DifferentiableAt ℂ (fun w => logDeriv riemannZeta s * w⁻¹) z := by
              have h := hinv_sub_diff 0 z h0; simp only [sub_zero] at h; exact h.const_mul _
            have hi1 : DifferentiableAt ℂ (fun w => selbergKernel X (1 - s) * (w - (1 - s))⁻¹) z :=
              (hinv_sub_diff (1 - s) z h1).const_mul _
            have hsum : DifferentiableAt ℂ (fun w => ∑ ρ ∈ S_R,
                (analyticOrderNatAt riemannZeta ρ : ℂ) * selbergKernel X (ρ - s) * (w - (ρ - s))⁻¹) z :=
              DifferentiableAt.fun_sum fun ρ hρm =>
                (hinv_sub_diff (ρ - s) z fun heq => hρ ⟨ρ, hρm, heq⟩).const_mul _
            exact ((hF_d.add hi0).sub hi1).add hsum
          exact tendsto_nhds_unique (hH_d.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
            ((hg_diff.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' hg_eq.symm)
      · have hz_notP : z ∉ P := fun hmem => hz_not (by simp [hzw, hmem])
        dsimp only [Hext]; rw [if_neg hz_notP]; exact hz_eq hzw
    exact (hg_diff.congr_of_eventuallyEq hHext_near).differentiableWithinAt
  have hrect := Complex.integral_boundary_rect_eq_zero_of_differentiableOn Hext
    ((a : ℂ) + (c : ℂ) * I) ((b : ℂ) + (d : ℂ) * I) hHext_diff
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.ofReal_im,
    Complex.I_im, mul_zero, sub_zero, add_zero, Complex.add_im, Complex.mul_im, mul_one,
    zero_add, smul_eq_mul] at hrect
  have hP_int : ∀ p ∈ P, a < p.re ∧ p.re < b ∧ c < p.im ∧ p.im < d := by
    intro p hp
    simp only [P, Finset.mem_insert, Finset.mem_image] at hp
    rcases hp with rfl | rfl | ⟨ρ, hρ, rfl⟩
    · refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [a, b, c, d] <;> linarith
    · refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [s, a, b, c, d] <;> linarith
    · have hρi := hρ_int ρ hρ
      refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [s, a, b, c, d, hρi.1] <;> linarith [hρi.2.1, hρi.2.2]
  have hnotP_horiz : ∀ y : ℝ, (y = c ∨ y = d) → ∀ x ∈ uIcc a b,
      ((x : ℂ) + (y : ℂ) * I) ∉ P ∧ ((x : ℂ) + (y : ℂ) * I) ∈ Rw := by
    intro y hy x hx
    rw [uIcc_of_le hab.le] at hx
    refine ⟨fun hmem => ?_, ⟨by simpa using hx, ?_⟩⟩
    · have hi := hP_int _ hmem
      simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re, Complex.I_im,
        Complex.I_re, mul_one, mul_zero, add_zero, zero_add] at hi
      rcases hy with rfl | rfl <;> linarith
    · simp only [Set.mem_preimage, Complex.add_im, Complex.ofReal_im, Complex.mul_im,
        Complex.ofReal_re, Complex.I_im, Complex.I_re, mul_one, mul_zero, add_zero, zero_add]
      rcases hy with rfl | rfl
      · exact ⟨le_rfl, hcd.le⟩
      · exact ⟨hcd.le, le_rfl⟩
  have hnotP_vert : ∀ x : ℝ, (x = a ∨ x = b) → ∀ y ∈ uIcc c d,
      ((x : ℂ) + (y : ℂ) * I) ∉ P ∧ ((x : ℂ) + (y : ℂ) * I) ∈ Rw := by
    intro x hx y hy
    rw [uIcc_of_le hcd.le] at hy
    refine ⟨fun hmem => ?_, ⟨?_, by simpa using hy⟩⟩
    · have hi := hP_int _ hmem
      simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.ofReal_im,
        Complex.I_im, mul_zero, mul_one, sub_zero, add_zero] at hi
      rcases hx with rfl | rfl <;> linarith
    · simp only [Set.mem_preimage, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
        Complex.ofReal_im, Complex.I_im, mul_zero, mul_one, sub_zero, add_zero]
      rcases hx with rfl | rfl
      · exact ⟨le_rfl, hab.le⟩
      · exact ⟨hab.le, le_rfl⟩
  have hF_cont_at : ∀ w : ℂ, w ∉ P → w ∈ Rw → ContinuousAt F w := fun w hwP hwR => by
    have h0 : w ≠ 0 := fun h => hwP (by simp [P, h])
    have h1 : w ≠ 1 - s := fun h => hwP (by simp [P, h])
    have hsw1 : s + w ≠ 1 := fun heq => h1 (by linear_combination heq)
    have hsw0 : riemannZeta (s + w) ≠ 0 := fun hζ =>
      hwP (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
        (Finset.mem_image.mpr ⟨s + w, (Set.Finite.mem_toFinset _).mpr ⟨hRw_shift w hwR, hζ⟩, by ring⟩)))
    exact ((DifferentiableAt.comp (g := logDeriv riemannZeta) (f := fun u : ℂ => s + u) w
      (hld_diff (s + w) hsw1 hsw0) (differentiableAt_id.const_add s)).neg.mul
      (hK_diff w h0)).continuousAt
  have hsplit_h : ∀ y : ℝ, (y = c ∨ y = d) →
      (∫ x in a..b, Hext ((x : ℂ) + (y : ℂ) * I)) =
      (∫ x in a..b, F ((x : ℂ) + (y : ℂ) * I)) +
      logDeriv riemannZeta s * (∫ x in a..b, ((x : ℂ) + (y : ℂ) * I)⁻¹) -
      selbergKernel X (1 - s) * (∫ x in a..b, (((x : ℂ) + (y : ℂ) * I) - (1 - s))⁻¹) +
      ∑ ρ ∈ S_R, (analyticOrderNatAt riemannZeta ρ : ℂ) * selbergKernel X (ρ - s) *
        (∫ x in a..b, (((x : ℂ) + (y : ℂ) * I) - (ρ - s))⁻¹) := by
    intro y hy
    have hcongr : (∫ x in a..b, Hext ((x : ℂ) + (y : ℂ) * I)) =
        ∫ x in a..b, Hfun ((x : ℂ) + (y : ℂ) * I) :=
      intervalIntegral.integral_congr fun x hx => by
        dsimp only [Hext]; rw [if_neg (hnotP_horiz y hy x hx).1]
    rw [hcongr]
    have hiF : IntervalIntegrable (fun x : ℝ => F ((x : ℂ) + (y : ℂ) * I)) volume a b := by
      refine ContinuousOn.intervalIntegrable fun x hx => ?_
      have hm := hnotP_horiz y hy x hx
      exact (ContinuousAt.comp (g := F) (f := fun t : ℝ => (t : ℂ) + (y : ℂ) * I)
        (hF_cont_at _ hm.1 hm.2) (by fun_prop : Continuous fun t : ℝ => (t : ℂ) + (y : ℂ) * I).continuousAt).continuousWithinAt
    have hi_inv : ∀ p ∈ P, IntervalIntegrable (fun x : ℝ => (((x : ℂ) + (y : ℂ) * I) - p)⁻¹) volume a b := fun p hp => by
      refine ContinuousOn.intervalIntegrable fun x hx => ?_
      have hne : ((x : ℂ) + (y : ℂ) * I) - p ≠ 0 := sub_ne_zero.mpr fun h =>
        (hnotP_horiz y hy x hx).1 (h ▸ hp)
      exact ((((Complex.continuous_ofReal.add continuous_const).sub continuous_const).continuousAt).inv₀ hne).continuousWithinAt
    have hi0 : IntervalIntegrable (fun x : ℝ => logDeriv riemannZeta s * ((x : ℂ) + (y : ℂ) * I)⁻¹) volume a b := by
      have h := (hi_inv 0 (by simp [P])).const_mul (logDeriv riemannZeta s)
      simpa only [sub_zero] using h
    have hi1 : IntervalIntegrable (fun x : ℝ => selbergKernel X (1 - s) * (((x : ℂ) + (y : ℂ) * I) - (1 - s))⁻¹) volume a b :=
      (hi_inv (1 - s) (by simp [P])).const_mul _
    have hiρ : ∀ ρ ∈ S_R, IntervalIntegrable (fun x : ℝ =>
        (analyticOrderNatAt riemannZeta ρ : ℂ) * selbergKernel X (ρ - s) * (((x : ℂ) + (y : ℂ) * I) - (ρ - s))⁻¹) volume a b :=
      fun ρ hρ => (hi_inv (ρ - s) (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hρ)))).const_mul _
    have hisum : IntervalIntegrable (fun x : ℝ => ∑ ρ ∈ S_R,
        (analyticOrderNatAt riemannZeta ρ : ℂ) * selbergKernel X (ρ - s) * (((x : ℂ) + (y : ℂ) * I) - (ρ - s))⁻¹) volume a b :=
      intervalIntegrable_finset_sum S_R _ hiρ
    dsimp only [Hfun]
    rw [intervalIntegral.integral_add ((hiF.add hi0).sub hi1) hisum,
      intervalIntegral.integral_sub (hiF.add hi0) hi1,
      intervalIntegral.integral_add hiF hi0,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_finsetSum hiρ]
    congr 1
    refine Finset.sum_congr rfl fun ρ _ => intervalIntegral.integral_const_mul _ _
  have hsplit_v : ∀ x : ℝ, (x = a ∨ x = b) →
      (∫ y in c..d, Hext ((x : ℂ) + (y : ℂ) * I)) =
      (∫ y in c..d, F ((x : ℂ) + (y : ℂ) * I)) +
      logDeriv riemannZeta s * (∫ y in c..d, ((x : ℂ) + (y : ℂ) * I)⁻¹) -
      selbergKernel X (1 - s) * (∫ y in c..d, (((x : ℂ) + (y : ℂ) * I) - (1 - s))⁻¹) +
      ∑ ρ ∈ S_R, (analyticOrderNatAt riemannZeta ρ : ℂ) * selbergKernel X (ρ - s) *
        (∫ y in c..d, (((x : ℂ) + (y : ℂ) * I) - (ρ - s))⁻¹) := by
    intro x hx
    have hcongr : (∫ y in c..d, Hext ((x : ℂ) + (y : ℂ) * I)) =
        ∫ y in c..d, Hfun ((x : ℂ) + (y : ℂ) * I) :=
      intervalIntegral.integral_congr fun y hy => by
        dsimp only [Hext]; rw [if_neg (hnotP_vert x hx y hy).1]
    rw [hcongr]
    have hiF : IntervalIntegrable (fun y : ℝ => F ((x : ℂ) + (y : ℂ) * I)) volume c d := by
      refine ContinuousOn.intervalIntegrable fun y hy => ?_
      have hm := hnotP_vert x hx y hy
      exact (ContinuousAt.comp (g := F) (f := fun t : ℝ => (x : ℂ) + (t : ℂ) * I)
        (hF_cont_at _ hm.1 hm.2) (by fun_prop : Continuous fun t : ℝ => (x : ℂ) + (t : ℂ) * I).continuousAt).continuousWithinAt
    have hi_inv : ∀ p ∈ P, IntervalIntegrable (fun y : ℝ => (((x : ℂ) + (y : ℂ) * I) - p)⁻¹) volume c d := fun p hp => by
      refine ContinuousOn.intervalIntegrable fun y hy => ?_
      have hne : ((x : ℂ) + (y : ℂ) * I) - p ≠ 0 := sub_ne_zero.mpr fun h =>
        (hnotP_vert x hx y hy).1 (h ▸ hp)
      exact ((((continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).sub continuous_const).continuousAt).inv₀ hne).continuousWithinAt
    have hi0 : IntervalIntegrable (fun y : ℝ => logDeriv riemannZeta s * ((x : ℂ) + (y : ℂ) * I)⁻¹) volume c d := by
      have h := (hi_inv 0 (by simp [P])).const_mul (logDeriv riemannZeta s)
      simpa only [sub_zero] using h
    have hi1 : IntervalIntegrable (fun y : ℝ => selbergKernel X (1 - s) * (((x : ℂ) + (y : ℂ) * I) - (1 - s))⁻¹) volume c d :=
      (hi_inv (1 - s) (by simp [P])).const_mul _
    have hiρ : ∀ ρ ∈ S_R, IntervalIntegrable (fun y : ℝ =>
        (analyticOrderNatAt riemannZeta ρ : ℂ) * selbergKernel X (ρ - s) * (((x : ℂ) + (y : ℂ) * I) - (ρ - s))⁻¹) volume c d :=
      fun ρ hρ => (hi_inv (ρ - s) (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hρ)))).const_mul _
    have hisum : IntervalIntegrable (fun y : ℝ => ∑ ρ ∈ S_R,
        (analyticOrderNatAt riemannZeta ρ : ℂ) * selbergKernel X (ρ - s) * (((x : ℂ) + (y : ℂ) * I) - (ρ - s))⁻¹) volume c d :=
      intervalIntegrable_finset_sum S_R _ hiρ
    dsimp only [Hfun]
    rw [intervalIntegral.integral_add ((hiF.add hi0).sub hi1) hisum,
      intervalIntegral.integral_sub (hiF.add hi0) hi1,
      intervalIntegral.integral_add hiF hi0,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_finsetSum hiρ]
    congr 1
    refine Finset.sum_congr rfl fun ρ _ => intervalIntegral.integral_const_mul _ _
  rw [hsplit_h c (.inl rfl), hsplit_h d (.inr rfl), hsplit_v b (.inr rfl), hsplit_v a (.inl rfl)] at hrect
  have hinv0 := rect_integral_inv_sub (a := a) (b := b) (c := c) (d := d) (p := 0)
    (hP_int 0 (by simp [P])).1 (hP_int 0 (by simp [P])).2.1
    (hP_int 0 (by simp [P])).2.2.1 (hP_int 0 (by simp [P])).2.2.2
  simp only [sub_zero] at hinv0
  have hinv1 := rect_integral_inv_sub (a := a) (b := b) (c := c) (d := d) (p := 1 - s)
    (hP_int (1 - s) (by simp [P])).1 (hP_int (1 - s) (by simp [P])).2.1
    (hP_int (1 - s) (by simp [P])).2.2.1 (hP_int (1 - s) (by simp [P])).2.2.2
  have hinv_sum :
      (∑ ρ ∈ S_R, (analyticOrderNatAt riemannZeta ρ : ℂ) * selbergKernel X (ρ - s) *
        (∫ x in a..b, (((x : ℂ) + (c : ℂ) * I) - (ρ - s))⁻¹)) -
      (∑ ρ ∈ S_R, (analyticOrderNatAt riemannZeta ρ : ℂ) * selbergKernel X (ρ - s) *
        (∫ x in a..b, (((x : ℂ) + (d : ℂ) * I) - (ρ - s))⁻¹)) +
      I * (∑ ρ ∈ S_R, (analyticOrderNatAt riemannZeta ρ : ℂ) * selbergKernel X (ρ - s) *
        (∫ y in c..d, (((b : ℂ) + (y : ℂ) * I) - (ρ - s))⁻¹)) -
      I * (∑ ρ ∈ S_R, (analyticOrderNatAt riemannZeta ρ : ℂ) * selbergKernel X (ρ - s) *
        (∫ y in c..d, (((a : ℂ) + (y : ℂ) * I) - (ρ - s))⁻¹)) =
      2 * (Real.pi : ℂ) * I *
        (∑ ρ ∈ S_R, (analyticOrderNatAt riemannZeta ρ : ℂ) * selbergKernel X (ρ - s)) := by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib,
      ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun ρ hρ => ?_
    have hp := hP_int (ρ - s) (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hρ)))
    have hinvρ := rect_integral_inv_sub hp.1 hp.2.1 hp.2.2.1 hp.2.2.2
    linear_combination ((analyticOrderNatAt riemannZeta ρ : ℂ) * selbergKernel X (ρ - s)) * hinvρ
  linear_combination hrect - logDeriv riemannZeta s * hinv0 + selbergKernel X (1 - s) * hinv1 - hinv_sum

private lemma selberg_right_edge_integrable {X t η : ℝ}
    (hX1 : 1 < X) (hη0 : 0 < η) (hη1 : η ≤ 1 / 2) :
    let s : ℂ := ((1 / 2 + η : ℝ) : ℂ) + (t : ℂ) * I
    let b : ℝ := 3 / 2 - η
    Integrable (fun y : ℝ => (-logDeriv riemannZeta (s + ((b : ℂ) + (y : ℂ) * I))) *
      selbergKernel X ((b : ℂ) + (y : ℂ) * I)) volume := by
  dsimp only
  let s : ℂ := ((1 / 2 + η : ℝ) : ℂ) + (t : ℂ) * I
  let b : ℝ := 3 / 2 - η
  have hX_pos : 0 < X := zero_lt_one.trans hX1
  have hlogX_pos : 0 < Real.log X := Real.log_pos hX1
  have hb_pos : 0 < b := by dsimp only [b]; linarith
  have hinv_int : Integrable (fun y : ℝ => (b ^ 2 + y ^ 2)⁻¹) volume := by
    have h1 : Integrable (fun y : ℝ => (1 + (y / b) ^ 2)⁻¹) volume :=
      integrable_inv_one_add_sq.comp_div hb_pos.ne'
    refine (h1.const_mul (b ^ 2)⁻¹).congr (Eventually.of_forall fun y => ?_)
    dsimp only; have hpos : 0 < b ^ 2 + y ^ 2 := by positivity
    field_simp [hb_pos.ne', hpos.ne']
  have hcont : Continuous (fun y : ℝ => (-logDeriv riemannZeta (s + ((b : ℂ) + (y : ℂ) * I))) *
      selbergKernel X ((b : ℂ) + (y : ℂ) * I)) := by
    have hne_b : ∀ y : ℝ, (b : ℂ) + (y : ℂ) * I ≠ 0 := fun y h => by
      have := congrArg Complex.re h; simp at this; linarith
    have hs_re2 : ∀ y : ℝ, (s + ((b : ℂ) + (y : ℂ) * I)).re = 2 := fun y => by simp [s, b]; ring
    have hld_c : Continuous (fun y : ℝ => -logDeriv riemannZeta (s + ((b : ℂ) + (y : ℂ) * I))) := by
      have hd_on : DifferentiableOn ℂ riemannZeta ({(1 : ℂ)}ᶜ) :=
        fun w hw => (differentiableAt_riemannZeta hw).differentiableWithinAt
      have hd_open : IsOpen ({(1 : ℂ)}ᶜ : Set ℂ) := isClosed_singleton.isOpen_compl
      refine continuous_iff_continuousAt.mpr fun y => ?_
      let z := s + ((b : ℂ) + (y : ℂ) * I)
      have hz_re : z.re = 2 := hs_re2 y
      have hz1 : z ≠ 1 := fun h => by rw [h] at hz_re; simp at hz_re
      have hz0 : riemannZeta z ≠ 0 := riemannZeta_ne_zero_of_one_le_re (by linarith)
      have hld_at : ContinuousAt (fun w => -logDeriv riemannZeta w) z :=
        (((hd_on.deriv hd_open).differentiableAt (hd_open.mem_nhds hz1)).div
          (differentiableAt_riemannZeta hz1) hz0).neg.continuousAt
      exact ContinuousAt.comp (g := fun w => -logDeriv riemannZeta w)
        (f := fun u : ℝ => s + ((b : ℂ) + (u : ℂ) * I)) hld_at
        (by fun_prop : Continuous fun u : ℝ => s + ((b : ℂ) + (u : ℂ) * I)).continuousAt
    have hK_c : Continuous (fun y : ℝ => selbergKernel X ((b : ℂ) + (y : ℂ) * I)) := by
      dsimp only [selbergKernel]
      have hlogX_ne : (Real.log X : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hlogX_pos.ne'
      exact ((continuous_const.cpow (by fun_prop) (fun _ => Or.inl (by simp [hX_pos]))).sub
        (continuous_const.cpow (by fun_prop) (fun _ => Or.inl (by simp [hX_pos])))).div
        (by fun_prop) fun y => mul_ne_zero (pow_ne_zero 2 (hne_b y)) hlogX_ne
    exact hld_c.mul hK_c
  let M_r : ℝ := ∑' n : ℕ, ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ 2
  refine Integrable.mono' (hinv_int.const_mul (M_r * ((X ^ (2 * b) + X ^ b) / Real.log X)))
    hcont.aestronglyMeasurable (Eventually.of_forall fun y => ?_)
  have hre1 : 1 < (s + ((b : ℂ) + (y : ℂ) * I)).re := by simp [s, b]; linarith
  have hre2 : (s + ((b : ℂ) + (y : ℂ) * I)).re = 2 := by simp [s, b]; ring
  have hld_bd : ‖-logDeriv riemannZeta (s + ((b : ℂ) + (y : ℂ) * I))‖ ≤ M_r := by
    have hL := ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hre1
    rw [logDeriv_apply, ← neg_div, ← hL, LSeries]
    have hsumm := ArithmeticFunction.LSeriesSummable_vonMangoldt hre1
    refine (norm_tsum_le_tsum_norm hsumm.norm).trans_eq ?_
    refine tsum_congr fun n => ?_
    rcases eq_or_ne n 0 with rfl | hn
    · simp [LSeries.term_zero, ArithmeticFunction.map_zero]
    · simp only [LSeries.term_of_ne_zero hn, norm_div, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg, ← Complex.ofReal_natCast,
        Complex.norm_cpow_eq_rpow_re_of_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)),
        hre2, Real.rpow_two]
  have hK_bd : ‖selbergKernel X ((b : ℂ) + (y : ℂ) * I)‖ ≤ ((X ^ (2 * b) + X ^ b) / Real.log X) * (b ^ 2 + y ^ 2)⁻¹ := by
    dsimp only [selbergKernel]
    rw [norm_div, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hlogX_pos]
    have hnum : ‖(X : ℂ) ^ (2 * ((b : ℂ) + (y : ℂ) * I)) - (X : ℂ) ^ ((b : ℂ) + (y : ℂ) * I)‖ ≤
        X ^ (2 * b) + X ^ b := by
      refine (norm_sub_le _ _).trans_eq ?_
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hX_pos, Complex.norm_cpow_eq_rpow_re_of_pos hX_pos]
      simp [mul_add]
    have hsq : ‖(b : ℂ) + (y : ℂ) * I‖ ^ 2 = b ^ 2 + y ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp [sq]
    rw [hsq]
    calc _ ≤ (X ^ (2 * b) + X ^ b) / ((b ^ 2 + y ^ 2) * Real.log X) :=
          div_le_div_of_nonneg_right hnum (by positivity)
      _ = ((X ^ (2 * b) + X ^ b) / Real.log X) * (b ^ 2 + y ^ 2)⁻¹ := by
          rw [div_eq_mul_inv, mul_inv, div_eq_mul_inv]; ring
  rw [norm_mul]
  calc ‖-logDeriv riemannZeta (s + ((b : ℂ) + (y : ℂ) * I))‖ * ‖selbergKernel X ((b : ℂ) + (y : ℂ) * I)‖
      ≤ M_r * (((X ^ (2 * b) + X ^ b) / Real.log X) * (b ^ 2 + y ^ 2)⁻¹) :=
        mul_le_mul hld_bd hK_bd (norm_nonneg _) (tsum_nonneg fun _ => by positivity)
    _ = M_r * ((X ^ (2 * b) + X ^ b) / Real.log X) * (b ^ 2 + y ^ 2)⁻¹ := by ring

private lemma selberg_left_edge_bound (hRH : RiemannHypothesis) {M_left : ℝ} (hM_left : 0 ≤ M_left)
    (hlow_left : ∀ y ∈ Set.Icc (-10 : ℝ) 10, ‖logDeriv riemannZeta (-(1 / 2 : ℂ) + (y : ℂ) * I)‖ ≤ M_left)
    {X t η H : ℝ} (hX2 : 2 ≤ X) (ht : 10 ≤ t) (hη0 : 0 < η) (hH : t + 11 ≤ H) :
    let s : ℂ := ((1 / 2 + η : ℝ) : ℂ) + (t : ℂ) * I
    let a : ℝ := -(1 + η)
    ‖(2 * (Real.pi : ℂ))⁻¹ * ∫ y in (-H - t)..(H - t),
      (-logDeriv riemannZeta (s + ((a : ℂ) + (y : ℂ) * I))) * selbergKernel X ((a : ℂ) + (y : ℂ) * I)‖ ≤
      2 * (M_left + 12120 * 13) * Real.log (t + 2) := by
  dsimp only
  let s : ℂ := ((1 / 2 + η : ℝ) : ℂ) + (t : ℂ) * I
  let a : ℝ := -(1 + η)
  let c : ℝ := -H - t
  let d : ℝ := H - t
  have hX1 : 1 < X := by linarith
  have hX_pos : 0 < X := by linarith
  have hlogX_pos : 0 < Real.log X := Real.log_pos hX1
  have hlogX_ge : 1 / 2 ≤ Real.log X := by
    have h2 : Real.exp (1 / 2 : ℝ) ≤ 2 := by
      have hexp := Real.exp_bound (x := (1 / 2 : ℝ)) (by norm_num) (n := 2) (by norm_num)
      rw [Finset.sum_range_succ, Finset.sum_range_one] at hexp
      norm_num at hexp; linarith [(abs_le.mp hexp).2]
    have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
      calc (1 / 2 : ℝ) = Real.log (Real.exp (1 / 2)) := (Real.log_exp _).symm
        _ ≤ Real.log 2 := Real.log_le_log (Real.exp_pos _) h2
    exact hlog2.trans (Real.log_le_log (by norm_num) hX2)
  have hXlogX_ge : 1 ≤ X * Real.log X := by nlinarith
  have hlogt_ge : 1 ≤ Real.log (t + 2) := by
    have he : Real.exp 1 ≤ t + 2 := by linarith [Real.exp_one_lt_d9]
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log (t + 2) := Real.log_le_log (Real.exp_pos 1) he
  rw [norm_mul, norm_inv, norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos Real.pi_pos]
  have hcd : c ≤ d := by dsimp only [c, d]; linarith
  have h1_cont : Continuous (fun y : ℝ => (1 + y ^ 2)⁻¹) :=
    (continuous_const.add (continuous_pow 2)).inv₀ fun y => (by positivity : 1 + y ^ 2 ≠ 0)
  have h2_cont : Continuous (fun y : ℝ => Real.log (|y| + 2) / (1 + y ^ 2)) :=
    ((continuous_abs.add continuous_const).log fun y => by change |y| + 2 ≠ 0; linarith [abs_nonneg y]).div
      (continuous_const.add (continuous_pow 2)) fun y => (by positivity : 1 + y ^ 2 ≠ 0)
  have hg_cont : Continuous (fun y : ℝ =>
      (2 / (X * Real.log X)) * ((M_left + 12120 * Real.log (t + 2)) * (1 + y ^ 2)⁻¹ +
        12120 * (Real.log (|y| + 2) / (1 + y ^ 2)))) :=
    continuous_const.mul ((continuous_const.mul h1_cont).add (continuous_const.mul h2_cont))
  have hm := intervalIntegral.norm_integral_le_of_norm_le
    (f := fun y : ℝ => (-logDeriv riemannZeta (s + ((a : ℂ) + (y : ℂ) * I))) * selbergKernel X ((a : ℂ) + (y : ℂ) * I))
    (g := fun y : ℝ => (2 / (X * Real.log X)) * ((M_left + 12120 * Real.log (t + 2)) * (1 + y ^ 2)⁻¹ +
        12120 * (Real.log (|y| + 2) / (1 + y ^ 2))))
    hcd
    (Eventually.of_forall fun y _ => by
      have hsw : s + ((a : ℂ) + (y : ℂ) * I) = -(1 / 2 : ℂ) + ((t + y : ℝ) : ℂ) * I := by
        apply Complex.ext
        · simp [s, a]; ring
        · simp [s, a]
      have hld_le : ‖-logDeriv riemannZeta (s + ((a : ℂ) + (y : ℂ) * I))‖ ≤
          (M_left + 12120 * Real.log (t + 2)) + 12120 * Real.log (|y| + 2) := by
        rw [norm_neg, hsw]
        by_cases h10 : 10 ≤ |t + y|
        · have hle := zeta_logDeriv_left_edge hRH h10
          have hprod : |t + y| + 2 ≤ (t + 2) * (|y| + 2) := by
            have htri : |t + y| ≤ t + |y| := by
              calc |t + y| ≤ |t| + |y| := abs_add_le t y
                _ = t + |y| := by rw [abs_of_pos (by linarith)]
            nlinarith [abs_nonneg y]
          have hlog : Real.log (|t + y| + 2) ≤ Real.log (t + 2) + Real.log (|y| + 2) := by
            calc Real.log (|t + y| + 2) ≤ Real.log ((t + 2) * (|y| + 2)) :=
                  Real.log_le_log (by linarith [abs_nonneg (t + y)]) hprod
              _ = Real.log (t + 2) + Real.log (|y| + 2) :=
                  Real.log_mul (by linarith) (by linarith [abs_nonneg y])
          linarith
        · push Not at h10
          have hle := hlow_left (t + y) (abs_le.mp h10.le)
          have hl2 : 0 ≤ Real.log (|y| + 2) := Real.log_nonneg (by linarith [abs_nonneg y])
          linarith
      have hK_le : ‖selbergKernel X ((a : ℂ) + (y : ℂ) * I)‖ ≤ (2 / (X * Real.log X)) * (1 + y ^ 2)⁻¹ := by
        dsimp only [selbergKernel]
        rw [norm_div, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hlogX_pos]
        have hnum : ‖(X : ℂ) ^ (2 * ((a : ℂ) + (y : ℂ) * I)) - (X : ℂ) ^ ((a : ℂ) + (y : ℂ) * I)‖ ≤ 2 / X := by
          refine (norm_sub_le _ _).trans ?_
          rw [Complex.norm_cpow_eq_rpow_re_of_pos hX_pos, Complex.norm_cpow_eq_rpow_re_of_pos hX_pos]
          have hre2 : (2 * ((a : ℂ) + (y : ℂ) * I)).re = 2 * a := by simp
          have hre1 : ((a : ℂ) + (y : ℂ) * I).re = a := by simp
          rw [hre2, hre1]
          have h1 : X ^ (2 * a) ≤ X ^ (-1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hX1.le (by dsimp only [a]; linarith)
          have h2 : X ^ a ≤ X ^ (-1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hX1.le (by dsimp only [a]; linarith)
          rw [Real.rpow_neg_one] at h1 h2; rw [div_eq_mul_inv]; linarith
        have hsq : 1 + y ^ 2 ≤ ‖(a : ℂ) + (y : ℂ) * I‖ ^ 2 := by
          rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
          simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
            Complex.ofReal_im, Complex.I_im, mul_zero, sub_zero, add_zero, Complex.add_im,
            Complex.mul_im, mul_one, zero_add]
          dsimp only [a]; nlinarith
        calc _ ≤ (2 / X) / ((1 + y ^ 2) * Real.log X) :=
              div_le_div₀ (by positivity) hnum (by positivity) (mul_le_mul_of_nonneg_right hsq hlogX_pos.le)
          _ = (2 / (X * Real.log X)) * (1 + y ^ 2)⁻¹ := by
              rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, mul_inv, mul_inv]; ring
      rw [norm_mul]
      have hlog_nn : 0 ≤ Real.log (|y| + 2) := Real.log_nonneg (by linarith [abs_nonneg y])
      calc ‖-logDeriv riemannZeta (s + ((a : ℂ) + (y : ℂ) * I))‖ * ‖selbergKernel X ((a : ℂ) + (y : ℂ) * I)‖
          ≤ ((M_left + 12120 * Real.log (t + 2)) + 12120 * Real.log (|y| + 2)) *
            ((2 / (X * Real.log X)) * (1 + y ^ 2)⁻¹) :=
            mul_le_mul hld_le hK_le (norm_nonneg _) (by positivity)
        _ = _ := by ring)
    (hg_cont.intervalIntegrable (μ := volume) c d)
  let M_int : ℝ := H + t
  have hM_int_pos : 0 ≤ M_int := by dsimp only [M_int]; linarith
  have hg_nn : ∀ y : ℝ, 0 ≤ (2 / (X * Real.log X)) *
      ((M_left + 12120 * Real.log (t + 2)) * (1 + y ^ 2)⁻¹ +
        12120 * (Real.log (|y| + 2) / (1 + y ^ 2))) := fun y => by
    have h1 : 0 ≤ Real.log (|y| + 2) := Real.log_nonneg (by linarith [abs_nonneg y])
    positivity
  have henlarge : (∫ y in c..d, (2 / (X * Real.log X)) *
        ((M_left + 12120 * Real.log (t + 2)) * (1 + y ^ 2)⁻¹ +
          12120 * (Real.log (|y| + 2) / (1 + y ^ 2)))) ≤
      ∫ y in (-M_int)..M_int, (2 / (X * Real.log X)) *
        ((M_left + 12120 * Real.log (t + 2)) * (1 + y ^ 2)⁻¹ +
          12120 * (Real.log (|y| + 2) / (1 + y ^ 2))) := by
    have h1 : -M_int = c := by dsimp only [M_int, c]; ring
    have h2 : d ≤ M_int := by dsimp only [M_int, d]; linarith
    rw [h1, ← intervalIntegral.integral_add_adjacent_intervals
      (hg_cont.intervalIntegrable (μ := volume) c d) (hg_cont.intervalIntegrable d M_int)]
    have htail_nn : 0 ≤ ∫ y in d..M_int, (2 / (X * Real.log X)) *
        ((M_left + 12120 * Real.log (t + 2)) * (1 + y ^ 2)⁻¹ +
          12120 * (Real.log (|y| + 2) / (1 + y ^ 2))) :=
      intervalIntegral.integral_nonneg h2 fun y _ => hg_nn y
    linarith
  have henlarge_rhs : (∫ y in (-M_int)..M_int, (2 / (X * Real.log X)) *
        ((M_left + 12120 * Real.log (t + 2)) * (1 + y ^ 2)⁻¹ +
          12120 * (Real.log (|y| + 2) / (1 + y ^ 2)))) =
      (2 / (X * Real.log X)) *
        ((M_left + 12120 * Real.log (t + 2)) * (∫ y in (-M_int)..M_int, (1 + y ^ 2)⁻¹) +
          12120 * (∫ y in (-M_int)..M_int, Real.log (|y| + 2) / (1 + y ^ 2))) := by
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_add ((h1_cont.intervalIntegrable _ _).const_mul _)
        ((h2_cont.intervalIntegrable _ _).const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  have hint1 : (∫ y in (-M_int)..M_int, (1 + y ^ 2)⁻¹) ≤ Real.pi := by
    simpa using integral_inv_add_sq_le (A := 1) (H := M_int) zero_lt_one hM_int_pos
  have hint2 : (∫ y in (-M_int)..M_int, Real.log (|y| + 2) / (1 + y ^ 2)) ≤ 12 :=
    integral_log_add_two_div_one_add_sq hM_int_pos
  have h12_pi : (12 : ℝ) ≤ 6 * Real.pi := by linarith [Real.two_le_pi]
  have hbd_big : (2 * Real.pi)⁻¹ * ((2 / (X * Real.log X)) *
      ((M_left + 12120 * Real.log (t + 2)) * Real.pi + 12120 * (6 * Real.pi))) ≤
      2 * (M_left + 12120 * 13) * Real.log (t + 2) := by
    have hrew : (2 * Real.pi)⁻¹ * ((2 / (X * Real.log X)) *
        ((M_left + 12120 * Real.log (t + 2)) * Real.pi + 12120 * (6 * Real.pi))) =
        (M_left + 12120 * Real.log (t + 2) + 12120 * 6) / (X * Real.log X) := by
      field_simp [Real.pi_ne_zero, hX_pos.ne', hlogX_pos.ne']
    rw [hrew]
    have hdiv : (M_left + 12120 * Real.log (t + 2) + 12120 * 6) / (X * Real.log X) ≤
        M_left + 12120 * Real.log (t + 2) + 12120 * 6 :=
      div_le_self (by positivity) hXlogX_ge
    nlinarith
  have hcomb : ‖∫ y in c..d, (-logDeriv riemannZeta (s + ((a : ℂ) + (y : ℂ) * I))) *
        selbergKernel X ((a : ℂ) + (y : ℂ) * I)‖ ≤
      (2 / (X * Real.log X)) * ((M_left + 12120 * Real.log (t + 2)) * Real.pi + 12120 * (6 * Real.pi)) := by
    refine ((hm.trans henlarge).trans_eq henlarge_rhs).trans ?_
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have h1 : (M_left + 12120 * Real.log (t + 2)) * (∫ y in (-M_int)..M_int, (1 + y ^ 2)⁻¹) ≤
        (M_left + 12120 * Real.log (t + 2)) * Real.pi :=
      mul_le_mul_of_nonneg_left hint1 (by positivity)
    linarith
  exact (mul_le_mul_of_nonneg_left hcomb (by positivity)).trans hbd_big

private lemma selberg_horiz_edge_bound {X t η H : ℝ}
    (hX1 : 1 < X) (ht : 10 ≤ t) (hη0 : 0 < η) (hη1 : η ≤ 1 / 2) (hH : t + 11 ≤ H)
    (hH_bd : ∀ x ∈ Set.Icc (-(1 / 2 : ℝ)) 2,
      ‖logDeriv riemannZeta ((x : ℂ) + (H : ℂ) * I)‖ ≤
        12000 * Real.log (H + 3) + 8000 * (Real.log (H + 3)) ^ 2)
    {sgn : ℝ} (hsgn : sgn = 1 ∨ sgn = -1) :
    let s : ℂ := ((1 / 2 + η : ℝ) : ℂ) + (t : ℂ) * I
    let a : ℝ := -(1 + η)
    let b : ℝ := 3 / 2 - η
    ‖(2 * (Real.pi : ℂ) * I)⁻¹ * ∫ x in a..b,
      (-logDeriv riemannZeta (s + ((x : ℂ) + ((sgn * H - t : ℝ) : ℂ) * I))) *
        selbergKernel X ((x : ℂ) + ((sgn * H - t : ℝ) : ℂ) * I)‖ ≤
      (5 / (4 * Real.pi)) * (12000 * Real.log (H + 3) + 8000 * (Real.log (H + 3)) ^ 2) *
        ((X ^ 4 + X ^ 2) / Real.log X) / (H - t) ^ 2 := by
  dsimp only
  let s : ℂ := ((1 / 2 + η : ℝ) : ℂ) + (t : ℂ) * I
  let a : ℝ := -(1 + η)
  let b : ℝ := 3 / 2 - η
  have hX_pos : 0 < X := zero_lt_one.trans hX1
  have hlogX_pos : 0 < Real.log X := Real.log_pos hX1
  rw [norm_mul, norm_inv, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos Real.pi_pos, Complex.norm_I, mul_one]
  have hba : a ≤ b := by dsimp only [a, b]; linarith
  have hm := intervalIntegral.norm_integral_le_of_norm_le
    (f := fun x : ℝ => (-logDeriv riemannZeta (s + ((x : ℂ) + ((sgn * H - t : ℝ) : ℂ) * I))) *
      selbergKernel X ((x : ℂ) + ((sgn * H - t : ℝ) : ℂ) * I))
    (g := fun _ : ℝ => (12000 * Real.log (H + 3) + 8000 * (Real.log (H + 3)) ^ 2) *
      ((X ^ 4 + X ^ 2) / Real.log X) / (H - t) ^ 2)
    hba
    (Eventually.of_forall fun x hx => by
      have hxb : x ∈ Set.Icc a b := ⟨hx.1.le, hx.2⟩
      have hu_mem : (1 / 2 + η + x) ∈ Set.Icc (-(1 / 2 : ℝ)) 2 := by
        dsimp only [a, b] at hxb; constructor <;> linarith [hxb.1, hxb.2]
      have hsw : s + ((x : ℂ) + ((sgn * H - t : ℝ) : ℂ) * I) =
          ((1 / 2 + η + x : ℝ) : ℂ) + ((sgn * H : ℝ) : ℂ) * I := by
        apply Complex.ext <;> simp [s]
      have hld_le : ‖-logDeriv riemannZeta (s + ((x : ℂ) + ((sgn * H - t : ℝ) : ℂ) * I))‖ ≤
          12000 * Real.log (H + 3) + 8000 * (Real.log (H + 3)) ^ 2 := by
        rw [norm_neg, hsw]
        rcases hsgn with rfl | rfl
        · simpa using hH_bd _ hu_mem
        · have hconj : ((1 / 2 + η + x : ℝ) : ℂ) + ((-1 * H : ℝ) : ℂ) * I =
              starRingEnd ℂ (((1 / 2 + η + x : ℝ) : ℂ) + (H : ℂ) * I) := by
            apply Complex.ext <;> simp
          have hne1 : ((1 / 2 + η + x : ℝ) : ℂ) + (H : ℂ) * I ≠ 1 := fun h => by
            have := congrArg Complex.im h; simp at this; linarith
          rw [hconj, norm_logDeriv_riemannZeta_conj hne1]
          exact hH_bd _ hu_mem
      have hK_le : ‖selbergKernel X ((x : ℂ) + ((sgn * H - t : ℝ) : ℂ) * I)‖ ≤
          ((X ^ 4 + X ^ 2) / Real.log X) / (H - t) ^ 2 := by
        dsimp only [selbergKernel]
        rw [norm_div, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hlogX_pos]
        have hnum : ‖(X : ℂ) ^ (2 * ((x : ℂ) + ((sgn * H - t : ℝ) : ℂ) * I)) -
            (X : ℂ) ^ ((x : ℂ) + ((sgn * H - t : ℝ) : ℂ) * I)‖ ≤ X ^ 4 + X ^ 2 := by
          refine (norm_sub_le _ _).trans ?_
          rw [Complex.norm_cpow_eq_rpow_re_of_pos hX_pos, Complex.norm_cpow_eq_rpow_re_of_pos hX_pos]
          have hre2 : (2 * ((x : ℂ) + ((sgn * H - t : ℝ) : ℂ) * I)).re = 2 * x := by simp
          have hre1 : ((x : ℂ) + ((sgn * H - t : ℝ) : ℂ) * I).re = x := by simp
          rw [hre2, hre1]
          have hx2 : x ≤ 2 := by dsimp only [b] at hxb; linarith [hxb.2]
          have hr1 : X ^ (2 * x) ≤ X ^ (4 : ℝ) := Real.rpow_le_rpow_of_exponent_le hX1.le (by linarith)
          have hr2 : X ^ x ≤ X ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hX1.le (by linarith)
          norm_cast at hr1 hr2; linarith
        have hsq : (H - t) ^ 2 ≤ ‖(x : ℂ) + ((sgn * H - t : ℝ) : ℂ) * I‖ ^ 2 := by
          rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
          simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
            Complex.ofReal_im, Complex.I_im, mul_zero, sub_zero, add_zero, Complex.add_im,
            Complex.mul_im, mul_one, zero_add]
          rcases hsgn with rfl | rfl <;> nlinarith
        have hHt_pos : 0 < H - t := by linarith
        calc _ ≤ (X ^ 4 + X ^ 2) / ((H - t) ^ 2 * Real.log X) :=
              div_le_div₀ (by positivity) hnum (by positivity)
                (mul_le_mul_of_nonneg_right hsq hlogX_pos.le)
          _ = ((X ^ 4 + X ^ 2) / Real.log X) / (H - t) ^ 2 := by
              rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, mul_inv]; ring
      rw [norm_mul]
      have hlog_nn : 0 ≤ Real.log (H + 3) := Real.log_nonneg (by linarith)
      calc ‖-logDeriv riemannZeta (s + ((x : ℂ) + ((sgn * H - t : ℝ) : ℂ) * I))‖ *
            ‖selbergKernel X ((x : ℂ) + ((sgn * H - t : ℝ) : ℂ) * I)‖
          ≤ (12000 * Real.log (H + 3) + 8000 * (Real.log (H + 3)) ^ 2) *
            (((X ^ 4 + X ^ 2) / Real.log X) / (H - t) ^ 2) :=
            mul_le_mul hld_le hK_le (norm_nonneg _) (by positivity)
        _ = _ := by ring)
    (continuous_const.intervalIntegrable (μ := volume) a b)
  rw [intervalIntegral.integral_const, smul_eq_mul] at hm
  have hba_eq : b - a = 5 / 2 := by dsimp only [a, b]; ring
  rw [hba_eq] at hm
  calc (2 * Real.pi)⁻¹ * ‖∫ x in a..b, (-logDeriv riemannZeta (s + ((x : ℂ) + ((sgn * H - t : ℝ) : ℂ) * I))) *
        selbergKernel X ((x : ℂ) + ((sgn * H - t : ℝ) : ℂ) * I)‖
      ≤ (2 * Real.pi)⁻¹ * (5 / 2 * ((12000 * Real.log (H + 3) + 8000 * (Real.log (H + 3)) ^ 2) *
          ((X ^ 4 + X ^ 2) / Real.log X) / (H - t) ^ 2)) :=
        mul_le_mul_of_nonneg_left hm (by positivity)
    _ = _ := by ring

private lemma selberg_zero_sum_bound (hRH : RiemannHypothesis) {N₀ : ℝ} (hN₀ : 0 ≤ N₀)
    (htail : ∀ t η H : ℝ, 10 ≤ t → 0 < η → t + 11 ≤ H →
      let R := (Set.Icc (-(1 / 2 : ℝ)) 2) ×ℂ (Set.Icc (-H) H)
      have hR : IsCompact R := isCompact_Icc.reProdIm isCompact_Icc
      let S_R := hR.inter_riemannZetaZeros_finite.toFinset
      let Z_loc := (isCompact_closedBall ((2 : ℂ) + (t : ℂ) * I) 3).inter_riemannZetaZeros_finite.toFinset
      (∑ ρ ∈ S_R \ Z_loc, (analyticOrderNatAt riemannZeta ρ : ℝ) * (η ^ 2 + (t - ρ.im) ^ 2)⁻¹) ≤
        N₀ + 120 * Real.log (t + 2))
    {X t η H : ℝ} (hX2 : 2 ≤ X) (ht : 10 ≤ t) (hη0 : 0 < η) (hH : t + 11 ≤ H) :
    let s : ℂ := ((1 / 2 + η : ℝ) : ℂ) + (t : ℂ) * I
    let R := (Set.Icc (-(1 / 2 : ℝ)) 2) ×ℂ (Set.Icc (-H) H)
    have hR : IsCompact R := isCompact_Icc.reProdIm isCompact_Icc
    let S_R := hR.inter_riemannZetaZeros_finite.toFinset
    (∑ ρ ∈ S_R, (analyticOrderNatAt riemannZeta ρ : ℝ) * ‖selbergKernel X (ρ - s)‖) ≤
      ((X ^ (-2 * η) + X ^ (-η)) / (η * Real.log X)) * localPoissonSum t η +
      4 * (N₀ + 120) * Real.log (t + 2) := by
  dsimp only
  let s : ℂ := ((1 / 2 + η : ℝ) : ℂ) + (t : ℂ) * I
  let R := (Set.Icc (-(1 / 2 : ℝ)) 2) ×ℂ (Set.Icc (-H) H)
  have hR : IsCompact R := isCompact_Icc.reProdIm isCompact_Icc
  let S_R := hR.inter_riemannZetaZeros_finite.toFinset
  let Z_loc := (isCompact_closedBall ((2 : ℂ) + (t : ℂ) * I) 3).inter_riemannZetaZeros_finite.toFinset
  have hX1 : 1 < X := by linarith
  have hX_pos : 0 < X := by linarith
  have hlogX_pos : 0 < Real.log X := Real.log_pos hX1
  have hlogX_ge : 1 / 2 ≤ Real.log X := by
    have h2 : Real.exp (1 / 2 : ℝ) ≤ 2 := by
      have hexp := Real.exp_bound (x := (1 / 2 : ℝ)) (by norm_num) (n := 2) (by norm_num)
      rw [Finset.sum_range_succ, Finset.sum_range_one] at hexp
      norm_num at hexp; linarith [(abs_le.mp hexp).2]
    have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
      calc (1 / 2 : ℝ) = Real.log (Real.exp (1 / 2)) := (Real.log_exp _).symm
        _ ≤ Real.log 2 := Real.log_le_log (Real.exp_pos _) h2
    exact hlog2.trans (Real.log_le_log (by norm_num) hX2)
  have hlogt_ge : 1 ≤ Real.log (t + 2) := by
    have he : Real.exp 1 ≤ t + 2 := by linarith [Real.exp_one_lt_d9]
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log (t + 2) := Real.log_le_log (Real.exp_pos 1) he
  have hK_zero : ∀ ρ ∈ S_R, ‖selbergKernel X (ρ - s)‖ ≤
      ((X ^ (-2 * η) + X ^ (-η)) / Real.log X) * (η ^ 2 + (t - ρ.im) ^ 2)⁻¹ := fun ρ hρ => by
    have hmem : ρ ∈ R ∧ riemannZeta ρ = 0 := by
      have h := (Set.Finite.mem_toFinset hR.inter_riemannZetaZeros_finite).mp hρ
      exact ⟨h.1, h.2⟩
    have hre : ρ.re = 1 / 2 := rh_zero_re_eq_half hRH hmem.2 (by linarith [hmem.1.1.1])
    dsimp only [selbergKernel]
    rw [norm_div, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hlogX_pos]
    have hnum : ‖(X : ℂ) ^ (2 * (ρ - s)) - (X : ℂ) ^ (ρ - s)‖ ≤ X ^ (-2 * η) + X ^ (-η) := by
      refine (norm_sub_le _ _).trans_eq ?_
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hX_pos, Complex.norm_cpow_eq_rpow_re_of_pos hX_pos]
      have hre2 : (2 * (ρ - s)).re = -2 * η := by simp [s, hre]
      have hre1 : (ρ - s).re = -η := by simp [s, hre]
      rw [hre2, hre1]
    have hsq : ‖ρ - s‖ ^ 2 = η ^ 2 + (t - ρ.im) ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      simp only [Complex.sub_re, Complex.sub_im, s, hre, Complex.add_re, Complex.ofReal_re,
        Complex.mul_re, Complex.I_re, Complex.ofReal_im, Complex.I_im, mul_zero, sub_zero,
        add_zero, Complex.add_im, Complex.mul_im, mul_one, zero_add]
      ring
    rw [hsq]
    calc _ ≤ (X ^ (-2 * η) + X ^ (-η)) / ((η ^ 2 + (t - ρ.im) ^ 2) * Real.log X) :=
          div_le_div_of_nonneg_right hnum (by positivity)
      _ = ((X ^ (-2 * η) + X ^ (-η)) / Real.log X) * (η ^ 2 + (t - ρ.im) ^ 2)⁻¹ := by
          rw [div_eq_mul_inv, mul_inv, div_eq_mul_inv]; ring
  have h1 : (∑ ρ ∈ S_R, (analyticOrderNatAt riemannZeta ρ : ℝ) * ‖selbergKernel X (ρ - s)‖) ≤
      ((X ^ (-2 * η) + X ^ (-η)) / Real.log X) *
        (∑ ρ ∈ S_R, (analyticOrderNatAt riemannZeta ρ : ℝ) * (η ^ 2 + (t - ρ.im) ^ 2)⁻¹) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun ρ hρ => ?_
    calc (analyticOrderNatAt riemannZeta ρ : ℝ) * ‖selbergKernel X (ρ - s)‖
        ≤ (analyticOrderNatAt riemannZeta ρ : ℝ) *
            (((X ^ (-2 * η) + X ^ (-η)) / Real.log X) * (η ^ 2 + (t - ρ.im) ^ 2)⁻¹) :=
          mul_le_mul_of_nonneg_left (hK_zero ρ hρ) (Nat.cast_nonneg _)
      _ = _ := by ring
  have hsplit : (∑ ρ ∈ S_R, (analyticOrderNatAt riemannZeta ρ : ℝ) * (η ^ 2 + (t - ρ.im) ^ 2)⁻¹) =
      (∑ ρ ∈ S_R.filter (· ∈ Z_loc), (analyticOrderNatAt riemannZeta ρ : ℝ) * (η ^ 2 + (t - ρ.im) ^ 2)⁻¹) +
      (∑ ρ ∈ S_R.filter (· ∉ Z_loc), (analyticOrderNatAt riemannZeta ρ : ℝ) * (η ^ 2 + (t - ρ.im) ^ 2)⁻¹) :=
    (Finset.sum_filter_add_sum_filter_not S_R (· ∈ Z_loc) _).symm
  have hloc_le : (∑ ρ ∈ S_R.filter (· ∈ Z_loc), (analyticOrderNatAt riemannZeta ρ : ℝ) * (η ^ 2 + (t - ρ.im) ^ 2)⁻¹) ≤
      η⁻¹ * localPoissonSum t η := by
    have hsub : S_R.filter (· ∈ Z_loc) ⊆ Z_loc := fun ρ hρ => (Finset.mem_filter.mp hρ).2
    refine (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity).trans_eq ?_
    dsimp only [localPoissonSum, Z_loc]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun ρ _ => by field_simp [hη0.ne']
  have htail_le : (∑ ρ ∈ S_R.filter (· ∉ Z_loc), (analyticOrderNatAt riemannZeta ρ : ℝ) * (η ^ 2 + (t - ρ.im) ^ 2)⁻¹) ≤
      N₀ + 120 * Real.log (t + 2) := by
    have heq : S_R.filter (· ∉ Z_loc) = S_R \ Z_loc := by
      ext ρ; simp only [Finset.mem_filter, Finset.mem_sdiff]
    rw [heq]; exact htail t η H ht hη0 hH
  have hpref_le : (X ^ (-2 * η) + X ^ (-η)) / Real.log X ≤ 4 := by
    have hx1 : X ^ (-2 * η) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hX1.le (by linarith)
    have hx2 : X ^ (-η) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hX1.le (by linarith)
    calc (X ^ (-2 * η) + X ^ (-η)) / Real.log X ≤ 2 / (1 / 2) :=
          div_le_div₀ (by norm_num) (by linarith) (by norm_num) hlogX_ge
      _ = 4 := by norm_num
  have hpref_nn : 0 ≤ (X ^ (-2 * η) + X ^ (-η)) / Real.log X := by positivity
  have hN0_nn : 0 ≤ N₀ + 120 * Real.log (t + 2) :=
    le_trans (Finset.sum_nonneg fun _ _ => by positivity) htail_le
  calc (∑ ρ ∈ S_R, (analyticOrderNatAt riemannZeta ρ : ℝ) * ‖selbergKernel X (ρ - s)‖)
      ≤ ((X ^ (-2 * η) + X ^ (-η)) / Real.log X) * (η⁻¹ * localPoissonSum t η + (N₀ + 120 * Real.log (t + 2))) := by
        rw [hsplit] at h1
        exact h1.trans (mul_le_mul_of_nonneg_left (by linarith) hpref_nn)
    _ = ((X ^ (-2 * η) + X ^ (-η)) / (η * Real.log X)) * localPoissonSum t η +
        ((X ^ (-2 * η) + X ^ (-η)) / Real.log X) * (N₀ + 120 * Real.log (t + 2)) := by
        field_simp [hη0.ne', hlogX_pos.ne']
    _ ≤ ((X ^ (-2 * η) + X ^ (-η)) / (η * Real.log X)) * localPoissonSum t η +
        4 * (N₀ + 120) * Real.log (t + 2) := by
        have h2 : ((X ^ (-2 * η) + X ^ (-η)) / Real.log X) * (N₀ + 120 * Real.log (t + 2)) ≤
            4 * (N₀ + 120) * Real.log (t + 2) := by
          calc _ ≤ 4 * (N₀ + 120 * Real.log (t + 2)) :=
                mul_le_mul_of_nonneg_right hpref_le hN0_nn
            _ ≤ 4 * (N₀ + 120) * Real.log (t + 2) := by nlinarith
        linarith

private lemma selberg_explicit_bound (hRH : RiemannHypothesis) :
    ∃ C_sel : ℝ, 0 ≤ C_sel ∧ ∀ X : ℝ, 2 ≤ X → ∀ t η : ℝ, 10 ≤ t → 0 < η → η ≤ 1 / 2 →
      let s : ℂ := ((1 / 2 + η : ℝ) : ℂ) + (t : ℂ) * I
      ‖logDeriv riemannZeta s‖ ≤
        ‖∑ n ∈ Finset.Icc 1 ⌊X ^ 2⌋₊, (selbergWeight X n : ℂ) * (n : ℂ) ^ (-s)‖ +
        2 * X / (t ^ 2 * Real.log X) +
        ((X ^ (-2 * η) + X ^ (-η)) / (η * Real.log X)) * localPoissonSum t η +
        C_sel * Real.log (t + 2) := by
  obtain ⟨M_left, hM_left, hlow_left⟩ := zeta_logDeriv_low_left_bound hRH
  obtain ⟨N₀, hN₀, htail⟩ := zero_tail_sum_bound hRH
  refine ⟨2 * (M_left + 12120 * 13) + 4 * (N₀ + 120), by positivity, ?_⟩
  intro X hX2 t η ht hη0 hη1
  dsimp only
  let s : ℂ := ((1 / 2 + η : ℝ) : ℂ) + (t : ℂ) * I
  let a : ℝ := -(1 + η)
  let b : ℝ := 3 / 2 - η
  let F : ℂ → ℂ := fun w => (-logDeriv riemannZeta (s + w)) * selbergKernel X w
  have hX1 : 1 < X := by linarith
  have hX_pos : 0 < X := by linarith
  have hlogX_pos : 0 < Real.log X := Real.log_pos hX1
  have hgood : ∀ n : ℕ, ∃ H ∈ Set.Icc ((n : ℝ) + 11) ((n : ℝ) + 12),
      (∀ x ∈ Set.Icc (-(1 / 2 : ℝ)) 2, riemannZeta ((x : ℂ) + (H : ℂ) * I) ≠ 0) ∧
      (∀ x ∈ Set.Icc (-(1 / 2 : ℝ)) 2,
        ‖logDeriv riemannZeta ((x : ℂ) + (H : ℂ) * I)‖ ≤
          12000 * Real.log (H + 3) + 8000 * (Real.log (H + 3)) ^ 2) := fun n => by
    have hge11 : (11 : ℝ) ≤ |((n : ℝ) + 11)| := by
      rw [abs_of_pos (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) n]
    obtain ⟨H, hH_mem, hH_all⟩ := zeta_logDeriv_good_height hge11
    refine ⟨H, ⟨hH_mem.1, by linarith [hH_mem.2]⟩, fun x hx => (hH_all x hx).1, fun x hx => (hH_all x hx).2.trans ?_⟩
    have hle : |((n : ℝ) + 11)| + 3 ≤ H + 3 := by
      rw [abs_of_pos (by positivity)]; linarith [hH_mem.1]
    have hlog_le : Real.log (|((n : ℝ) + 11)| + 3) ≤ Real.log (H + 3) :=
      Real.log_le_log (by positivity) hle
    have hlog_nn : 0 ≤ Real.log (|((n : ℝ) + 11)| + 3) := Real.log_nonneg (by linarith [abs_nonneg ((n : ℝ) + 11)])
    nlinarith
  choose Hseq hH_mem hH_nz hH_bd using hgood
  have hright_int : Integrable (fun y : ℝ => F ((b : ℂ) + (y : ℂ) * I)) volume :=
    selberg_right_edge_integrable hX1 hη0 hη1
  let RHS_n : ℕ → ℝ := fun n =>
    ‖(2 * (Real.pi : ℂ))⁻¹ * ∫ y in (-Hseq n - t)..(Hseq n - t), F ((b : ℂ) + (y : ℂ) * I)‖ +
    (5 / (2 * Real.pi)) * (12000 * Real.log (Hseq n + 3) + 8000 * (Real.log (Hseq n + 3)) ^ 2) *
      ((X ^ 4 + X ^ 2) / Real.log X) / (Hseq n - t) ^ 2 +
    2 * X / (t ^ 2 * Real.log X) +
    ((X ^ (-2 * η) + X ^ (-η)) / (η * Real.log X)) * localPoissonSum t η +
    (2 * (M_left + 12120 * 13) + 4 * (N₀ + 120)) * Real.log (t + 2)
  have hRHS_lim : Tendsto RHS_n atTop (𝓝 (
      ‖∑ n ∈ Finset.Icc 1 ⌊X ^ 2⌋₊, (selbergWeight X n : ℂ) * (n : ℂ) ^ (-s)‖ +
      0 +
      2 * X / (t ^ 2 * Real.log X) +
      ((X ^ (-2 * η) + X ^ (-η)) / (η * Real.log X)) * localPoissonSum t η +
      (2 * (M_left + 12120 * 13) + 4 * (N₀ + 120)) * Real.log (t + 2))) := by
    have hH_atTop : Tendsto Hseq atTop atTop :=
      tendsto_atTop_mono (fun n => (hH_mem n).1) (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have h1 : Tendsto (fun n : ℕ => ‖(2 * (Real.pi : ℂ))⁻¹ * ∫ y in (-Hseq n - t)..(Hseq n - t), F ((b : ℂ) + (y : ℂ) * I)‖)
        atTop (𝓝 ‖∑ n ∈ Finset.Icc 1 ⌊X ^ 2⌋₊, (selbergWeight X n : ℂ) * (n : ℂ) ^ (-s)‖) := by
      have hlo : Tendsto (fun n : ℕ => -Hseq n - t) atTop atBot :=
        (tendsto_neg_atTop_atBot.comp hH_atTop).atBot_add tendsto_const_nhds
      have hhi : Tendsto (fun n : ℕ => Hseq n - t) atTop atTop :=
        hH_atTop.atTop_add tendsto_const_nhds
      have hint := ((intervalIntegral_tendsto_integral hright_int hlo hhi).const_mul (2 * (Real.pi : ℂ))⁻¹).norm
      have hs_eq := selberg_right_edge hX1 (s := s) (by simp [s]; linarith) (by simp [s]; linarith)
      have hb_eq : b = 2 - s.re := by simp [s, b]; ring
      have hrew : (2 * (Real.pi : ℂ))⁻¹ * ∫ y : ℝ, F ((b : ℂ) + (y : ℂ) * I) =
          ∑ n ∈ Finset.Icc 1 ⌊X ^ 2⌋₊, (selbergWeight X n : ℂ) * (n : ℂ) ^ (-s) := by
        rw [← hs_eq, ← hb_eq]
        congr 1; refine integral_congr_ae (Eventually.of_forall fun y => ?_)
        dsimp only [F]; rw [← add_assoc s (b : ℂ) ((y : ℂ) * I)]
      rwa [hrew] at hint
    have h2 : Tendsto (fun n : ℕ =>
        (5 / (2 * Real.pi)) * (12000 * Real.log (Hseq n + 3) + 8000 * (Real.log (Hseq n + 3)) ^ 2) *
          ((X ^ 4 + X ^ 2) / Real.log X) / (Hseq n - t) ^ 2) atTop (𝓝 0) := by
      have hsq : Tendsto (fun u : ℝ => (12000 * Real.log (u + 3) + 8000 * (Real.log (u + 3)) ^ 2) / (u - t) ^ 2)
          atTop (𝓝 0) := by
        have hdom : Tendsto (fun u : ℝ => (12000 * (2 * Real.sqrt (u + 1)) + 8000 * (4 * (u + 1))) / (u - t) ^ 2)
            atTop (𝓝 0) := by
          have ha : Tendsto (fun u : ℝ => 24000 * Real.sqrt (u + 1) / (u - t) ^ 2) atTop (𝓝 0) := by
            refine squeeze_zero' ?_ ?_ (tendsto_const_nhds.div_atTop (tendsto_id.atTop_add (tendsto_const_nhds (x := -t))) :
              Tendsto (fun u : ℝ => 96000 / (u - t)) atTop (𝓝 0))
            · filter_upwards [eventually_ge_atTop (t + 2)] with u hu; positivity
            · filter_upwards [eventually_ge_atTop (2 * t + 4)] with u hu
              have hu_t : 0 < u - t := by linarith
              have hsq_le : Real.sqrt (u + 1) ≤ u + 1 := by
                have h2 : u + 1 ≤ (u + 1) ^ 2 := by nlinarith
                calc Real.sqrt (u + 1) ≤ Real.sqrt ((u + 1) ^ 2) := Real.sqrt_le_sqrt h2
                  _ = u + 1 := Real.sqrt_sq (by linarith)
              calc 24000 * Real.sqrt (u + 1) / (u - t) ^ 2
                  ≤ 24000 * (4 * (u - t)) / (u - t) ^ 2 :=
                    div_le_div_of_nonneg_right (by linarith) (by positivity)
                _ = 96000 / (u - t) := by field_simp [hu_t.ne']; ring
          have hb : Tendsto (fun u : ℝ => 32000 * (u + 1) / (u - t) ^ 2) atTop (𝓝 0) := by
            refine squeeze_zero' ?_ ?_ (tendsto_const_nhds.div_atTop (tendsto_id.atTop_add (tendsto_const_nhds (x := -t))) :
              Tendsto (fun u : ℝ => 128000 / (u - t)) atTop (𝓝 0))
            · filter_upwards [eventually_ge_atTop (t + 2)] with u hu
              have hu_t : 0 < u - t := by linarith
              have hu1 : 0 ≤ u + 1 := by linarith
              positivity
            · filter_upwards [eventually_ge_atTop (2 * t + 4)] with u hu
              have hu_t : 0 < u - t := by linarith
              calc 32000 * (u + 1) / (u - t) ^ 2
                  ≤ 32000 * (4 * (u - t)) / (u - t) ^ 2 :=
                    div_le_div_of_nonneg_right (by linarith) (by positivity)
                _ = 128000 / (u - t) := by field_simp [hu_t.ne']; ring
          have hab := ha.add hb
          simp only [add_zero] at hab
          refine hab.congr' ?_
          filter_upwards [eventually_ge_atTop (t + 2)] with u hu
          have hu_t : u - t ≠ 0 := by linarith
          field_simp [hu_t]; ring
        refine squeeze_zero' ?_ ?_ hdom
        · filter_upwards [eventually_ge_atTop (t + 2)] with u hu
          have hlog : 0 ≤ Real.log (u + 3) := Real.log_nonneg (by linarith)
          positivity
        · filter_upwards [eventually_ge_atTop (t + 2)] with u hu
          have hlog_le : Real.log (u + 3) ≤ 2 * Real.sqrt (u + 1) := by
            have := log_add_two_le_two_sqrt (x := u + 1) (by linarith)
            rwa [show u + 1 + 2 = u + 3 by ring] at this
          have hlog_nn : 0 ≤ Real.log (u + 3) := Real.log_nonneg (by linarith)
          have hsq_le : (Real.log (u + 3)) ^ 2 ≤ 4 * (u + 1) := by
            have h1 : (Real.log (u + 3)) ^ 2 ≤ (2 * Real.sqrt (u + 1)) ^ 2 := by nlinarith
            have h2 : (2 * Real.sqrt (u + 1)) ^ 2 = 4 * (u + 1) := by
              rw [mul_pow, Real.sq_sqrt (by linarith)]; ring
            linarith
          exact div_le_div_of_nonneg_right (by linarith) (by positivity)
      have hmul := (hsq.comp hH_atTop).const_mul ((5 / (2 * Real.pi)) * ((X ^ 4 + X ^ 2) / Real.log X))
      simp only [mul_zero] at hmul
      refine hmul.congr fun n => ?_
      dsimp only [Function.comp_def]; ring
    exact (((h1.add h2).add tendsto_const_nhds).add tendsto_const_nhds).add tendsto_const_nhds
  have hev_le : ∀ᶠ n : ℕ in atTop, ‖logDeriv riemannZeta s‖ ≤ RHS_n n := by
    filter_upwards [eventually_ge_atTop (⌈t⌉₊ + 1)] with n hn
    set H : ℝ := Hseq n
    have hH_ge : t + 11 ≤ H := by
      have h1 : t ≤ (n : ℝ) := (Nat.le_ceil t).trans (by exact_mod_cast (by omega : ⌈t⌉₊ ≤ n))
      linarith [(hH_mem n).1]
    have hcid := selberg_contour_identity hRH hX1 ht hη0 hη1 hH_ge (hH_nz n)
    dsimp only at hcid
    let c : ℝ := -H - t
    let d : ℝ := H - t
    let R := (Set.Icc (-(1 / 2 : ℝ)) 2) ×ℂ (Set.Icc (-H) H)
    have hR : IsCompact R := isCompact_Icc.reProdIm isCompact_Icc
    let S_R := hR.inter_riemannZetaZeros_finite.toFinset
    have h2piI_ne : (2 * (Real.pi : ℂ) * I) ≠ 0 :=
      mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero
    have hsolve : -logDeriv riemannZeta s =
        (2 * (Real.pi : ℂ))⁻¹ * (∫ y in c..d, F ((b : ℂ) + (y : ℂ) * I)) -
        (2 * (Real.pi : ℂ))⁻¹ * (∫ y in c..d, F ((a : ℂ) + (y : ℂ) * I)) +
        (2 * (Real.pi : ℂ) * I)⁻¹ * (∫ x in a..b, F ((x : ℂ) + (c : ℂ) * I)) -
        (2 * (Real.pi : ℂ) * I)⁻¹ * (∫ x in a..b, F ((x : ℂ) + (d : ℂ) * I)) -
        selbergKernel X (1 - s) +
        ∑ ρ ∈ S_R, (analyticOrderNatAt riemannZeta ρ : ℂ) * selbergKernel X (ρ - s) := by
      apply mul_left_cancel₀ h2piI_ne
      have hI2 : (2 * (Real.pi : ℂ) * I) * (2 * (Real.pi : ℂ))⁻¹ = I := by
        have h2pi : (2 * (Real.pi : ℂ)) ≠ 0 := mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
        field_simp [h2pi]
      have h1 : (2 * (Real.pi : ℂ) * I) * (2 * (Real.pi : ℂ) * I)⁻¹ = 1 := mul_inv_cancel₀ h2piI_ne
      calc (2 * (Real.pi : ℂ) * I) * (-logDeriv riemannZeta s)
          = (∫ x in a..b, F ((x : ℂ) + (c : ℂ) * I)) - (∫ x in a..b, F ((x : ℂ) + (d : ℂ) * I)) +
            I * (∫ y in c..d, F ((b : ℂ) + (y : ℂ) * I)) - I * (∫ y in c..d, F ((a : ℂ) + (y : ℂ) * I)) -
            2 * (Real.pi : ℂ) * I * selbergKernel X (1 - s) +
            2 * (Real.pi : ℂ) * I * ∑ ρ ∈ S_R, (analyticOrderNatAt riemannZeta ρ : ℂ) * selbergKernel X (ρ - s) := by
              linear_combination -hcid
        _ = _ := by
              rw [mul_add, mul_sub, mul_sub, mul_add, mul_sub, ← mul_assoc, hI2, ← mul_assoc, hI2,
                ← mul_assoc, h1, ← mul_assoc, h1]; ring
    have hnorm_tri : ‖logDeriv riemannZeta s‖ ≤
        ‖(2 * (Real.pi : ℂ))⁻¹ * (∫ y in c..d, F ((b : ℂ) + (y : ℂ) * I))‖ +
        ‖(2 * (Real.pi : ℂ))⁻¹ * (∫ y in c..d, F ((a : ℂ) + (y : ℂ) * I))‖ +
        ‖(2 * (Real.pi : ℂ) * I)⁻¹ * (∫ x in a..b, F ((x : ℂ) + (c : ℂ) * I))‖ +
        ‖(2 * (Real.pi : ℂ) * I)⁻¹ * (∫ x in a..b, F ((x : ℂ) + (d : ℂ) * I))‖ +
        ‖selbergKernel X (1 - s)‖ +
        ∑ ρ ∈ S_R, (analyticOrderNatAt riemannZeta ρ : ℝ) * ‖selbergKernel X (ρ - s)‖ := by
      rw [← norm_neg, hsolve]
      have h1 := norm_add_le
        ((2 * (Real.pi : ℂ))⁻¹ * (∫ y in c..d, F ((b : ℂ) + (y : ℂ) * I)) -
         (2 * (Real.pi : ℂ))⁻¹ * (∫ y in c..d, F ((a : ℂ) + (y : ℂ) * I)) +
         (2 * (Real.pi : ℂ) * I)⁻¹ * (∫ x in a..b, F ((x : ℂ) + (c : ℂ) * I)) -
         (2 * (Real.pi : ℂ) * I)⁻¹ * (∫ x in a..b, F ((x : ℂ) + (d : ℂ) * I)) -
         selbergKernel X (1 - s))
        (∑ ρ ∈ S_R, (analyticOrderNatAt riemannZeta ρ : ℂ) * selbergKernel X (ρ - s))
      have h2 := norm_sub_le
        ((2 * (Real.pi : ℂ))⁻¹ * (∫ y in c..d, F ((b : ℂ) + (y : ℂ) * I)) -
         (2 * (Real.pi : ℂ))⁻¹ * (∫ y in c..d, F ((a : ℂ) + (y : ℂ) * I)) +
         (2 * (Real.pi : ℂ) * I)⁻¹ * (∫ x in a..b, F ((x : ℂ) + (c : ℂ) * I)) -
         (2 * (Real.pi : ℂ) * I)⁻¹ * (∫ x in a..b, F ((x : ℂ) + (d : ℂ) * I)))
        (selbergKernel X (1 - s))
      have h3 := norm_sub_le
        ((2 * (Real.pi : ℂ))⁻¹ * (∫ y in c..d, F ((b : ℂ) + (y : ℂ) * I)) -
         (2 * (Real.pi : ℂ))⁻¹ * (∫ y in c..d, F ((a : ℂ) + (y : ℂ) * I)) +
         (2 * (Real.pi : ℂ) * I)⁻¹ * (∫ x in a..b, F ((x : ℂ) + (c : ℂ) * I)))
        ((2 * (Real.pi : ℂ) * I)⁻¹ * (∫ x in a..b, F ((x : ℂ) + (d : ℂ) * I)))
      have h4 := norm_add_le
        ((2 * (Real.pi : ℂ))⁻¹ * (∫ y in c..d, F ((b : ℂ) + (y : ℂ) * I)) -
         (2 * (Real.pi : ℂ))⁻¹ * (∫ y in c..d, F ((a : ℂ) + (y : ℂ) * I)))
        ((2 * (Real.pi : ℂ) * I)⁻¹ * (∫ x in a..b, F ((x : ℂ) + (c : ℂ) * I)))
      have h5 := norm_sub_le
        ((2 * (Real.pi : ℂ))⁻¹ * (∫ y in c..d, F ((b : ℂ) + (y : ℂ) * I)))
        ((2 * (Real.pi : ℂ))⁻¹ * (∫ y in c..d, F ((a : ℂ) + (y : ℂ) * I)))
      have hsum : ‖∑ ρ ∈ S_R, (analyticOrderNatAt riemannZeta ρ : ℂ) * selbergKernel X (ρ - s)‖ ≤
          ∑ ρ ∈ S_R, (analyticOrderNatAt riemannZeta ρ : ℝ) * ‖selbergKernel X (ρ - s)‖ := by
        refine (norm_sum_le _ _).trans_eq ?_
        refine Finset.sum_congr rfl fun ρ _ => by rw [norm_mul, Complex.norm_natCast]
      linarith
    have hbot_bd : ‖(2 * (Real.pi : ℂ) * I)⁻¹ * ∫ x in a..b, F ((x : ℂ) + (c : ℂ) * I)‖ ≤
        (5 / (4 * Real.pi)) * (12000 * Real.log (H + 3) + 8000 * (Real.log (H + 3)) ^ 2) *
          ((X ^ 4 + X ^ 2) / Real.log X) / (H - t) ^ 2 := by
      have h := selberg_horiz_edge_bound hX1 ht hη0 hη1 hH_ge (hH_bd n) (sgn := -1) (.inr rfl)
      dsimp only at h
      have hceq : ((-1 : ℝ) * H - t : ℝ) = c := by dsimp only [c]; ring
      simpa only [hceq] using h
    have htop_bd : ‖(2 * (Real.pi : ℂ) * I)⁻¹ * ∫ x in a..b, F ((x : ℂ) + (d : ℂ) * I)‖ ≤
        (5 / (4 * Real.pi)) * (12000 * Real.log (H + 3) + 8000 * (Real.log (H + 3)) ^ 2) *
          ((X ^ 4 + X ^ 2) / Real.log X) / (H - t) ^ 2 := by
      have h := selberg_horiz_edge_bound hX1 ht hη0 hη1 hH_ge (hH_bd n) (sgn := 1) (.inl rfl)
      dsimp only at h
      have hdeq : ((1 : ℝ) * H - t : ℝ) = d := by dsimp only [d]; ring
      simpa only [hdeq] using h
    have hleft_bd : ‖(2 * (Real.pi : ℂ))⁻¹ * ∫ y in c..d, F ((a : ℂ) + (y : ℂ) * I)‖ ≤
        2 * (M_left + 12120 * 13) * Real.log (t + 2) :=
      selberg_left_edge_bound hRH hM_left hlow_left hX2 ht hη0 hH_ge
    have hpole1_bd : ‖selbergKernel X (1 - s)‖ ≤ 2 * X / (t ^ 2 * Real.log X) := by
      dsimp only [selbergKernel]
      rw [norm_div, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hlogX_pos]
      have hnum : ‖(X : ℂ) ^ (2 * (1 - s)) - (X : ℂ) ^ (1 - s)‖ ≤ 2 * X := by
        refine (norm_sub_le _ _).trans ?_
        rw [Complex.norm_cpow_eq_rpow_re_of_pos hX_pos, Complex.norm_cpow_eq_rpow_re_of_pos hX_pos]
        have hre2 : (2 * (1 - s)).re = 1 - 2 * η := by simp [s]; ring
        have hre1 : (1 - s).re = 1 / 2 - η := by simp [s]; ring
        rw [hre2, hre1]
        have h1 : X ^ (1 - 2 * η) ≤ X ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hX1.le (by linarith)
        have h2 : X ^ (1 / 2 - η) ≤ X ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hX1.le (by linarith)
        rw [Real.rpow_one] at h1 h2; linarith
      have hsq : t ^ 2 ≤ ‖1 - s‖ ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
        simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im, s,
          Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.ofReal_im,
          Complex.I_im, mul_zero, sub_zero, add_zero, Complex.add_im, Complex.mul_im, mul_one,
          zero_add]
        nlinarith
      exact div_le_div₀ (by positivity) hnum (by positivity) (mul_le_mul_of_nonneg_right hsq hlogX_pos.le)
    have hzeros_bd := selberg_zero_sum_bound hRH hN₀ htail hX2 ht hη0 hH_ge
    dsimp only at hzeros_bd
    dsimp only [RHS_n]
    have hsum_h : (5 / (4 * Real.pi)) * (12000 * Real.log (H + 3) + 8000 * (Real.log (H + 3)) ^ 2) *
        ((X ^ 4 + X ^ 2) / Real.log X) / (H - t) ^ 2 +
        (5 / (4 * Real.pi)) * (12000 * Real.log (H + 3) + 8000 * (Real.log (H + 3)) ^ 2) *
        ((X ^ 4 + X ^ 2) / Real.log X) / (H - t) ^ 2 =
        (5 / (2 * Real.pi)) * (12000 * Real.log (H + 3) + 8000 * (Real.log (H + 3)) ^ 2) *
        ((X ^ 4 + X ^ 2) / Real.log X) / (H - t) ^ 2 := by ring
    linarith
  have hfinal := ge_of_tendsto hRHS_lim hev_le
  linarith

/- Section 4: Dirichlet Polynomial L^2 Mean Value and Pair Correlation Upper Bound -/

private lemma sum_vonMangoldt_div_le (N : ℕ) :
    (∑ n ∈ Finset.Icc 1 N, ArithmeticFunction.vonMangoldt n / (n : ℝ)) ≤
      6 * (Real.log ((N : ℝ) + 2) + 1) := by
  have hlog_inv : ∀ k : ℕ, 2 ≤ k → ((k : ℝ))⁻¹ ≤ Real.log (k : ℝ) - Real.log ((k - 1 : ℕ) : ℝ) := by
    intro k hk
    have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
    have hkm1_pos : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < k - 1)
    have hcast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
    have h1 := Real.log_le_sub_one_of_pos (div_pos hkm1_pos hk_pos)
    rw [Real.log_div hkm1_pos.ne' hk_pos.ne'] at h1
    have h2 : ((k - 1 : ℕ) : ℝ) / (k : ℝ) - 1 = -((k : ℝ))⁻¹ := by
      rw [hcast]; field_simp [hk_pos.ne']; ring
    linarith
  have hharm : ∀ M : ℕ, (∑ k ∈ Finset.Icc 2 M, ((k : ℝ))⁻¹) ≤ Real.log ((M : ℝ) + 2) := by
    intro M
    have hle : (∑ k ∈ Finset.Icc 2 M, ((k : ℝ))⁻¹) ≤
        ∑ k ∈ Finset.Icc 2 M, (Real.log (k : ℝ) - Real.log ((k - 1 : ℕ) : ℝ)) :=
      Finset.sum_le_sum fun k hk => hlog_inv k (Finset.mem_Icc.mp hk).1
    refine hle.trans ?_
    rcases eq_or_ne M 0 with rfl | hM
    · simp only [Finset.Icc_eq_empty (by norm_num : ¬(2 ≤ 0)), Finset.sum_empty, Nat.cast_zero, zero_add]
      exact Real.log_nonneg (by norm_num)
    · have htel : ∀ m : ℕ, 1 ≤ m →
          (∑ k ∈ Finset.Icc 2 m, (Real.log (k : ℝ) - Real.log ((k - 1 : ℕ) : ℝ))) = Real.log (m : ℝ) := by
        intro m hm
        induction m with
        | zero => omega
        | succ r ihr =>
          rcases eq_or_lt_of_le hm with h0 | h0
          · have hr0 : r = 0 := by omega
            subst hr0; simp
          · have hr1 : 1 ≤ r := by omega
            have hs : Finset.Icc 2 (r + 1) = insert (r + 1) (Finset.Icc 2 r) := by
              ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
            rw [hs, Finset.sum_insert (by simp), ihr hr1]
            simp only [Nat.add_sub_cancel]; ring
      rw [htel M (Nat.pos_of_ne_zero hM)]
      exact Real.log_le_log (by positivity) (by linarith)
  have hpsi_diff : ∀ n : ℕ, 1 ≤ n →
      ArithmeticFunction.vonMangoldt n = Chebyshev.psi (n : ℝ) - Chebyshev.psi ((n - 1 : ℕ) : ℝ) := by
    intro n hn
    rw [Chebyshev.psi_eq_sum_Icc, Chebyshev.psi_eq_sum_Icc, Nat.floor_natCast, Nat.floor_natCast]
    have hsplit : Finset.Icc 0 n = insert n (Finset.Icc 0 (n - 1)) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot : n ∉ Finset.Icc 0 (n - 1) := by simp only [Finset.mem_Icc]; omega
    rw [hsplit, Finset.sum_insert hnot]; ring
  -- Summation by parts on `[1, N]`.
  have hsbp : ∀ M : ℕ,
      (∑ n ∈ Finset.Icc 1 M, ArithmeticFunction.vonMangoldt n / (n : ℝ)) =
      (if M = 0 then 0 else Chebyshev.psi (M : ℝ) / (M : ℝ)) +
      ∑ n ∈ Finset.Icc 1 (M - 1), Chebyshev.psi (n : ℝ) * (((n : ℝ))⁻¹ - ((n + 1 : ℕ) : ℝ)⁻¹) := by
    intro M
    induction M with
    | zero => simp
    | succ r ihr =>
      rcases eq_or_ne r 0 with rfl | hr0
      · simp [Chebyshev.psi_one]
      · have hs1 : Finset.Icc 1 (r + 1) = insert (r + 1) (Finset.Icc 1 r) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        have hs2 : Finset.Icc 1 r = insert r (Finset.Icc 1 (r - 1)) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hs1, Finset.sum_insert (by simp), ihr, if_neg hr0, Nat.add_sub_cancel,
          if_neg (Nat.succ_ne_zero r), hs2, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega),
          hpsi_diff (r + 1) (by omega), Nat.add_sub_cancel]
        simp only [div_eq_mul_inv]; ring
  rw [hsbp N]
  have hpsi_bd : ∀ n : ℕ, Chebyshev.psi (n : ℝ) ≤ 6 * (n : ℝ) := fun n => by
    have h1 := Chebyshev.psi_le_const_mul_self (x := (n : ℝ)) (Nat.cast_nonneg n)
    have hlog4 : Real.log 4 ≤ 2 := by
      have h4 : (4 : ℝ) ≤ Real.exp 2 := by
        have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
        have hsq : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
        nlinarith
      calc Real.log 4 ≤ Real.log (Real.exp 2) := Real.log_le_log (by norm_num) h4
        _ = 2 := Real.log_exp 2
    nlinarith [Nat.cast_nonneg (α := ℝ) n]
  have hhead : (if N = 0 then 0 else Chebyshev.psi (N : ℝ) / (N : ℝ)) ≤ 6 := by
    split_ifs with hN
    · norm_num
    · have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
      exact (div_le_iff₀ hN_pos).mpr (hpsi_bd N)
  have htail : (∑ n ∈ Finset.Icc 1 (N - 1), Chebyshev.psi (n : ℝ) * (((n : ℝ))⁻¹ - ((n + 1 : ℕ) : ℝ)⁻¹)) ≤
      6 * Real.log ((N : ℝ) + 2) := by
    have hterm : ∀ n ∈ Finset.Icc 1 (N - 1),
        Chebyshev.psi (n : ℝ) * (((n : ℝ))⁻¹ - ((n + 1 : ℕ) : ℝ)⁻¹) ≤ 6 * ((n + 1 : ℕ) : ℝ)⁻¹ := by
      intro n hn
      rw [Finset.mem_Icc] at hn
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
      have hn1_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
      have hdiff : ((n : ℝ))⁻¹ - ((n + 1 : ℕ) : ℝ)⁻¹ = ((n : ℝ) * ((n + 1 : ℕ) : ℝ))⁻¹ := by
        push_cast; field_simp [hn_pos.ne', (by positivity : (n : ℝ) + 1 ≠ 0)]; ring
      rw [hdiff]
      calc Chebyshev.psi (n : ℝ) * ((n : ℝ) * ((n + 1 : ℕ) : ℝ))⁻¹
          ≤ (6 * (n : ℝ)) * ((n : ℝ) * ((n + 1 : ℕ) : ℝ))⁻¹ :=
            mul_le_mul_of_nonneg_right (hpsi_bd n) (by positivity)
        _ = 6 * ((n + 1 : ℕ) : ℝ)⁻¹ := by field_simp [hn_pos.ne', hn1_pos.ne']
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [← Finset.mul_sum]
    have hshift' : (∑ n ∈ Finset.Icc 1 (N - 1), ((n + 1 : ℕ) : ℝ)⁻¹) = ∑ k ∈ Finset.Icc 2 N, ((k : ℝ))⁻¹ := by
      refine Finset.sum_bij (fun n _ => n + 1) ?_ ?_ ?_ ?_
      · intro n hn; rw [Finset.mem_Icc] at hn ⊢; omega
      · intro a _ b _ h; omega
      · intro k hk; rw [Finset.mem_Icc] at hk; exact ⟨k - 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro _ _; rfl
    rw [hshift']
    exact mul_le_mul_of_nonneg_left (hharm N) (by norm_num)
  linarith

private lemma dirichlet_poly_L2_bound {T X η : ℝ} (hT : Real.exp 32 ≤ T)
    (hX : X = T ^ (1 / 8 : ℝ)) (hη : 0 < η) :
    (∫ t in (10 : ℝ)..(T + 2),
      ‖∑ n ∈ Finset.Icc 1 ⌊X ^ 2⌋₊,
        (selbergWeight X n : ℂ) * (n : ℂ) ^ (-(((1 / 2 + η : ℝ) : ℂ) + (t : ℂ) * I))‖ ^ 2) ≤
      100 * T * (Real.log T) ^ 2 := by
  have hT_pos : 0 < T := (Real.exp_pos 32).trans_le hT
  have hlogT_ge : 32 ≤ Real.log T := by
    calc (32 : ℝ) = Real.log (Real.exp 32) := (Real.log_exp 32).symm
      _ ≤ Real.log T := Real.log_le_log (Real.exp_pos 32) hT
  have hT_ge10 : 10 ≤ T := by
    have h1 : (33 : ℝ) ≤ Real.exp 32 := by linarith [Real.add_one_le_exp (32 : ℝ)]
    linarith
  have hX_pos : 0 < X := by rw [hX]; positivity
  have hX2_eq : X ^ 2 = T ^ (1 / 4 : ℝ) := by
    rw [hX, ← Real.rpow_natCast (T ^ (1 / 8 : ℝ)) 2, ← Real.rpow_mul hT_pos.le]; norm_num
  have hX_ge2 : 2 ≤ X := by
    have he4 : Real.exp 4 ≤ X := by
      rw [hX]
      calc Real.exp 4 = (Real.exp 32) ^ (1 / 8 : ℝ) := by rw [← Real.exp_mul]; norm_num
        _ ≤ T ^ (1 / 8 : ℝ) := Real.rpow_le_rpow (Real.exp_pos 32).le hT (by norm_num)
    linarith [Real.add_one_le_exp (4 : ℝ)]
  have hX1 : 1 < X := by linarith
  set N : ℕ := ⌊X ^ 2⌋₊
  let a : ℕ → ℝ := fun n => selbergWeight X n * (n : ℝ) ^ (-(1 / 2 + η))
  -- Expand norm squared into real cosine double sum.
  have hexpand : ∀ t : ℝ,
      ‖∑ n ∈ Finset.Icc 1 N, (selbergWeight X n : ℂ) * (n : ℂ) ^ (-(((1 / 2 + η : ℝ) : ℂ) + (t : ℂ) * I))‖ ^ 2 =
      ∑ n ∈ Finset.Icc 1 N, ∑ m ∈ Finset.Icc 1 N,
        a n * a m * Real.cos (t * (Real.log (m : ℝ) - Real.log (n : ℝ))) := fun t => by
    have hterm : ∀ n ∈ Finset.Icc 1 N,
        (selbergWeight X n : ℂ) * (n : ℂ) ^ (-(((1 / 2 + η : ℝ) : ℂ) + (t : ℂ) * I)) =
        (a n : ℂ) * Complex.exp ((-(t * Real.log (n : ℝ)) : ℝ) * I) := fun n hn => by
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by have := (Finset.mem_Icc.mp hn).1; omega : 0 < n)
      have hnR : ((n : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hn_pos.ne'
      rw [← Complex.ofReal_natCast, Complex.cpow_def_of_ne_zero hnR, ← Complex.ofReal_log hn_pos.le]
      dsimp only [a]
      rw [Real.rpow_def_of_pos hn_pos, Complex.ofReal_mul, Complex.ofReal_exp, mul_assoc, ← Complex.exp_add]
      congr 2; push_cast; ring
    have hnsq : ∀ z : ℂ, Complex.normSq z = (z * starRingEnd ℂ z).re := fun z => by
      rw [Complex.mul_conj, Complex.ofReal_re]
    rw [Finset.sum_congr rfl hterm, ← Complex.normSq_eq_norm_sq, hnsq, map_sum, Finset.sum_mul]
    simp_rw [Finset.mul_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun m _ => ?_
    rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I]
    have hmul : ((a n : ℂ) * Complex.exp ((-(t * Real.log (n : ℝ)) : ℝ) * I)) *
        ((a m : ℂ) * Complex.exp ((-(t * Real.log (m : ℝ)) : ℝ) * -I)) =
        ((a n * a m : ℝ) : ℂ) * Complex.exp (((t * (Real.log (m : ℝ) - Real.log (n : ℝ)) : ℝ) : ℂ) * I) := by
      have hexp : Complex.exp ((-(t * Real.log (n : ℝ)) : ℝ) * I) *
          Complex.exp ((-(t * Real.log (m : ℝ)) : ℝ) * -I) =
          Complex.exp (((t * (Real.log (m : ℝ) - Real.log (n : ℝ)) : ℝ) : ℂ) * I) := by
        rw [← Complex.exp_add]; congr 1
        simp only [Complex.ofReal_neg, Complex.ofReal_mul, Complex.ofReal_sub]; ring
      calc ((a n : ℂ) * Complex.exp ((-(t * Real.log (n : ℝ)) : ℝ) * I)) *
            ((a m : ℂ) * Complex.exp ((-(t * Real.log (m : ℝ)) : ℝ) * -I))
          = ((a n : ℂ) * (a m : ℂ)) *
              (Complex.exp ((-(t * Real.log (n : ℝ)) : ℝ) * I) *
                Complex.exp ((-(t * Real.log (m : ℝ)) : ℝ) * -I)) := by ring
        _ = ((a n * a m : ℝ) : ℂ) *
              Complex.exp (((t * (Real.log (m : ℝ) - Real.log (n : ℝ)) : ℝ) : ℂ) * I) := by
            rw [hexp, Complex.ofReal_mul]; dsimp only [a]; push_cast; ring
    rw [hmul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      Complex.exp_ofReal_mul_I_re]
  simp_rw [hexpand]
  have hint_term : ∀ n m : ℕ, IntervalIntegrable
      (fun t : ℝ => a n * a m * Real.cos (t * (Real.log (m : ℝ) - Real.log (n : ℝ)))) volume 10 (T + 2) := fun n m =>
    (continuous_const.mul (Real.continuous_cos.comp (continuous_id.mul continuous_const))).intervalIntegrable 10 (T + 2)
  rw [intervalIntegral.integral_finsetSum (fun n _ =>
    intervalIntegrable_finset_sum (Finset.Icc 1 N) _ (fun m _ => hint_term n m))]
  have hswap : (∑ n ∈ Finset.Icc 1 N, ∫ t in (10 : ℝ)..(T + 2),
        ∑ m ∈ Finset.Icc 1 N, a n * a m * Real.cos (t * (Real.log (m : ℝ) - Real.log (n : ℝ)))) =
      ∑ n ∈ Finset.Icc 1 N, ∑ m ∈ Finset.Icc 1 N,
        a n * a m * ∫ t in (10 : ℝ)..(T + 2), Real.cos (t * (Real.log (m : ℝ) - Real.log (n : ℝ))) := by
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [intervalIntegral.integral_finsetSum (fun m _ => hint_term n m)]
    refine Finset.sum_congr rfl fun m _ => intervalIntegral.integral_const_mul _ _
  rw [hswap]
  -- Split diagonal (`m = n`) and off-diagonal (`m ≠ n`).
  have hsplit : (∑ n ∈ Finset.Icc 1 N, ∑ m ∈ Finset.Icc 1 N,
        a n * a m * ∫ t in (10 : ℝ)..(T + 2), Real.cos (t * (Real.log (m : ℝ) - Real.log (n : ℝ)))) =
      (∑ n ∈ Finset.Icc 1 N, a n ^ 2 * (T - 8)) +
      (∑ n ∈ Finset.Icc 1 N, ∑ m ∈ (Finset.Icc 1 N).erase n,
        a n * a m * ∫ t in (10 : ℝ)..(T + 2), Real.cos (t * (Real.log (m : ℝ) - Real.log (n : ℝ)))) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun n hn => ?_
    rw [← Finset.add_sum_erase _ _ hn]
    congr 1
    simp only [sub_self, mul_zero, Real.cos_zero, intervalIntegral.integral_const, smul_eq_mul, mul_one]
    ring
  rw [hsplit]
  -- Bound `a n` pointwise and in L^2.
  have ha_nn : ∀ n : ℕ, 0 ≤ a n := fun n =>
    mul_nonneg (selbergWeight_bounds hX1 n).1 (by positivity)
  have hlogN : Real.log ((N : ℝ) + 2) + 1 ≤ Real.log T := by
    have hN_le : (N : ℝ) ≤ T ^ (1 / 4 : ℝ) := by rw [← hX2_eq]; exact Nat.floor_le (by positivity)
    have hT_4 : T ^ (1 / 4 : ℝ) + 2 ≤ T ^ (1 / 2 : ℝ) := by
      have h1 : (4 : ℝ) ≤ T ^ (1 / 4 : ℝ) := by
        have : Real.exp 8 ≤ T ^ (1 / 4 : ℝ) := by
          calc Real.exp 8 = (Real.exp 32) ^ (1 / 4 : ℝ) := by rw [← Real.exp_mul]; norm_num
            _ ≤ T ^ (1 / 4 : ℝ) := Real.rpow_le_rpow (Real.exp_pos 32).le hT (by norm_num)
        linarith [Real.add_one_le_exp (8 : ℝ)]
      have hsq : T ^ (1 / 2 : ℝ) = T ^ (1 / 4 : ℝ) * T ^ (1 / 4 : ℝ) := by
        rw [← Real.rpow_add hT_pos]; norm_num
      nlinarith
    have hlog1 : Real.log ((N : ℝ) + 2) ≤ (1 / 2) * Real.log T := by
      calc Real.log ((N : ℝ) + 2) ≤ Real.log (T ^ (1 / 2 : ℝ)) :=
            Real.log_le_log (by positivity) (by linarith)
        _ = (1 / 2) * Real.log T := by rw [Real.log_rpow hT_pos]
    linarith
  have ha_le_log : ∀ n ∈ Finset.Icc 1 N, a n ≤ Real.log T := fun n hn => by
    rw [Finset.mem_Icc] at hn
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn.1
    have hrpow : (n : ℝ) ^ (-(1 / 2 + η)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hn1 (by linarith)
    have hΛ : selbergWeight X n ≤ Real.log (n : ℝ) :=
      (selbergWeight_bounds hX1 n).2.trans ArithmeticFunction.vonMangoldt_le_log
    have hlogn : Real.log (n : ℝ) ≤ Real.log ((N : ℝ) + 2) :=
      Real.log_le_log (by positivity) (by exact_mod_cast (by omega : n ≤ N + 2))
    calc a n ≤ Real.log (n : ℝ) * 1 := mul_le_mul hΛ hrpow (by positivity) (Real.log_nonneg hn1)
      _ ≤ Real.log T := by linarith
  -- Bound diagonal sum: `≤ 12 * T * (log T)^2`.
  have hdiag : (∑ n ∈ Finset.Icc 1 N, a n ^ 2 * (T - 8)) ≤ 12 * T * (Real.log T) ^ 2 := by
    have hsum_a2 : (∑ n ∈ Finset.Icc 1 N, a n ^ 2) ≤ 6 * (Real.log T) ^ 2 := by
      have hterm : ∀ n ∈ Finset.Icc 1 N, a n ^ 2 ≤ Real.log T * (ArithmeticFunction.vonMangoldt n / (n : ℝ)) := by
        intro n hn
        rw [Finset.mem_Icc] at hn
        have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn.1
        have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
        have hrpow2 : ((n : ℝ) ^ (-(1 / 2 + η))) ^ 2 ≤ ((n : ℝ))⁻¹ := by
          rw [← Real.rpow_natCast ((n : ℝ) ^ (-(1 / 2 + η))) 2, ← Real.rpow_mul hn_pos.le,
            ← Real.rpow_neg_one (n : ℝ)]
          exact Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
        have hsw := selbergWeight_bounds hX1 n
        have hleN : (n : ℝ) ≤ (N : ℝ) := by exact_mod_cast hn.2
        have hsw_log : selbergWeight X n ≤ Real.log T :=
          (hsw.2.trans ArithmeticFunction.vonMangoldt_le_log).trans
            ((Real.log_le_log hn_pos (show (n : ℝ) ≤ (N : ℝ) + 2 by linarith)).trans (by linarith))
        dsimp only [a]
        rw [mul_pow, sq (selbergWeight X n)]
        calc selbergWeight X n * selbergWeight X n * ((n : ℝ) ^ (-(1 / 2 + η))) ^ 2
            ≤ (Real.log T * ArithmeticFunction.vonMangoldt n) * ((n : ℝ))⁻¹ :=
              mul_le_mul (mul_le_mul hsw_log hsw.2 hsw.1 (by linarith)) hrpow2 (by positivity) (by positivity)
          _ = Real.log T * (ArithmeticFunction.vonMangoldt n / (n : ℝ)) := by ring
      refine (Finset.sum_le_sum hterm).trans ?_
      rw [← Finset.mul_sum]
      have h1 := sum_vonMangoldt_div_le N
      have h2 : 6 * (Real.log ((N : ℝ) + 2) + 1) ≤ 6 * Real.log T := by linarith
      calc Real.log T * (∑ n ∈ Finset.Icc 1 N, ArithmeticFunction.vonMangoldt n / (n : ℝ))
          ≤ Real.log T * (6 * Real.log T) := mul_le_mul_of_nonneg_left (h1.trans h2) (by linarith)
        _ = 6 * (Real.log T) ^ 2 := by ring
    rw [← Finset.sum_mul]
    calc (∑ n ∈ Finset.Icc 1 N, a n ^ 2) * (T - 8)
        ≤ (6 * (Real.log T) ^ 2) * T := mul_le_mul hsum_a2 (by linarith) (by linarith) (by positivity)
      _ ≤ 12 * T * (Real.log T) ^ 2 := by nlinarith
  -- Bound off-diagonal sum: `≤ 2 * N^3 * (log T)^2 ≤ 2 * T * (log T)^2`.
  have hoff : (∑ n ∈ Finset.Icc 1 N, ∑ m ∈ (Finset.Icc 1 N).erase n,
        a n * a m * ∫ t in (10 : ℝ)..(T + 2), Real.cos (t * (Real.log (m : ℝ) - Real.log (n : ℝ)))) ≤
      2 * T * (Real.log T) ^ 2 := by
    have hcos_int : ∀ n ∈ Finset.Icc 1 N, ∀ m ∈ (Finset.Icc 1 N).erase n,
        |∫ t in (10 : ℝ)..(T + 2), Real.cos (t * (Real.log (m : ℝ) - Real.log (n : ℝ)))| ≤ 2 * (N : ℝ) := by
      intro n hn m hm
      have hm_ne : m ≠ n := (Finset.mem_erase.mp hm).1
      have hm_icc := Finset.mem_Icc.mp (Finset.mem_erase.mp hm).2
      have hn_icc := Finset.mem_Icc.mp hn
      set ω : ℝ := Real.log (m : ℝ) - Real.log (n : ℝ)
      have hω_lb : ((N : ℝ))⁻¹ ≤ |ω| := by
        have hgap : ∀ p q : ℕ, 1 ≤ p → p < q → q ≤ N → ((N : ℝ))⁻¹ ≤ Real.log (q : ℝ) - Real.log (p : ℝ) := by
          intro p q hp hpq hqN
          have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
          have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
          have h1 := Real.log_le_sub_one_of_pos (div_pos hp_pos hq_pos)
          rw [Real.log_div hp_pos.ne' hq_pos.ne'] at h1
          have h2 : ((N : ℝ))⁻¹ ≤ 1 - (p : ℝ) / (q : ℝ) := by
            have hqp : (1 : ℝ) ≤ (q : ℝ) - (p : ℝ) := by
              have h1' : (p : ℝ) + 1 ≤ (q : ℝ) := by exact_mod_cast hpq
              linarith
            have hqN' : (q : ℝ) ≤ (N : ℝ) := by exact_mod_cast hqN
            calc ((N : ℝ))⁻¹ ≤ ((q : ℝ))⁻¹ := inv_anti₀ hq_pos hqN'
              _ ≤ ((q : ℝ) - (p : ℝ)) / (q : ℝ) := by rw [inv_eq_one_div]; exact div_le_div_of_nonneg_right hqp hq_pos.le
              _ = 1 - (p : ℝ) / (q : ℝ) := by field_simp [hq_pos.ne']
          linarith
        rcases lt_or_gt_of_ne hm_ne with hlt | hgt
        · rw [abs_of_neg (by
            have := hgap m n hm_icc.1 hlt hn_icc.2
            have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
            linarith [inv_pos.mpr hN_pos])]
          have := hgap m n hm_icc.1 hlt hn_icc.2; linarith
        · rw [abs_of_pos (by
            have := hgap n m hn_icc.1 hgt hm_icc.2
            have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
            linarith [inv_pos.mpr hN_pos])]
          exact hgap n m hn_icc.1 hgt hm_icc.2
      have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
      have hω_pos : 0 < |ω| := (inv_pos.mpr hN_pos).trans_le hω_lb
      have hω_ne : ω ≠ 0 := abs_pos.mp hω_pos
      have hder : ∀ t ∈ uIcc (10 : ℝ) (T + 2),
          HasDerivAt (fun x : ℝ => Real.sin (x * ω) / ω) (Real.cos (t * ω)) t := fun t _ => by
        have h1 := ((Real.hasDerivAt_sin (t * ω)).comp t ((hasDerivAt_id t).mul_const ω)).div_const ω
        refine h1.congr_deriv ?_; field_simp [hω_ne]
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hder
        ((Real.continuous_cos.comp (continuous_id.mul continuous_const)).intervalIntegrable 10 (T + 2))]
      rw [← sub_div, abs_div]
      have hnum : |Real.sin ((T + 2) * ω) - Real.sin (10 * ω)| ≤ 2 := by
        calc |Real.sin ((T + 2) * ω) - Real.sin (10 * ω)|
            ≤ |Real.sin ((T + 2) * ω)| + |Real.sin (10 * ω)| := abs_sub _ _
          _ ≤ 1 + 1 := add_le_add (Real.abs_sin_le_one _) (Real.abs_sin_le_one _)
          _ = 2 := by norm_num
      calc |Real.sin ((T + 2) * ω) - Real.sin (10 * ω)| / |ω|
          ≤ 2 / ((N : ℝ))⁻¹ := div_le_div₀ (by norm_num) hnum (inv_pos.mpr hN_pos) hω_lb
        _ = 2 * (N : ℝ) := by rw [div_inv_eq_mul]
    have hsum_le : (∑ n ∈ Finset.Icc 1 N, ∑ m ∈ (Finset.Icc 1 N).erase n,
          a n * a m * ∫ t in (10 : ℝ)..(T + 2), Real.cos (t * (Real.log (m : ℝ) - Real.log (n : ℝ)))) ≤
        ∑ _n ∈ Finset.Icc 1 N, ∑ _m ∈ Finset.Icc 1 N, (Real.log T) ^ 2 * (2 * (N : ℝ)) := by
      refine Finset.sum_le_sum fun n hn => ?_
      refine (Finset.sum_le_sum fun m hm => ?_).trans
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset n _) fun _ _ _ => by positivity)
      have hm' := (Finset.mem_erase.mp hm).2
      have h1 : a n * a m ≤ (Real.log T) ^ 2 := by
        rw [sq]; exact mul_le_mul (ha_le_log n hn) (ha_le_log m hm') (ha_nn m) (by linarith)
      have h2 := (le_abs_self _).trans (hcos_int n hn m hm)
      calc a n * a m * ∫ t in (10 : ℝ)..(T + 2), Real.cos (t * (Real.log (m : ℝ) - Real.log (n : ℝ)))
          ≤ a n * a m * (2 * (N : ℝ)) := mul_le_mul_of_nonneg_left h2 (mul_nonneg (ha_nn n) (ha_nn m))
        _ ≤ (Real.log T) ^ 2 * (2 * (N : ℝ)) := mul_le_mul_of_nonneg_right h1 (by positivity)
    refine hsum_le.trans ?_
    simp only [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
    have hN_le : (N : ℝ) ≤ T ^ (1 / 4 : ℝ) := by rw [← hX2_eq]; exact Nat.floor_le (by positivity)
    have hN3 : (N : ℝ) ^ 3 ≤ T := by
      calc (N : ℝ) ^ 3 ≤ (T ^ (1 / 4 : ℝ)) ^ 3 := pow_le_pow_left₀ (Nat.cast_nonneg N) hN_le 3
        _ = T ^ (3 / 4 : ℝ) := by rw [← Real.rpow_natCast (T ^ (1 / 4 : ℝ)) 3, ← Real.rpow_mul hT_pos.le]; norm_num
        _ ≤ T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
        _ = T := Real.rpow_one T
    have hrew : (N : ℝ) * ((N : ℝ) * ((Real.log T) ^ 2 * (2 * (N : ℝ)))) =
        2 * (N : ℝ) ^ 3 * (Real.log T) ^ 2 := by ring
    rw [hrew]
    nlinarith [sq_nonneg (Real.log T)]
  nlinarith [sq_nonneg (Real.log T)]

private noncomputable def critZeroCountIoc (a b : ℝ) : ℕ :=
  Complex.zeroCountOn riemannZeta {s : ℂ | s.re = 1 / 2 ∧ s.im ∈ Set.Ioc a b}

private lemma critZeroCountIoc_finite (a b : ℝ) :
    ({s : ℂ | s.re = 1 / 2 ∧ s.im ∈ Set.Ioc a b} ∩ riemannZetaZeros).Finite := by
  have hb : Bornology.IsBounded {s : ℂ | s.re = 1 / 2 ∧ s.im ∈ Set.Ioc a b} :=
    ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).reProdIm (isCompact_Icc (a := a) (b := b))).isBounded.subset
      fun s hs => ⟨⟨by linarith [hs.1], by linarith [hs.1]⟩, ⟨hs.2.1.le, hs.2.2⟩⟩
  exact hb.finite_riemannZeta_zeros

private lemma critZeroCountIoc_eq_sum {a b : ℝ} :
    critZeroCountIoc a b =
      ∑ ρ ∈ (critZeroCountIoc_finite a b).toFinset, analyticOrderNatAt riemannZeta ρ :=
  zeroCountOn_riemannZeta_eq_sum (critZeroCountIoc_finite a b)

private lemma critZeroCountIoc_mono_subset {S₁ S₂ : Set ℂ} (hsub : S₁ ⊆ S₂)
    (hfin : (S₂ ∩ riemannZetaZeros).Finite) :
    Complex.zeroCountOn riemannZeta S₁ ≤ Complex.zeroCountOn riemannZeta S₂ := by
  have hfin1 : (S₁ ∩ riemannZetaZeros).Finite := hfin.subset fun s hs => ⟨hsub hs.1, hs.2⟩
  rw [zeroCountOn_riemannZeta_eq_sum hfin1, zeroCountOn_riemannZeta_eq_sum hfin]
  refine Finset.sum_le_sum_of_subset fun s hs => ?_
  rw [Set.Finite.mem_toFinset] at hs ⊢
  exact ⟨hsub hs.1, hs.2⟩

private lemma critZeroCountIoc_add_le {a b c : ℝ} :
    critZeroCountIoc a c ≤ critZeroCountIoc a b + critZeroCountIoc b c := by
  rw [critZeroCountIoc_eq_sum, critZeroCountIoc_eq_sum, critZeroCountIoc_eq_sum]
  have hsub : (critZeroCountIoc_finite a c).toFinset ⊆
      (critZeroCountIoc_finite a b).toFinset ∪ (critZeroCountIoc_finite b c).toFinset := fun s hs => by
    rw [Finset.mem_union, Set.Finite.mem_toFinset, Set.Finite.mem_toFinset]
    rw [Set.Finite.mem_toFinset] at hs
    rcases le_or_gt s.im b with hle | hgt
    · exact Or.inl ⟨⟨hs.1.1, hs.1.2.1, hle⟩, hs.2⟩
    · exact Or.inr ⟨⟨hs.1.1, hgt, hs.1.2.2⟩, hs.2⟩
  refine (Finset.sum_le_sum_of_subset hsub).trans ?_
  rw [← Finset.sum_union_inter]
  exact Nat.le_add_right _ _

private lemma localPoissonSum_ge_micro_interval {a b t η : ℝ} (hη : 0 < η)
    (ht : t ∈ Set.Icc a b) (hba : b - a ≤ η) (hη_le : η ≤ 1) :
    (critZeroCountIoc a b : ℝ) / (2 * η) ≤ localPoissonSum t η := by
  rw [critZeroCountIoc_eq_sum, Nat.cast_sum, Finset.sum_div]
  dsimp only [localPoissonSum]
  let Z_loc := (isCompact_closedBall ((2 : ℂ) + (t : ℂ) * I) 3).inter_riemannZetaZeros_finite.toFinset
  have hsub : (critZeroCountIoc_finite a b).toFinset ⊆ Z_loc := fun ρ hρ => by
    rw [Set.Finite.mem_toFinset] at hρ
    have hdiff : |ρ.im - t| ≤ η := by
      rw [abs_le]; constructor <;> linarith [hρ.1.2.1, hρ.1.2.2, ht.1, ht.2]
    have hdist : dist ρ ((2 : ℂ) + (t : ℂ) * I) ≤ 3 := by
      rw [Complex.dist_eq]
      have hsq : ‖ρ - ((2 : ℂ) + (t : ℂ) * I)‖ ^ 2 ≤ 3 ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
        simp only [Complex.sub_re, Complex.add_re, Complex.re_ofNat, Complex.mul_re,
          Complex.ofReal_re, Complex.I_re, Complex.ofReal_im, Complex.I_im, mul_zero, sub_zero,
          add_zero, Complex.sub_im, Complex.add_im, Complex.im_ofNat, Complex.mul_im, mul_one,
          zero_add, hρ.1.1]
        have h2 : (ρ.im - t) ^ 2 ≤ η ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg (ρ.im - t)]
        nlinarith
      nlinarith [norm_nonneg (ρ - ((2 : ℂ) + (t : ℂ) * I))]
    exact (Set.Finite.mem_toFinset (isCompact_closedBall ((2 : ℂ) + (t : ℂ) * I) 3).inter_riemannZetaZeros_finite).mpr
      ⟨Metric.mem_closedBall.mpr hdist, hρ.2⟩
  refine (Finset.sum_le_sum fun ρ hρ => ?_).trans
    (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity)
  rw [Set.Finite.mem_toFinset] at hρ
  have hdiff : |t - ρ.im| ≤ η := by
    rw [abs_le]; constructor <;> linarith [hρ.1.2.1, hρ.1.2.2, ht.1, ht.2]
  have hsq : (t - ρ.im) ^ 2 ≤ η ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg (t - ρ.im)]
  have h1 : (2 * η)⁻¹ ≤ η / (η ^ 2 + (t - ρ.im) ^ 2) := by
    rw [inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  rw [div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)

private lemma selberg_g_L2_bound {C_5 T : ℝ} (_hC_5 : 0 ≤ C_5) (hT : Real.exp 32 ≤ T) :
    let X : ℝ := T ^ (1 / 8 : ℝ)
    let η : ℝ := 16 / Real.log T
    let D : ℝ → ℂ := fun t =>
      ∑ n ∈ Finset.Icc 1 ⌊X ^ 2⌋₊,
        (selbergWeight X n : ℂ) * (n : ℂ) ^ (-(((1 / 2 + η : ℝ) : ℂ) + (t : ℂ) * I))
    let g : ℝ → ℝ := fun t =>
      2 * (‖D t‖ + 2 * X / (t ^ 2 * Real.log X) + C_5 * Real.log (T + 4))
    (∫ t in (10 : ℝ)..(T + 2), g t ^ 2) ≤ (12 * (100 + 1 + 4 * C_5 ^ 2)) * T * (Real.log T) ^ 2 := by
  dsimp only
  let X : ℝ := T ^ (1 / 8 : ℝ)
  let η : ℝ := 16 / Real.log T
  let D : ℝ → ℂ := fun t =>
    ∑ n ∈ Finset.Icc 1 ⌊X ^ 2⌋₊,
      (selbergWeight X n : ℂ) * (n : ℂ) ^ (-(((1 / 2 + η : ℝ) : ℂ) + (t : ℂ) * I))
  let g : ℝ → ℝ := fun t =>
    2 * (‖D t‖ + 2 * X / (t ^ 2 * Real.log X) + C_5 * Real.log (T + 4))
  have hT_pos : 0 < T := (Real.exp_pos 32).trans_le hT
  have hlogT_ge : 32 ≤ Real.log T := by
    calc (32 : ℝ) = Real.log (Real.exp 32) := (Real.log_exp 32).symm
      _ ≤ Real.log T := Real.log_le_log (Real.exp_pos 32) hT
  have hT_ge10 : 10 ≤ T := by linarith [Real.add_one_le_exp (32 : ℝ)]
  have hlogX_eq : Real.log X = Real.log T / 8 := by
    dsimp only [X]; rw [Real.log_rpow hT_pos]; ring
  have hX_ge2 : 2 ≤ X := by
    have he4 : Real.exp 4 ≤ X := by
      dsimp only [X]
      calc Real.exp 4 = (Real.exp 32) ^ (1 / 8 : ℝ) := by rw [← Real.exp_mul]; norm_num
        _ ≤ T ^ (1 / 8 : ℝ) := Real.rpow_le_rpow (Real.exp_pos 32).le hT (by norm_num)
    linarith [Real.add_one_le_exp (4 : ℝ)]
  have hη_pos : 0 < η := by dsimp only [η]; positivity
  have hD_c : Continuous D := by
    dsimp only [D]
    refine continuous_finsetSum _ fun n hn => ?_
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by have := (Finset.mem_Icc.mp hn).1; omega : 0 < n)
    exact continuous_const.mul (continuous_const.cpow (by fun_prop) fun _ => Or.inl (by simp [hn_pos]))
  have h2_c : ContinuousOn (fun t : ℝ => 2 * X / (t ^ 2 * Real.log X)) (Set.Icc 10 (T + 2)) := fun t ht => by
    have ht_pos : 0 < t := by linarith [ht.1]
    have hlogX_pos : 0 < Real.log X := by linarith [hlogX_eq]
    exact (continuousAt_const.div ((continuousAt_id.pow 2).mul continuousAt_const)
      (mul_ne_zero (pow_ne_zero 2 ht_pos.ne') hlogX_pos.ne')).continuousWithinAt
  have hg_cont : ContinuousOn (fun t : ℝ => g t ^ 2) (Set.Icc 10 (T + 2)) :=
    (continuousOn_const.mul (((hD_c.norm.continuousOn).add h2_c).add continuousOn_const)).pow 2
  have hiD : IntervalIntegrable (fun t : ℝ => ‖D t‖ ^ 2) volume 10 (T + 2) :=
    (hD_c.norm.pow 2).intervalIntegrable 10 (T + 2)
  have hi2 : IntervalIntegrable (fun t : ℝ => (2 * X / (t ^ 2 * Real.log X)) ^ 2) volume 10 (T + 2) :=
    ((h2_c.pow 2).mono fun t ht => by rwa [uIcc_of_le (by linarith)] at ht).intervalIntegrable
  have hi3 : IntervalIntegrable (fun _ : ℝ => (C_5 * Real.log (T + 4)) ^ 2) volume 10 (T + 2) :=
    continuous_const.intervalIntegrable (μ := volume) 10 (T + 2)
  have hi_g : IntervalIntegrable (fun t : ℝ => g t ^ 2) volume 10 (T + 2) :=
    (hg_cont.mono fun t ht => by rwa [uIcc_of_le (by linarith)] at ht).intervalIntegrable
  have hmono := intervalIntegral.integral_mono_on (by linarith : (10 : ℝ) ≤ T + 2) hi_g
    (((hiD.add hi2).add hi3).const_mul 12) (fun t _ => by
      dsimp only [g]
      nlinarith [sq_nonneg (‖D t‖ - 2 * X / (t ^ 2 * Real.log X)),
        sq_nonneg (‖D t‖ - C_5 * Real.log (T + 4)),
        sq_nonneg (2 * X / (t ^ 2 * Real.log X) - C_5 * Real.log (T + 4))])
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add (hiD.add hi2) hi3,
    intervalIntegral.integral_add hiD hi2] at hmono
  have hb1 : (∫ t in (10 : ℝ)..(T + 2), ‖D t‖ ^ 2) ≤ 100 * T * (Real.log T) ^ 2 :=
    dirichlet_poly_L2_bound hT rfl hη_pos
  have hb2 : (∫ t in (10 : ℝ)..(T + 2), (2 * X / (t ^ 2 * Real.log X)) ^ 2) ≤ T * (Real.log T) ^ 2 := by
    have hinv2_c : ContinuousOn (fun t : ℝ => (t ^ 2)⁻¹) (uIcc 10 (T + 2)) := by
      intro t ht; rw [uIcc_of_le (by linarith)] at ht
      have ht_pos : 0 < t := by linarith [ht.1]
      exact ((continuousAt_id.pow 2).inv₀ (pow_ne_zero 2 ht_pos.ne')).continuousWithinAt
    have hdom : (∫ t in (10 : ℝ)..(T + 2), (2 * X / (t ^ 2 * Real.log X)) ^ 2) ≤
        ∫ t in (10 : ℝ)..(T + 2), (X ^ 2) * (t ^ 2)⁻¹ := by
      refine intervalIntegral.integral_mono_on (by linarith) hi2 (hinv2_c.intervalIntegrable.const_mul _) fun t ht => ?_
      have ht_pos : 0 < t := by linarith [ht.1]
      have hlogX_ge4 : 4 ≤ Real.log X := by linarith [hlogX_eq]
      have h1 : 2 * X / (t ^ 2 * Real.log X) ≤ X / t := by
        rw [div_le_div_iff₀ (by positivity) ht_pos]
        have htr : 2 ≤ t * Real.log X := by nlinarith [ht.1]
        have hXt : 0 < X * t := by positivity
        nlinarith
      have h2 : (2 * X / (t ^ 2 * Real.log X)) ^ 2 ≤ (X / t) ^ 2 := by
        have hnn : 0 ≤ 2 * X / (t ^ 2 * Real.log X) := by positivity
        nlinarith
      exact h2.trans_eq (by rw [div_pow, div_eq_mul_inv])
    have hder : ∀ t ∈ uIcc (10 : ℝ) (T + 2), HasDerivAt (fun x : ℝ => -x⁻¹) ((t ^ 2)⁻¹) t := fun t ht => by
      rw [uIcc_of_le (by linarith)] at ht
      have ht_pos : 0 < t := by linarith [ht.1]
      have h := (hasDerivAt_inv ht_pos.ne').neg
      refine h.congr_deriv ?_; ring
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_eq_sub_of_hasDerivAt hder hinv2_c.intervalIntegrable] at hdom
    have hX2_le : X ^ 2 ≤ T := by
      have hX2_eq : X ^ 2 = T ^ (1 / 4 : ℝ) := by
        dsimp only [X]; rw [← Real.rpow_natCast (T ^ (1 / 8 : ℝ)) 2, ← Real.rpow_mul hT_pos.le]; norm_num
      rw [hX2_eq]
      calc T ^ (1 / 4 : ℝ) ≤ T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
        _ = T := Real.rpow_one T
    have hdiff_le : -(T + 2)⁻¹ - -(10 : ℝ)⁻¹ ≤ 1 := by
      have : (0 : ℝ) < (T + 2)⁻¹ := by positivity
      linarith
    have hlogT2 : 1 ≤ (Real.log T) ^ 2 := by nlinarith
    calc (∫ t in (10 : ℝ)..(T + 2), (2 * X / (t ^ 2 * Real.log X)) ^ 2)
        ≤ X ^ 2 * (-(T + 2)⁻¹ - -(10 : ℝ)⁻¹) := hdom
      _ ≤ X ^ 2 * 1 := mul_le_mul_of_nonneg_left hdiff_le (by positivity)
      _ ≤ T * 1 := by linarith
      _ ≤ T * (Real.log T) ^ 2 := mul_le_mul_of_nonneg_left hlogT2 hT_pos.le
  have hb3 : (∫ _t in (10 : ℝ)..(T + 2), (C_5 * Real.log (T + 4)) ^ 2) ≤ 4 * C_5 ^ 2 * T * (Real.log T) ^ 2 := by
    rw [intervalIntegral.integral_const, smul_eq_mul]
    have hlog4 : Real.log (T + 4) ≤ 2 * Real.log T := by
      have hle : T + 4 ≤ T ^ 2 := by nlinarith
      calc Real.log (T + 4) ≤ Real.log (T ^ 2) := Real.log_le_log (by linarith) hle
        _ = 2 * Real.log T := by rw [Real.log_pow]; push_cast; ring
    have hlog4_nn : 0 ≤ Real.log (T + 4) := Real.log_nonneg (by linarith)
    have hsq1 : (Real.log (T + 4)) ^ 2 ≤ 4 * (Real.log T) ^ 2 := by nlinarith
    have hsq : (C_5 * Real.log (T + 4)) ^ 2 ≤ 4 * C_5 ^ 2 * (Real.log T) ^ 2 := by
      rw [mul_pow]
      calc C_5 ^ 2 * (Real.log (T + 4)) ^ 2 ≤ C_5 ^ 2 * (4 * (Real.log T) ^ 2) :=
            mul_le_mul_of_nonneg_left hsq1 (sq_nonneg C_5)
        _ = 4 * C_5 ^ 2 * (Real.log T) ^ 2 := by ring
    calc (T + 2 - 10) * (C_5 * Real.log (T + 4)) ^ 2
        ≤ T * (4 * C_5 ^ 2 * (Real.log T) ^ 2) := mul_le_mul (by linarith) hsq (by positivity) hT_pos.le
      _ = 4 * C_5 ^ 2 * T * (Real.log T) ^ 2 := by ring
  have hrhs : 12 * (100 * T * (Real.log T) ^ 2 + T * (Real.log T) ^ 2 + 4 * C_5 ^ 2 * T * (Real.log T) ^ 2) =
      12 * (100 + 1 + 4 * C_5 ^ 2) * T * (Real.log T) ^ 2 := by ring
  linarith

private lemma micro_interval_integral_sum {g : ℝ → ℝ} {T δ η : ℝ} (hδ : 0 < δ) (hη : 0 < η)
    (hδη : δ ≤ η) (hη1 : η ≤ 1)
    (hg_cont : ContinuousOn (fun t : ℝ => g t ^ 2) (Set.Icc 10 (T + 2)))
    (hP_le_g : ∀ t ∈ Set.Icc (10 : ℝ) (T + 2), localPoissonSum t η ≤ g t)
    (m : ℕ) (hm : 10 + (m : ℝ) * δ ≤ T + 2) :
    (∑ k ∈ Finset.range m, δ * ((critZeroCountIoc (10 + (k : ℝ) * δ) (10 + ((k + 1 : ℕ) : ℝ) * δ) : ℝ) / (2 * η)) ^ 2) ≤
      ∫ t in (10 : ℝ)..(10 + (m : ℝ) * δ), g t ^ 2 := by
  induction m with
  | zero => simp
  | succ r ihr =>
    have hr_le : 10 + (r : ℝ) * δ ≤ T + 2 := by push_cast at hm; nlinarith
    have ha_ge : 10 ≤ 10 + (r : ℝ) * δ := by nlinarith [Nat.cast_nonneg (α := ℝ) r]
    have hab : 10 + (r : ℝ) * δ ≤ 10 + ((r + 1 : ℕ) : ℝ) * δ := by push_cast; nlinarith
    have hint1 : IntervalIntegrable (fun t : ℝ => g t ^ 2) volume 10 (10 + (r : ℝ) * δ) :=
      (hg_cont.mono fun t ht => by rw [uIcc_of_le ha_ge] at ht; exact ⟨ht.1, ht.2.trans hr_le⟩).intervalIntegrable
    have hint2 : IntervalIntegrable (fun t : ℝ => g t ^ 2) volume (10 + (r : ℝ) * δ) (10 + ((r + 1 : ℕ) : ℝ) * δ) :=
      (hg_cont.mono fun t ht => by rw [uIcc_of_le hab] at ht; exact ⟨ha_ge.trans ht.1, ht.2.trans hm⟩).intervalIntegrable
    rw [Finset.sum_range_succ, ← intervalIntegral.integral_add_adjacent_intervals hint1 hint2]
    have hstep : δ * ((critZeroCountIoc (10 + (r : ℝ) * δ) (10 + ((r + 1 : ℕ) : ℝ) * δ) : ℝ) / (2 * η)) ^ 2 ≤
        ∫ t in (10 + (r : ℝ) * δ)..(10 + ((r + 1 : ℕ) : ℝ) * δ), g t ^ 2 := by
      have hconst : δ * ((critZeroCountIoc (10 + (r : ℝ) * δ) (10 + ((r + 1 : ℕ) : ℝ) * δ) : ℝ) / (2 * η)) ^ 2 =
          ∫ _t in (10 + (r : ℝ) * δ)..(10 + ((r + 1 : ℕ) : ℝ) * δ),
            ((critZeroCountIoc (10 + (r : ℝ) * δ) (10 + ((r + 1 : ℕ) : ℝ) * δ) : ℝ) / (2 * η)) ^ 2 := by
        rw [intervalIntegral.integral_const, smul_eq_mul]; push_cast; ring
      rw [hconst]
      refine intervalIntegral.integral_mono_on hab (continuous_const.intervalIntegrable (μ := volume) _ _) hint2
        fun t ht => ?_
      have h1 := localPoissonSum_ge_micro_interval hη ht (by push_cast; linarith) hη1
      have h2 := hP_le_g t ⟨ha_ge.trans ht.1, ht.2.trans hm⟩
      have h3 : 0 ≤ (critZeroCountIoc (10 + (r : ℝ) * δ) (10 + ((r + 1 : ℕ) : ℝ) * δ) : ℝ) / (2 * η) := by positivity
      nlinarith
    linarith [ihr hr_le]

private lemma sum_critZeroCountIoc_sq_le (hRH : RiemannHypothesis) :
    ∃ C_sq : ℝ, 0 < C_sq ∧ ∀ T : ℝ, Real.exp 32 ≤ T →
      let δ : ℝ := 2 * Real.pi / Real.log T
      let K : ℕ := ⌈(T - 10) / δ⌉₊
      (∑ k ∈ Finset.range (K + 1), (critZeroCountIoc (10 + (k : ℝ) * δ) (10 + ((k + 1 : ℕ) : ℝ) * δ) : ℝ) ^ 2) ≤
        C_sq * T * Real.log T := by
  obtain ⟨C_sel, hC_sel, hsel⟩ := selberg_explicit_bound hRH
  let C_5 : ℝ := C_sel + 12000
  let C_g : ℝ := 12 * (100 + 1 + 4 * C_5 ^ 2)
  refine ⟨512 * C_g / Real.pi + 1, by positivity, ?_⟩
  intro T hT
  dsimp only
  let δ : ℝ := 2 * Real.pi / Real.log T
  let K : ℕ := ⌈(T - 10) / δ⌉₊
  let X : ℝ := T ^ (1 / 8 : ℝ)
  let η : ℝ := 16 / Real.log T
  have hT_pos : 0 < T := (Real.exp_pos 32).trans_le hT
  have hlogT_ge : 32 ≤ Real.log T := by
    calc (32 : ℝ) = Real.log (Real.exp 32) := (Real.log_exp 32).symm
      _ ≤ Real.log T := Real.log_le_log (Real.exp_pos 32) hT
  have hT_ge10 : 10 ≤ T := by linarith [Real.add_one_le_exp (32 : ℝ)]
  have hlogX_eq : Real.log X = Real.log T / 8 := by
    dsimp only [X]; rw [Real.log_rpow hT_pos]; ring
  have hX_ge2 : 2 ≤ X := by
    have he4 : Real.exp 4 ≤ X := by
      dsimp only [X]
      calc Real.exp 4 = (Real.exp 32) ^ (1 / 8 : ℝ) := by rw [← Real.exp_mul]; norm_num
        _ ≤ T ^ (1 / 8 : ℝ) := Real.rpow_le_rpow (Real.exp_pos 32).le hT (by norm_num)
    linarith [Real.add_one_le_exp (4 : ℝ)]
  have hη_pos : 0 < η := by dsimp only [η]; positivity
  have hη_le : η ≤ 1 / 2 := by dsimp only [η]; rw [div_le_iff₀ (by linarith)]; linarith
  have hδ_pos : 0 < δ := by dsimp only [δ]; positivity
  have hδ_le_η : δ ≤ η := by
    dsimp only [δ, η]
    exact div_le_div_of_nonneg_right (by linarith [Real.pi_lt_four]) (by linarith)
  have hδ_le_half : δ ≤ 1 / 2 := hδ_le_η.trans hη_le
  have hcoeff : (X ^ (-2 * η) + X ^ (-η)) / (η * Real.log X) ≤ 1 / 2 := by
    have hηlog : η * Real.log X = 2 := by
      dsimp only [η]; rw [hlogX_eq]; field_simp [(by linarith : Real.log T ≠ 0)]; ring
    have hXη : X ^ (-η) = Real.exp (-2) := by
      rw [Real.rpow_def_of_pos (by linarith : 0 < X), mul_neg, mul_comm (Real.log X), hηlog]
    have hX2η : X ^ (-2 * η) = Real.exp (-4) := by
      rw [Real.rpow_def_of_pos (by linarith : 0 < X)]
      have : Real.log X * (-2 * η) = -4 := by linarith [hηlog]
      rw [this]
    have he2 : Real.exp (-2) ≤ 1 / 2 := by
      rw [Real.exp_neg, inv_eq_one_div]
      refine one_div_le_one_div_of_le (by norm_num) ?_
      linarith [Real.add_one_le_exp (2 : ℝ)]
    have he4 : Real.exp (-4) ≤ 1 / 2 := by
      rw [Real.exp_neg, inv_eq_one_div]
      refine one_div_le_one_div_of_le (by norm_num) ?_
      linarith [Real.add_one_le_exp (4 : ℝ)]
    rw [hηlog, hXη, hX2η]; linarith
  let D : ℝ → ℂ := fun t =>
    ∑ n ∈ Finset.Icc 1 ⌊X ^ 2⌋₊,
      (selbergWeight X n : ℂ) * (n : ℂ) ^ (-(((1 / 2 + η : ℝ) : ℂ) + (t : ℂ) * I))
  let g : ℝ → ℝ := fun t =>
    2 * (‖D t‖ + 2 * X / (t ^ 2 * Real.log X) + C_5 * Real.log (T + 4))
  have hP_le_g : ∀ t ∈ Set.Icc (10 : ℝ) (T + 2), localPoissonSum t η ≤ g t := fun t ht => by
    have h1 := localPoissonSum_le hRH ht.1 hη_pos hη_le
    have h2 := hsel X hX_ge2 t η ht.1 hη_pos hη_le
    dsimp only at h2
    have h3 : ((X ^ (-2 * η) + X ^ (-η)) / (η * Real.log X)) * localPoissonSum t η ≤
        (1 / 2) * localPoissonSum t η :=
      mul_le_mul_of_nonneg_right hcoeff (localPoissonSum_nonneg hη_pos)
    have hlog_le : Real.log (t + 2) ≤ Real.log (T + 4) :=
      Real.log_le_log (by linarith [ht.1]) (by linarith [ht.2])
    dsimp only [g, D, C_5]
    nlinarith
  have hg_cont : ContinuousOn (fun t : ℝ => g t ^ 2) (Set.Icc 10 (T + 2)) := by
    have hD_cont : Continuous D := by
      dsimp only [D]
      refine continuous_finsetSum _ fun n hn => ?_
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by have := (Finset.mem_Icc.mp hn).1; omega : 0 < n)
      exact continuous_const.mul (continuous_const.cpow (by fun_prop) fun _ => Or.inl (by simp [hn_pos]))
    have h2_cont : ContinuousOn (fun t : ℝ => 2 * X / (t ^ 2 * Real.log X)) (Set.Icc 10 (T + 2)) := fun t ht => by
      have ht_pos : 0 < t := by linarith [ht.1]
      have hlogX_pos : 0 < Real.log X := by linarith [hlogX_eq]
      exact (continuousAt_const.div ((continuousAt_id.pow 2).mul continuousAt_const)
        (mul_ne_zero (pow_ne_zero 2 ht_pos.ne') hlogX_pos.ne')).continuousWithinAt
    exact (continuousOn_const.mul (((hD_cont.norm.continuousOn).add h2_cont).add continuousOn_const)).pow 2
  have hK_end : 10 + ((K + 1 : ℕ) : ℝ) * δ ≤ T + 2 := by
    have hK_lt : (K : ℝ) < (T - 10) / δ + 1 := Nat.ceil_lt_add_one (by positivity)
    push_cast
    have hmul : ((K : ℝ) + 1) * δ ≤ ((T - 10) / δ + 2) * δ :=
      mul_le_mul_of_nonneg_right (by linarith) hδ_pos.le
    have hsimp : ((T - 10) / δ + 2) * δ = T - 10 + 2 * δ := by field_simp [hδ_pos.ne']
    linarith
  have hstep1 := micro_interval_integral_sum hδ_pos hη_pos hδ_le_η (by linarith) hg_cont hP_le_g (K + 1) hK_end
  have hstep2 : (∫ t in (10 : ℝ)..(10 + ((K + 1 : ℕ) : ℝ) * δ), g t ^ 2) ≤
      ∫ t in (10 : ℝ)..(T + 2), g t ^ 2 := by
    have hge10 : 10 ≤ 10 + ((K + 1 : ℕ) : ℝ) * δ := by
      have : 0 ≤ ((K + 1 : ℕ) : ℝ) * δ := by positivity
      linarith
    have hint1 : IntervalIntegrable (fun t : ℝ => g t ^ 2) volume 10 (10 + ((K + 1 : ℕ) : ℝ) * δ) :=
      (hg_cont.mono fun t ht => by rw [uIcc_of_le hge10] at ht; exact ⟨ht.1, ht.2.trans hK_end⟩).intervalIntegrable
    have hint2 : IntervalIntegrable (fun t : ℝ => g t ^ 2) volume (10 + ((K + 1 : ℕ) : ℝ) * δ) (T + 2) :=
      (hg_cont.mono fun t ht => by rw [uIcc_of_le hK_end] at ht; exact ⟨hge10.trans ht.1, ht.2⟩).intervalIntegrable
    rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2]
    have hnn : 0 ≤ ∫ t in (10 + ((K + 1 : ℕ) : ℝ) * δ)..(T + 2), g t ^ 2 :=
      intervalIntegral.integral_nonneg hK_end fun _ _ => sq_nonneg _
    linarith
  have hstep3 : (∫ t in (10 : ℝ)..(T + 2), g t ^ 2) ≤ C_g * T * (Real.log T) ^ 2 :=
    selberg_g_L2_bound (by dsimp only [C_5]; linarith) hT
  have hcomb : (Real.pi / 512 * Real.log T) *
      (∑ k ∈ Finset.range (K + 1), (critZeroCountIoc (10 + (k : ℝ) * δ) (10 + ((k + 1 : ℕ) : ℝ) * δ) : ℝ) ^ 2) ≤
      C_g * T * (Real.log T) ^ 2 := by
    have hfactor : (Real.pi / 512 * Real.log T) *
        (∑ k ∈ Finset.range (K + 1), (critZeroCountIoc (10 + (k : ℝ) * δ) (10 + ((k + 1 : ℕ) : ℝ) * δ) : ℝ) ^ 2) =
        ∑ k ∈ Finset.range (K + 1), δ * ((critZeroCountIoc (10 + (k : ℝ) * δ) (10 + ((k + 1 : ℕ) : ℝ) * δ) : ℝ) / (2 * η)) ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      dsimp only [δ, η]
      field_simp [(by linarith : Real.log T ≠ 0), Real.pi_ne_zero]; ring
    rw [hfactor]
    exact (hstep1.trans hstep2).trans hstep3
  have hden_pos : 0 < Real.pi / 512 * Real.log T := by positivity
  have hdiv : (∑ k ∈ Finset.range (K + 1), (critZeroCountIoc (10 + (k : ℝ) * δ) (10 + ((k + 1 : ℕ) : ℝ) * δ) : ℝ) ^ 2) ≤
      (C_g * T * (Real.log T) ^ 2) / (Real.pi / 512 * Real.log T) :=
    (le_div_iff₀' hden_pos).mpr hcomb
  have hsimp : (C_g * T * (Real.log T) ^ 2) / (Real.pi / 512 * Real.log T) =
      (512 * C_g / Real.pi) * T * Real.log T := by
    field_simp [(by linarith : Real.log T ≠ 0), Real.pi_ne_zero]
  rw [hsimp] at hdiv
  have hadd : (512 * C_g / Real.pi) * T * Real.log T ≤ (512 * C_g / Real.pi + 1) * T * Real.log T := by
    have hpos : 0 ≤ T * Real.log T := by positivity
    rw [add_mul, add_mul, one_mul]; linarith
  exact hdiv.trans hadd

private lemma zetaPairCorrelationCount_le_micro_sq {T : ℝ} (hT : Real.exp 32 ≤ T) :
    let δ : ℝ := 2 * Real.pi / Real.log T
    let K : ℕ := ⌈(T - 10) / δ⌉₊
    (MontgomeryPairCorrelationConjecture.zetaPairCorrelationCount T 0 1 : ℝ) ≤
      (critZeroCountIoc 0 11 : ℝ) ^ 2 +
      3 * ∑ k ∈ Finset.range (K + 1),
        (critZeroCountIoc (10 + (k : ℝ) * δ) (10 + ((k + 1 : ℕ) : ℝ) * δ) : ℝ) ^ 2 := by
  dsimp only
  let δ : ℝ := 2 * Real.pi / Real.log T
  let K : ℕ := ⌈(T - 10) / δ⌉₊
  have hlogT_ge : 32 ≤ Real.log T := by
    calc (32 : ℝ) = Real.log (Real.exp 32) := (Real.log_exp 32).symm
      _ ≤ Real.log T := Real.log_le_log (Real.exp_pos 32) hT
  have hT_ge10 : 10 < T := by linarith [Real.add_one_le_exp (32 : ℝ)]
  have hδ_pos : 0 < δ := by dsimp only [δ]; positivity
  have hδ_le1 : δ ≤ 1 := by
    dsimp only [δ]; rw [div_le_one (by linarith)]; linarith [Real.pi_lt_four]
  have hfin_ST : ({s : ℂ | s.re = 1 / 2 ∧ s.im ∈ Set.Ioc 0 T} ∩ riemannZetaZeros).Finite :=
    critZeroCountIoc_finite 0 T
  let Γ_set : Set ℝ := Complex.im '' ({s : ℂ | s.re = 1 / 2 ∧ s.im ∈ Set.Ioc 0 T} ∩ riemannZetaZeros)
  have hfin_Γ : Γ_set.Finite := hfin_ST.image Complex.im
  have hpair_eq : MontgomeryPairCorrelationConjecture.zetaPairCorrelationCount T 0 1 =
      ∑ γ₂ ∈ hfin_Γ.toFinset,
        MontgomeryPairCorrelationConjecture.zetaCriticalZeroMultiplicity γ₂ *
          Complex.zeroCountOn riemannZeta
            {s : ℂ | s.re = 1 / 2 ∧ s.im ∈ Set.Ioc 0 T ∧
              2 * Real.pi * 0 / Real.log T ≤ s.im - γ₂ ∧
              s.im - γ₂ ≤ 2 * Real.pi * 1 / Real.log T} := by
    dsimp only [MontgomeryPairCorrelationConjecture.zetaPairCorrelationCount]
    rw [← finsum_mem_coe_finset (s := hfin_Γ.toFinset)]
    refine finsum_mem_inter_support_eq' _ _ _ fun γ hγ => ?_
    have hsupp : MontgomeryPairCorrelationConjecture.zetaCriticalZeroMultiplicity γ *
        Complex.zeroCountOn riemannZeta
          {s : ℂ | s.re = 1 / 2 ∧ s.im ∈ Set.Ioc 0 T ∧
            2 * Real.pi * 0 / Real.log T ≤ s.im - γ ∧
            s.im - γ ≤ 2 * Real.pi * 1 / Real.log T} ≠ 0 := Function.mem_support.mp hγ
    have hmult_ne : MontgomeryPairCorrelationConjecture.zetaCriticalZeroMultiplicity γ ≠ 0 := by
      intro hz; apply hsupp; simp [hz]
    have hζ0 : riemannZeta ((1 / 2 : ℂ) + Complex.I * (γ : ℂ)) = 0 := by
      by_contra hnz
      apply hmult_ne
      dsimp only [MontgomeryPairCorrelationConjecture.zetaCriticalZeroMultiplicity]
      rw [Complex.zeroCountOn_singleton]
      exact Complex.analyticOrderNatAt_eq_zero_of_ne_zero hnz
    constructor
    · intro hγ_mem
      rw [Finset.mem_coe, Set.Finite.mem_toFinset]
      exact ⟨(1 / 2 : ℂ) + Complex.I * (γ : ℂ), ⟨⟨by simp, by simpa using hγ_mem⟩, hζ0⟩, by simp⟩
    · intro hγ_mem
      rw [Finset.mem_coe, Set.Finite.mem_toFinset] at hγ_mem
      rcases hγ_mem with ⟨s, hs, rfl⟩
      exact hs.1.2
  have hmult_sum_le : ∀ (F : Finset ℝ) (a b : ℝ), (∀ γ ∈ F, γ ∈ Set.Ioc a b) →
      (∑ γ ∈ F, MontgomeryPairCorrelationConjecture.zetaCriticalZeroMultiplicity γ) ≤ critZeroCountIoc a b := by
    intro F a b hF
    rw [critZeroCountIoc_eq_sum]
    let F_nz : Finset ℝ := F.filter (fun γ : ℝ => riemannZeta ((1 / 2 : ℂ) + Complex.I * (γ : ℂ)) = 0)
    have hfilt : (∑ γ ∈ F, MontgomeryPairCorrelationConjecture.zetaCriticalZeroMultiplicity γ) =
        ∑ γ ∈ F_nz, analyticOrderNatAt riemannZeta ((1 / 2 : ℂ) + Complex.I * (γ : ℂ)) := by
      rw [← Finset.sum_filter_add_sum_filter_not F (fun γ : ℝ => riemannZeta ((1 / 2 : ℂ) + Complex.I * (γ : ℂ)) = 0)]
      have hzero : (∑ γ ∈ F.filter (fun γ : ℝ => ¬riemannZeta ((1 / 2 : ℂ) + Complex.I * (γ : ℂ)) = 0),
          MontgomeryPairCorrelationConjecture.zetaCriticalZeroMultiplicity γ) = 0 := by
        refine Finset.sum_eq_zero fun γ hγ => ?_
        dsimp only [MontgomeryPairCorrelationConjecture.zetaCriticalZeroMultiplicity]
        rw [Complex.zeroCountOn_singleton]
        exact Complex.analyticOrderNatAt_eq_zero_of_ne_zero (Finset.mem_filter.mp hγ).2
      rw [hzero, add_zero]
      refine Finset.sum_congr rfl fun γ _ => by
        dsimp only [MontgomeryPairCorrelationConjecture.zetaCriticalZeroMultiplicity]
        rw [Complex.zeroCountOn_singleton]
    rw [hfilt]
    have himg : (∑ γ ∈ F_nz, analyticOrderNatAt riemannZeta ((1 / 2 : ℂ) + Complex.I * (γ : ℂ))) =
        ∑ s ∈ F_nz.image (fun γ : ℝ => (1 / 2 : ℂ) + Complex.I * (γ : ℂ)), analyticOrderNatAt riemannZeta s := by
      symm
      refine Finset.sum_image fun x _ y _ heq => ?_
      have := congrArg Complex.im heq; simpa using this
    rw [himg]
    refine Finset.sum_le_sum_of_subset fun s hs => ?_
    rcases Finset.mem_image.mp hs with ⟨γ, hγ, rfl⟩
    rw [Set.Finite.mem_toFinset]
    have hγm := Finset.mem_filter.mp hγ
    exact ⟨⟨by simp, by simpa using hF γ hγm.1⟩, hγm.2⟩
  let Γ_low := hfin_Γ.toFinset.filter (fun γ => γ ≤ 10)
  let Γ_hi := hfin_Γ.toFinset.filter (fun γ => ¬(γ ≤ 10))
  have hnat_bound : MontgomeryPairCorrelationConjecture.zetaPairCorrelationCount T 0 1 ≤
      critZeroCountIoc 0 11 ^ 2 +
      3 * ∑ k ∈ Finset.range (K + 1),
        critZeroCountIoc (10 + (k : ℝ) * δ) (10 + ((k + 1 : ℕ) : ℝ) * δ) ^ 2 := by
    rw [hpair_eq, ← Finset.sum_filter_add_sum_filter_not hfin_Γ.toFinset (fun γ => γ ≤ 10)]
    have hlow_le : (∑ γ₂ ∈ Γ_low, MontgomeryPairCorrelationConjecture.zetaCriticalZeroMultiplicity γ₂ *
          Complex.zeroCountOn riemannZeta
            {s : ℂ | s.re = 1 / 2 ∧ s.im ∈ Set.Ioc 0 T ∧
              2 * Real.pi * 0 / Real.log T ≤ s.im - γ₂ ∧
              s.im - γ₂ ≤ 2 * Real.pi * 1 / Real.log T}) ≤ critZeroCountIoc 0 11 ^ 2 := by
      have hterm : ∀ γ₂ ∈ Γ_low,
          MontgomeryPairCorrelationConjecture.zetaCriticalZeroMultiplicity γ₂ *
            Complex.zeroCountOn riemannZeta
              {s : ℂ | s.re = 1 / 2 ∧ s.im ∈ Set.Ioc 0 T ∧
                2 * Real.pi * 0 / Real.log T ≤ s.im - γ₂ ∧
                s.im - γ₂ ≤ 2 * Real.pi * 1 / Real.log T} ≤
          MontgomeryPairCorrelationConjecture.zetaCriticalZeroMultiplicity γ₂ * critZeroCountIoc 0 11 := by
        intro γ₂ hγ₂
        refine Nat.mul_le_mul_left _ ?_
        have hγ₂_le : γ₂ ≤ 10 := (Finset.mem_filter.mp hγ₂).2
        refine critZeroCountIoc_mono_subset (fun s hs => ?_) (critZeroCountIoc_finite 0 11)
        have hδ' : 2 * Real.pi * 1 / Real.log T = δ := by dsimp only [δ]; ring
        exact ⟨hs.1, hs.2.1.1, by linarith [hs.2.2.2, hδ']⟩
      refine (Finset.sum_le_sum hterm).trans ?_
      rw [← Finset.sum_mul, sq]
      refine Nat.mul_le_mul_right _ (hmult_sum_le Γ_low 0 11 fun γ hγ => ?_)
      have hγm := Finset.mem_filter.mp hγ
      rcases (Set.Finite.mem_toFinset hfin_Γ).mp hγm.1 with ⟨s, hs, rfl⟩
      exact ⟨hs.1.2.1, by linarith [hγm.2]⟩
    have hhi_le : (∑ γ₂ ∈ Γ_hi, MontgomeryPairCorrelationConjecture.zetaCriticalZeroMultiplicity γ₂ *
          Complex.zeroCountOn riemannZeta
            {s : ℂ | s.re = 1 / 2 ∧ s.im ∈ Set.Ioc 0 T ∧
              2 * Real.pi * 0 / Real.log T ≤ s.im - γ₂ ∧
              s.im - γ₂ ≤ 2 * Real.pi * 1 / Real.log T}) ≤
        3 * ∑ k ∈ Finset.range (K + 1),
          critZeroCountIoc (10 + (k : ℝ) * δ) (10 + ((k + 1 : ℕ) : ℝ) * δ) ^ 2 := by
      let idx : ℝ → ℕ := fun γ => ⌈(γ - 10) / δ⌉₊ - 1
      have hmaps : ∀ γ ∈ Γ_hi, idx γ ∈ Finset.range K := fun γ hγ => by
        rw [Finset.mem_range]
        have hγm := Finset.mem_filter.mp hγ
        have hgt10 : 10 < γ := not_le.mp hγm.2
        rcases (Set.Finite.mem_toFinset hfin_Γ).mp hγm.1 with ⟨s, hs, rfl⟩
        have h1 : 1 ≤ ⌈(s.im - 10) / δ⌉₊ := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (div_pos (by linarith) hδ_pos)).ne'
        have h2 : ⌈(s.im - 10) / δ⌉₊ ≤ K := Nat.ceil_mono (div_le_div_of_nonneg_right (by linarith [hs.1.2.2]) hδ_pos.le)
        dsimp only [idx]; omega
      rw [← Finset.sum_fiberwise_of_maps_to hmaps]
      have hfib : ∀ k ∈ Finset.range K,
          (∑ γ₂ ∈ Γ_hi.filter (fun γ => idx γ = k),
            MontgomeryPairCorrelationConjecture.zetaCriticalZeroMultiplicity γ₂ *
              Complex.zeroCountOn riemannZeta
                {s : ℂ | s.re = 1 / 2 ∧ s.im ∈ Set.Ioc 0 T ∧
                  2 * Real.pi * 0 / Real.log T ≤ s.im - γ₂ ∧
                  s.im - γ₂ ≤ 2 * Real.pi * 1 / Real.log T}) ≤
          critZeroCountIoc (10 + (k : ℝ) * δ) (10 + ((k + 1 : ℕ) : ℝ) * δ) *
            (critZeroCountIoc (10 + (k : ℝ) * δ) (10 + ((k + 1 : ℕ) : ℝ) * δ) +
             critZeroCountIoc (10 + ((k + 1 : ℕ) : ℝ) * δ) (10 + ((k + 2 : ℕ) : ℝ) * δ)) := by
        intro k _
        have hmem_Ioc : ∀ γ ∈ Γ_hi.filter (fun γ => idx γ = k),
            γ ∈ Set.Ioc (10 + (k : ℝ) * δ) (10 + ((k + 1 : ℕ) : ℝ) * δ) := by
          intro γ hγ
          have h1 := Finset.mem_filter.mp hγ
          have hgt10 : 10 < γ := not_le.mp (Finset.mem_filter.mp h1.1).2
          have hpos : 0 < (γ - 10) / δ := div_pos (by linarith) hδ_pos
          have hceil_pos : 1 ≤ ⌈(γ - 10) / δ⌉₊ := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr hpos).ne'
          have hceil_eq : ⌈(γ - 10) / δ⌉₊ = k + 1 := by dsimp only [idx] at h1; omega
          have hle : (γ - 10) / δ ≤ ((k + 1 : ℕ) : ℝ) := by rw [← hceil_eq]; exact Nat.le_ceil _
          have hlt : (k : ℝ) < (γ - 10) / δ := Nat.lt_ceil.mp (by omega : k < ⌈(γ - 10) / δ⌉₊)
          exact ⟨by have := (lt_div_iff₀ hδ_pos).mp hlt; linarith,
                 by have := (div_le_iff₀ hδ_pos).mp hle; linarith⟩
        have hterm : ∀ γ₂ ∈ Γ_hi.filter (fun γ => idx γ = k),
            MontgomeryPairCorrelationConjecture.zetaCriticalZeroMultiplicity γ₂ *
              Complex.zeroCountOn riemannZeta
                {s : ℂ | s.re = 1 / 2 ∧ s.im ∈ Set.Ioc 0 T ∧
                  2 * Real.pi * 0 / Real.log T ≤ s.im - γ₂ ∧
                  s.im - γ₂ ≤ 2 * Real.pi * 1 / Real.log T} ≤
            MontgomeryPairCorrelationConjecture.zetaCriticalZeroMultiplicity γ₂ *
              (critZeroCountIoc (10 + (k : ℝ) * δ) (10 + ((k + 1 : ℕ) : ℝ) * δ) +
               critZeroCountIoc (10 + ((k + 1 : ℕ) : ℝ) * δ) (10 + ((k + 2 : ℕ) : ℝ) * δ)) := by
          intro γ₂ hγ₂
          refine Nat.mul_le_mul_left _ ?_
          have hγ₂_m := hmem_Ioc γ₂ hγ₂
          have hsub : Complex.zeroCountOn riemannZeta
              {s : ℂ | s.re = 1 / 2 ∧ s.im ∈ Set.Ioc 0 T ∧
                2 * Real.pi * 0 / Real.log T ≤ s.im - γ₂ ∧
                s.im - γ₂ ≤ 2 * Real.pi * 1 / Real.log T} ≤
              critZeroCountIoc (10 + (k : ℝ) * δ) (10 + ((k + 2 : ℕ) : ℝ) * δ) := by
            refine critZeroCountIoc_mono_subset (fun s hs => ?_)
              (critZeroCountIoc_finite (10 + (k : ℝ) * δ) (10 + ((k + 2 : ℕ) : ℝ) * δ))
            have h0 : 2 * Real.pi * 0 / Real.log T = 0 := by ring
            have h1 : 2 * Real.pi * 1 / Real.log T = δ := by dsimp only [δ]; ring
            have h2 : 10 + ((k + 1 : ℕ) : ℝ) * δ + δ = 10 + ((k + 2 : ℕ) : ℝ) * δ := by push_cast; ring
            exact ⟨hs.1, by linarith [hs.2.2.1, h0, hγ₂_m.1], by linarith [hs.2.2.2, h1, h2, hγ₂_m.2]⟩
          exact hsub.trans critZeroCountIoc_add_le
        refine (Finset.sum_le_sum hterm).trans ?_
        rw [← Finset.sum_mul]
        exact Nat.mul_le_mul_right _ (hmult_sum_le _ _ _ hmem_Ioc)
      let N : ℕ → ℕ := fun k => critZeroCountIoc (10 + (k : ℝ) * δ) (10 + ((k + 1 : ℕ) : ℝ) * δ)
      have hquad : ∀ k ∈ Finset.range K, N k * (N k + N (k + 1)) ≤ 2 * N k ^ 2 + N (k + 1) ^ 2 := by
        intro k _
        have hcross : N k * N (k + 1) ≤ N k ^ 2 + N (k + 1) ^ 2 := by
          rcases le_total (N k) (N (k + 1)) with hle | hle
          · calc N k * N (k + 1) ≤ N (k + 1) * N (k + 1) := Nat.mul_le_mul_right _ hle
              _ = N (k + 1) ^ 2 := (sq _).symm
              _ ≤ N k ^ 2 + N (k + 1) ^ 2 := Nat.le_add_left _ _
          · calc N k * N (k + 1) ≤ N k * N k := Nat.mul_le_mul_left _ hle
              _ = N k ^ 2 := (sq _).symm
              _ ≤ N k ^ 2 + N (k + 1) ^ 2 := Nat.le_add_right _ _
        have hrew : N k * (N k + N (k + 1)) = N k ^ 2 + N k * N (k + 1) := by ring
        omega
      calc (∑ k ∈ Finset.range K, ∑ γ₂ ∈ Γ_hi.filter (fun γ => idx γ = k), _)
          ≤ ∑ k ∈ Finset.range K, (2 * N k ^ 2 + N (k + 1) ^ 2) :=
            Finset.sum_le_sum fun k hk => (hfib k hk).trans (hquad k hk)
        _ = 2 * (∑ k ∈ Finset.range K, N k ^ 2) + ∑ k ∈ Finset.range K, N (k + 1) ^ 2 := by
            rw [Finset.sum_add_distrib, Finset.mul_sum]
        _ ≤ 2 * (∑ k ∈ Finset.range (K + 1), N k ^ 2) + ∑ k ∈ Finset.range (K + 1), N k ^ 2 := by
            have h1 : ∑ k ∈ Finset.range K, N k ^ 2 ≤ ∑ k ∈ Finset.range (K + 1), N k ^ 2 := by
              rw [Finset.sum_range_succ]; exact Nat.le_add_right _ _
            have h2 : ∑ k ∈ Finset.range K, N (k + 1) ^ 2 ≤ ∑ k ∈ Finset.range (K + 1), N k ^ 2 := by
              rw [Finset.sum_range_succ']; exact Nat.le_add_right _ _
            omega
        _ = 3 * ∑ k ∈ Finset.range (K + 1), N k ^ 2 := by ring
    exact Nat.add_le_add hlow_le hhi_le
  exact_mod_cast hnat_bound

theorem montgomery_pair_correlation_upper_bound :
    RiemannHypothesis → ∃ C : ℝ, 0 < C ∧ ∀ᶠ T : ℝ in atTop,
      (MontgomeryPairCorrelationConjecture.zetaPairCorrelationCount T 0 1 : ℝ) /
        ((T / (2 * Real.pi)) * Real.log T) ≤ C := by
  intro hRH
  obtain ⟨C_sq, hC_sq, hsq⟩ := sum_critZeroCountIoc_sq_le hRH
  let C : ℝ := 2 * Real.pi * (3 * C_sq + 1)
  refine ⟨C, by positivity, ?_⟩
  let T0 : ℝ := max (Real.exp 32) ((critZeroCountIoc 0 11 : ℝ) ^ 2 + 1)
  filter_upwards [eventually_ge_atTop T0] with T hT
  have hTe : Real.exp 32 ≤ T := (le_max_left _ _).trans hT
  have hTc : (critZeroCountIoc 0 11 : ℝ) ^ 2 + 1 ≤ T := (le_max_right _ _).trans hT
  have hlogT_ge : 32 ≤ Real.log T := by
    calc (32 : ℝ) = Real.log (Real.exp 32) := (Real.log_exp 32).symm
      _ ≤ Real.log T := Real.log_le_log (Real.exp_pos 32) hTe
  have hT_pos : 0 < T := (Real.exp_pos 32).trans_le hTe
  have hden_pos : 0 < (T / (2 * Real.pi)) * Real.log T := by positivity
  rw [div_le_iff₀ hden_pos]
  have h1 := zetaPairCorrelationCount_le_micro_sq hTe
  have h2 := hsq T hTe
  dsimp only at h1 h2
  have h3 : (critZeroCountIoc 0 11 : ℝ) ^ 2 ≤ T * Real.log T := by nlinarith
  have h4 : C * ((T / (2 * Real.pi)) * Real.log T) = (3 * C_sq + 1) * T * Real.log T := by
    dsimp only [C]; field_simp [Real.pi_ne_zero]
  rw [h4]; linarith

end MontgomeryPairBoundBSub2

theorem OMA.solution :
    OMA.R_MontgomeryPairCorrelationConjecture_montgomery_pair_correlation_conjecture_R1_H1_R2_H2_R1.H1 :=
  MontgomeryPairBoundBSub2.montgomery_pair_correlation_upper_bound
