import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H2_R2_H2_R1_H2_R1_H3_R1_H3_R1
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.PSeries
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-
Proof of `WeierstrassCurve.Affine.Rat.weakBSD.R3.H2.R2.H2.R1.H2.R1.H3.R1.H3.R1.H1`:
Vanishing of the Gaussian-lattice trace `U` for odd squarefree `n ≡ 5 (mod 8)`.
-/

namespace WeakBSDGaussianTraceSub2

open MeasureTheory Set Filter Topology
open scoped ComplexConjugate Real

/- Section 1: 1D Gaussian Fourier Transform and 1D Gaussian Poisson Summation -/

private lemma integrable_abs_mul_exp_neg_sq {a : ℝ} (ha : 0 < a) :
    Integrable (fun x : ℝ => |x| * Real.exp (-a * x ^ 2)) volume := by
  have h1 : Integrable (fun x : ℝ => x * Real.exp (-a * x ^ 2)) volume :=
    integrable_mul_exp_neg_mul_sq ha
  refine h1.norm.congr (Filter.Eventually.of_forall fun x => ?_)
  simp [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]

private lemma integrable_exp_neg_sq_mul_cos {a : ℝ} (ha : 0 < a) (ξ : ℝ) :
    Integrable (fun x : ℝ => Real.exp (-a * x ^ 2) * Real.cos (2 * Real.pi * ξ * x)) volume := by
  refine (integrable_exp_neg_mul_sq ha).mono' (by fun_prop) (Filter.Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
  exact mul_le_of_le_one_right (Real.exp_pos _).le (Real.abs_cos_le_one _)

private lemma integrable_x_exp_neg_sq_mul_sin {a : ℝ} (ha : 0 < a) (ξ : ℝ) :
    Integrable (fun x : ℝ => x * Real.exp (-a * x ^ 2) * Real.sin (2 * Real.pi * ξ * x)) volume := by
  refine (integrable_abs_mul_exp_neg_sq ha).mono' (by fun_prop)
    (Filter.Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
  exact mul_le_of_le_one_right (by positivity) (Real.abs_sin_le_one _)

private lemma gaussian_fourier_cos_deriv {s : ℝ} (hs : 0 < s) (ξ : ℝ) :
    HasDerivAt
      (fun u : ℝ => ∫ x : ℝ, Real.exp (-(Real.pi * s) * x ^ 2) * Real.cos (2 * Real.pi * u * x))
      (∫ x : ℝ, -(2 * Real.pi * x * Real.exp (-(Real.pi * s) * x ^ 2) *
        Real.sin (2 * Real.pi * ξ * x)))
      ξ := by
  have ha : 0 < Real.pi * s := mul_pos Real.pi_pos hs
  let F : ℝ → ℝ → ℝ := fun u x =>
    Real.exp (-(Real.pi * s) * x ^ 2) * Real.cos (2 * Real.pi * u * x)
  let F' : ℝ → ℝ → ℝ := fun u x =>
    -(2 * Real.pi * x * Real.exp (-(Real.pi * s) * x ^ 2) * Real.sin (2 * Real.pi * u * x))
  let bound : ℝ → ℝ := fun x => 2 * Real.pi * (|x| * Real.exp (-(Real.pi * s) * x ^ 2))
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le (𝕜 := ℝ) (μ := volume)
    (s := Set.univ) (F := F) (F' := F') (x₀ := ξ) (bound := bound)
    Filter.univ_mem
    (Filter.Eventually.of_forall fun u => (by fun_prop : Continuous (F u)).aestronglyMeasurable)
    (integrable_exp_neg_sq_mul_cos ha ξ)
    (by fun_prop : Continuous (F' ξ)).aestronglyMeasurable
    (Filter.Eventually.of_forall fun x u _ => by
      dsimp only [F', bound]
      rw [Real.norm_eq_abs, abs_neg, abs_mul, abs_mul, abs_mul,
        abs_of_pos (mul_pos (by norm_num) Real.pi_pos), abs_of_pos (Real.exp_pos _)]
      have hsin : |Real.sin (2 * Real.pi * u * x)| ≤ 1 := Real.abs_sin_le_one _
      calc 2 * Real.pi * |x| * Real.exp (-(Real.pi * s) * x ^ 2) * |Real.sin (2 * Real.pi * u * x)|
          ≤ 2 * Real.pi * |x| * Real.exp (-(Real.pi * s) * x ^ 2) * 1 :=
            mul_le_mul_of_nonneg_left hsin (by positivity)
        _ = 2 * Real.pi * (|x| * Real.exp (-(Real.pi * s) * x ^ 2)) := by ring)
    ((integrable_abs_mul_exp_neg_sq ha).const_mul (2 * Real.pi))
    (Filter.Eventually.of_forall fun x u _ => by
      dsimp only [F, F']
      have h1 : HasDerivAt (fun v : ℝ => 2 * Real.pi * v * x) (2 * Real.pi * x) u := by
        simpa [mul_assoc, mul_comm, mul_left_comm] using
          ((hasDerivAt_id u).const_mul (2 * Real.pi)).mul_const x
      have h2 := (Real.hasDerivAt_cos (2 * Real.pi * u * x)).comp u h1
      have h3 := h2.const_mul (Real.exp (-(Real.pi * s) * x ^ 2))
      refine h3.congr_deriv ?_
      ring)
  exact h.2

private lemma gaussian_ibp_sin {s : ℝ} (hs : 0 < s) (ξ : ℝ) :
    (∫ x : ℝ, -(2 * Real.pi * x * Real.exp (-(Real.pi * s) * x ^ 2) *
      Real.sin (2 * Real.pi * ξ * x))) =
    -(2 * Real.pi * ξ / s) *
      ∫ x : ℝ, Real.exp (-(Real.pi * s) * x ^ 2) * Real.cos (2 * Real.pi * ξ * x) := by
  have ha : 0 < Real.pi * s := mul_pos Real.pi_pos hs
  let f : ℝ → ℝ := fun x =>
    -(2 * Real.pi * x * Real.exp (-(Real.pi * s) * x ^ 2) * Real.sin (2 * Real.pi * ξ * x))
  let g : ℝ → ℝ := fun x =>
    Real.exp (-(Real.pi * s) * x ^ 2) * Real.cos (2 * Real.pi * ξ * x)
  have hf_int : Integrable f volume := by
    have h1 := (integrable_x_exp_neg_sq_mul_sin ha ξ).const_mul (-(2 * Real.pi))
    refine h1.congr (Filter.Eventually.of_forall fun x => ?_)
    dsimp only [f]; ring
  have hg_int : Integrable g volume := integrable_exp_neg_sq_mul_cos ha ξ
  have hlim_f : Tendsto (fun R : ℝ => ∫ x in (-R)..R, f x) atTop (𝓝 (∫ x, f x)) :=
    intervalIntegral_tendsto_integral hf_int tendsto_neg_atTop_atBot tendsto_id
  have hlim_g : Tendsto (fun R : ℝ => ∫ x in (-R)..R, g x) atTop (𝓝 (∫ x, g x)) :=
    intervalIntegral_tendsto_integral hg_int tendsto_neg_atTop_atBot tendsto_id
  have hibp : ∀ R : ℝ,
      s * (∫ x in (-R)..R, f x) =
        (Real.exp (-(Real.pi * s) * R ^ 2) * Real.sin (2 * Real.pi * ξ * R) -
         Real.exp (-(Real.pi * s) * (-R) ^ 2) * Real.sin (2 * Real.pi * ξ * (-R))) -
        (2 * Real.pi * ξ) * (∫ x in (-R)..R, g x) := by
    intro R
    let u : ℝ → ℝ := fun x => Real.exp (-(Real.pi * s) * x ^ 2)
    let u' : ℝ → ℝ := fun x => -(2 * Real.pi * s) * x * Real.exp (-(Real.pi * s) * x ^ 2)
    let v : ℝ → ℝ := fun x => Real.sin (2 * Real.pi * ξ * x)
    let v' : ℝ → ℝ := fun x => (2 * Real.pi * ξ) * Real.cos (2 * Real.pi * ξ * x)
    have hu : ∀ x ∈ uIcc (-R) R, HasDerivAt u (u' x) x := fun x _ => by
      dsimp only [u, u']
      have h1 : HasDerivAt (fun t : ℝ => -(Real.pi * s) * t ^ 2) (-(Real.pi * s) * (2 * x)) x := by
        simpa [pow_one] using (hasDerivAt_pow 2 x).const_mul (-(Real.pi * s))
      refine (Real.hasDerivAt_exp _).comp x h1 |>.congr_deriv ?_
      ring
    have hv : ∀ x ∈ uIcc (-R) R, HasDerivAt v (v' x) x := fun x _ => by
      dsimp only [v, v']
      have h1 : HasDerivAt (fun t : ℝ => 2 * Real.pi * ξ * t) (2 * Real.pi * ξ) x := by
        simpa using (hasDerivAt_id x).const_mul (2 * Real.pi * ξ)
      refine (Real.hasDerivAt_sin _).comp x h1 |>.congr_deriv ?_
      ring
    have hparts := intervalIntegral.integral_deriv_mul_eq_sub_of_hasDerivAt
      (fun x hx => (hu x hx).continuousAt.continuousWithinAt)
      (fun x hx => (hv x hx).continuousAt.continuousWithinAt)
      (fun x hx => hu x (Ioo_subset_Icc_self hx))
      (fun x hx => hv x (Ioo_subset_Icc_self hx))
      ((by fun_prop : Continuous u').intervalIntegrable (-R) R)
      ((by fun_prop : Continuous v').intervalIntegrable (-R) R)
    have hadd : ∫ x in (-R)..R, (u' x * v x + u x * v' x) =
        (∫ x in (-R)..R, u' x * v x) + (∫ x in (-R)..R, u x * v' x) :=
      intervalIntegral.integral_add
        ((by fun_prop : Continuous (fun x => u' x * v x)).intervalIntegrable (-R) R)
        ((by fun_prop : Continuous (fun x => u x * v' x)).intervalIntegrable (-R) R)
    have hlhs : ∫ x in (-R)..R, u' x * v x = s * ∫ x in (-R)..R, f x := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun x _ => ?_
      dsimp only [u', v, f]; ring
    have hrhs : ∫ x in (-R)..R, u x * v' x = (2 * Real.pi * ξ) * ∫ x in (-R)..R, g x := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun x _ => ?_
      dsimp only [u, v', g]; ring
    rw [hadd, hlhs, hrhs] at hparts
    dsimp only [u, v] at hparts
    linarith
  have hbd : Tendsto (fun R : ℝ =>
      Real.exp (-(Real.pi * s) * R ^ 2) * Real.sin (2 * Real.pi * ξ * R) -
      Real.exp (-(Real.pi * s) * (-R) ^ 2) * Real.sin (2 * Real.pi * ξ * (-R))) atTop (𝓝 0) := by
    have hexp : Tendsto (fun R : ℝ => Real.exp (-(Real.pi * s) * R ^ 2)) atTop (𝓝 0) := by
      have hsq : Tendsto (fun R : ℝ => -(Real.pi * s) * R ^ 2) atTop atBot := by
        have h1 : Tendsto (fun R : ℝ => R ^ 2) atTop atTop :=
          tendsto_pow_atTop (by norm_num : 2 ≠ 0)
        have h2 : Tendsto (fun R : ℝ => -((Real.pi * s) * R ^ 2)) atTop atBot :=
          tendsto_neg_atTop_atBot.comp (h1.const_mul_atTop ha)
        refine h2.congr fun R => by ring
      exact Real.tendsto_exp_atBot.comp hsq
    have h1 : Tendsto (fun R : ℝ =>
        Real.exp (-(Real.pi * s) * R ^ 2) * Real.sin (2 * Real.pi * ξ * R)) atTop (𝓝 0) := by
      refine squeeze_zero_norm (fun R => ?_) hexp
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      exact mul_le_of_le_one_right (Real.exp_pos _).le (Real.abs_sin_le_one _)
    have h2 : Tendsto (fun R : ℝ =>
        Real.exp (-(Real.pi * s) * (-R) ^ 2) * Real.sin (2 * Real.pi * ξ * (-R))) atTop (𝓝 0) := by
      refine squeeze_zero_norm (fun R => ?_) hexp
      rw [Real.norm_eq_abs, abs_mul, neg_sq, abs_of_pos (Real.exp_pos _)]
      exact mul_le_of_le_one_right (Real.exp_pos _).le (Real.abs_sin_le_one _)
    simpa using h1.sub h2
  have hlim_lhs : Tendsto (fun R : ℝ => s * ∫ x in (-R)..R, f x) atTop (𝓝 (s * ∫ x, f x)) :=
    hlim_f.const_mul s
  have hlim_rhs : Tendsto (fun R : ℝ =>
      (Real.exp (-(Real.pi * s) * R ^ 2) * Real.sin (2 * Real.pi * ξ * R) -
       Real.exp (-(Real.pi * s) * (-R) ^ 2) * Real.sin (2 * Real.pi * ξ * (-R))) -
      (2 * Real.pi * ξ) * (∫ x in (-R)..R, g x)) atTop (𝓝 (0 - (2 * Real.pi * ξ) * ∫ x, g x)) :=
    hbd.sub (hlim_g.const_mul (2 * Real.pi * ξ))
  have heq : s * ∫ x, f x = 0 - (2 * Real.pi * ξ) * ∫ x, g x :=
    tendsto_nhds_unique hlim_lhs (by simpa only [hibp] using hlim_rhs)
  have hs0 : s ≠ 0 := hs.ne'
  change ∫ x, f x = -(2 * Real.pi * ξ / s) * ∫ x, g x
  have hdiv : ∫ x, f x = -(2 * Real.pi * ξ * ∫ x, g x) / s := by
    rw [eq_div_iff hs0]
    linarith
  rw [hdiv]; ring

private lemma gaussian_fourier_cos {s : ℝ} (hs : 0 < s) (ξ : ℝ) :
    (∫ x : ℝ, Real.exp (-(Real.pi * s) * x ^ 2) * Real.cos (2 * Real.pi * ξ * x)) =
      (Real.sqrt s)⁻¹ * Real.exp (-(Real.pi * ξ ^ 2 / s)) := by
  let F : ℝ → ℝ := fun u =>
    ∫ x : ℝ, Real.exp (-(Real.pi * s) * x ^ 2) * Real.cos (2 * Real.pi * u * x)
  let H : ℝ → ℝ := fun u => Real.exp (Real.pi * u ^ 2 / s) * F u
  have hH_deriv : ∀ u : ℝ, HasDerivAt H 0 u := fun u => by
    have hF : HasDerivAt F (-(2 * Real.pi * u / s) * F u) u := by
      simpa only [gaussian_ibp_sin hs u] using gaussian_fourier_cos_deriv hs u
    have hE : HasDerivAt (fun v : ℝ => Real.exp (Real.pi * v ^ 2 / s))
        (Real.exp (Real.pi * u ^ 2 / s) * (2 * Real.pi * u / s)) u := by
      have h1 : HasDerivAt (fun v : ℝ => Real.pi * v ^ 2 / s) (Real.pi * (2 * u) / s) u := by
        simpa [pow_one] using ((hasDerivAt_pow 2 u).const_mul Real.pi).div_const s
      refine (Real.hasDerivAt_exp _).comp u h1 |>.congr_deriv ?_
      ring
    refine (hE.mul hF).congr_deriv ?_
    ring
  have hH_const : H ξ = H 0 := is_const_of_deriv_eq_zero
    (fun u => (hH_deriv u).differentiableAt)
    (fun u => (hH_deriv u).deriv) ξ 0
  have hF0 : F 0 = (Real.sqrt s)⁻¹ := by
    dsimp only [F]
    simp only [mul_zero, zero_mul, Real.cos_zero, mul_one]
    have h := integral_gaussian (Real.pi * s)
    rw [show (∫ x : ℝ, Real.exp (-(Real.pi * s) * x ^ 2)) =
        Real.sqrt (Real.pi / (Real.pi * s)) from h]
    rw [div_mul_eq_div_div, div_self Real.pi_ne_zero, one_div, Real.sqrt_inv]
  have hH0 : H 0 = (Real.sqrt s)⁻¹ := by
    dsimp only [H]
    simp [hF0]
  have hHξ : Real.exp (Real.pi * ξ ^ 2 / s) * F ξ = (Real.sqrt s)⁻¹ := hH_const.trans hH0
  calc F ξ = Real.exp (-(Real.pi * ξ ^ 2 / s)) * (Real.exp (Real.pi * ξ ^ 2 / s) * F ξ) := by
        rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
    _ = (Real.sqrt s)⁻¹ * Real.exp (-(Real.pi * ξ ^ 2 / s)) := by rw [hHξ, mul_comm]

private lemma integral_odd_eq_zero {f : ℝ → ℝ} (hf : ∀ x, f (-x) = -f x) :
    ∫ x : ℝ, f x = 0 := by
  have h1 : (∫ x : ℝ, f (-x)) = ∫ x : ℝ, f x := by
    have := Measure.integral_comp_mul_left (g := f) (-1 : ℝ)
    simpa [abs_neg, abs_one, neg_one_mul] using this
  have h2 : (∫ x : ℝ, f (-x)) = -(∫ x : ℝ, f x) := by
    simp_rw [hf, integral_neg]
  linarith

private lemma cexp_neg_mul_I_real (θ : ℝ) :
    Complex.exp (-((θ : ℂ) * Complex.I)) = (Real.cos θ : ℂ) - (Real.sin θ : ℂ) * Complex.I := by
  rw [show -((θ : ℂ) * Complex.I) = ((-θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]
  push_cast
  ring

private lemma gaussian_fourier_exp {s : ℝ} (hs : 0 < s) (ξ : ℝ) :
    (∫ x : ℝ, Complex.exp (-((Real.pi * s : ℝ) : ℂ) * (x : ℂ) ^ 2) *
      Complex.exp (-(2 * Real.pi * Complex.I * (ξ : ℂ) * (x : ℂ)))) =
    (((Real.sqrt s)⁻¹ * Real.exp (-(Real.pi * ξ ^ 2 / s)) : ℝ) : ℂ) := by
  have ha : 0 < Real.pi * s := mul_pos Real.pi_pos hs
  let fR : ℝ → ℝ := fun x => Real.exp (-(Real.pi * s) * x ^ 2) * Real.cos (2 * Real.pi * ξ * x)
  let fI : ℝ → ℝ := fun x => -(Real.exp (-(Real.pi * s) * x ^ 2) * Real.sin (2 * Real.pi * ξ * x))
  have hfR : Integrable fR volume := integrable_exp_neg_sq_mul_cos ha ξ
  have hfI : Integrable fI volume := by
    refine ((integrable_exp_neg_mul_sq ha).mono' (by fun_prop)
      (Filter.Eventually.of_forall fun x => ?_)).neg
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_of_le_one_right (Real.exp_pos _).le (Real.abs_sin_le_one _)
  have hpt : ∀ x : ℝ,
      Complex.exp (-((Real.pi * s : ℝ) : ℂ) * (x : ℂ) ^ 2) *
        Complex.exp (-(2 * Real.pi * Complex.I * (ξ : ℂ) * (x : ℂ))) =
      (fR x : ℂ) + (fI x : ℂ) * Complex.I := by
    intro x
    have h1 : Complex.exp (-((Real.pi * s : ℝ) : ℂ) * (x : ℂ) ^ 2) =
        ((Real.exp (-(Real.pi * s) * x ^ 2) : ℝ) : ℂ) := by
      rw [Complex.ofReal_exp]; congr 1; push_cast; ring
    have h2 : Complex.exp (-(2 * Real.pi * Complex.I * (ξ : ℂ) * (x : ℂ))) =
        (Real.cos (2 * Real.pi * ξ * x) : ℂ) - (Real.sin (2 * Real.pi * ξ * x) : ℂ) * Complex.I := by
      rw [show -(2 * Real.pi * Complex.I * (ξ : ℂ) * (x : ℂ)) =
          -(((2 * Real.pi * ξ * x : ℝ) : ℂ) * Complex.I) by push_cast; ring]
      exact cexp_neg_mul_I_real (2 * Real.pi * ξ * x)
    rw [h1, h2]
    dsimp only [fR, fI]; push_cast; ring
  simp_rw [hpt]
  have hadd : ∫ x : ℝ, ((fR x : ℂ) + (fI x : ℂ) * Complex.I) =
      (∫ x : ℝ, (fR x : ℂ)) + ∫ x : ℝ, (fI x : ℂ) * Complex.I :=
    integral_add hfR.ofReal (hfI.ofReal.mul_const Complex.I)
  have hR_int : (∫ x : ℝ, (fR x : ℂ)) = ((∫ x : ℝ, fR x : ℝ) : ℂ) :=
    Complex.ofRealCLM.integral_comp_comm hfR
  have hI_int : (∫ x : ℝ, (fI x : ℂ)) = ((∫ x : ℝ, fI x : ℝ) : ℂ) :=
    Complex.ofRealCLM.integral_comp_comm hfI
  rw [hadd, integral_mul_const, hR_int, hI_int]
  have hI0 : ∫ x : ℝ, fI x = 0 := integral_odd_eq_zero fun x => by
    dsimp only [fI]; rw [neg_sq, show 2 * Real.pi * ξ * -x = -(2 * Real.pi * ξ * x) by ring,
      Real.sin_neg]; ring
  rw [hI0, Complex.ofReal_zero, zero_mul, add_zero]
  exact congrArg Complex.ofReal (gaussian_fourier_cos hs ξ)

private lemma gaussian_fourier_mul_exp {s : ℝ} (hs : 0 < s) (ξ : ℝ) :
    (∫ x : ℝ, (x : ℂ) * Complex.exp (-((Real.pi * s : ℝ) : ℂ) * (x : ℂ) ^ 2) *
      Complex.exp (-(2 * Real.pi * Complex.I * (ξ : ℂ) * (x : ℂ)))) =
    -Complex.I * (((ξ / (s * Real.sqrt s) * Real.exp (-(Real.pi * ξ ^ 2 / s)) : ℝ) : ℂ)) := by
  have ha : 0 < Real.pi * s := mul_pos Real.pi_pos hs
  let fR : ℝ → ℝ := fun x => x * Real.exp (-(Real.pi * s) * x ^ 2) * Real.cos (2 * Real.pi * ξ * x)
  let fI : ℝ → ℝ := fun x => -(x * Real.exp (-(Real.pi * s) * x ^ 2) * Real.sin (2 * Real.pi * ξ * x))
  have hfR : Integrable fR volume := by
    refine (integrable_abs_mul_exp_neg_sq ha).mono' (by fun_prop)
      (Filter.Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one _)
  have hfI : Integrable fI volume := (integrable_x_exp_neg_sq_mul_sin ha ξ).neg
  have hpt : ∀ x : ℝ,
      (x : ℂ) * Complex.exp (-((Real.pi * s : ℝ) : ℂ) * (x : ℂ) ^ 2) *
        Complex.exp (-(2 * Real.pi * Complex.I * (ξ : ℂ) * (x : ℂ))) =
      (fR x : ℂ) + (fI x : ℂ) * Complex.I := by
    intro x
    have h1 : Complex.exp (-((Real.pi * s : ℝ) : ℂ) * (x : ℂ) ^ 2) =
        ((Real.exp (-(Real.pi * s) * x ^ 2) : ℝ) : ℂ) := by
      rw [Complex.ofReal_exp]; congr 1; push_cast; ring
    have h2 : Complex.exp (-(2 * Real.pi * Complex.I * (ξ : ℂ) * (x : ℂ))) =
        (Real.cos (2 * Real.pi * ξ * x) : ℂ) - (Real.sin (2 * Real.pi * ξ * x) : ℂ) * Complex.I := by
      rw [show -(2 * Real.pi * Complex.I * (ξ : ℂ) * (x : ℂ)) =
          -(((2 * Real.pi * ξ * x : ℝ) : ℂ) * Complex.I) by push_cast; ring]
      exact cexp_neg_mul_I_real (2 * Real.pi * ξ * x)
    rw [h1, h2]
    dsimp only [fR, fI]; push_cast; ring
  simp_rw [hpt]
  have hadd : ∫ x : ℝ, ((fR x : ℂ) + (fI x : ℂ) * Complex.I) =
      (∫ x : ℝ, (fR x : ℂ)) + ∫ x : ℝ, (fI x : ℂ) * Complex.I :=
    integral_add hfR.ofReal (hfI.ofReal.mul_const Complex.I)
  have hR_int : (∫ x : ℝ, (fR x : ℂ)) = ((∫ x : ℝ, fR x : ℝ) : ℂ) :=
    Complex.ofRealCLM.integral_comp_comm hfR
  have hI_int : (∫ x : ℝ, (fI x : ℂ)) = ((∫ x : ℝ, fI x : ℝ) : ℂ) :=
    Complex.ofRealCLM.integral_comp_comm hfI
  rw [hadd, integral_mul_const, hR_int, hI_int]
  have hR0 : ∫ x : ℝ, fR x = 0 := integral_odd_eq_zero fun x => by
    dsimp only [fR]; rw [neg_sq, show 2 * Real.pi * ξ * -x = -(2 * Real.pi * ξ * x) by ring,
      Real.cos_neg]; ring
  rw [hR0, Complex.ofReal_zero, zero_add]
  have hI_val : ∫ x : ℝ, fI x = -(ξ / (s * Real.sqrt s) * Real.exp (-(Real.pi * ξ ^ 2 / s))) := by
    have hibp := gaussian_ibp_sin hs ξ
    have h2pi : (2 * Real.pi) * (∫ x : ℝ, fI x) =
        ∫ x : ℝ, -(2 * Real.pi * x * Real.exp (-(Real.pi * s) * x ^ 2) *
          Real.sin (2 * Real.pi * ξ * x)) := by
      rw [← integral_const_mul]
      refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
      dsimp only [fI]; ring
    rw [← h2pi, gaussian_fourier_cos hs ξ] at hibp
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    have hs0 : s ≠ 0 := hs.ne'
    have hsq : Real.sqrt s ≠ 0 := (Real.sqrt_pos.mpr hs).ne'
    have hdiv : ∫ x : ℝ, fI x = (-(2 * Real.pi * ξ / s) *
        ((Real.sqrt s)⁻¹ * Real.exp (-(Real.pi * ξ ^ 2 / s)))) / (2 * Real.pi) := by
      rw [eq_div_iff (mul_ne_zero two_ne_zero hpi)]
      linarith
    rw [hdiv]
    field_simp [hpi, hs0, hsq]
  rw [hI_val]
  push_cast
  ring

private lemma cexp_sub_neg_eq_two_I_sin (θ : ℝ) :
    Complex.exp ((θ : ℂ) * Complex.I) - Complex.exp (-((θ : ℂ) * Complex.I)) =
      2 * Complex.I * (Real.sin θ : ℂ) := by
  rw [Complex.exp_mul_I, cexp_neg_mul_I_real, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  ring

private lemma dirichlet_kernel_sum (N : ℕ) {u : ℝ} (hsin : Real.sin (Real.pi * u) ≠ 0) :
    (∑ m ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
      Complex.exp (-(2 * Real.pi * Complex.I * (m : ℂ) * (u : ℂ)))) =
    ((Real.sin ((2 * (N : ℝ) + 1) * Real.pi * u) / Real.sin (Real.pi * u) : ℝ) : ℂ) := by
  have hden : 2 * Complex.I * (Real.sin (Real.pi * u) : ℂ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero Complex.I_ne_zero) (Complex.ofReal_ne_zero.mpr hsin)
  have htel : ∀ n : ℕ,
      (Complex.exp ((Real.pi * u : ℝ) * Complex.I) -
        Complex.exp (-((Real.pi * u : ℝ) * Complex.I))) *
      (∑ m ∈ Finset.Icc (-(n : ℤ)) (n : ℤ),
        Complex.exp (-(2 * Real.pi * Complex.I * (m : ℂ) * (u : ℂ)))) =
      Complex.exp ((((2 * (n : ℝ) + 1) * Real.pi * u : ℝ) : ℂ) * Complex.I) -
      Complex.exp (-((((2 * (n : ℝ) + 1) * Real.pi * u : ℝ) : ℂ) * Complex.I)) := by
    intro n
    induction n with
    | zero =>
      simp
    | succ n ih =>
      have hmem1 : -((n + 1 : ℕ) : ℤ) ∉ Finset.Icc (-(n : ℤ)) (n : ℤ) := by
        simp
      have hmem2 : ((n + 1 : ℕ) : ℤ) ∉ insert (-((n + 1 : ℕ) : ℤ)) (Finset.Icc (-(n : ℤ)) (n : ℤ)) := by
        simp; omega
      have hset : Finset.Icc (-((n + 1 : ℕ) : ℤ)) ((n + 1 : ℕ) : ℤ) =
          insert ((n + 1 : ℕ) : ℤ) (insert (-((n + 1 : ℕ) : ℤ)) (Finset.Icc (-(n : ℤ)) (n : ℤ))) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hset, Finset.sum_insert hmem2, Finset.sum_insert hmem1, mul_add, mul_add, ih]
      have hstep : ∀ k : ℤ,
          (Complex.exp ((Real.pi * u : ℝ) * Complex.I) -
            Complex.exp (-((Real.pi * u : ℝ) * Complex.I))) *
            Complex.exp (-(2 * Real.pi * Complex.I * (k : ℂ) * (u : ℂ))) =
          Complex.exp ((((-2 * (k : ℝ) + 1) * Real.pi * u : ℝ) : ℂ) * Complex.I) -
          Complex.exp ((((-2 * (k : ℝ) - 1) * Real.pi * u : ℝ) : ℂ) * Complex.I) := by
        intro k
        rw [sub_mul, ← Complex.exp_add, ← Complex.exp_add]
        congr 1 <;> (congr 1; push_cast; ring)
      rw [hstep ((n + 1 : ℕ) : ℤ), hstep (-((n + 1 : ℕ) : ℤ))]
      have ha1 : (((-2 * ((-((n + 1 : ℕ) : ℤ) : ℤ) : ℝ) + 1) * Real.pi * u : ℝ) : ℂ) * Complex.I =
          ((((2 * ((n + 1 : ℕ) : ℝ) + 1) * Real.pi * u : ℝ) : ℂ) * Complex.I) := by
        push_cast; ring
      have ha2 : (((-2 * ((-((n + 1 : ℕ) : ℤ) : ℤ) : ℝ) - 1) * Real.pi * u : ℝ) : ℂ) * Complex.I =
          ((((2 * (n : ℝ) + 1) * Real.pi * u : ℝ) : ℂ) * Complex.I) := by
        push_cast; ring
      have ha3 : (((-2 * ((((n + 1 : ℕ) : ℤ) : ℝ)) + 1) * Real.pi * u : ℝ) : ℂ) * Complex.I =
          -((((2 * (n : ℝ) + 1) * Real.pi * u : ℝ) : ℂ) * Complex.I) := by
        push_cast; ring
      have ha4 : (((-2 * ((((n + 1 : ℕ) : ℤ) : ℝ)) - 1) * Real.pi * u : ℝ) : ℂ) * Complex.I =
          -((((2 * ((n + 1 : ℕ) : ℝ) + 1) * Real.pi * u : ℝ) : ℂ) * Complex.I) := by
        push_cast; ring
      rw [ha1, ha2, ha3, ha4]
      ring
  have hN := htel N
  rw [cexp_sub_neg_eq_two_I_sin (Real.pi * u),
    cexp_sub_neg_eq_two_I_sin ((2 * (N : ℝ) + 1) * Real.pi * u)] at hN
  rw [Complex.ofReal_div]
  apply mul_left_cancel₀ hden
  rw [hN]
  have hsinC : (Real.sin (Real.pi * u) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsin
  field_simp [hsinC]

private lemma intervalIntegral_cexp_int (m : ℤ) :
    (∫ u in (-1 / 2 : ℝ)..(1 / 2 : ℝ),
      Complex.exp (-(2 * Real.pi * Complex.I * (m : ℂ) * (u : ℂ)))) =
    if m = 0 then 1 else 0 := by
  by_cases hm : m = 0
  · subst hm
    simp; norm_num
  · rw [if_neg hm]
    let c : ℂ := -(2 * Real.pi * Complex.I * (m : ℂ))
    have hc : c ≠ 0 := by
      dsimp only [c]
      refine neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero
        (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero)
        (Int.cast_ne_zero.mpr hm))
    have hderiv : ∀ u ∈ uIcc (-1 / 2 : ℝ) (1 / 2 : ℝ),
        HasDerivAt (fun t : ℝ => Complex.exp (c * (t : ℂ)) / c)
          (Complex.exp (-(2 * Real.pi * Complex.I * (m : ℂ) * (u : ℂ)))) u := fun u _ => by
      have h1 : HasDerivAt (fun t : ℝ => c * (t : ℂ)) c u := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := u)).const_mul c
      have h2 := ((Complex.hasDerivAt_exp (c * (u : ℂ))).comp u h1).div_const c
      refine h2.congr_deriv ?_
      rw [mul_div_cancel_right₀ _ hc]
      dsimp only [c]; congr 1; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((by fun_prop : Continuous fun u : ℝ =>
        Complex.exp (-(2 * Real.pi * Complex.I * (m : ℂ) * (u : ℂ)))).intervalIntegrable _ _)]
    have heq : Complex.exp (c * ((1 / 2 : ℝ) : ℂ)) = Complex.exp (c * ((-1 / 2 : ℝ) : ℂ)) := by
      have hdiff : c * ((1 / 2 : ℝ) : ℂ) = c * ((-1 / 2 : ℝ) : ℂ) + (-m : ℤ) * (2 * Real.pi * Complex.I) := by
        dsimp only [c]; push_cast; ring
      rw [hdiff, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    rw [heq, sub_self]

private lemma periodic_intervalIntegral_shift (F : ℝ → ℂ) (hper : Function.Periodic F 1)
    (hcont : Continuous F) (a : ℝ) :
    (∫ t in (0 : ℝ)..1, F t) = ∫ t in a..(a + 1), F t := by
  have hshift : (∫ t in (1 : ℝ)..(a + 1), F t) = ∫ t in (0 : ℝ)..a, F t := by
    have h1 := intervalIntegral.integral_comp_add_right F (1 : ℝ) (a := (0 : ℝ)) (b := a)
    simp only [zero_add] at h1
    rw [show (∫ x in (0 : ℝ)..a, F (x + 1)) = ∫ x in (0 : ℝ)..a, F x from
      intervalIntegral.integral_congr fun x _ => hper x] at h1
    exact h1.symm
  have h1 := intervalIntegral.integral_add_adjacent_intervals (μ := volume) (a := (0 : ℝ)) (b := 1) (c := a + 1)
    (hcont.intervalIntegrable 0 1) (hcont.intervalIntegrable 1 (a + 1))
  have h2 := intervalIntegral.integral_add_adjacent_intervals (μ := volume) (a := (0 : ℝ)) (b := a) (c := a + 1)
    (hcont.intervalIntegrable 0 a) (hcont.intervalIntegrable a (a + 1))
  rw [hshift] at h1
  linear_combination h1 - h2

private lemma fourier_series_of_c2 (g g' g'' : ℝ → ℂ)
    (hper : Function.Periodic g 1)
    (hg' : ∀ x, HasDerivAt g (g' x) x)
    (hg'' : ∀ x, HasDerivAt g' (g'' x) x)
    (hc'' : Continuous g'')
    (hc : Summable (fun m : ℤ =>
      ∫ t in (0 : ℝ)..1, g t * Complex.exp (-(2 * Real.pi * Complex.I * (m : ℂ) * (t : ℂ)))))
    (α : ℝ) :
    g α = ∑' m : ℤ,
      (∫ t in (0 : ℝ)..1, g t * Complex.exp (-(2 * Real.pi * Complex.I * (m : ℂ) * (t : ℂ)))) *
      Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (α : ℂ)) := by
  have hc' : Continuous g' := continuous_iff_continuousAt.mpr fun x => (hg'' x).continuousAt
  have hcg : Continuous g := continuous_iff_continuousAt.mpr fun x => (hg' x).continuousAt
  let c : ℤ → ℂ := fun m =>
    ∫ t in (0 : ℝ)..1, g t * Complex.exp (-(2 * Real.pi * Complex.I * (m : ℂ) * (t : ℂ)))
  have hc_shift : ∀ m : ℤ,
      c m * Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (α : ℂ)) =
      ∫ u in (-1 / 2 : ℝ)..(1 / 2 : ℝ),
        g (α + u) * Complex.exp (-(2 * Real.pi * Complex.I * (m : ℂ) * (u : ℂ))) := by
    intro m
    let F : ℝ → ℂ := fun t =>
      g t * Complex.exp (-(2 * Real.pi * Complex.I * (m : ℂ) * (t : ℂ)))
    have hF_per : Function.Periodic F 1 := fun t => by
      dsimp only [F]
      rw [hper t]
      congr 1
      have hadd : -(2 * Real.pi * Complex.I * (m : ℂ) * ((t + 1 : ℝ) : ℂ)) =
          -(2 * Real.pi * Complex.I * (m : ℂ) * (t : ℂ)) + (-m : ℤ) * (2 * Real.pi * Complex.I) := by
        push_cast; ring
      rw [hadd, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    have h1 : c m = ∫ t in (α - 1 / 2)..(α - 1 / 2 + 1), F t :=
      periodic_intervalIntegral_shift F hF_per (by fun_prop) (α - 1 / 2)
    rw [h1, ← intervalIntegral.integral_mul_const]
    have h2 : ∫ t in (α - 1 / 2)..(α - 1 / 2 + 1),
        F t * Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (α : ℂ)) =
        ∫ u in (-1 / 2 : ℝ)..(1 / 2 : ℝ),
          F (α + u) * Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (α : ℂ)) := by
      have := intervalIntegral.integral_comp_add_left
        (fun t => F t * Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (α : ℂ))) α
        (a := (-1 / 2 : ℝ)) (b := (1 / 2 : ℝ))
      have ha : α + (-1 / 2 : ℝ) = α - 1 / 2 := by ring
      have hb : α + (1 / 2 : ℝ) = α - 1 / 2 + 1 := by ring
      rw [ha, hb] at this
      exact this.symm
    rw [h2]
    refine intervalIntegral.integral_congr fun u _ => ?_
    dsimp only [F]
    rw [mul_assoc, ← Complex.exp_add]
    congr 2
    push_cast; ring
  let A : ℝ → ℂ := fun u => ∫ θ in (0 : ℝ)..1, g' (α + θ * u)
  let A' : ℝ → ℂ := fun u => ∫ θ in (0 : ℝ)..1, (θ : ℂ) * g'' (α + θ * u)
  let B : ℝ → ℝ := fun u => Real.pi * ∫ θ in (0 : ℝ)..1, Real.cos (Real.pi * θ * u)
  let B' : ℝ → ℝ := fun u => -(Real.pi ^ 2) * ∫ θ in (0 : ℝ)..1, θ * Real.sin (Real.pi * θ * u)
  have hA_eq : ∀ u : ℝ, (u : ℂ) * A u = g (α + u) - g α := fun u => by
    dsimp only [A]
    rw [← intervalIntegral.integral_const_mul]
    have hder : ∀ θ ∈ uIcc (0 : ℝ) 1,
        HasDerivAt (fun s : ℝ => g (α + s * u)) ((u : ℂ) * g' (α + θ * u)) θ := fun θ _ => by
      have h1 : HasDerivAt (fun s : ℝ => α + s * u) u θ := by
        simpa using ((hasDerivAt_id θ).mul_const u).const_add α
      have h2 := (hg' (α + θ * u)).scomp θ h1
      refine h2.congr_deriv ?_
      rw [Complex.real_smul]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hder
      ((by fun_prop : Continuous fun θ : ℝ => (u : ℂ) * g' (α + θ * u)).intervalIntegrable 0 1)]
    simp
  have hB_eq : ∀ u : ℝ, u * B u = Real.sin (Real.pi * u) := fun u => by
    dsimp only [B]
    rw [← mul_assoc, ← intervalIntegral.integral_const_mul]
    have hder : ∀ θ ∈ uIcc (0 : ℝ) 1,
        HasDerivAt (fun s : ℝ => Real.sin (Real.pi * s * u))
          (u * Real.pi * Real.cos (Real.pi * θ * u)) θ := fun θ _ => by
      have h1 : HasDerivAt (fun s : ℝ => Real.pi * s * u) (Real.pi * u) θ := by
        simpa [mul_assoc] using ((hasDerivAt_id θ).const_mul Real.pi).mul_const u
      refine (Real.hasDerivAt_sin _).comp θ h1 |>.congr_deriv ?_
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hder
      ((by fun_prop : Continuous fun θ : ℝ => u * Real.pi * Real.cos (Real.pi * θ * u)).intervalIntegrable 0 1)]
    simp
  have hB_pos : ∀ u ∈ Icc (-1 / 2 : ℝ) (1 / 2 : ℝ), 0 < B u := by
    intro u hu
    rcases lt_trichotomy u 0 with hlt | rfl | hgt
    · have hsin : Real.sin (Real.pi * u) < 0 := by
        have hpos : 0 < Real.sin (Real.pi * (-u)) := Real.sin_pos_of_pos_of_lt_pi
          (mul_pos Real.pi_pos (neg_pos.mpr hlt))
          (by nlinarith [hu.1, Real.pi_pos])
        rw [mul_neg, Real.sin_neg] at hpos
        linarith
      nlinarith [hB_eq u]
    · dsimp only [B]
      simp [Real.pi_pos]
    · have hsin : 0 < Real.sin (Real.pi * u) := Real.sin_pos_of_pos_of_lt_pi
        (mul_pos Real.pi_pos hgt) (by nlinarith [hu.2, Real.pi_pos])
      nlinarith [hB_eq u]
  have hA_deriv : ∀ u ∈ Icc (-1 / 2 : ℝ) (1 / 2 : ℝ), HasDerivAt A (A' u) u := by
    intro u _
    have hcomp : IsCompact (Icc (α - 1) (α + 1)) := isCompact_Icc
    obtain ⟨M, hM⟩ := hcomp.exists_bound_of_continuousOn hc''.continuousOn
    let s : Set ℝ := Ioo (-1 : ℝ) 1
    have hs : s ∈ 𝓝 u := Ioo_mem_nhds (by linarith [‹u ∈ Icc (-1 / 2 : ℝ) (1 / 2 : ℝ)›.1])
      (by linarith [‹u ∈ Icc (-1 / 2 : ℝ) (1 / 2 : ℝ)›.2])
    have h1 := hasDerivAt_integral_of_dominated_loc_of_deriv_le (𝕜 := ℝ)
      (μ := volume.restrict (Ioc (0 : ℝ) 1)) (s := s) (x₀ := u)
      (F := fun v θ => g' (α + θ * v))
      (F' := fun v θ => (θ : ℂ) * g'' (α + θ * v))
      (bound := fun _ => max M 0)
      hs
      (Filter.Eventually.of_forall fun v => (by fun_prop : Continuous fun (θ : ℝ) => g' (α + θ * v)).aestronglyMeasurable)
      ((by fun_prop : Continuous fun (θ : ℝ) => g' (α + θ * u)).continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
      ((by fun_prop : Continuous fun (θ : ℝ) => (θ : ℂ) * g'' (α + θ * u)).aestronglyMeasurable)
      ((ae_restrict_iff' measurableSet_Ioc).mpr (Filter.Eventually.of_forall fun θ hθ v hv => by
        have hmem : α + θ * v ∈ Icc (α - 1) (α + 1) := by
          constructor <;> nlinarith [hθ.1, hθ.2, hv.1, hv.2]
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hθ.1]
        exact (mul_le_of_le_one_left (norm_nonneg _) hθ.2).trans ((hM _ hmem).trans (le_max_left M 0))))
      (integrableOn_const (hs := measure_Ioc_lt_top.ne))
      ((ae_restrict_iff' measurableSet_Ioc).mpr (Filter.Eventually.of_forall fun θ _ v _ => by
        have hlin : HasDerivAt (fun w : ℝ => α + θ * w) θ v := by
          simpa using ((hasDerivAt_id v).const_mul θ).const_add α
        refine ((hg'' (α + θ * v)).scomp v hlin).congr_deriv ?_
        rw [Complex.real_smul]))
    have heqA : (fun v : ℝ => ∫ θ, g' (α + θ * v) ∂volume.restrict (Ioc (0 : ℝ) 1)) = A := by
      ext v; exact (intervalIntegral.integral_of_le zero_le_one).symm
    have heqA' : (∫ θ, (θ : ℂ) * g'' (α + θ * u) ∂volume.restrict (Ioc (0 : ℝ) 1)) = A' u :=
      (intervalIntegral.integral_of_le zero_le_one).symm
    rw [heqA, heqA'] at h1
    exact h1.2
  have hB_deriv : ∀ u ∈ Icc (-1 / 2 : ℝ) (1 / 2 : ℝ), HasDerivAt B (B' u) u := by
    intro u _
    have h1 := hasDerivAt_integral_of_dominated_loc_of_deriv_le (𝕜 := ℝ)
      (μ := volume.restrict (Ioc (0 : ℝ) 1)) (s := Set.univ) (x₀ := u)
      (F := fun v θ => Real.cos (Real.pi * θ * v))
      (F' := fun v θ => -(Real.pi * θ * Real.sin (Real.pi * θ * v)))
      (bound := fun _ => Real.pi)
      Filter.univ_mem
      (Filter.Eventually.of_forall fun v => (by fun_prop : Continuous fun θ => Real.cos (Real.pi * θ * v)).aestronglyMeasurable)
      ((by fun_prop : Continuous fun θ => Real.cos (Real.pi * θ * u)).continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
      ((by fun_prop : Continuous fun θ => -(Real.pi * θ * Real.sin (Real.pi * θ * u))).aestronglyMeasurable)
      ((ae_restrict_iff' measurableSet_Ioc).mpr (Filter.Eventually.of_forall fun θ hθ v _ => by
        rw [Real.norm_eq_abs, abs_neg, abs_mul, abs_mul, abs_of_pos Real.pi_pos, abs_of_pos hθ.1]
        have hsin := Real.abs_sin_le_one (Real.pi * θ * v)
        calc Real.pi * θ * |Real.sin (Real.pi * θ * v)|
            ≤ Real.pi * θ * 1 := mul_le_mul_of_nonneg_left hsin (mul_nonneg Real.pi_pos.le hθ.1.le)
          _ ≤ Real.pi * 1 * 1 := by nlinarith [hθ.2, Real.pi_pos]
          _ = Real.pi := by ring))
      (integrableOn_const (hs := measure_Ioc_lt_top.ne))
      ((ae_restrict_iff' measurableSet_Ioc).mpr (Filter.Eventually.of_forall fun θ _ v _ => by
        have hlin : HasDerivAt (fun w : ℝ => Real.pi * θ * w) (Real.pi * θ) v := by
          simpa using (hasDerivAt_id v).const_mul (Real.pi * θ)
        refine ((Real.hasDerivAt_cos _).comp v hlin).congr_deriv ?_
        ring))
    have h2 := h1.2.const_mul Real.pi
    have heqB : (fun v : ℝ => Real.pi * ∫ θ, Real.cos (Real.pi * θ * v) ∂volume.restrict (Ioc (0 : ℝ) 1)) = B := by
      ext v; dsimp only [B]; rw [intervalIntegral.integral_of_le zero_le_one]
    rw [heqB] at h2
    refine h2.congr_deriv ?_
    dsimp only [B']
    rw [← intervalIntegral.integral_of_le zero_le_one,
      show (∫ θ in (0 : ℝ)..1, -(Real.pi * θ * Real.sin (Real.pi * θ * u))) =
        (-Real.pi) * ∫ θ in (0 : ℝ)..1, θ * Real.sin (Real.pi * θ * u) by
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun θ _ => by ring]
    ring
  have hA'_cont : ContinuousOn A' (Icc (-1 / 2 : ℝ) (1 / 2 : ℝ)) := by
    have hcomp : IsCompact (Icc (α - 1) (α + 1)) := isCompact_Icc
    obtain ⟨M, hM⟩ := hcomp.exists_bound_of_continuousOn hc''.continuousOn
    intro u hu
    have hcont_at : ContinuousAt (fun v : ℝ => ∫ θ, (θ : ℂ) * g'' (α + θ * v) ∂volume.restrict (Ioc (0 : ℝ) 1)) u :=
      continuousAt_of_dominated (bound := fun _ => max M 0)
        (Filter.Eventually.of_forall fun v => (by fun_prop : Continuous fun (θ : ℝ) => (θ : ℂ) * g'' (α + θ * v)).aestronglyMeasurable)
        (Filter.eventually_of_mem (Ioo_mem_nhds (a := (-1 : ℝ)) (b := (1 : ℝ))
          (by linarith [hu.1]) (by linarith [hu.2])) fun v hv =>
          (ae_restrict_iff' measurableSet_Ioc).mpr (Filter.Eventually.of_forall fun θ hθ => by
            have hmem : α + θ * v ∈ Icc (α - 1) (α + 1) := by
              constructor <;> nlinarith [hθ.1, hθ.2, hv.1, hv.2]
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hθ.1]
            exact (mul_le_of_le_one_left (norm_nonneg _) hθ.2).trans ((hM _ hmem).trans (le_max_left M 0))))
        (integrableOn_const (hs := measure_Ioc_lt_top.ne))
        (Filter.Eventually.of_forall fun (θ : ℝ) => (by fun_prop : Continuous fun v : ℝ => (θ : ℂ) * g'' (α + θ * v)).continuousAt)
    have heqA' : (fun v : ℝ => ∫ θ, (θ : ℂ) * g'' (α + θ * v) ∂volume.restrict (Ioc (0 : ℝ) 1)) = A' := by
      ext v; exact (intervalIntegral.integral_of_le zero_le_one).symm
    rw [heqA'] at hcont_at
    exact hcont_at.continuousWithinAt
  have hB'_cont : Continuous B' := by
    have hcont : Continuous (fun v : ℝ => ∫ θ, θ * Real.sin (Real.pi * θ * v) ∂volume.restrict (Ioc (0 : ℝ) 1)) :=
      continuous_of_dominated (bound := fun _ => (1 : ℝ))
        (fun v => (by fun_prop : Continuous fun θ => θ * Real.sin (Real.pi * θ * v)).aestronglyMeasurable)
        (fun v => (ae_restrict_iff' measurableSet_Ioc).mpr (Filter.Eventually.of_forall fun θ hθ => by
          rw [Real.norm_eq_abs, abs_mul, abs_of_pos hθ.1]
          exact (mul_le_of_le_one_right hθ.1.le (Real.abs_sin_le_one _)).trans hθ.2))
        (integrableOn_const (hs := measure_Ioc_lt_top.ne))
        (Filter.Eventually.of_forall fun θ => by fun_prop)
    have heq : (fun v : ℝ => -(Real.pi ^ 2) * ∫ θ, θ * Real.sin (Real.pi * θ * v) ∂volume.restrict (Ioc (0 : ℝ) 1)) = B' := by
      ext v; dsimp only [B']; rw [intervalIntegral.integral_of_le zero_le_one]
    rw [← heq]
    exact continuous_const.mul hcont
  let h : ℝ → ℂ := fun u => A u / (B u : ℂ)
  let h' : ℝ → ℂ := fun u => (A' u * (B u : ℂ) - A u * (B' u : ℂ)) / (B u : ℂ) ^ 2
  have hh_deriv : ∀ u ∈ Icc (-1 / 2 : ℝ) (1 / 2 : ℝ), HasDerivAt h (h' u) u := by
    intro u hu
    have hB0 : (B u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hB_pos u hu).ne'
    have hBC : HasDerivAt (fun v : ℝ => (B v : ℂ)) (B' u : ℂ) u :=
      (hB_deriv u hu).ofReal_comp
    exact (hA_deriv u hu).div hBC hB0
  have hh'_cont : ContinuousOn h' (Icc (-1 / 2 : ℝ) (1 / 2 : ℝ)) := by
    have hA_cont : ContinuousOn A (Icc (-1 / 2 : ℝ) (1 / 2 : ℝ)) :=
      fun u hu => (hA_deriv u hu).continuousAt.continuousWithinAt
    have hB_cont : ContinuousOn B (Icc (-1 / 2 : ℝ) (1 / 2 : ℝ)) :=
      fun u hu => (hB_deriv u hu).continuousAt.continuousWithinAt
    refine ContinuousOn.div ?_ ?_ (fun u hu => pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr (hB_pos u hu).ne'))
    · exact (hA'_cont.mul (Complex.continuous_ofReal.comp_continuousOn hB_cont)).sub
        (hA_cont.mul (Complex.continuous_ofReal.comp_continuousOn hB'_cont.continuousOn))
    · exact (Complex.continuous_ofReal.comp_continuousOn hB_cont).pow 2
  have hdiff_eq : ∀ N : ℕ,
      (∑ m ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
        c m * Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (α : ℂ))) - g α =
      ∫ u in (-1 / 2 : ℝ)..(1 / 2 : ℝ),
        h u * ((Real.sin ((2 * (N : ℝ) + 1) * Real.pi * u) : ℝ) : ℂ) := by
    intro N
    simp_rw [hc_shift]
    have hsum1 : ∑ m ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
        ∫ u in (-1 / 2 : ℝ)..(1 / 2 : ℝ),
          g (α + u) * Complex.exp (-(2 * Real.pi * Complex.I * (m : ℂ) * (u : ℂ))) =
        ∫ u in (-1 / 2 : ℝ)..(1 / 2 : ℝ),
          ∑ m ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
            g (α + u) * Complex.exp (-(2 * Real.pi * Complex.I * (m : ℂ) * (u : ℂ))) :=
      (intervalIntegral.integral_finsetSum (s := Finset.Icc (-(N : ℤ)) (N : ℤ)) (μ := volume)
        (a := (-1 / 2 : ℝ)) (b := (1 / 2 : ℝ)) fun m _ =>
        (by fun_prop : Continuous fun u : ℝ =>
          g (α + u) * Complex.exp (-(2 * Real.pi * Complex.I * (m : ℂ) * (u : ℂ)))).intervalIntegrable _ _).symm
    have hconst : g α = ∫ u in (-1 / 2 : ℝ)..(1 / 2 : ℝ),
        ∑ m ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
          g α * Complex.exp (-(2 * Real.pi * Complex.I * (m : ℂ) * (u : ℂ))) := by
      rw [intervalIntegral.integral_finsetSum (s := Finset.Icc (-(N : ℤ)) (N : ℤ)) (μ := volume)
        (a := (-1 / 2 : ℝ)) (b := (1 / 2 : ℝ)) fun m _ =>
        (by fun_prop : Continuous fun u : ℝ =>
          g α * Complex.exp (-(2 * Real.pi * Complex.I * (m : ℂ) * (u : ℂ)))).intervalIntegrable _ _]
      simp_rw [intervalIntegral.integral_const_mul, intervalIntegral_cexp_int]
      have h0mem : (0 : ℤ) ∈ Finset.Icc (-(N : ℤ)) (N : ℤ) := by simp
      rw [Finset.sum_eq_single (0 : ℤ)]
      · simp
      · intro b _ hb; simp [hb]
      · intro h0; exact (h0 h0mem).elim
    rw [hsum1, hconst, ← intervalIntegral.integral_sub
      ((by fun_prop : Continuous fun u : ℝ =>
        ∑ m ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
          g (α + u) * Complex.exp (-(2 * Real.pi * Complex.I * (m : ℂ) * (u : ℂ)))).intervalIntegrable _ _)
      ((by fun_prop : Continuous fun u : ℝ =>
        ∑ m ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
          g α * Complex.exp (-(2 * Real.pi * Complex.I * (m : ℂ) * (u : ℂ)))).intervalIntegrable _ _)]
    have hle : (-1 / 2 : ℝ) ≤ (1 / 2 : ℝ) := by norm_num
    rw [intervalIntegral.integral_of_le hle, intervalIntegral.integral_of_le hle]
    refine setIntegral_congr_ae measurableSet_Ioc ?_
    have hzero : ({0} : Set ℝ)ᶜ ∈ ae volume := by
      rw [mem_ae_iff, compl_compl]
      exact measure_singleton 0
    filter_upwards [hzero] with u hu huIoc
    have hu0 : u ≠ 0 := hu
    have hsin : Real.sin (Real.pi * u) ≠ 0 := by
      rcases lt_or_gt_of_ne hu0 with hlt | hgt
      · have hpos : 0 < Real.sin (Real.pi * (-u)) := Real.sin_pos_of_pos_of_lt_pi
          (mul_pos Real.pi_pos (neg_pos.mpr hlt)) (by nlinarith [huIoc.1, Real.pi_pos])
        rw [mul_neg, Real.sin_neg] at hpos
        linarith
      · exact (Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos hgt)
          (by nlinarith [huIoc.2, Real.pi_pos])).ne'
    rw [← Finset.sum_sub_distrib]
    have hfac : ∑ m ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
        (g (α + u) * Complex.exp (-(2 * Real.pi * Complex.I * (m : ℂ) * (u : ℂ))) -
         g α * Complex.exp (-(2 * Real.pi * Complex.I * (m : ℂ) * (u : ℂ)))) =
        (g (α + u) - g α) *
          ∑ m ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
            Complex.exp (-(2 * Real.pi * Complex.I * (m : ℂ) * (u : ℂ))) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ => by ring
    rw [hfac, dirichlet_kernel_sum N hsin, ← hA_eq u]
    have hBu : (u : ℂ) * (B u : ℂ) = (Real.sin (Real.pi * u) : ℂ) := by
      exact_mod_cast hB_eq u
    have hsinC : (Real.sin (Real.pi * u) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsin
    have huC : (u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hu0
    have hBC : (B u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr
      (hB_pos u ⟨huIoc.1.le, huIoc.2⟩).ne'
    dsimp only [h]
    rw [Complex.ofReal_div, ← hBu]
    field_simp [huC, hBC]
  have hlim_zero : Tendsto (fun N : ℕ =>
      ∫ u in (-1 / 2 : ℝ)..(1 / 2 : ℝ),
        h u * ((Real.sin ((2 * (N : ℝ) + 1) * Real.pi * u) : ℝ) : ℂ)) atTop (𝓝 0) := by
    have hcomp : IsCompact (Icc (-1 / 2 : ℝ) (1 / 2 : ℝ)) := isCompact_Icc
    obtain ⟨Mh', hMh'⟩ := hcomp.exists_bound_of_continuousOn hh'_cont
    let C : ℝ := ‖h (1 / 2)‖ + ‖h (-1 / 2)‖ + max Mh' 0
    have hbound : ∀ N : ℕ,
        ‖∫ u in (-1 / 2 : ℝ)..(1 / 2 : ℝ),
          h u * ((Real.sin ((2 * (N : ℝ) + 1) * Real.pi * u) : ℝ) : ℂ)‖ ≤
        C / ((2 * (N : ℝ) + 1) * Real.pi) := by
      intro N
      let ω : ℝ := (2 * (N : ℝ) + 1) * Real.pi
      have hω : 0 < ω := mul_pos (by positivity) Real.pi_pos
      let v : ℝ → ℂ := fun u => -((Real.cos (ω * u) / ω : ℝ) : ℂ)
      let v' : ℝ → ℂ := fun u => (Real.sin (ω * u) : ℂ)
      have hv : ∀ u ∈ Icc (-1 / 2 : ℝ) (1 / 2 : ℝ), HasDerivAt v (v' u) u := fun u _ => by
        dsimp only [v, v']
        have h1 : HasDerivAt (fun t : ℝ => Real.cos (ω * t)) (-Real.sin (ω * u) * ω) u := by
          have hlin : HasDerivAt (fun t : ℝ => ω * t) ω u := by
            simpa using (hasDerivAt_id u).const_mul ω
          exact (Real.hasDerivAt_cos (ω * u)).comp u hlin
        have h2 : HasDerivAt (fun t : ℝ => -(Real.cos (ω * t) / ω)) (Real.sin (ω * u)) u := by
          refine (h1.div_const ω).neg.congr_deriv ?_
          field_simp [hω.ne']
        simpa [Complex.ofReal_neg] using h2.ofReal_comp
      have hle : (-1 / 2 : ℝ) ≤ (1 / 2 : ℝ) := by norm_num
      have huIcc_eq : uIcc (-1 / 2 : ℝ) (1 / 2 : ℝ) = Icc (-1 / 2 : ℝ) (1 / 2 : ℝ) :=
        uIcc_of_le hle
      have hmin : min (-1 / 2 : ℝ) (1 / 2 : ℝ) = -1 / 2 := min_eq_left hle
      have hmax : max (-1 / 2 : ℝ) (1 / 2 : ℝ) = 1 / 2 := max_eq_right hle
      have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
        (fun u hu => (hh_deriv u (huIcc_eq ▸ hu)).continuousAt.continuousWithinAt)
        (fun u hu => (hv u (huIcc_eq ▸ hu)).continuousAt.continuousWithinAt)
        (fun u hu => hh_deriv u (Ioo_subset_Icc_self (by rwa [hmin, hmax] at hu)))
        (fun u hu => hv u (Ioo_subset_Icc_self (by rwa [hmin, hmax] at hu)))
        (hh'_cont.intervalIntegrable_of_Icc hle)
        ((by fun_prop : Continuous v').intervalIntegrable _ _)
      change ‖∫ u in (-1 / 2 : ℝ)..(1 / 2 : ℝ), h u * v' u‖ ≤ C / ω
      rw [hibp]
      have hv_le : ∀ u : ℝ, ‖v u‖ ≤ 1 / ω := fun u => by
        dsimp only [v]
        rw [norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_pos hω]
        exact div_le_div_of_nonneg_right (Real.abs_cos_le_one _) hω.le
      have hint_le : ‖∫ u in (-1 / 2 : ℝ)..(1 / 2 : ℝ), h' u * v u‖ ≤ max Mh' 0 / ω := by
        have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := (-1 / 2 : ℝ))
          (b := (1 / 2 : ℝ)) (C := max Mh' 0 / ω) (f := fun u => h' u * v u) fun u hu => by
          have huIcc : u ∈ Icc (-1 / 2 : ℝ) (1 / 2 : ℝ) := by
            rw [uIoc_of_le hle] at hu
            exact ⟨hu.1.le, hu.2⟩
          rw [norm_mul]
          calc ‖h' u‖ * ‖v u‖ ≤ max Mh' 0 * (1 / ω) :=
                mul_le_mul ((hMh' u huIcc).trans (le_max_left Mh' 0)) (hv_le u)
                  (norm_nonneg _) (le_max_right Mh' 0)
            _ = max Mh' 0 / ω := by ring
        have hlen : |(1 / 2 : ℝ) - (-1 / 2 : ℝ)| = 1 := by norm_num
        rwa [hlen, mul_one] at h1
      calc ‖h (1 / 2) * v (1 / 2) - h (-1 / 2) * v (-1 / 2) -
            ∫ u in (-1 / 2 : ℝ)..(1 / 2 : ℝ), h' u * v u‖
          ≤ ‖h (1 / 2) * v (1 / 2) - h (-1 / 2) * v (-1 / 2)‖ +
            ‖∫ u in (-1 / 2 : ℝ)..(1 / 2 : ℝ), h' u * v u‖ := norm_sub_le _ _
        _ ≤ ‖h (1 / 2) * v (1 / 2)‖ + ‖h (-1 / 2) * v (-1 / 2)‖ +
            ‖∫ u in (-1 / 2 : ℝ)..(1 / 2 : ℝ), h' u * v u‖ := by
            linarith [norm_sub_le (h (1 / 2) * v (1 / 2)) (h (-1 / 2) * v (-1 / 2))]
        _ ≤ ‖h (1 / 2)‖ * (1 / ω) + ‖h (-1 / 2)‖ * (1 / ω) + max Mh' 0 / ω := by
            rw [norm_mul, norm_mul]
            gcongr
            · exact hv_le (1 / 2)
            · exact hv_le (-1 / 2)
        _ = C / ω := by dsimp only [C]; ring
    have hC0 : Tendsto (fun N : ℕ => C / ((2 * (N : ℝ) + 1) * Real.pi)) atTop (𝓝 0) := by
      have hden : Tendsto (fun N : ℕ => (2 * (N : ℝ) + 1) * Real.pi) atTop atTop :=
        ((tendsto_natCast_atTop_atTop.const_mul_atTop zero_lt_two).atTop_add tendsto_const_nhds).atTop_mul_const Real.pi_pos
      exact tendsto_const_nhds.div_atTop hden
    exact squeeze_zero_norm hbound hC0
  have hsum_term : Summable (fun m : ℤ =>
      c m * Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (α : ℂ))) := by
    refine Summable.of_norm_bounded (g := fun m : ℤ => ‖c m‖) hc.norm fun m => ?_
    rw [norm_mul, show 2 * Real.pi * Complex.I * (m : ℂ) * (α : ℂ) =
        (((2 * Real.pi * (m : ℝ) * α : ℝ) : ℂ) * Complex.I) by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, mul_one]
  have hsym : Tendsto (fun N : ℕ =>
      ∑ m ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
        c m * Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (α : ℂ))) atTop
      (𝓝 (∑' m : ℤ, c m * Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (α : ℂ)))) := by
    have hhs := hsum_term.hasSum
    have hmono : Tendsto (fun N : ℕ => Finset.Icc (-(N : ℤ)) (N : ℤ)) atTop atTop := by
      rw [Filter.tendsto_atTop_atTop]
      intro s
      by_cases hs : s.Nonempty
      · let M : ℕ := s.sup (fun k => k.natAbs)
        refine ⟨M, fun N hN k hk => ?_⟩
        have hkM : k.natAbs ≤ M := Finset.le_sup (f := fun j : ℤ => j.natAbs) hk
        rw [Finset.mem_Icc]
        omega
      · exact ⟨0, fun N _ k hk => (hs ⟨k, hk⟩).elim⟩
    exact hhs.comp hmono
  have hlim1 : Tendsto (fun N : ℕ =>
      ∑ m ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
        c m * Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (α : ℂ))) atTop (𝓝 (g α)) := by
    have hsub := hlim_zero.add_const (g α)
    simp only [zero_add] at hsub
    refine hsub.congr fun N => ?_
    rw [← hdiff_eq N]
    ring
  exact tendsto_nhds_unique hlim1 hsym

private lemma summable_int_of_nat {f : ℤ → ℝ} (hpos : Summable fun n : ℕ => f n)
    (hneg : Summable fun n : ℕ => f (-((n : ℤ) + 1))) : Summable f := by
  have h1 : Summable fun k : ℤ => if 0 ≤ k then f k else 0 := by
    have hinj : Function.Injective (fun n : ℕ => (n : ℤ)) := Int.ofNat_injective
    refine (Function.Injective.summable_iff hinj ?_).mp ?_
    · intro k hk
      have hneg' : ¬ 0 ≤ k := by
        intro h0
        exact hk ⟨k.toNat, Int.toNat_of_nonneg h0⟩
      simp [hneg']
    · refine hpos.congr fun n => ?_
      simp
  have h2 : Summable fun k : ℤ => if k < 0 then f k else 0 := by
    have hinj : Function.Injective (fun n : ℕ => -((n : ℤ) + 1)) := fun a b h => by
      dsimp only at h; omega
    refine (Function.Injective.summable_iff hinj ?_).mp ?_
    · intro k hk
      have hge : ¬ k < 0 := by
        intro hlt
        exact hk ⟨(-k - 1).toNat, by dsimp only; omega⟩
      rw [if_neg hge]
    · refine hneg.congr fun n => ?_
      have hlt : -((n : ℤ) + 1) < 0 := by omega
      dsimp only [Function.comp_def]
      rw [if_pos hlt]
  refine (h1.add h2).congr fun k => ?_
  by_cases hk : 0 ≤ k
  · have hlt : ¬ k < 0 := by omega
    simp [hk, hlt]
  · have hlt : k < 0 := by omega
    simp [hk, hlt]

private lemma summable_int_pow_exp_neg_sq {c : ℝ} (hc : 0 < c) (p : ℕ) :
    Summable fun k : ℤ => (|k| : ℝ) ^ p * Real.exp (-c * (k : ℝ) ^ 2) := by
  have hnat : Summable fun n : ℕ => (n : ℝ) ^ p * Real.exp (-c * (n : ℝ) ^ 2) := by
    let C : ℝ := 4 * max 1 (((p + 2).factorial : ℝ) / c ^ (p + 2))
    have hinv : Summable fun n : ℕ => C * (1 / ((n + 1 : ℕ) : ℝ) ^ 2) :=
      ((summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr one_lt_two)).mul_left C
    refine Summable.of_nonneg_of_le
      (fun n => mul_nonneg (pow_nonneg (Nat.cast_nonneg n) p) (Real.exp_pos _).le)
      (fun n => ?_) hinv
    have hden2 : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) ^ 2 :=
      pow_pos (Nat.cast_pos.mpr (Nat.succ_pos n)) 2
    by_cases hn : n = 0
    · subst hn
      have hC1 : (1 : ℝ) ≤ C := by
        have h1 : (1 : ℝ) ≤ max 1 (((p + 2).factorial : ℝ) / c ^ (p + 2)) := le_max_left 1 _
        dsimp only [C]; linarith
      cases p with
      | zero =>
        simp only [Nat.cast_zero, pow_zero, sq, mul_zero, Real.exp_zero, mul_one, zero_add,
          Nat.cast_one, div_one]
        exact hC1
      | succ q =>
        simp only [Nat.cast_zero, zero_pow (Nat.succ_ne_zero q), zero_mul]
        exact mul_nonneg (le_trans zero_le_one hC1) (div_nonneg zero_le_one hden2.le)
    · have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
      have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
      have hcn : 0 ≤ c * (n : ℝ) ^ 2 := mul_nonneg hc.le (sq_nonneg _)
      have hexp : (c * (n : ℝ) ^ 2) ^ (p + 2) / ((p + 2).factorial : ℝ) ≤
          Real.exp (c * (n : ℝ) ^ 2) :=
        Real.pow_div_factorial_le_exp (c * (n : ℝ) ^ 2) hcn (p + 2)
      have hfac : (0 : ℝ) < ((p + 2).factorial : ℝ) :=
        Nat.cast_pos.mpr (Nat.factorial_pos (p + 2))
      have hcp : 0 < c ^ (p + 2) := pow_pos hc (p + 2)
      have hstep1 : (n : ℝ) ^ p * (Real.exp (c * (n : ℝ) ^ 2))⁻¹ ≤
          (((p + 2).factorial : ℝ) / c ^ (p + 2)) * ((n : ℝ) ^ p / ((n : ℝ) ^ 2) ^ (p + 2)) := by
        have hinv_le : (Real.exp (c * (n : ℝ) ^ 2))⁻¹ ≤
            ((c * (n : ℝ) ^ 2) ^ (p + 2) / ((p + 2).factorial : ℝ))⁻¹ :=
          inv_anti₀ (div_pos (pow_pos (mul_pos hc (sq_pos_of_pos hn_pos)) _) hfac) hexp
        have hmul := mul_le_mul_of_nonneg_left hinv_le (pow_nonneg hn_pos.le p)
        refine hmul.trans_eq ?_
        rw [inv_div, mul_pow, div_mul_div_comm]
        ring
      have hstep2 : (n : ℝ) ^ p / ((n : ℝ) ^ 2) ^ (p + 2) ≤ 4 * (1 / ((n + 1 : ℕ) : ℝ) ^ 2) := by
        have h1 : ((n + 1 : ℕ) : ℝ) ≤ 2 * (n : ℝ) := by
          rw [Nat.cast_add, Nat.cast_one]; linarith
        have hsq : ((n + 1 : ℕ) : ℝ) ^ 2 ≤ 4 * (n : ℝ) ^ 2 := by nlinarith
        have hden1 : (0 : ℝ) < ((n : ℝ) ^ 2) ^ (p + 2) := pow_pos (sq_pos_of_pos hn_pos) (p + 2)
        rw [show 4 * (1 / ((n + 1 : ℕ) : ℝ) ^ 2) = 4 / ((n + 1 : ℕ) : ℝ) ^ 2 by ring,
          div_le_div_iff₀ hden1 hden2, ← pow_mul]
        have h2p : (n : ℝ) ^ p * ((n + 1 : ℕ) : ℝ) ^ 2 ≤ (n : ℝ) ^ p * (4 * (n : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_left hsq (pow_nonneg hn_pos.le p)
        have h4 : (n : ℝ) ^ p * (4 * (n : ℝ) ^ 2) = 4 * (n : ℝ) ^ (p + 2) := by
          rw [pow_add]; ring
        have h5 : (n : ℝ) ^ (p + 2) ≤ (n : ℝ) ^ (2 * (p + 2)) :=
          pow_le_pow_right₀ hn1 (by omega)
        linarith
      rw [neg_mul, Real.exp_neg]
      have hmax : ((p + 2).factorial : ℝ) / c ^ (p + 2) ≤
          max 1 (((p + 2).factorial : ℝ) / c ^ (p + 2)) := le_max_right _ _
      have hpos4 : (0 : ℝ) ≤ 4 * (1 / ((n + 1 : ℕ) : ℝ) ^ 2) :=
        mul_nonneg (by norm_num) (div_nonneg zero_le_one hden2.le)
      calc (n : ℝ) ^ p * (Real.exp (c * (n : ℝ) ^ 2))⁻¹
          ≤ (((p + 2).factorial : ℝ) / c ^ (p + 2)) * ((n : ℝ) ^ p / ((n : ℝ) ^ 2) ^ (p + 2)) := hstep1
        _ ≤ (((p + 2).factorial : ℝ) / c ^ (p + 2)) * (4 * (1 / ((n + 1 : ℕ) : ℝ) ^ 2)) :=
            mul_le_mul_of_nonneg_left hstep2 (div_nonneg hfac.le hcp.le)
        _ ≤ max 1 (((p + 2).factorial : ℝ) / c ^ (p + 2)) * (4 * (1 / ((n + 1 : ℕ) : ℝ) ^ 2)) :=
            mul_le_mul_of_nonneg_right hmax hpos4
        _ = C * (1 / ((n + 1 : ℕ) : ℝ) ^ 2) := by dsimp only [C]; ring
  refine summable_int_of_nat ?_ ?_
  · refine hnat.congr fun n => ?_
    simp
  · have hshift : Summable fun n : ℕ => ((n + 1 : ℕ) : ℝ) ^ p * Real.exp (-c * ((n + 1 : ℕ) : ℝ) ^ 2) :=
      (summable_nat_add_iff 1).mpr hnat
    refine hshift.congr fun n => ?_
    have h1 : (|((-((n : ℤ) + 1) : ℤ) : ℝ)| : ℝ) = ((n + 1 : ℕ) : ℝ) := by
      have hpos : (0 : ℤ) ≤ (n : ℤ) + 1 := by omega
      have habs : |-((n : ℤ) + 1)| = (n : ℤ) + 1 := by rw [abs_neg, abs_of_nonneg hpos]
      rw [← Int.cast_abs, habs, Int.cast_add, Int.cast_natCast, Int.cast_one, Nat.cast_add,
        Nat.cast_one]
    have h2 : ((-((n : ℤ) + 1) : ℤ) : ℝ) ^ 2 = ((n + 1 : ℕ) : ℝ) ^ 2 := by
      rw [Int.cast_neg, Int.cast_add, Int.cast_natCast, Int.cast_one, Nat.cast_add, Nat.cast_one]
      ring
    rw [h1, h2]

private lemma integrable_sumDirac_iff {α E : Type*} [Countable α] [MeasurableSpace α]
    [MeasurableSingletonClass α] [NormedAddCommGroup E] (f : α → E) :
    Integrable f (Measure.sum fun a : α => (1 : ENNReal) • Measure.dirac a) ↔
      Summable (fun a : α => ‖f a‖) := by
  simpa using integrable_sum_dirac_iff (f := f) (c := fun _ : α => (1 : ENNReal))
    (x := id) (fun _ => ENNReal.one_ne_top)

private lemma integral_sumDirac_eq_tsum {α E : Type*} [Countable α] [MeasurableSpace α]
    [MeasurableSingletonClass α] [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {f : α → E} (hf : Summable fun a : α => ‖f a‖) :
    (∫ a, f a ∂(Measure.sum fun a : α => (1 : ENNReal) • Measure.dirac a)) = ∑' a, f a := by
  have h := integral_sum_dirac_eq_tsum (f := f) (c := fun _ : α => (1 : ENNReal))
    (x := id) (fun _ => ENNReal.one_ne_top) (by simpa using hf)
  simpa using h

private lemma hasDerivAt_tsum_of_bound {α : Type*} [Countable α]
    {F F' : ℝ → α → ℂ} {bound : α → ℝ} {x₀ : ℝ} {s : Set ℝ} (hs : s ∈ 𝓝 x₀)
    (hF_sum : ∀ x ∈ s, Summable fun a => ‖F x a‖)
    (hbound_sum : Summable bound)
    (hbound : ∀ a, ∀ x ∈ s, ‖F' x a‖ ≤ bound a)
    (hderiv : ∀ a, ∀ x ∈ s, HasDerivAt (F · a) (F' x a) x) :
    HasDerivAt (fun x => ∑' a, F x a) (∑' a, F' x₀ a) x₀ := by
  let _ : MeasurableSpace α := ⊤
  have _ : MeasurableSingletonClass α := ⟨fun _ => trivial⟩
  let μ : Measure α := Measure.sum fun a : α => (1 : ENNReal) • Measure.dirac a
  have hx₀ : x₀ ∈ s := mem_of_mem_nhds hs
  have hF_meas : ∀ᶠ x in 𝓝 x₀, AEStronglyMeasurable (F x) μ :=
    Filter.Eventually.of_forall fun x => (Measurable.of_discrete).aestronglyMeasurable
  have hF_int : Integrable (F x₀) μ := (integrable_sumDirac_iff (F x₀)).mpr (hF_sum x₀ hx₀)
  have hF'_meas : AEStronglyMeasurable (F' x₀) μ := (Measurable.of_discrete).aestronglyMeasurable
  have hbound_int : Integrable bound μ := by
    rw [integrable_sumDirac_iff]
    refine hbound_sum.congr fun a => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg ((norm_nonneg _).trans (hbound a x₀ hx₀))]
  have hres := hasDerivAt_integral_of_dominated_loc_of_deriv_le (𝕜 := ℝ) (μ := μ)
    hs hF_meas hF_int hF'_meas
    (Filter.Eventually.of_forall hbound) hbound_int
    (Filter.Eventually.of_forall hderiv)
  have hF'_sum : Summable fun a => ‖F' x₀ a‖ := (integrable_sumDirac_iff (F' x₀)).mp hres.1
  have hval : ∫ a, F' x₀ a ∂μ = ∑' a, F' x₀ a := integral_sumDirac_eq_tsum hF'_sum
  rw [hval] at hres
  refine hres.2.congr_of_eventuallyEq ?_
  filter_upwards [hs] with x hx
  exact (integral_sumDirac_eq_tsum (hF_sum x hx)).symm

private lemma continuous_tsum_of_bound {α : Type*} [Countable α]
    {F : ℝ → α → ℂ} {x₀ : ℝ} {s : Set ℝ} (hs : s ∈ 𝓝 x₀) {bound : α → ℝ}
    (hbound_sum : Summable bound)
    (hbound : ∀ a, ∀ x ∈ s, ‖F x a‖ ≤ bound a)
    (hcont : ∀ a, ContinuousAt (F · a) x₀) :
    ContinuousAt (fun x => ∑' a, F x a) x₀ := by
  let _ : MeasurableSpace α := ⊤
  have _ : MeasurableSingletonClass α := ⟨fun _ => trivial⟩
  let μ : Measure α := Measure.sum fun a : α => (1 : ENNReal) • Measure.dirac a
  have hx₀ : x₀ ∈ s := mem_of_mem_nhds hs
  have hbound_int : Integrable bound μ := by
    rw [integrable_sumDirac_iff]
    refine hbound_sum.congr fun a => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg ((norm_nonneg _).trans (hbound a x₀ hx₀))]
  have hc := continuousAt_of_dominated (μ := μ) (F := F) (bound := bound) (x₀ := x₀)
    (Filter.Eventually.of_forall fun x => (Measurable.of_discrete).aestronglyMeasurable)
    (Filter.eventually_of_mem hs fun x hx => Filter.Eventually.of_forall fun a => hbound a x hx)
    hbound_int
    (Filter.Eventually.of_forall hcont)
  refine hc.congr ?_
  filter_upwards [hs] with x hx
  have hsum : Summable fun a => ‖F x a‖ :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun a => hbound a x hx) hbound_sum
  exact integral_sumDirac_eq_tsum hsum

private lemma tendsto_tsum_of_bound {α ι : Type*} [Countable α] {l : Filter ι}
    [l.IsCountablyGenerated] {F : ι → α → ℂ} {f : α → ℂ} {bound : α → ℝ}
    (hbound_sum : Summable bound)
    (hbound : ∀ᶠ i in l, ∀ a, ‖F i a‖ ≤ bound a)
    (hlim : ∀ a, Tendsto (fun i => F i a) l (𝓝 (f a))) :
    Tendsto (fun i => ∑' a, F i a) l (𝓝 (∑' a, f a)) := by
  let _ : MeasurableSpace α := ⊤
  have _ : MeasurableSingletonClass α := ⟨fun _ => trivial⟩
  let μ : Measure α := Measure.sum fun a : α => (1 : ENNReal) • Measure.dirac a
  by_cases hl : l.NeBot
  · have hbn : ∀ a, 0 ≤ bound a := fun a => by
      obtain ⟨i, hi⟩ := (hbound.mono fun i hi => (norm_nonneg _).trans (hi a)).exists
      exact hi
    have hbound_int : Integrable bound μ := by
      rw [integrable_sumDirac_iff]
      refine hbound_sum.congr fun a => ?_
      rw [Real.norm_eq_abs, abs_of_nonneg (hbn a)]
    have hdom := tendsto_integral_filter_of_dominated_convergence (μ := μ) (F := F) (f := f)
      (bound := bound)
      (Filter.Eventually.of_forall fun i => (Measurable.of_discrete).aestronglyMeasurable)
      (hbound.mono fun i hi => Filter.Eventually.of_forall hi)
      hbound_int
      (Filter.Eventually.of_forall hlim)
    have hf_sum : Summable fun a => ‖f a‖ := by
      refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun a => ?_) hbound_sum
      exact le_of_tendsto (hlim a).norm (hbound.mono fun i hi => hi a)
    rw [integral_sumDirac_eq_tsum hf_sum] at hdom
    refine hdom.congr' ?_
    filter_upwards [hbound] with i hi
    exact integral_sumDirac_eq_tsum
      (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hi hbound_sum)
  · rw [Filter.not_neBot] at hl
    subst hl
    exact tendsto_bot

private lemma sq_sub_ge_half_sq (x k : ℝ) : (x - k) ^ 2 ≥ k ^ 2 / 2 - x ^ 2 := by
  nlinarith [sq_nonneg (k - 2 * x)]

private lemma exp_neg_sq_shift_le {c R : ℝ} (hc : 0 < c) {x : ℝ} (hx : |x| ≤ R) (k : ℤ) :
    Real.exp (-c * (x - (k : ℝ)) ^ 2) ≤
      Real.exp (c * R ^ 2) * Real.exp (-(c / 2) * (k : ℝ) ^ 2) := by
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have h1 : (x - (k : ℝ)) ^ 2 ≥ (k : ℝ) ^ 2 / 2 - x ^ 2 := sq_sub_ge_half_sq x k
  have h2 : x ^ 2 ≤ R ^ 2 := by
    rw [← sq_abs]
    exact sq_le_sq' (by linarith [abs_nonneg x]) hx
  nlinarith

private lemma periodization_integral {f : ℝ → ℂ} (hf_cont : Continuous f)
    (hf_int : Integrable f volume)
    (hsum : Summable fun k : ℤ => ∫ t in (0 : ℝ)..1, ‖f (t - (k : ℝ))‖)
    (m : ℤ) :
    (∫ t in (0 : ℝ)..1, (∑' k : ℤ, f (t - (k : ℝ))) *
      Complex.exp (-(2 * Real.pi * Complex.I * (m : ℂ) * (t : ℂ)))) =
    ∫ x : ℝ, f x * Complex.exp (-(2 * Real.pi * Complex.I * (m : ℂ) * (x : ℂ))) := by
  let e : ℝ → ℂ := fun t => Complex.exp (-(2 * Real.pi * Complex.I * (m : ℂ) * (t : ℂ)))
  have he_norm : ∀ t : ℝ, ‖e t‖ = 1 := fun t => by
    dsimp only [e]
    rw [show -(2 * Real.pi * Complex.I * (m : ℂ) * (t : ℂ)) =
        (((-(2 * Real.pi * (m : ℝ) * t) : ℝ) : ℂ) * Complex.I) by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I]
  have he_per : ∀ (t : ℝ) (k : ℤ), e (t - (k : ℝ)) = e t := fun t k => by
    dsimp only [e]
    have hadd : -(2 * Real.pi * Complex.I * (m : ℂ) * ((t - (k : ℝ) : ℝ) : ℂ)) =
        -(2 * Real.pi * Complex.I * (m : ℂ) * (t : ℂ)) + (m * k : ℤ) * (2 * Real.pi * Complex.I) := by
      push_cast; ring
    rw [hadd, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  have hterm_int : ∀ k : ℤ,
      Integrable (fun t : ℝ => f (t - (k : ℝ)) * e t) (volume.restrict (Ioc (0 : ℝ) 1)) := fun k =>
    (by fun_prop : Continuous fun t : ℝ => f (t - (k : ℝ)) * e t).continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hterm_norm : Summable fun k : ℤ =>
      ∫ t in Ioc (0 : ℝ) 1, ‖f (t - (k : ℝ)) * e t‖ := by
    refine hsum.congr fun k => ?_
    rw [intervalIntegral.integral_of_le zero_le_one]
    refine setIntegral_congr_fun measurableSet_Ioc fun t _ => ?_
    rw [norm_mul, he_norm, mul_one]
  have hfub := integral_tsum_of_summable_integral_norm hterm_int hterm_norm
  have hlhs_eq : (∫ t in (0 : ℝ)..1, (∑' k : ℤ, f (t - (k : ℝ))) * e t) =
      ∑' k : ℤ, ∫ t in Ioc (0 : ℝ) 1, f (t - (k : ℝ)) * e t := by
    rw [intervalIntegral.integral_of_le zero_le_one, hfub]
    refine setIntegral_congr_fun measurableSet_Ioc fun t _ => ?_
    rw [tsum_mul_right]
  rw [hlhs_eq]
  have hshift : ∀ k : ℤ,
      (∫ t in Ioc (0 : ℝ) 1, f (t - (k : ℝ)) * e t) =
      ∫ x in Ioc (-(k : ℝ)) (-(k : ℝ) + 1), f x * e x := fun k => by
    rw [← intervalIntegral.integral_of_le zero_le_one,
      ← intervalIntegral.integral_of_le (by linarith : -(k : ℝ) ≤ -(k : ℝ) + 1)]
    have h1 := intervalIntegral.integral_comp_sub_right (fun x => f x * e x) (k : ℝ)
      (a := (0 : ℝ)) (b := 1)
    have h2 : (∫ t in (0 : ℝ)..1, f (t - (k : ℝ)) * e (t - (k : ℝ))) =
        ∫ t in (0 : ℝ)..1, f (t - (k : ℝ)) * e t :=
      intervalIntegral.integral_congr fun t _ => by rw [he_per]
    rw [h2] at h1
    rw [h1]
    congr 1 <;> ring
  simp_rw [hshift]
  have hfe_int : Integrable (fun x : ℝ => f x * e x) volume := by
    refine hf_int.norm.mono' (by fun_prop) (Filter.Eventually.of_forall fun x => ?_)
    rw [norm_mul, he_norm, mul_one]
  let S : ℤ → Set ℝ := fun k => Ioc (-(k : ℝ)) (-(k : ℝ) + 1)
  have hmeas : ∀ k : ℤ, MeasurableSet (S k) := fun _ => measurableSet_Ioc
  have hdisj : Pairwise (Function.onFun Disjoint S) := fun j k hjk => by
    rw [Function.onFun, Set.disjoint_left]
    intro x hj hk
    have h1 : (-(j : ℝ)) < x ∧ x ≤ -(j : ℝ) + 1 := hj
    have h2 : (-(k : ℝ)) < x ∧ x ≤ -(k : ℝ) + 1 := hk
    have hlt1 : (j : ℝ) < (k : ℝ) + 1 := by linarith
    have hlt2 : (k : ℝ) < (j : ℝ) + 1 := by linarith
    have hlt1' : j < k + 1 := by exact_mod_cast hlt1
    have hlt2' : k < j + 1 := by exact_mod_cast hlt2
    omega
  have hunion : ⋃ k : ℤ, S k = Set.univ := by
    ext x
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    refine ⟨-⌈x⌉ + 1, ?_⟩
    dsimp only [S]
    have h1 : (⌈x⌉ : ℝ) - 1 < x := Int.ceil_lt_add_one x |> fun h => by linarith
    have h2 : x ≤ (⌈x⌉ : ℝ) := Int.le_ceil x
    constructor <;> push_cast <;> linarith
  have hi := MeasureTheory.integral_iUnion hmeas hdisj hfe_int.integrableOn
  rw [hunion, Measure.restrict_univ] at hi
  exact hi.symm

private noncomputable def theta0 (s : ℝ) (α : ℝ) : ℂ :=
  ∑' k : ℤ, Complex.exp (-((Real.pi * s : ℝ) : ℂ) * ((α - (k : ℝ) : ℝ) : ℂ) ^ 2)

private noncomputable def theta1 (s : ℝ) (α : ℝ) : ℂ :=
  ∑' k : ℤ, ((α - (k : ℝ) : ℝ) : ℂ) *
    Complex.exp (-((Real.pi * s : ℝ) : ℂ) * ((α - (k : ℝ) : ℝ) : ℂ) ^ 2)

private lemma cexp_neg_real_sq (a x : ℝ) :
    Complex.exp (-(a : ℂ) * (x : ℂ) ^ 2) = ((Real.exp (-a * x ^ 2) : ℝ) : ℂ) := by
  rw [Complex.ofReal_exp]
  congr 1; push_cast; ring

private lemma cexp_neg_int_sq (a : ℝ) (m : ℤ) :
    Complex.exp (-(a : ℂ) * (m : ℂ) ^ 2) = ((Real.exp (-a * (m : ℝ) ^ 2) : ℝ) : ℂ) := by
  rw [Complex.ofReal_exp]
  congr 1; push_cast; ring

private lemma poisson_theta0 {s : ℝ} (hs : 0 < s) (α : ℝ) :
    theta0 s α =
      (((Real.sqrt s)⁻¹ : ℝ) : ℂ) *
        ∑' m : ℤ, Complex.exp (-((Real.pi / s : ℝ) : ℂ) * (m : ℂ) ^ 2) *
          Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (α : ℂ)) := by
  have ha : 0 < Real.pi * s := mul_pos Real.pi_pos hs
  let f : ℝ → ℂ := fun x => Complex.exp (-((Real.pi * s : ℝ) : ℂ) * (x : ℂ) ^ 2)
  let f' : ℝ → ℂ := fun x => -((2 * Real.pi * s : ℝ) : ℂ) * (x : ℂ) * f x
  let f'' : ℝ → ℂ := fun x =>
    (((2 * Real.pi * s) ^ 2 * x ^ 2 - 2 * Real.pi * s : ℝ) : ℂ) * f x
  let g : ℝ → ℂ := theta0 s
  let g' : ℝ → ℂ := fun x => ∑' k : ℤ, f' (x - (k : ℝ))
  let g'' : ℝ → ℂ := fun x => ∑' k : ℤ, f'' (x - (k : ℝ))
  have hf_norm : ∀ x : ℝ, ‖f x‖ = Real.exp (-(Real.pi * s) * x ^ 2) := fun x => by
    dsimp only [f]; rw [cexp_neg_real_sq, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  have hdom0 : ∀ R : ℝ, 0 ≤ R →
      ∃ b : ℤ → ℝ, Summable b ∧ ∀ k : ℤ, ∀ x ∈ Ioo (-R) R, ‖f (x - (k : ℝ))‖ ≤ b k := fun R _ => by
    refine ⟨fun k => Real.exp (Real.pi * s * R ^ 2) * Real.exp (-(Real.pi * s / 2) * (k : ℝ) ^ 2), ?_, ?_⟩
    · simpa using (summable_int_pow_exp_neg_sq (half_pos ha) 0).mul_left (Real.exp (Real.pi * s * R ^ 2))
    · intro k x hx
      rw [hf_norm]
      exact exp_neg_sq_shift_le ha (abs_lt.mpr hx).le k
  have hdom1 : ∀ R : ℝ, 0 ≤ R →
      ∃ b : ℤ → ℝ, Summable b ∧ ∀ k : ℤ, ∀ x ∈ Ioo (-R) R, ‖f' (x - (k : ℝ))‖ ≤ b k := fun R hR => by
    let C : ℝ := 2 * Real.pi * s * Real.exp (Real.pi * s * R ^ 2)
    refine ⟨fun k => C * R * Real.exp (-(Real.pi * s / 2) * (k : ℝ) ^ 2) +
        C * ((|k| : ℝ) * Real.exp (-(Real.pi * s / 2) * (k : ℝ) ^ 2)), ?_, ?_⟩
    · exact Summable.add
        (by simpa using (summable_int_pow_exp_neg_sq (half_pos ha) 0).mul_left (C * R))
        (by simpa using (summable_int_pow_exp_neg_sq (half_pos ha) 1).mul_left C)
    · intro k x hx
      dsimp only [f']
      rw [norm_mul, norm_mul, norm_neg, Complex.norm_real, Complex.norm_real,
        Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (by positivity : 0 < 2 * Real.pi * s), hf_norm]
      have hxR : |x| ≤ R := (abs_lt.mpr hx).le
      have hxk : |x - (k : ℝ)| ≤ R + |(k : ℝ)| := by
        calc |x - (k : ℝ)| = |x + -(k : ℝ)| := by ring_nf
          _ ≤ |x| + |-(k : ℝ)| := abs_add_le _ _
          _ = |x| + |(k : ℝ)| := by rw [abs_neg]
          _ ≤ R + |(k : ℝ)| := by linarith
      have hexp := exp_neg_sq_shift_le ha hxR k
      have habsk : |(k : ℝ)| = (|k| : ℝ) := by exact_mod_cast (Int.cast_abs (a := k)).symm
      rw [habsk] at hxk
      calc 2 * Real.pi * s * |x - (k : ℝ)| * Real.exp (-(Real.pi * s) * (x - (k : ℝ)) ^ 2)
          ≤ 2 * Real.pi * s * (R + (|k| : ℝ)) *
              (Real.exp (Real.pi * s * R ^ 2) * Real.exp (-(Real.pi * s / 2) * (k : ℝ) ^ 2)) := by
            gcongr
        _ = C * R * Real.exp (-(Real.pi * s / 2) * (k : ℝ) ^ 2) +
            C * ((|k| : ℝ) * Real.exp (-(Real.pi * s / 2) * (k : ℝ) ^ 2)) := by
            dsimp only [C]; ring
  have hdom2 : ∀ R : ℝ, 0 ≤ R →
      ∃ b : ℤ → ℝ, Summable b ∧ ∀ k : ℤ, ∀ x ∈ Ioo (-R) R, ‖f'' (x - (k : ℝ))‖ ≤ b k := fun R hR => by
    let E0 : ℝ := Real.exp (Real.pi * s * R ^ 2)
    let C0 : ℝ := ((2 * Real.pi * s) ^ 2 * (2 * R ^ 2) + 2 * Real.pi * s) * E0
    let C2 : ℝ := ((2 * Real.pi * s) ^ 2 * 2) * E0
    refine ⟨fun k => C0 * Real.exp (-(Real.pi * s / 2) * (k : ℝ) ^ 2) +
        C2 * ((|k| : ℝ) ^ 2 * Real.exp (-(Real.pi * s / 2) * (k : ℝ) ^ 2)), ?_, ?_⟩
    · exact Summable.add
        (by simpa using (summable_int_pow_exp_neg_sq (half_pos ha) 0).mul_left C0)
        ((summable_int_pow_exp_neg_sq (half_pos ha) 2).mul_left C2)
    · intro k x hx
      dsimp only [f'']
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, hf_norm]
      have hxR : |x| ≤ R := (abs_lt.mpr hx).le
      have hxsq : (x - (k : ℝ)) ^ 2 ≤ 2 * R ^ 2 + 2 * (|k| : ℝ) ^ 2 := by
        have h1 : x ^ 2 ≤ R ^ 2 := by rw [← sq_abs]; exact sq_le_sq' (by linarith [abs_nonneg x]) hxR
        have h2 : ((k : ℝ)) ^ 2 = (|k| : ℝ) ^ 2 := by
          have : |(k : ℝ)| = (|k| : ℝ) := by exact_mod_cast (Int.cast_abs (a := k)).symm
          rw [← sq_abs (k : ℝ), this]
        nlinarith [sq_nonneg (x + (k : ℝ))]
      have habs : |(2 * Real.pi * s) ^ 2 * (x - (k : ℝ)) ^ 2 - 2 * Real.pi * s| ≤
          (2 * Real.pi * s) ^ 2 * (2 * R ^ 2) + 2 * Real.pi * s +
          (2 * Real.pi * s) ^ 2 * 2 * (|k| : ℝ) ^ 2 := by
        calc |(2 * Real.pi * s) ^ 2 * (x - (k : ℝ)) ^ 2 - 2 * Real.pi * s|
            ≤ |(2 * Real.pi * s) ^ 2 * (x - (k : ℝ)) ^ 2| + |2 * Real.pi * s| := abs_sub _ _
          _ = (2 * Real.pi * s) ^ 2 * (x - (k : ℝ)) ^ 2 + 2 * Real.pi * s := by
              rw [abs_of_nonneg (by positivity), abs_of_pos (by positivity)]
          _ ≤ (2 * Real.pi * s) ^ 2 * (2 * R ^ 2 + 2 * (|k| : ℝ) ^ 2) + 2 * Real.pi * s := by gcongr
          _ = _ := by ring
      have hexp := exp_neg_sq_shift_le ha hxR k
      calc |(2 * Real.pi * s) ^ 2 * (x - (k : ℝ)) ^ 2 - 2 * Real.pi * s| *
            Real.exp (-(Real.pi * s) * (x - (k : ℝ)) ^ 2)
          ≤ ((2 * Real.pi * s) ^ 2 * (2 * R ^ 2) + 2 * Real.pi * s +
              (2 * Real.pi * s) ^ 2 * 2 * (|k| : ℝ) ^ 2) *
            (E0 * Real.exp (-(Real.pi * s / 2) * (k : ℝ) ^ 2)) := by gcongr
        _ = C0 * Real.exp (-(Real.pi * s / 2) * (k : ℝ) ^ 2) +
            C2 * ((|k| : ℝ) ^ 2 * Real.exp (-(Real.pi * s / 2) * (k : ℝ) ^ 2)) := by
            dsimp only [C0, C2]; ring
  have hf_deriv : ∀ x : ℝ, HasDerivAt f (f' x) x := fun x => by
    dsimp only [f, f']
    have h1 : HasDerivAt (fun t : ℝ => -((Real.pi * s : ℝ) : ℂ) * (t : ℂ) ^ 2)
        (-((Real.pi * s : ℝ) : ℂ) * (2 * (x : ℂ))) x := by
      have hp : HasDerivAt (fun t : ℝ => (t : ℂ) ^ 2) (2 * (x : ℂ)) x := by
        simpa [pow_one] using (hasDerivAt_pow 2 x).ofReal_comp
      exact hp.const_mul (-((Real.pi * s : ℝ) : ℂ))
    refine ((Complex.hasDerivAt_exp _).comp x h1).congr_deriv ?_
    push_cast; ring
  have hf'_deriv : ∀ x : ℝ, HasDerivAt f' (f'' x) x := fun x => by
    dsimp only [f', f'']
    have h1 : HasDerivAt (fun t : ℝ => -((2 * Real.pi * s : ℝ) : ℂ) * (t : ℂ))
        (-((2 * Real.pi * s : ℝ) : ℂ)) x := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := x)).const_mul (-((2 * Real.pi * s : ℝ) : ℂ))
    refine (h1.mul (hf_deriv x)).congr_deriv ?_
    dsimp only [f']; push_cast; ring
  have hg_per : Function.Periodic g 1 := fun x => by
    dsimp only [g, theta0]
    let e : ℤ ≃ ℤ := ⟨fun k => k + 1, fun k => k - 1, fun k => by ring, fun k => by ring⟩
    have he : ∀ k : ℤ, e k = k + 1 := fun _ => rfl
    rw [← e.tsum_eq]
    congr 1; ext k; rw [he]; push_cast; congr 2; ring
  have hg' : ∀ x : ℝ, HasDerivAt g (g' x) x := fun x => by
    let R : ℝ := |x| + 1
    have hR : 0 ≤ R := by positivity
    obtain ⟨b0, hb0s, hb0⟩ := hdom0 R hR
    obtain ⟨b1, hb1s, hb1⟩ := hdom1 R hR
    have hs_mem : Ioo (-R) R ∈ 𝓝 x := Ioo_mem_nhds (by linarith [neg_abs_le x]) (by linarith [le_abs_self x])
    exact hasDerivAt_tsum_of_bound hs_mem
      (fun y hy => Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => hb0 k y hy) hb0s)
      hb1s hb1
      (fun k y _ => by
        have hlin : HasDerivAt (fun t : ℝ => t - (k : ℝ)) 1 y := (hasDerivAt_id y).sub_const _
        simpa [Function.comp_def] using (hf_deriv (y - (k : ℝ))).scomp y hlin)
  have hg'' : ∀ x : ℝ, HasDerivAt g' (g'' x) x := fun x => by
    let R : ℝ := |x| + 1
    have hR : 0 ≤ R := by positivity
    obtain ⟨b1, hb1s, hb1⟩ := hdom1 R hR
    obtain ⟨b2, hb2s, hb2⟩ := hdom2 R hR
    have hs_mem : Ioo (-R) R ∈ 𝓝 x := Ioo_mem_nhds (by linarith [neg_abs_le x]) (by linarith [le_abs_self x])
    exact hasDerivAt_tsum_of_bound hs_mem
      (fun y hy => Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => hb1 k y hy) hb1s)
      hb2s hb2
      (fun k y _ => by
        have hlin : HasDerivAt (fun t : ℝ => t - (k : ℝ)) 1 y := (hasDerivAt_id y).sub_const _
        simpa [Function.comp_def] using (hf'_deriv (y - (k : ℝ))).scomp y hlin)
  have hcg'' : Continuous g'' := continuous_iff_continuousAt.mpr fun x => by
    let R : ℝ := |x| + 1
    obtain ⟨b2, hb2s, hb2⟩ := hdom2 R (by positivity)
    have hs_mem : Ioo (-R) R ∈ 𝓝 x := Ioo_mem_nhds (by linarith [neg_abs_le x]) (by linarith [le_abs_self x])
    exact continuous_tsum_of_bound hs_mem hb2s hb2 fun k =>
      (by fun_prop : Continuous fun t : ℝ => f'' (t - (k : ℝ))).continuousAt
  have hcoeff : ∀ m : ℤ,
      (∫ t in (0 : ℝ)..1, g t * Complex.exp (-(2 * Real.pi * Complex.I * (m : ℂ) * (t : ℂ)))) =
      (((Real.sqrt s)⁻¹ : ℝ) : ℂ) * Complex.exp (-((Real.pi / s : ℝ) : ℂ) * (m : ℂ) ^ 2) := fun m => by
    have hf_int : Integrable f volume := by
      refine (integrable_exp_neg_mul_sq ha).mono' (by fun_prop) (Filter.Eventually.of_forall fun x => ?_)
      rw [hf_norm]
    have hsum_int : Summable fun k : ℤ => ∫ t in (0 : ℝ)..1, ‖f (t - (k : ℝ))‖ := by
      obtain ⟨b0, hb0s, hb0⟩ := hdom0 2 (by norm_num)
      refine Summable.of_nonneg_of_le (fun k => intervalIntegral.integral_nonneg zero_le_one
        fun _ _ => norm_nonneg _) (fun k => ?_) hb0s
      have hle : ∫ t in (0 : ℝ)..1, ‖f (t - (k : ℝ))‖ ≤ ∫ _ in (0 : ℝ)..1, b0 k :=
        intervalIntegral.integral_mono_on zero_le_one
          ((by fun_prop : Continuous fun t : ℝ => ‖f (t - (k : ℝ))‖).intervalIntegrable 0 1)
          intervalIntegrable_const
          (fun t ht => hb0 k t ⟨by linarith [ht.1], by linarith [ht.2]⟩)
      simpa using hle
    dsimp only [g, theta0]
    change (∫ t in (0 : ℝ)..1, (∑' k : ℤ, f (t - (k : ℝ))) *
      Complex.exp (-(2 * Real.pi * Complex.I * (m : ℂ) * (t : ℂ)))) = _
    rw [periodization_integral (by fun_prop) hf_int hsum_int m]
    dsimp only [f]
    have hgf := gaussian_fourier_exp hs (m : ℝ)
    simp only [Complex.ofReal_intCast] at hgf
    rw [hgf, Complex.ofReal_mul, cexp_neg_int_sq]
    congr 3; ring
  have hc_sum : Summable fun m : ℤ =>
      ∫ t in (0 : ℝ)..1, g t * Complex.exp (-(2 * Real.pi * Complex.I * (m : ℂ) * (t : ℂ))) := by
    simp_rw [hcoeff]
    refine Summable.of_norm_bounded (g := fun m : ℤ =>
      (Real.sqrt s)⁻¹ * Real.exp (-(Real.pi / s) * (m : ℝ) ^ 2))
      (by simpa using (summable_int_pow_exp_neg_sq (div_pos Real.pi_pos hs) 0).mul_left (Real.sqrt s)⁻¹)
      fun m => ?_
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr (Real.sqrt_pos.mpr hs)), cexp_neg_int_sq, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  have hfs := fourier_series_of_c2 g g' g'' hg_per hg' hg'' hcg'' hc_sum α
  change g α = _
  rw [hfs]
  simp_rw [hcoeff, mul_assoc]
  rw [tsum_mul_left]

private lemma poisson_theta1 {s : ℝ} (hs : 0 < s) (α : ℝ) :
    theta1 s α =
      (-Complex.I * (((s * Real.sqrt s)⁻¹ : ℝ) : ℂ)) *
        ∑' m : ℤ, (m : ℂ) * Complex.exp (-((Real.pi / s : ℝ) : ℂ) * (m : ℂ) ^ 2) *
          Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (α : ℂ)) := by
  have ha : 0 < Real.pi * s := mul_pos Real.pi_pos hs
  let f0 : ℝ → ℂ := fun x => Complex.exp (-((Real.pi * s : ℝ) : ℂ) * (x : ℂ) ^ 2)
  let f : ℝ → ℂ := fun x => (x : ℂ) * f0 x
  let f' : ℝ → ℂ := fun x => (1 - ((2 * Real.pi * s : ℝ) : ℂ) * (x : ℂ) ^ 2) * f0 x
  let f'' : ℝ → ℂ := fun x =>
    (((2 * Real.pi * s) ^ 2 * x ^ 3 - 6 * Real.pi * s * x : ℝ) : ℂ) * f0 x
  let g : ℝ → ℂ := theta1 s
  let g' : ℝ → ℂ := fun x => ∑' k : ℤ, f' (x - (k : ℝ))
  let g'' : ℝ → ℂ := fun x => ∑' k : ℤ, f'' (x - (k : ℝ))
  have hf0_norm : ∀ x : ℝ, ‖f0 x‖ = Real.exp (-(Real.pi * s) * x ^ 2) := fun x => by
    dsimp only [f0]; rw [cexp_neg_real_sq, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  have hxk_le : ∀ {R x : ℝ}, |x| ≤ R → ∀ k : ℤ, |x - (k : ℝ)| ≤ R + (|k| : ℝ) := fun {R x} hxR k => by
    have habsk : |(k : ℝ)| = (|k| : ℝ) := by exact_mod_cast (Int.cast_abs (a := k)).symm
    calc |x - (k : ℝ)| = |x + -(k : ℝ)| := by ring_nf
      _ ≤ |x| + |-(k : ℝ)| := abs_add_le _ _
      _ = |x| + (|k| : ℝ) := by rw [abs_neg, habsk]
      _ ≤ R + (|k| : ℝ) := by linarith
  have hdom_poly : ∀ (R : ℝ) (hR : 0 ≤ R) (p : ℕ),
      ∃ b : ℤ → ℝ, Summable b ∧ ∀ k : ℤ, ∀ x ∈ Ioo (-R) R,
        |x - (k : ℝ)| ^ p * Real.exp (-(Real.pi * s) * (x - (k : ℝ)) ^ 2) ≤ b k := fun R hR p => by
    let E0 : ℝ := Real.exp (Real.pi * s * R ^ 2)
    let C : ℝ := (2 : ℝ) ^ p * E0
    refine ⟨fun k => C * R ^ p * Real.exp (-(Real.pi * s / 2) * (k : ℝ) ^ 2) +
        C * ((|k| : ℝ) ^ p * Real.exp (-(Real.pi * s / 2) * (k : ℝ) ^ 2)), ?_, ?_⟩
    · exact Summable.add
        (by simpa using (summable_int_pow_exp_neg_sq (half_pos ha) 0).mul_left (C * R ^ p))
        ((summable_int_pow_exp_neg_sq (half_pos ha) p).mul_left C)
    · intro k x hx
      have hxR : |x| ≤ R := (abs_lt.mpr hx).le
      have h1 : |x - (k : ℝ)| ≤ R + (|k| : ℝ) := hxk_le hxR k
      have hpow : |x - (k : ℝ)| ^ p ≤ (2 : ℝ) ^ p * (R ^ p + (|k| : ℝ) ^ p) := by
        have hmax : R + (|k| : ℝ) ≤ 2 * max R (|k| : ℝ) := by
          linarith [le_max_left R (|k| : ℝ), le_max_right R (|k| : ℝ)]
        have h3 : |x - (k : ℝ)| ^ p ≤ (2 * max R (|k| : ℝ)) ^ p :=
          pow_le_pow_left₀ (abs_nonneg _) (h1.trans hmax) p
        rw [mul_pow] at h3
        have h4 : (max R (|k| : ℝ)) ^ p ≤ R ^ p + (|k| : ℝ) ^ p := by
          rcases le_total R (|k| : ℝ) with hle | hle
          · rw [max_eq_right hle]; linarith [pow_nonneg hR p]
          · rw [max_eq_left hle]; linarith [pow_nonneg (Nat.cast_nonneg (α := ℝ) |k|.toNat) p,
              (show (0 : ℝ) ≤ (|k| : ℝ) ^ p by positivity)]
        exact h3.trans (mul_le_mul_of_nonneg_left h4 (by positivity))
      have hexp := exp_neg_sq_shift_le ha hxR k
      calc |x - (k : ℝ)| ^ p * Real.exp (-(Real.pi * s) * (x - (k : ℝ)) ^ 2)
          ≤ ((2 : ℝ) ^ p * (R ^ p + (|k| : ℝ) ^ p)) *
              (E0 * Real.exp (-(Real.pi * s / 2) * (k : ℝ) ^ 2)) := by gcongr
        _ = _ := by dsimp only [C]; ring
  have hdom0 : ∀ R : ℝ, 0 ≤ R →
      ∃ b : ℤ → ℝ, Summable b ∧ ∀ k : ℤ, ∀ x ∈ Ioo (-R) R, ‖f (x - (k : ℝ))‖ ≤ b k := fun R hR => by
    obtain ⟨b, hbs, hb⟩ := hdom_poly R hR 1
    refine ⟨b, hbs, fun k x hx => ?_⟩
    dsimp only [f]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, hf0_norm]
    simpa [pow_one] using hb k x hx
  have hdom1 : ∀ R : ℝ, 0 ≤ R →
      ∃ b : ℤ → ℝ, Summable b ∧ ∀ k : ℤ, ∀ x ∈ Ioo (-R) R, ‖f' (x - (k : ℝ))‖ ≤ b k := fun R hR => by
    obtain ⟨b0, hb0s, hb0⟩ := hdom_poly R hR 0
    obtain ⟨b2, hb2s, hb2⟩ := hdom_poly R hR 2
    refine ⟨fun k => b0 k + (2 * Real.pi * s) * b2 k, hb0s.add (hb2s.mul_left _), fun k x hx => ?_⟩
    dsimp only [f']
    rw [norm_mul, hf0_norm]
    have hnorm : ‖(1 : ℂ) - ((2 * Real.pi * s : ℝ) : ℂ) * ((x - (k : ℝ) : ℝ) : ℂ) ^ 2‖ ≤
        1 + 2 * Real.pi * s * |x - (k : ℝ)| ^ 2 := by
      calc ‖(1 : ℂ) - ((2 * Real.pi * s : ℝ) : ℂ) * ((x - (k : ℝ) : ℝ) : ℂ) ^ 2‖
          ≤ ‖(1 : ℂ)‖ + ‖((2 * Real.pi * s : ℝ) : ℂ) * ((x - (k : ℝ) : ℝ) : ℂ) ^ 2‖ := norm_sub_le _ _
        _ = 1 + 2 * Real.pi * s * |x - (k : ℝ)| ^ 2 := by
            rw [norm_one, norm_mul, norm_pow, Complex.norm_real, Complex.norm_real,
              Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (by positivity : 0 < 2 * Real.pi * s)]
    calc ‖(1 : ℂ) - ((2 * Real.pi * s : ℝ) : ℂ) * ((x - (k : ℝ) : ℝ) : ℂ) ^ 2‖ *
          Real.exp (-(Real.pi * s) * (x - (k : ℝ)) ^ 2)
        ≤ (1 + 2 * Real.pi * s * |x - (k : ℝ)| ^ 2) *
            Real.exp (-(Real.pi * s) * (x - (k : ℝ)) ^ 2) := by gcongr
      _ = |x - (k : ℝ)| ^ 0 * Real.exp (-(Real.pi * s) * (x - (k : ℝ)) ^ 2) +
          (2 * Real.pi * s) * (|x - (k : ℝ)| ^ 2 * Real.exp (-(Real.pi * s) * (x - (k : ℝ)) ^ 2)) := by
          simp; ring
      _ ≤ b0 k + (2 * Real.pi * s) * b2 k := by
          gcongr
          · exact hb0 k x hx
          · exact hb2 k x hx
  have hdom2 : ∀ R : ℝ, 0 ≤ R →
      ∃ b : ℤ → ℝ, Summable b ∧ ∀ k : ℤ, ∀ x ∈ Ioo (-R) R, ‖f'' (x - (k : ℝ))‖ ≤ b k := fun R hR => by
    obtain ⟨b1, hb1s, hb1⟩ := hdom_poly R hR 1
    obtain ⟨b3, hb3s, hb3⟩ := hdom_poly R hR 3
    refine ⟨fun k => (2 * Real.pi * s) ^ 2 * b3 k + (6 * Real.pi * s) * b1 k,
      (hb3s.mul_left _).add (hb1s.mul_left _), fun k x hx => ?_⟩
    dsimp only [f'']
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, hf0_norm]
    have habs : |(2 * Real.pi * s) ^ 2 * (x - (k : ℝ)) ^ 3 - 6 * Real.pi * s * (x - (k : ℝ))| ≤
        (2 * Real.pi * s) ^ 2 * |x - (k : ℝ)| ^ 3 + 6 * Real.pi * s * |x - (k : ℝ)| := by
      calc |(2 * Real.pi * s) ^ 2 * (x - (k : ℝ)) ^ 3 - 6 * Real.pi * s * (x - (k : ℝ))|
          ≤ |(2 * Real.pi * s) ^ 2 * (x - (k : ℝ)) ^ 3| + |6 * Real.pi * s * (x - (k : ℝ))| := abs_sub _ _
        _ = (2 * Real.pi * s) ^ 2 * |x - (k : ℝ)| ^ 3 + 6 * Real.pi * s * |x - (k : ℝ)| := by
            rw [abs_mul, abs_mul, abs_pow, abs_pow,
              abs_of_pos (by positivity : 0 < 2 * Real.pi * s),
              abs_of_pos (by positivity : 0 < 6 * Real.pi * s)]
    calc |(2 * Real.pi * s) ^ 2 * (x - (k : ℝ)) ^ 3 - 6 * Real.pi * s * (x - (k : ℝ))| *
          Real.exp (-(Real.pi * s) * (x - (k : ℝ)) ^ 2)
        ≤ ((2 * Real.pi * s) ^ 2 * |x - (k : ℝ)| ^ 3 + 6 * Real.pi * s * |x - (k : ℝ)|) *
            Real.exp (-(Real.pi * s) * (x - (k : ℝ)) ^ 2) := by gcongr
      _ = (2 * Real.pi * s) ^ 2 * (|x - (k : ℝ)| ^ 3 * Real.exp (-(Real.pi * s) * (x - (k : ℝ)) ^ 2)) +
          (6 * Real.pi * s) * (|x - (k : ℝ)| ^ 1 * Real.exp (-(Real.pi * s) * (x - (k : ℝ)) ^ 2)) := by
          rw [pow_one]; ring
      _ ≤ (2 * Real.pi * s) ^ 2 * b3 k + (6 * Real.pi * s) * b1 k := by
          gcongr
          · exact hb3 k x hx
          · exact hb1 k x hx
  have hf0_deriv : ∀ x : ℝ, HasDerivAt f0 (-((2 * Real.pi * s : ℝ) : ℂ) * (x : ℂ) * f0 x) x := fun x => by
    dsimp only [f0]
    have h1 : HasDerivAt (fun t : ℝ => -((Real.pi * s : ℝ) : ℂ) * (t : ℂ) ^ 2)
        (-((Real.pi * s : ℝ) : ℂ) * (2 * (x : ℂ))) x := by
      have hp : HasDerivAt (fun t : ℝ => (t : ℂ) ^ 2) (2 * (x : ℂ)) x := by
        simpa [pow_one] using (hasDerivAt_pow 2 x).ofReal_comp
      exact hp.const_mul (-((Real.pi * s : ℝ) : ℂ))
    refine ((Complex.hasDerivAt_exp _).comp x h1).congr_deriv ?_
    push_cast; ring
  have hf_deriv : ∀ x : ℝ, HasDerivAt f (f' x) x := fun x => by
    dsimp only [f, f']
    refine ((Complex.ofRealCLM.hasDerivAt (x := x)).mul (hf0_deriv x)).congr_deriv ?_
    simp; ring
  have hf'_deriv : ∀ x : ℝ, HasDerivAt f' (f'' x) x := fun x => by
    dsimp only [f', f'']
    have h1 : HasDerivAt (fun t : ℝ => (1 : ℂ) - ((2 * Real.pi * s : ℝ) : ℂ) * (t : ℂ) ^ 2)
        (-((2 * Real.pi * s : ℝ) : ℂ) * (2 * (x : ℂ))) x := by
      have hp : HasDerivAt (fun t : ℝ => (t : ℂ) ^ 2) (2 * (x : ℂ)) x := by
        simpa [pow_one] using (hasDerivAt_pow 2 x).ofReal_comp
      simpa [Pi.sub_def] using (hasDerivAt_const x (1 : ℂ)).sub (hp.const_mul ((2 * Real.pi * s : ℝ) : ℂ))
    refine (h1.mul (hf0_deriv x)).congr_deriv ?_
    push_cast; ring
  have hg_per : Function.Periodic g 1 := fun x => by
    dsimp only [g, theta1]
    let e : ℤ ≃ ℤ := ⟨fun k => k + 1, fun k => k - 1, fun k => by ring, fun k => by ring⟩
    have he : ∀ k : ℤ, e k = k + 1 := fun _ => rfl
    rw [← e.tsum_eq]
    congr 1; ext k; rw [he]; push_cast
    have hsub : (x : ℂ) + 1 - ((k : ℂ) + 1) = (x : ℂ) - (k : ℂ) := by ring
    rw [hsub]
  have hg' : ∀ x : ℝ, HasDerivAt g (g' x) x := fun x => by
    let R : ℝ := |x| + 1
    obtain ⟨b0, hb0s, hb0⟩ := hdom0 R (by positivity)
    obtain ⟨b1, hb1s, hb1⟩ := hdom1 R (by positivity)
    have hs_mem : Ioo (-R) R ∈ 𝓝 x := Ioo_mem_nhds (by linarith [neg_abs_le x]) (by linarith [le_abs_self x])
    exact hasDerivAt_tsum_of_bound hs_mem
      (fun y hy => Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => hb0 k y hy) hb0s)
      hb1s hb1
      (fun k y _ => by
        have hlin : HasDerivAt (fun t : ℝ => t - (k : ℝ)) 1 y := (hasDerivAt_id y).sub_const _
        simpa [Function.comp_def] using (hf_deriv (y - (k : ℝ))).scomp y hlin)
  have hg'' : ∀ x : ℝ, HasDerivAt g' (g'' x) x := fun x => by
    let R : ℝ := |x| + 1
    obtain ⟨b1, hb1s, hb1⟩ := hdom1 R (by positivity)
    obtain ⟨b2, hb2s, hb2⟩ := hdom2 R (by positivity)
    have hs_mem : Ioo (-R) R ∈ 𝓝 x := Ioo_mem_nhds (by linarith [neg_abs_le x]) (by linarith [le_abs_self x])
    exact hasDerivAt_tsum_of_bound hs_mem
      (fun y hy => Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => hb1 k y hy) hb1s)
      hb2s hb2
      (fun k y _ => by
        have hlin : HasDerivAt (fun t : ℝ => t - (k : ℝ)) 1 y := (hasDerivAt_id y).sub_const _
        simpa [Function.comp_def] using (hf'_deriv (y - (k : ℝ))).scomp y hlin)
  have hcg'' : Continuous g'' := continuous_iff_continuousAt.mpr fun x => by
    let R : ℝ := |x| + 1
    obtain ⟨b2, hb2s, hb2⟩ := hdom2 R (by positivity)
    have hs_mem : Ioo (-R) R ∈ 𝓝 x := Ioo_mem_nhds (by linarith [neg_abs_le x]) (by linarith [le_abs_self x])
    exact continuous_tsum_of_bound hs_mem hb2s hb2 fun k =>
      (by fun_prop : Continuous fun t : ℝ => f'' (t - (k : ℝ))).continuousAt
  have hcoeff : ∀ m : ℤ,
      (∫ t in (0 : ℝ)..1, g t * Complex.exp (-(2 * Real.pi * Complex.I * (m : ℂ) * (t : ℂ)))) =
      (-Complex.I * (((s * Real.sqrt s)⁻¹ : ℝ) : ℂ)) *
        ((m : ℂ) * Complex.exp (-((Real.pi / s : ℝ) : ℂ) * (m : ℂ) ^ 2)) := fun m => by
    have hf_int : Integrable f volume := by
      refine (integrable_abs_mul_exp_neg_sq ha).mono' (by fun_prop) (Filter.Eventually.of_forall fun x => ?_)
      dsimp only [f]
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, hf0_norm]
    have hsum_int : Summable fun k : ℤ => ∫ t in (0 : ℝ)..1, ‖f (t - (k : ℝ))‖ := by
      obtain ⟨b0, hb0s, hb0⟩ := hdom0 2 (by norm_num)
      refine Summable.of_nonneg_of_le (fun k => intervalIntegral.integral_nonneg zero_le_one
        fun _ _ => norm_nonneg _) (fun k => ?_) hb0s
      have hle : ∫ t in (0 : ℝ)..1, ‖f (t - (k : ℝ))‖ ≤ ∫ _ in (0 : ℝ)..1, b0 k :=
        intervalIntegral.integral_mono_on zero_le_one
          ((by fun_prop : Continuous fun t : ℝ => ‖f (t - (k : ℝ))‖).intervalIntegrable 0 1)
          intervalIntegrable_const
          (fun t ht => hb0 k t ⟨by linarith [ht.1], by linarith [ht.2]⟩)
      simpa using hle
    dsimp only [g, theta1]
    change (∫ t in (0 : ℝ)..1, (∑' k : ℤ, f (t - (k : ℝ))) *
      Complex.exp (-(2 * Real.pi * Complex.I * (m : ℂ) * (t : ℂ)))) = _
    rw [periodization_integral (by fun_prop) hf_int hsum_int m]
    dsimp only [f, f0]
    have hgf := gaussian_fourier_mul_exp hs (m : ℝ)
    simp only [Complex.ofReal_intCast] at hgf
    rw [hgf]
    have h1 : Complex.exp (-((Real.pi / s : ℝ) : ℂ) * (m : ℂ) ^ 2) =
        ((Real.exp (-(Real.pi * (m : ℝ) ^ 2 / s)) : ℝ) : ℂ) := by
      rw [cexp_neg_int_sq]; congr 2; ring
    rw [h1]
    push_cast; ring
  have hc_sum : Summable fun m : ℤ =>
      ∫ t in (0 : ℝ)..1, g t * Complex.exp (-(2 * Real.pi * Complex.I * (m : ℂ) * (t : ℂ))) := by
    simp_rw [hcoeff]
    refine Summable.of_norm_bounded (g := fun m : ℤ =>
      (s * Real.sqrt s)⁻¹ * ((|m| : ℝ) * Real.exp (-(Real.pi / s) * (m : ℝ) ^ 2)))
      (by simpa using (summable_int_pow_exp_neg_sq (div_pos Real.pi_pos hs) 1).mul_left (s * Real.sqrt s)⁻¹)
      fun m => ?_
    rw [norm_mul, norm_mul, norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (mul_pos hs (Real.sqrt_pos.mpr hs))),
      Complex.norm_intCast, cexp_neg_int_sq, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (Real.exp_pos _)]
  have hfs := fourier_series_of_c2 g g' g'' hg_per hg' hg'' hcg'' hc_sum α
  change g α = _
  rw [hfs]
  simp_rw [hcoeff]
  have hmul : ∀ m : ℤ,
      (-Complex.I * (((s * Real.sqrt s)⁻¹ : ℝ) : ℂ)) *
          ((m : ℂ) * Complex.exp (-((Real.pi / s : ℝ) : ℂ) * (m : ℂ) ^ 2)) *
          Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (α : ℂ)) =
      (-Complex.I * (((s * Real.sqrt s)⁻¹ : ℝ) : ℂ)) *
          ((m : ℂ) * Complex.exp (-((Real.pi / s : ℝ) : ℂ) * (m : ℂ) ^ 2) *
            Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (α : ℂ))) := fun m => by ring
  simp_rw [hmul, tsum_mul_left]

/- Section 2: 2D Square-Lattice Poisson Identity -/

private lemma summable_prod_of_mul {α β : Type*} {f : α → ℂ} {g : β → ℂ}
    (hf : Summable fun a => ‖f a‖) (hg : Summable fun b => ‖g b‖) :
    Summable fun p : α × β => f p.1 * g p.2 := by
  refine Summable.of_norm ?_
  simp_rw [norm_mul]
  exact hf.mul_of_nonneg hg (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)

private lemma tsum_prod_mul {α β : Type*} {f : α → ℂ} {g : β → ℂ}
    (hf : Summable fun a => ‖f a‖) (hg : Summable fun b => ‖g b‖) :
    (∑' a, f a) * (∑' b, g b) = ∑' p : α × β, f p.1 * g p.2 := by
  have h1 : Summable fun p : α × β => f p.1 * g p.2 := summable_prod_of_mul hf hg
  rw [h1.tsum_prod]
  simp_rw [tsum_mul_left, tsum_mul_right]

private lemma lattice_poisson_2d {f t : ℝ} (hf : 0 < f) (ht : 0 < t) (z : ℂ) :
    (∑' k : ℤ × ℤ, (z - (f : ℂ) * ((k.1 : ℂ) + (k.2 : ℂ) * Complex.I)) *
      Complex.exp (-((Real.pi * t : ℝ) : ℂ) *
        (‖z - (f : ℂ) * ((k.1 : ℂ) + (k.2 : ℂ) * Complex.I)‖ : ℂ) ^ 2)) =
    (-Complex.I / ((f : ℂ) ^ 3 * (t : ℂ) ^ 2)) *
      ∑' m : ℤ × ℤ, ((m.1 : ℂ) + (m.2 : ℂ) * Complex.I) *
        Complex.exp (-((Real.pi / (f ^ 2 * t) : ℝ) : ℂ) * ((m.1 : ℂ) ^ 2 + (m.2 : ℂ) ^ 2)) *
        Complex.exp (2 * Real.pi * Complex.I *
          (((m.1 : ℝ) * z.re + (m.2 : ℝ) * z.im) / f : ℝ)) := by
  let α : ℝ := z.re / f
  let β : ℝ := z.im / f
  let s : ℝ := t * f ^ 2
  have hs : 0 < s := mul_pos ht (pow_pos hf 2)
  have hf0 : f ≠ 0 := hf.ne'
  have hre : ∀ k : ℤ, z.re - f * (k : ℝ) = f * (α - (k : ℝ)) := fun k => by
    dsimp only [α]; field_simp [hf0]
  have him : ∀ k : ℤ, z.im - f * (k : ℝ) = f * (β - (k : ℝ)) := fun k => by
    dsimp only [β]; field_simp [hf0]
  have hnorm_sq : ∀ k : ℤ × ℤ,
      ‖z - (f : ℂ) * ((k.1 : ℂ) + (k.2 : ℂ) * Complex.I)‖ ^ 2 =
      f ^ 2 * ((α - (k.1 : ℝ)) ^ 2 + (β - (k.2 : ℝ)) ^ 2) := fun k => by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    have hr : (z - (f : ℂ) * ((k.1 : ℂ) + (k.2 : ℂ) * Complex.I)).re = f * (α - (k.1 : ℝ)) := by
      simp [← hre k.1]
    have hi : (z - (f : ℂ) * ((k.1 : ℂ) + (k.2 : ℂ) * Complex.I)).im = f * (β - (k.2 : ℝ)) := by
      simp [← him k.2]
    rw [hr, hi]; ring
  have hsplit : ∀ k : ℤ × ℤ,
      (z - (f : ℂ) * ((k.1 : ℂ) + (k.2 : ℂ) * Complex.I)) *
        Complex.exp (-((Real.pi * t : ℝ) : ℂ) *
          (‖z - (f : ℂ) * ((k.1 : ℂ) + (k.2 : ℂ) * Complex.I)‖ : ℂ) ^ 2) =
      (f : ℂ) * (((α - (k.1 : ℝ) : ℝ) : ℂ) *
          Complex.exp (-((Real.pi * s : ℝ) : ℂ) * ((α - (k.1 : ℝ) : ℝ) : ℂ) ^ 2)) *
        Complex.exp (-((Real.pi * s : ℝ) : ℂ) * ((β - (k.2 : ℝ) : ℝ) : ℂ) ^ 2) +
      Complex.I * (f : ℂ) *
        Complex.exp (-((Real.pi * s : ℝ) : ℂ) * ((α - (k.1 : ℝ) : ℝ) : ℂ) ^ 2) *
        (((β - (k.2 : ℝ) : ℝ) : ℂ) *
          Complex.exp (-((Real.pi * s : ℝ) : ℂ) * ((β - (k.2 : ℝ) : ℝ) : ℂ) ^ 2)) := fun k => by
    have hz : z - (f : ℂ) * ((k.1 : ℂ) + (k.2 : ℂ) * Complex.I) =
        (f : ℂ) * ((α - (k.1 : ℝ) : ℝ) : ℂ) + Complex.I * (f : ℂ) * ((β - (k.2 : ℝ) : ℝ) : ℂ) := by
      apply Complex.ext <;> simp [← hre, ← him]
    have hexp : Complex.exp (-((Real.pi * t : ℝ) : ℂ) *
          (‖z - (f : ℂ) * ((k.1 : ℂ) + (k.2 : ℂ) * Complex.I)‖ : ℂ) ^ 2) =
        Complex.exp (-((Real.pi * s : ℝ) : ℂ) * ((α - (k.1 : ℝ) : ℝ) : ℂ) ^ 2) *
        Complex.exp (-((Real.pi * s : ℝ) : ℂ) * ((β - (k.2 : ℝ) : ℝ) : ℂ) ^ 2) := by
      rw [← Complex.exp_add, ← Complex.ofReal_pow, hnorm_sq k]
      congr 1; dsimp only [s]; push_cast; ring
    rw [hexp, hz]; ring
  let u0 : ℝ → ℤ → ℂ := fun γ k =>
    Complex.exp (-((Real.pi * s : ℝ) : ℂ) * ((γ - (k : ℝ) : ℝ) : ℂ) ^ 2)
  let u1 : ℝ → ℤ → ℂ := fun γ k =>
    ((γ - (k : ℝ) : ℝ) : ℂ) * u0 γ k
  have hu0_sum : ∀ γ : ℝ, Summable fun k : ℤ => ‖u0 γ k‖ := fun γ => by
    have ha : 0 < Real.pi * s := mul_pos Real.pi_pos hs
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => ?_)
      (by simpa using (summable_int_pow_exp_neg_sq (half_pos ha) 0).mul_left (Real.exp (Real.pi * s * |γ| ^ 2)))
    dsimp only [u0]
    rw [cexp_neg_real_sq, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    simpa [neg_mul] using exp_neg_sq_shift_le ha (le_rfl : |γ| ≤ |γ|) k
  have hu1_sum : ∀ γ : ℝ, Summable fun k : ℤ => ‖u1 γ k‖ := fun γ => by
    have ha : 0 < Real.pi * s := mul_pos Real.pi_pos hs
    let E0 : ℝ := Real.exp (Real.pi * s * |γ| ^ 2)
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => ?_)
      (Summable.add
        (by simpa using (summable_int_pow_exp_neg_sq (half_pos ha) 0).mul_left (|γ| * E0))
        (by simpa using (summable_int_pow_exp_neg_sq (half_pos ha) 1).mul_left E0))
    dsimp only [u1, u0]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, cexp_neg_real_sq, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    have habsk : |(k : ℝ)| = (|k| : ℝ) := by exact_mod_cast (Int.cast_abs (a := k)).symm
    have h1 : |γ - (k : ℝ)| ≤ |γ| + (|k| : ℝ) := by
      calc |γ - (k : ℝ)| = |γ + -(k : ℝ)| := by ring_nf
        _ ≤ |γ| + |-(k : ℝ)| := abs_add_le _ _
        _ = |γ| + (|k| : ℝ) := by rw [abs_neg, habsk]
    have hexp := exp_neg_sq_shift_le ha (le_rfl : |γ| ≤ |γ|) k
    calc |γ - (k : ℝ)| * Real.exp (-(Real.pi * s) * (γ - (k : ℝ)) ^ 2)
        ≤ (|γ| + (|k| : ℝ)) * (E0 * Real.exp (-(Real.pi * s / 2) * (k : ℝ) ^ 2)) := by gcongr
      _ = |γ| * E0 * Real.exp (-(Real.pi * s / 2 * (k : ℝ) ^ 2)) +
          E0 * ((|k| : ℝ) * Real.exp (-(Real.pi * s / 2 * (k : ℝ) ^ 2))) := by
          rw [neg_mul]; ring
  have hsumA : Summable fun k : ℤ × ℤ => (f : ℂ) * u1 α k.1 * u0 β k.2 := by
    simpa [mul_assoc] using (summable_prod_of_mul (hu1_sum α) (hu0_sum β)).mul_left (f : ℂ)
  have hsumB : Summable fun k : ℤ × ℤ => Complex.I * (f : ℂ) * u0 α k.1 * u1 β k.2 := by
    simpa [mul_assoc] using (summable_prod_of_mul (hu0_sum α) (hu1_sum β)).mul_left (Complex.I * (f : ℂ))
  simp_rw [hsplit]
  rw [hsumA.tsum_add hsumB]
  have hA : (∑' k : ℤ × ℤ, (f : ℂ) * u1 α k.1 * u0 β k.2) = (f : ℂ) * (theta1 s α * theta0 s β) := by
    simp_rw [mul_assoc, tsum_mul_left, ← tsum_prod_mul (hu1_sum α) (hu0_sum β)]; rfl
  have hB : (∑' k : ℤ × ℤ, Complex.I * (f : ℂ) * u0 α k.1 * u1 β k.2) =
      Complex.I * (f : ℂ) * (theta0 s α * theta1 s β) := by
    simp_rw [mul_assoc, tsum_mul_left, ← tsum_prod_mul (hu0_sum α) (hu1_sum β)]; rfl
  rw [hA, hB, poisson_theta0 hs α, poisson_theta0 hs β, poisson_theta1 hs α, poisson_theta1 hs β]
  let v0 : ℝ → ℤ → ℂ := fun γ m =>
    Complex.exp (-((Real.pi / s : ℝ) : ℂ) * (m : ℂ) ^ 2) *
      Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (γ : ℂ))
  let v1 : ℝ → ℤ → ℂ := fun γ m => (m : ℂ) * v0 γ m
  have hv0_sum : ∀ γ : ℝ, Summable fun m : ℤ => ‖v0 γ m‖ := fun γ => by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun m => ?_)
      (by simpa using summable_int_pow_exp_neg_sq (div_pos Real.pi_pos hs) 0)
    dsimp only [v0]
    rw [norm_mul, cexp_neg_int_sq, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
      show 2 * Real.pi * Complex.I * (m : ℂ) * (γ : ℂ) =
        (((2 * Real.pi * (m : ℝ) * γ : ℝ) : ℂ) * Complex.I) by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, mul_one, neg_mul]
  have hv1_sum : ∀ γ : ℝ, Summable fun m : ℤ => ‖v1 γ m‖ := fun γ => by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun m => ?_)
      (by simpa using summable_int_pow_exp_neg_sq (div_pos Real.pi_pos hs) 1)
    dsimp only [v1, v0]
    rw [norm_mul, norm_mul, Complex.norm_intCast, cexp_neg_int_sq, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
      show 2 * Real.pi * Complex.I * (m : ℂ) * (γ : ℂ) =
        (((2 * Real.pi * (m : ℝ) * γ : ℝ) : ℂ) * Complex.I) by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, mul_one, neg_mul]
  have hprod1 : (∑' m : ℤ, v1 α m) * (∑' m : ℤ, v0 β m) = ∑' m : ℤ × ℤ, v1 α m.1 * v0 β m.2 :=
    tsum_prod_mul (hv1_sum α) (hv0_sum β)
  have hprod2 : (∑' m : ℤ, v0 α m) * (∑' m : ℤ, v1 β m) = ∑' m : ℤ × ℤ, v0 α m.1 * v1 β m.2 :=
    tsum_prod_mul (hv0_sum α) (hv1_sum β)
  have hpref : (f : ℂ) * ((-Complex.I * (((s * Real.sqrt s)⁻¹ : ℝ) : ℂ)) * (((Real.sqrt s)⁻¹ : ℝ) : ℂ)) =
      -Complex.I / ((f : ℂ) ^ 3 * (t : ℂ) ^ 2) := by
    have hsq : Real.sqrt s ^ 2 = s := Real.sq_sqrt hs.le
    have hsqC : (Real.sqrt s : ℂ) ^ 2 = (s : ℂ) := by exact_mod_cast hsq
    have hfC : (f : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hf0
    have htC : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
    have hsC : (s : ℂ) = (t : ℂ) * (f : ℂ) ^ 2 := by dsimp only [s]; push_cast; ring
    have hsq0 : (Real.sqrt s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hs).ne'
    have hs0 : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs.ne'
    push_cast
    field_simp [hfC, htC, hsq0, hs0]
    rw [hsqC, hsC]
    ring
  have hcombine :
      (f : ℂ) * ((-Complex.I * (((s * Real.sqrt s)⁻¹ : ℝ) : ℂ)) * (∑' m : ℤ, v1 α m) *
          ((((Real.sqrt s)⁻¹ : ℝ) : ℂ) * (∑' m : ℤ, v0 β m))) +
      Complex.I * (f : ℂ) * ((((Real.sqrt s)⁻¹ : ℝ) : ℂ) * (∑' m : ℤ, v0 α m) *
          ((-Complex.I * (((s * Real.sqrt s)⁻¹ : ℝ) : ℂ)) * (∑' m : ℤ, v1 β m))) =
      (-Complex.I / ((f : ℂ) ^ 3 * (t : ℂ) ^ 2)) *
        ((∑' m : ℤ × ℤ, v1 α m.1 * v0 β m.2) +
          Complex.I * (∑' m : ℤ × ℤ, v0 α m.1 * v1 β m.2)) := by
    rw [← hprod1, ← hprod2, ← hpref]
    ring
  have hv1_eq : ∀ γ : ℝ,
      (∑' m : ℤ, (m : ℂ) * Complex.exp (-((Real.pi / s : ℝ) : ℂ) * (m : ℂ) ^ 2) *
        Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (γ : ℂ))) = ∑' m : ℤ, v1 γ m := fun γ => by
    congr 1; ext m; dsimp only [v1, v0]; ring
  rw [hv1_eq α, hv1_eq β]
  change (f : ℂ) * ((-Complex.I * (((s * Real.sqrt s)⁻¹ : ℝ) : ℂ)) * (∑' m : ℤ, v1 α m) *
          ((((Real.sqrt s)⁻¹ : ℝ) : ℂ) * (∑' m : ℤ, v0 β m))) +
      Complex.I * (f : ℂ) * ((((Real.sqrt s)⁻¹ : ℝ) : ℂ) * (∑' m : ℤ, v0 α m) *
          ((-Complex.I * (((s * Real.sqrt s)⁻¹ : ℝ) : ℂ)) * (∑' m : ℤ, v1 β m))) = _
  rw [hcombine, ← tsum_mul_left,
    ← (summable_prod_of_mul (hv1_sum α) (hv0_sum β)).tsum_add
      ((summable_prod_of_mul (hv0_sum α) (hv1_sum β)).mul_left Complex.I)]
  congr 1; congr 1; ext m
  dsimp only [v1, v0, α, β, s]
  have hexp1 :
      Complex.exp (-((Real.pi / (t * f ^ 2) : ℝ) : ℂ) * (m.1 : ℂ) ^ 2) *
        Complex.exp (-((Real.pi / (t * f ^ 2) : ℝ) : ℂ) * (m.2 : ℂ) ^ 2) =
      Complex.exp (-((Real.pi / (f ^ 2 * t) : ℝ) : ℂ) * ((m.1 : ℂ) ^ 2 + (m.2 : ℂ) ^ 2)) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  have hexp2 :
      Complex.exp (2 * Real.pi * Complex.I * (m.1 : ℂ) * ((z.re / f : ℝ) : ℂ)) *
        Complex.exp (2 * Real.pi * Complex.I * (m.2 : ℂ) * ((z.im / f : ℝ) : ℂ)) =
      Complex.exp (2 * Real.pi * Complex.I *
        ((((m.1 : ℝ) * z.re + (m.2 : ℝ) * z.im) / f : ℝ) : ℂ)) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  calc (m.1 : ℂ) * (Complex.exp (-((Real.pi / (t * f ^ 2) : ℝ) : ℂ) * (m.1 : ℂ) ^ 2) *
          Complex.exp (2 * Real.pi * Complex.I * (m.1 : ℂ) * ((z.re / f : ℝ) : ℂ))) *
        (Complex.exp (-((Real.pi / (t * f ^ 2) : ℝ) : ℂ) * (m.2 : ℂ) ^ 2) *
          Complex.exp (2 * Real.pi * Complex.I * (m.2 : ℂ) * ((z.im / f : ℝ) : ℂ))) +
        Complex.I * ((Complex.exp (-((Real.pi / (t * f ^ 2) : ℝ) : ℂ) * (m.1 : ℂ) ^ 2) *
          Complex.exp (2 * Real.pi * Complex.I * (m.1 : ℂ) * ((z.re / f : ℝ) : ℂ))) *
          ((m.2 : ℂ) * (Complex.exp (-((Real.pi / (t * f ^ 2) : ℝ) : ℂ) * (m.2 : ℂ) ^ 2) *
            Complex.exp (2 * Real.pi * Complex.I * (m.2 : ℂ) * ((z.im / f : ℝ) : ℂ)))))
      = ((m.1 : ℂ) + (m.2 : ℂ) * Complex.I) *
        (Complex.exp (-((Real.pi / (t * f ^ 2) : ℝ) : ℂ) * (m.1 : ℂ) ^ 2) *
          Complex.exp (-((Real.pi / (t * f ^ 2) : ℝ) : ℂ) * (m.2 : ℂ) ^ 2)) *
        (Complex.exp (2 * Real.pi * Complex.I * (m.1 : ℂ) * ((z.re / f : ℝ) : ℂ)) *
          Complex.exp (2 * Real.pi * Complex.I * (m.2 : ℂ) * ((z.im / f : ℝ) : ℂ))) := by ring
    _ = _ := by rw [hexp1, hexp2]

/- Section 3A: Character chi and 2D Quadratic-Character Gauss Sums -/

private noncomputable def chi (n : ℕ) (b : GaussianInt) : ℤ :=
  open Classical in
  if (⟨2, 2⟩ : GaussianInt) ∣ b - 1 then
    (if Odd b.norm.natAbs then jacobiSym (n : ℤ) b.norm.natAbs else 0)
  else 0

private noncomputable def e2pi (x : ℝ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (x : ℂ))

private lemma e2pi_zero : e2pi 0 = 1 := by
  simp [e2pi]

private lemma e2pi_add (x y : ℝ) : e2pi (x + y) = e2pi x * e2pi y := by
  dsimp only [e2pi]
  rw [← Complex.exp_add]
  congr 1; push_cast; ring

private lemma e2pi_int (k : ℤ) : e2pi (k : ℝ) = 1 := by
  dsimp only [e2pi]
  rw [show 2 * Real.pi * Complex.I * ((k : ℝ) : ℂ) = (k : ℂ) * (2 * Real.pi * Complex.I) by
    push_cast; ring]
  exact Complex.exp_int_mul_two_pi_mul_I k

private lemma e2pi_add_int (x : ℝ) (k : ℤ) : e2pi (x + (k : ℝ)) = e2pi x := by
  rw [e2pi_add, e2pi_int, mul_one]

private lemma norm_e2pi (x : ℝ) : ‖e2pi x‖ = 1 := by
  dsimp only [e2pi]
  rw [show 2 * Real.pi * Complex.I * (x : ℂ) = (((2 * Real.pi * x : ℝ) : ℂ) * Complex.I) by
    push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

private lemma e2pi_half : e2pi (1 / 2 : ℝ) = -1 := by
  dsimp only [e2pi]
  rw [show 2 * Real.pi * Complex.I * (((1 / 2 : ℝ) : ℂ)) = Real.pi * Complex.I by
    push_cast; ring]
  exact Complex.exp_pi_mul_I

private lemma e2pi_quarter : e2pi (1 / 4 : ℝ) = Complex.I := by
  dsimp only [e2pi]
  rw [show 2 * Real.pi * Complex.I * (((1 / 4 : ℝ) : ℂ)) = (Real.pi / 2 : ℂ) * Complex.I by
    push_cast; ring]
  exact Complex.exp_pi_div_two_mul_I

private lemma e2pi_mod_eq {m : ℕ} (hm : m ≠ 0) {a b : ℤ} (h : a ≡ b [ZMOD (m : ℤ)]) :
    e2pi ((a : ℝ) / (m : ℝ)) = e2pi ((b : ℝ) / (m : ℝ)) := by
  rw [Int.modEq_iff_dvd] at h
  obtain ⟨k, hk⟩ := h
  have hmR : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm
  have hdiv : (b : ℝ) / (m : ℝ) = (a : ℝ) / (m : ℝ) + (k : ℝ) := by
    have hkR : (b : ℝ) - (a : ℝ) = (m : ℝ) * (k : ℝ) := by exact_mod_cast hk
    field_simp [hmR]
    linarith
  rw [hdiv, e2pi_add_int]

private lemma e2pi_zmod_add {m : ℕ} [NeZero m] (a b : ZMod m) :
    e2pi ((((a + b).val : ℤ) : ℝ) / (m : ℝ)) =
      e2pi (((a.val : ℤ) : ℝ) / (m : ℝ)) * e2pi (((b.val : ℤ) : ℝ) / (m : ℝ)) := by
  rw [← e2pi_add, ← add_div, ← Int.cast_add]
  refine e2pi_mod_eq (NeZero.ne m) ?_
  rw [← ZMod.intCast_eq_intCast_iff]
  simp

private lemma e2pi_zmod_mul {m : ℕ} [NeZero m] (g : ℤ) (a : ZMod m) :
    e2pi (((g * (a.val : ℤ) : ℤ) : ℝ) / (m : ℝ)) =
      e2pi (((((g : ZMod m) * a).val : ℤ) : ℝ) / (m : ℝ)) := by
  refine e2pi_mod_eq (NeZero.ne m) ?_
  rw [← ZMod.intCast_eq_intCast_iff]
  simp

private lemma dvd_two_add_two_I_iff (b : GaussianInt) :
    (⟨2, 2⟩ : GaussianInt) ∣ b - 1 ↔
      b.re % 2 = 1 ∧ b.im % 2 = 0 ∧ (b.re - 1 - b.im) % 4 = 0 := by
  constructor
  · rintro ⟨⟨x, y⟩, h⟩
    have hre := congrArg Zsqrtd.re h
    have him := congrArg Zsqrtd.im h
    simp at hre him
    omega
  · rintro ⟨h1, h2, h3⟩
    refine ⟨⟨b.im / 2 + (b.re - 1 - b.im) / 4, -((b.re - 1 - b.im) / 4)⟩, ?_⟩
    ext <;> dsimp <;> omega

private lemma norm_mod_four_of_dvd {b : GaussianInt}
    (h : (⟨2, 2⟩ : GaussianInt) ∣ b - 1) :
    b.norm.natAbs % 4 = 1 ∧ Odd b.norm.natAbs := by
  obtain ⟨h1, h2, _⟩ := (dvd_two_add_two_I_iff b).mp h
  have hnorm : b.norm = b.re * b.re + b.im * b.im := by
    simp [Zsqrtd.norm_def]
  have hnn : 0 ≤ b.norm := by
    rw [hnorm]; nlinarith
  have hre4 : (b.re * b.re) % 4 = 1 := by
    have : b.re = 2 * (b.re / 2) + 1 := by omega
    rw [this]; ring_nf; omega
  have him4 : (b.im * b.im) % 4 = 0 := by
    have : b.im = 2 * (b.im / 2) := by omega
    rw [this]; ring_nf; omega
  have h4 : b.norm % 4 = 1 := by
    rw [hnorm]; omega
  have hcast : (b.norm.natAbs : ℤ) = b.norm := Int.natAbs_of_nonneg hnn
  have hnat4 : b.norm.natAbs % 4 = 1 := by omega
  exact ⟨hnat4, Nat.odd_iff.mpr (by omega)⟩

private lemma chi_eq_jacobi_mod_n {n : ℕ} (hn : Odd n) (b : GaussianInt) :
    open Classical in
    chi n b = if (⟨2, 2⟩ : GaussianInt) ∣ b - 1 then jacobiSym (b.re ^ 2 + b.im ^ 2) n else 0 := by
  classical
  dsimp only [chi]
  split_ifs with hd hodd
  · obtain ⟨h4, _⟩ := norm_mod_four_of_dvd hd
    rw [jacobiSym.quadratic_reciprocity_one_mod_four' hn h4]
    have hnorm : b.norm = b.re * b.re + b.im * b.im := by simp [Zsqrtd.norm_def]
    have hnn : 0 ≤ b.norm := by rw [hnorm]; nlinarith
    have hcast : (b.norm.natAbs : ℤ) = b.re ^ 2 + b.im ^ 2 := by
      rw [Int.natAbs_of_nonneg hnn, hnorm]; ring
    rw [hcast]
  · exfalso; exact hodd (norm_mod_four_of_dvd hd).2
  · rfl

private lemma chi_periodic_int {n : ℕ} (hn : Odd n) (x y k1 k2 : ℤ) :
    chi n ⟨x + (4 * n : ℕ) * k1, y + (4 * n : ℕ) * k2⟩ = chi n ⟨x, y⟩ := by
  classical
  rw [chi_eq_jacobi_mod_n hn, chi_eq_jacobi_mod_n hn]
  have h2eq : ∀ (a k : ℤ), (a + 4 * (n : ℤ) * k) % 2 = a % 2 := fun a k => by
    have : a + 4 * (n : ℤ) * k = a + 2 * (2 * (n : ℤ) * k) := by ring
    rw [this, Int.add_mul_emod_self_left]
  have hsub4 : (x + 4 * (n : ℤ) * k1 - 1 - (y + 4 * (n : ℤ) * k2)) % 4 =
      (x - 1 - y) % 4 := by
    have : x + 4 * (n : ℤ) * k1 - 1 - (y + 4 * (n : ℤ) * k2) =
        (x - 1 - y) + 4 * ((n : ℤ) * (k1 - k2)) := by ring
    rw [this, Int.add_mul_emod_self_left]
  have hdvd_iff : (⟨2, 2⟩ : GaussianInt) ∣ (⟨x + (4 * n : ℕ) * k1, y + (4 * n : ℕ) * k2⟩ : GaussianInt) - 1 ↔
      (⟨2, 2⟩ : GaussianInt) ∣ (⟨x, y⟩ : GaussianInt) - 1 := by
    rw [dvd_two_add_two_I_iff, dvd_two_add_two_I_iff]
    dsimp
    rw [h2eq x k1, h2eq y k2, hsub4]
  rw [hdvd_iff]
  split_ifs with h1
  · rw [jacobiSym.mod_left, jacobiSym.mod_left (x ^ 2 + y ^ 2)]
    congr 1
    have hmod : (x + ((4 * n : ℕ) : ℤ) * k1) ^ 2 + (y + ((4 * n : ℕ) : ℤ) * k2) ^ 2 ≡
        x ^ 2 + y ^ 2 [ZMOD (n : ℤ)] := by
      rw [Int.modEq_iff_dvd]
      refine ⟨-(4 * k1 * (2 * x + 4 * (n : ℤ) * k1) + 4 * k2 * (2 * y + 4 * (n : ℤ) * k2)), ?_⟩
      push_cast; ring
    exact hmod
  · rfl

private lemma zmod_char_sum_eq {m : ℕ} [NeZero m] (c : ZMod m) :
    (∑ x : ZMod m, e2pi (((c.val * x.val : ℤ) : ℝ) / (m : ℝ))) =
      if c = 0 then (m : ℂ) else 0 := by
  by_cases hc : c = 0
  · subst hc
    simp [e2pi_zero]
  · rw [if_neg hc]
    let w : ℂ := e2pi (((c.val : ℤ) : ℝ) / (m : ℝ))
    have hw_ne : w ≠ 1 := by
      intro hw1
      dsimp only [w, e2pi] at hw1
      rw [Complex.exp_eq_one_iff] at hw1
      obtain ⟨k, hk⟩ := hw1
      have hpi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
        simp [Real.pi_ne_zero, Complex.I_ne_zero]
      have hrat : ((((c.val : ℤ) : ℝ) / (m : ℝ) : ℝ) : ℂ) = (k : ℂ) := by
        apply mul_left_cancel₀ hpi
        calc 2 * Real.pi * Complex.I * ((((c.val : ℤ) : ℝ) / (m : ℝ) : ℝ) : ℂ)
            = (k : ℂ) * (2 * Real.pi * Complex.I) := hk
          _ = 2 * Real.pi * Complex.I * (k : ℂ) := by ring
      have hreal : ((c.val : ℤ) : ℝ) / (m : ℝ) = (k : ℝ) := by exact_mod_cast hrat
      have hmR : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m)
      have hintR : (c.val : ℝ) = (k : ℝ) * (m : ℝ) := by
        have := (div_eq_iff hmR).mp hreal
        simpa using this
      have hint : (c.val : ℤ) = k * (m : ℤ) := by exact_mod_cast hintR
      have hlt : c.val < m := c.val_lt
      have hpos : 0 < c.val := Nat.pos_of_ne_zero (fun h0 => hc (by
        have := ZMod.natCast_zmod_val c; rw [h0, Nat.cast_zero] at this; exact this.symm))
      have hk0 : k ≤ 0 ∨ 1 ≤ k := by omega
      rcases hk0 with hk0 | hk1
      · nlinarith
      · nlinarith
    have hshift : w * (∑ x : ZMod m, e2pi (((c.val * x.val : ℤ) : ℝ) / (m : ℝ))) =
        ∑ x : ZMod m, e2pi (((c.val * x.val : ℤ) : ℝ) / (m : ℝ)) := by
      rw [Finset.mul_sum]
      let e : ZMod m ≃ ZMod m := ⟨fun x => x - 1, fun x => x + 1, fun x => by ring, fun x => by ring⟩
      have he : ∀ x : ZMod m, e x = x - 1 := fun _ => rfl
      rw [← Equiv.sum_comp e]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [he]
      dsimp only [w]
      rw [← e2pi_add, ← add_div, ← Int.cast_add]
      refine e2pi_mod_eq (NeZero.ne m) ?_
      rw [← ZMod.intCast_eq_intCast_iff]
      simp [mul_sub]
    have hzero : (w - 1) * (∑ x : ZMod m, e2pi (((c.val * x.val : ℤ) : ℝ) / (m : ℝ))) = 0 := by
      rw [sub_mul, one_mul, hshift, sub_self]
    exact (mul_eq_zero.mp hzero).resolve_left (sub_ne_zero.mpr hw_ne)

private lemma zmod_char_sum_units {p : ℕ} [Fact p.Prime] (c : ZMod p) :
    (∑ x ∈ Finset.univ.erase (0 : ZMod p), e2pi (((c.val * x.val : ℤ) : ℝ) / (p : ℝ))) =
      if c = 0 then ((p : ℂ) - 1) else -1 := by
  have hfull := zmod_char_sum_eq c
  have hsplit : (∑ x : ZMod p, e2pi (((c.val * x.val : ℤ) : ℝ) / (p : ℝ))) =
      e2pi (((c.val * (0 : ZMod p).val : ℤ) : ℝ) / (p : ℝ)) +
      ∑ x ∈ Finset.univ.erase (0 : ZMod p), e2pi (((c.val * x.val : ℤ) : ℝ) / (p : ℝ)) :=
    (Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ZMod p))).symm
  rw [hsplit] at hfull
  have h0 : e2pi (((c.val * (0 : ZMod p).val : ℤ) : ℝ) / (p : ℝ)) = 1 := by
    simp [e2pi_zero]
  rw [h0] at hfull
  split_ifs at hfull ⊢ <;> linear_combination hfull

private lemma sum_legendreSym_eq_zero {p : ℕ} [hp : Fact p.Prime] (hp2 : p ≠ 2) :
    (∑ x : ZMod p, ((legendreSym p (x.val : ℤ) : ℤ) : ℂ)) = 0 := by
  have h2ne : (2 : ZMod p) ≠ 0 := by
    intro h
    have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h)
    have hle : p ≤ 2 := Nat.le_of_dvd (by decide) hdvd
    have h2 : 2 ≤ p := hp.out.two_le
    omega
  have hsum_sq : (∑ t : ZMod p, ((1 + legendreSym p (t.val : ℤ) : ℤ) : ℂ)) = (p : ℂ) := by
    have hcard : ∀ t : ZMod p,
        ((Finset.univ.filter fun w : ZMod p => w ^ 2 = t).card : ℤ) =
        1 + legendreSym p (t.val : ℤ) := fun t => by
      by_cases ht0 : t = 0
      · subst ht0
        have hfilt : (Finset.univ.filter fun w : ZMod p => w ^ 2 = (0 : ZMod p)) = {0} := by
          ext w; simp
        rw [hfilt, Finset.card_singleton]
        simp
      · by_cases hsq : IsSquare t
        · have hleg : legendreSym p (t.val : ℤ) = 1 := by
            rw [legendreSym.eq_one_iff]
            · simpa using hsq
            · simpa [ZMod.intCast_zmod_eq_zero_iff_dvd] using ht0
          obtain ⟨r, hr⟩ := hsq
          have hr0 : r ≠ 0 := fun h => ht0 (by rw [hr, h, mul_zero])
          have hne : r ≠ -r := by
            intro h
            have : (2 : ZMod p) * r = 0 := by linear_combination h
            exact hr0 ((mul_eq_zero.mp this).resolve_left h2ne)
          have hfilt : (Finset.univ.filter fun w : ZMod p => w ^ 2 = t) = {r, -r} := by
            ext w
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
              Finset.mem_singleton]
            rw [hr, ← sq]
            exact sq_eq_sq_iff_eq_or_eq_neg
          rw [hfilt, Finset.card_pair hne]
          omega
        · have hfilt : (Finset.univ.filter fun w : ZMod p => w ^ 2 = t) = ∅ := by
            ext w
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
              iff_false]
            intro hw
            exact hsq ⟨w, by rw [← sq, hw]⟩
          rw [hfilt, Finset.card_empty]
          have hleg : legendreSym p (t.val : ℤ) = -1 := by
            rw [legendreSym.eq_neg_one_iff]
            simpa using hsq
          omega
    have hZ : (∑ t : ZMod p, (1 + legendreSym p (t.val : ℤ))) = (p : ℤ) := by
      simp_rw [← hcard]
      have hnat : (∑ t : ZMod p, (Finset.univ.filter fun w : ZMod p => w ^ 2 = t).card) = p := by
        rw [← Finset.card_biUnion]
        · have hunion : (Finset.univ.biUnion fun t : ZMod p =>
              Finset.univ.filter fun w : ZMod p => w ^ 2 = t) = Finset.univ := by
            ext w; simp
          rw [hunion, Finset.card_univ, ZMod.card]
        · intro t1 _ t2 _ hne
          rw [Function.onFun, Finset.disjoint_left]
          intro w hw1 hw2
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw1 hw2
          exact hne (hw1.symm.trans hw2)
      exact_mod_cast hnat
    exact_mod_cast hZ
  have h1 : (∑ t : ZMod p, ((1 + legendreSym p (t.val : ℤ) : ℤ) : ℂ)) =
      (p : ℂ) + ∑ t : ZMod p, ((legendreSym p (t.val : ℤ) : ℤ) : ℂ) := by
    simp [Finset.sum_add_distrib]
  linear_combination hsum_sq - h1

private lemma sum_legendreSym_one_add_sq {p : ℕ} [hp : Fact p.Prime] (hp4 : p % 4 = 3) :
    (∑ t : ZMod p, ((legendreSym p ((1 + t ^ 2).val : ℤ) : ℤ) : ℂ)) = -1 := by
  have h2ne : (2 : ZMod p) ≠ 0 := by
    intro h
    have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h)
    have hle : p ≤ 2 := Nat.le_of_dvd (by decide) hdvd
    omega
  have hno_neg1 : ¬ IsSquare (-1 : ZMod p) := by
    rw [ZMod.exists_sq_eq_neg_one_iff]; omega
  have hnz : ∀ t : ZMod p, (1 : ZMod p) + t ^ 2 ≠ 0 := fun t h => by
    have : t ^ 2 = -1 := by linear_combination h
    exact hno_neg1 ⟨t, by rw [← sq, this]⟩
  have hcard : ∀ t : ZMod p,
      ((Finset.univ.filter fun w : ZMod p => w ^ 2 = 1 + t ^ 2).card : ℤ) =
      1 + legendreSym p ((1 + t ^ 2).val : ℤ) := fun t => by
    by_cases hsq : IsSquare ((1 : ZMod p) + t ^ 2)
    · have hleg : legendreSym p ((1 + t ^ 2).val : ℤ) = 1 := by
        rw [legendreSym.eq_one_iff]
        · simpa using hsq
        · simpa using hnz t
      obtain ⟨r, hr⟩ := hsq
      have hr0 : r ≠ 0 := fun h => hnz t (by rw [hr, h, mul_zero])
      have hne : r ≠ -r := by
        intro h
        have : (2 : ZMod p) * r = 0 := by linear_combination h
        exact hr0 ((mul_eq_zero.mp this).resolve_left h2ne)
      have hfilt : (Finset.univ.filter fun w : ZMod p => w ^ 2 = 1 + t ^ 2) = {r, -r} := by
        ext w
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton]
        rw [hr, ← sq]
        exact sq_eq_sq_iff_eq_or_eq_neg
      rw [hfilt, Finset.card_pair hne]
      omega
    · have hfilt : (Finset.univ.filter fun w : ZMod p => w ^ 2 = 1 + t ^ 2) = ∅ := by
        ext w
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        intro hw; exact hsq ⟨w, by rw [← sq, hw]⟩
      rw [hfilt, Finset.card_empty]
      have hleg : legendreSym p ((1 + t ^ 2).val : ℤ) = -1 := by
        rw [legendreSym.eq_neg_one_iff]; simpa using hsq
      omega
  have hcount : (∑ t : ZMod p, (Finset.univ.filter fun w : ZMod p => w ^ 2 = 1 + t ^ 2).card) = p - 1 := by
    let S := Finset.univ.filter fun q : ZMod p × ZMod p => q.2 ^ 2 = 1 + q.1 ^ 2
    have hS1 : S.card = ∑ t : ZMod p, (Finset.univ.filter fun w : ZMod p => w ^ 2 = 1 + t ^ 2).card := by
      dsimp only [S]
      rw [Finset.card_filter, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [Finset.card_filter]
    rw [← hS1]
    let T := Finset.univ.filter fun u : ZMod p => u ≠ 0
    have hT : T.card = p - 1 := by
      have : T = Finset.univ.erase (0 : ZMod p) := by ext u; simp [T]
      rw [this, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card]
    rw [← hT]
    refine Finset.card_bij (fun q _ => q.2 - q.1) ?_ ?_ ?_
    · intro q hq
      simp only [S, T, Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
      intro h0
      have h1 : (q.2 - q.1) * (q.2 + q.1) = 1 := by linear_combination hq
      rw [h0, zero_mul] at h1
      exact zero_ne_one h1
    · intro q1 hq1 q2 hq2 heq
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hq1 hq2
      have h1 : (q1.2 - q1.1) * (q1.2 + q1.1) = 1 := by linear_combination hq1
      have h2 : (q2.2 - q2.1) * (q2.2 + q2.1) = 1 := by linear_combination hq2
      have hne0 : q1.2 - q1.1 ≠ 0 := fun h0 => zero_ne_one (by rw [h0, zero_mul] at h1; exact h1)
      have hsum_eq : q1.2 + q1.1 = q2.2 + q2.1 := by
        apply mul_left_cancel₀ hne0
        rw [h1, heq, h2]
      have h2re : (2 : ZMod p) * q1.2 = (2 : ZMod p) * q2.2 := by linear_combination heq + hsum_eq
      have h2im : (2 : ZMod p) * q1.1 = (2 : ZMod p) * q2.1 := by linear_combination hsum_eq - heq
      exact Prod.ext (mul_left_cancel₀ h2ne h2im) (mul_left_cancel₀ h2ne h2re)
    · intro u hu
      simp only [T, Finset.mem_filter, Finset.mem_univ, true_and] at hu
      refine ⟨((u⁻¹ - u) * (2 : ZMod p)⁻¹, (u⁻¹ + u) * (2 : ZMod p)⁻¹), ?_, ?_⟩
      · simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
        have hu1 : u * u⁻¹ = 1 := mul_inv_cancel₀ hu
        have h21 : (2 : ZMod p) * (2 : ZMod p)⁻¹ = 1 := mul_inv_cancel₀ h2ne
        have hsq : ((u⁻¹ + u) * (2 : ZMod p)⁻¹) ^ 2 - ((u⁻¹ - u) * (2 : ZMod p)⁻¹) ^ 2 =
            (u * u⁻¹) * ((2 : ZMod p) * (2 : ZMod p)⁻¹) ^ 2 := by ring
        rw [hu1, h21] at hsq
        linear_combination hsq
      · have h21 : (2 : ZMod p) * (2 : ZMod p)⁻¹ = 1 := mul_inv_cancel₀ h2ne
        have hcalc : (u⁻¹ + u) * (2 : ZMod p)⁻¹ - (u⁻¹ - u) * (2 : ZMod p)⁻¹ =
            u * ((2 : ZMod p) * (2 : ZMod p)⁻¹) := by ring
        rw [hcalc, h21, mul_one]
  have hZ : (∑ t : ZMod p, (1 + legendreSym p ((1 + t ^ 2).val : ℤ))) = (p : ℤ) - 1 := by
    simp_rw [← hcard]
    have hle : 1 ≤ p := hp.out.pos
    have hnat : ((∑ t : ZMod p, (Finset.univ.filter fun w : ZMod p => w ^ 2 = 1 + t ^ 2).card : ℕ) : ℤ) =
        ((p - 1 : ℕ) : ℤ) := by exact_mod_cast hcount
    rw [Nat.cast_sub hle, Nat.cast_one] at hnat
    simpa using hnat
  have hC : (∑ t : ZMod p, ((1 + legendreSym p ((1 + t ^ 2).val : ℤ) : ℤ) : ℂ)) = (p : ℂ) - 1 := by
    exact_mod_cast hZ
  have h1 : (∑ t : ZMod p, ((1 + legendreSym p ((1 + t ^ 2).val : ℤ) : ℤ) : ℂ)) =
      (p : ℂ) + ∑ t : ZMod p, ((legendreSym p ((1 + t ^ 2).val : ℤ) : ℤ) : ℂ) := by
    simp [Finset.sum_add_distrib]
  linear_combination hC - h1

private noncomputable def gauss2D (m : ℕ) [NeZero m] (g1 g2 : ℤ) : ℂ :=
  ∑ x : ZMod m, ∑ y : ZMod m,
    ((jacobiSym ((x.val : ℤ) ^ 2 + (y.val : ℤ) ^ 2) m : ℤ) : ℂ) *
      e2pi ((((g1 * (x.val : ℤ) + g2 * (y.val : ℤ) : ℤ) : ℝ)) / (m : ℝ))

private lemma legendreSym_eq_of_zmod_eq {p : ℕ} [Fact p.Prime] {a b : ℤ}
    (h : (a : ZMod p) = (b : ZMod p)) :
    legendreSym p a = legendreSym p b := by
  rw [legendreSym.mod p a, legendreSym.mod p b]
  have hmod : a ≡ b [ZMOD (p : ℤ)] := (ZMod.intCast_eq_intCast_iff a b p).mp h
  rw [hmod]

private lemma gauss2D_prime_three_mod_four {p : ℕ} [hp : Fact p.Prime] (hp4 : p % 4 = 3)
    (g1 g2 : ℤ) :
    gauss2D p g1 g2 = (p : ℂ) * ((jacobiSym (g1 ^ 2 + g2 ^ 2) p : ℤ) : ℂ) := by
  let a1 : ZMod p := (g1 : ZMod p)
  let a2 : ZMod p := (g2 : ZMod p)
  have hterm : ∀ x y : ZMod p,
      ((jacobiSym ((x.val : ℤ) ^ 2 + (y.val : ℤ) ^ 2) p : ℤ) : ℂ) *
        e2pi ((((g1 * (x.val : ℤ) + g2 * (y.val : ℤ) : ℤ) : ℝ)) / (p : ℝ)) =
      ((legendreSym p ((x ^ 2 + y ^ 2).val : ℤ) : ℤ) : ℂ) *
        e2pi ((((a1 * x + a2 * y).val : ℤ) : ℝ) / (p : ℝ)) := fun x y => by
    rw [← jacobiSym.legendreSym.to_jacobiSym p]
    congr 1
    · congr 1
      apply legendreSym_eq_of_zmod_eq
      simp
    · refine e2pi_mod_eq (NeZero.ne p) ?_
      rw [← ZMod.intCast_eq_intCast_iff]
      simp [a1, a2]
  dsimp only [gauss2D]
  simp_rw [hterm]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ZMod p))]
  have hx0 : (∑ y : ZMod p,
      ((legendreSym p (((0 : ZMod p) ^ 2 + y ^ 2).val : ℤ) : ℤ) : ℂ) *
        e2pi ((((a1 * 0 + a2 * y).val : ℤ) : ℝ) / (p : ℝ))) =
      if a2 = 0 then (p : ℂ) - 1 else -1 := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ZMod p))]
    have hy0 : ((legendreSym p (((0 : ZMod p) ^ 2 + (0 : ZMod p) ^ 2).val : ℤ) : ℤ) : ℂ) *
        e2pi ((((a1 * 0 + a2 * 0).val : ℤ) : ℝ) / (p : ℝ)) = 0 := by
      simp
    rw [hy0, zero_add]
    have hcongr : ∀ y ∈ Finset.univ.erase (0 : ZMod p),
        ((legendreSym p (((0 : ZMod p) ^ 2 + y ^ 2).val : ℤ) : ℤ) : ℂ) *
          e2pi ((((a1 * 0 + a2 * y).val : ℤ) : ℝ) / (p : ℝ)) =
        e2pi (((a2.val * y.val : ℤ) : ℝ) / (p : ℝ)) := fun y hy => by
      have hyne : y ≠ 0 := Finset.ne_of_mem_erase hy
      have hleg : legendreSym p (((0 : ZMod p) ^ 2 + y ^ 2).val : ℤ) = 1 := by
        rw [legendreSym.eq_one_iff]
        · simpa using IsSquare.sq y
        · simpa [sq_eq_zero_iff] using hyne
      rw [hleg]; push_cast; rw [one_mul, mul_zero, zero_add]
      rw [← Int.cast_natCast (a2 * y).val, ← Int.cast_natCast a2.val, ← Int.cast_natCast y.val,
        ← Int.cast_mul]
      refine e2pi_mod_eq (NeZero.ne p) ?_
      rw [← ZMod.intCast_eq_intCast_iff]; simp
    rw [Finset.sum_congr rfl hcongr]
    exact zmod_char_sum_units a2
  have hxn0 : (∑ x ∈ Finset.univ.erase (0 : ZMod p), ∑ y : ZMod p,
      ((legendreSym p ((x ^ 2 + y ^ 2).val : ℤ) : ℤ) : ℂ) *
        e2pi ((((a1 * x + a2 * y).val : ℤ) : ℝ) / (p : ℝ))) =
      ∑ t : ZMod p, ((legendreSym p ((1 + t ^ 2).val : ℤ) : ℤ) : ℂ) *
        (if a1 + a2 * t = 0 then (p : ℂ) - 1 else -1) := by
    have hinner : ∀ x ∈ Finset.univ.erase (0 : ZMod p),
        (∑ y : ZMod p, ((legendreSym p ((x ^ 2 + y ^ 2).val : ℤ) : ℤ) : ℂ) *
          e2pi ((((a1 * x + a2 * y).val : ℤ) : ℝ) / (p : ℝ))) =
        ∑ t : ZMod p, ((legendreSym p ((1 + t ^ 2).val : ℤ) : ℤ) : ℂ) *
          e2pi ((((a1 + a2 * t).val * x.val : ℤ) : ℝ) / (p : ℝ)) := fun x hx => by
      have hxne : x ≠ 0 := Finset.ne_of_mem_erase hx
      let e : ZMod p ≃ ZMod p := Equiv.mulRight₀ x hxne
      rw [← Equiv.sum_comp e]
      refine Finset.sum_congr rfl fun t _ => ?_
      have he : e t = t * x := rfl
      rw [he]
      congr 1
      · congr 1
        have hmul : (x ^ 2 + (t * x) ^ 2 : ZMod p) = x ^ 2 * (1 + t ^ 2) := by ring
        have h1 : legendreSym p ((x ^ 2 + (t * x) ^ 2).val : ℤ) =
            legendreSym p ((x.val : ℤ) ^ 2 * ((1 + t ^ 2).val : ℤ)) := by
          apply legendreSym_eq_of_zmod_eq; rw [hmul]; simp
        rw [h1, legendreSym.mul]
        have hxsq : legendreSym p ((x.val : ℤ) ^ 2) = 1 := by
          rw [legendreSym.eq_one_iff]
          · simpa using IsSquare.sq x
          · simpa [sq_eq_zero_iff] using hxne
        rw [hxsq, one_mul]
      · refine e2pi_mod_eq (NeZero.ne p) ?_
        rw [← ZMod.intCast_eq_intCast_iff]; simp; ring
    rw [Finset.sum_congr rfl hinner, Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [← Finset.mul_sum, zmod_char_sum_units (a1 + a2 * t)]
  rw [hx0, hxn0]
  have hsum1t := sum_legendreSym_one_add_sq hp4
  have hjac : ((jacobiSym (g1 ^ 2 + g2 ^ 2) p : ℤ) : ℂ) =
      ((legendreSym p ((a1 ^ 2 + a2 ^ 2).val : ℤ) : ℤ) : ℂ) := by
    rw [← jacobiSym.legendreSym.to_jacobiSym p]
    congr 1
    apply legendreSym_eq_of_zmod_eq
    simp [a1, a2]
  rw [hjac]
  by_cases ha2 : a2 = 0
  · rw [ha2]
    simp only [zero_mul, add_zero]
    by_cases ha1 : a1 = 0
    · rw [ha1]
      simp only [if_true, ← Finset.sum_mul, hsum1t]
      have h0 : legendreSym p (((0 : ZMod p) ^ 2 + (0 : ZMod p) ^ 2).val : ℤ) = 0 := by
        simp
      rw [h0]; push_cast; ring
    · simp only [if_true, if_neg ha1, ← Finset.sum_mul, hsum1t]
      have h1 : legendreSym p ((a1 ^ 2 + (0 : ZMod p) ^ 2).val : ℤ) = 1 := by
        rw [legendreSym.eq_one_iff]
        · simpa using IsSquare.sq a1
        · simpa [sq_eq_zero_iff] using ha1
      rw [h1]; push_cast; ring
  · rw [if_neg ha2]
    let t0 : ZMod p := -(a1 * a2⁻¹)
    have hsplit_t : ∀ t : ZMod p,
        ((legendreSym p ((1 + t ^ 2).val : ℤ) : ℤ) : ℂ) *
          (if a1 + a2 * t = 0 then (p : ℂ) - 1 else -1) =
        -((legendreSym p ((1 + t ^ 2).val : ℤ) : ℤ) : ℂ) +
          (if t = t0 then (p : ℂ) * ((legendreSym p ((1 + t0 ^ 2).val : ℤ) : ℤ) : ℂ) else 0) := fun t => by
      have hiff : a1 + a2 * t = 0 ↔ t = t0 := by
        constructor
        · intro h
          have : a2 * t = -a1 := by linear_combination h
          dsimp only [t0]
          calc t = a2⁻¹ * (a2 * t) := by rw [← mul_assoc, inv_mul_cancel₀ ha2, one_mul]
            _ = a2⁻¹ * (-a1) := by rw [this]
            _ = -(a1 * a2⁻¹) := by ring
        · intro h
          rw [h]; dsimp only [t0]
          have : a2 * (-(a1 * a2⁻¹)) = -(a1 * (a2 * a2⁻¹)) := by ring
          rw [this, mul_inv_cancel₀ ha2, mul_one, add_neg_cancel]
      by_cases ht : t = t0
      · rw [if_pos (hiff.mpr ht), if_pos ht, ht]; ring
      · rw [if_neg (mt hiff.mp ht), if_neg ht]; ring
    simp_rw [hsplit_t]
    rw [Finset.sum_add_distrib, Finset.sum_neg_distrib, hsum1t, Finset.sum_ite_eq' Finset.univ t0]
    simp only [Finset.mem_univ, if_true]
    have hleg_eq : legendreSym p ((1 + t0 ^ 2).val : ℤ) = legendreSym p ((a1 ^ 2 + a2 ^ 2).val : ℤ) := by
      have hmul : (a1 ^ 2 + a2 ^ 2 : ZMod p) = a2 ^ 2 * (1 + t0 ^ 2) := by
        dsimp only [t0]
        have hinv : a2 * a2⁻¹ = 1 := mul_inv_cancel₀ ha2
        calc a1 ^ 2 + a2 ^ 2 = a1 ^ 2 * (a2 * a2⁻¹) ^ 2 + a2 ^ 2 := by rw [hinv, one_pow, mul_one]
          _ = a2 ^ 2 * (1 + (-(a1 * a2⁻¹)) ^ 2) := by ring
      have h1 : legendreSym p ((a1 ^ 2 + a2 ^ 2).val : ℤ) =
          legendreSym p ((a2.val : ℤ) ^ 2 * ((1 + t0 ^ 2).val : ℤ)) := by
        apply legendreSym_eq_of_zmod_eq; rw [hmul]; simp
      rw [h1, legendreSym.mul]
      have ha2sq : legendreSym p ((a2.val : ℤ) ^ 2) = 1 := by
        rw [legendreSym.eq_one_iff]
        · simpa using IsSquare.sq a2
        · simpa [sq_eq_zero_iff] using ha2
      rw [ha2sq, one_mul]
    rw [hleg_eq]; ring

private lemma gauss1D_sq_one_mod_four {p : ℕ} [hp : Fact p.Prime] (hp4 : p % 4 = 1) :
    (∑ u : ZMod p, ((legendreSym p (u.val : ℤ) : ℤ) : ℂ) *
      e2pi (((u.val : ℤ) : ℝ) / (p : ℝ))) ^ 2 = (p : ℂ) := by
  have hp2 : p ≠ 2 := by omega
  let G : ZMod p → ℂ := fun c =>
    ∑ u : ZMod p, ((legendreSym p (u.val : ℤ) : ℤ) : ℂ) *
      e2pi (((c.val * u.val : ℤ) : ℝ) / (p : ℝ))
  have hG1 : G 1 = ∑ u : ZMod p, ((legendreSym p (u.val : ℤ) : ℤ) : ℂ) *
      e2pi (((u.val : ℤ) : ℝ) / (p : ℝ)) := by
    dsimp only [G]
    refine Finset.sum_congr rfl fun u _ => ?_
    have h1 : (1 : ZMod p).val = 1 := ZMod.val_one p
    rw [h1]; simp
  have hG_neg1 : G (-1) = G 1 := by
    let e : ZMod p ≃ ZMod p := Equiv.neg (ZMod p)
    dsimp only [G]
    rw [← Equiv.sum_comp e]
    refine Finset.sum_congr rfl fun u _ => ?_
    have he : e u = -u := rfl
    rw [he]
    have hneg_sq : IsSquare (-1 : ZMod p) := (ZMod.exists_sq_eq_neg_one_iff (p := p)).mpr (by omega)
    have hleg_neg1 : legendreSym p ((-1 : ZMod p).val : ℤ) = 1 := by
      rw [legendreSym.eq_one_iff]
      · simpa using hneg_sq
      · intro h
        simp at h
    have hleg : legendreSym p ((-u).val : ℤ) = legendreSym p (u.val : ℤ) := by
      have h1 : legendreSym p ((-u).val : ℤ) = legendreSym p (((-1 : ZMod p).val : ℤ) * (u.val : ℤ)) := by
        apply legendreSym_eq_of_zmod_eq; simp
      rw [h1, legendreSym.mul, hleg_neg1, one_mul]
    rw [hleg]
    congr 1
    refine e2pi_mod_eq (NeZero.ne p) ?_
    rw [← ZMod.intCast_eq_intCast_iff]; simp
  have hprod : G 1 * G (-1) = (p : ℂ) := by
    dsimp only [G]
    rw [Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ZMod p))]
    have hu0 : (∑ v : ZMod p,
        ((legendreSym p ((0 : ZMod p).val : ℤ) : ℤ) : ℂ) *
          e2pi ((((1 : ZMod p).val * (0 : ZMod p).val : ℤ) : ℝ) / (p : ℝ)) *
        (((legendreSym p (v.val : ℤ) : ℤ) : ℂ) *
          e2pi ((((-1 : ZMod p).val * v.val : ℤ) : ℝ) / (p : ℝ)))) = 0 := by
      simp
    rw [hu0, zero_add]
    have hinner : ∀ u ∈ Finset.univ.erase (0 : ZMod p),
        (∑ v : ZMod p,
          ((legendreSym p (u.val : ℤ) : ℤ) : ℂ) *
            e2pi ((((1 : ZMod p).val * u.val : ℤ) : ℝ) / (p : ℝ)) *
          (((legendreSym p (v.val : ℤ) : ℤ) : ℂ) *
            e2pi ((((-1 : ZMod p).val * v.val : ℤ) : ℝ) / (p : ℝ)))) =
        ∑ t : ZMod p, ((legendreSym p (t.val : ℤ) : ℤ) : ℂ) *
          e2pi ((((1 - t).val * u.val : ℤ) : ℝ) / (p : ℝ)) := fun u hu => by
      have hune : u ≠ 0 := Finset.ne_of_mem_erase hu
      let e : ZMod p ≃ ZMod p := Equiv.mulRight₀ u hune
      rw [← Equiv.sum_comp e]
      refine Finset.sum_congr rfl fun t _ => ?_
      have he : e t = t * u := rfl
      rw [he]
      have hleg : ((legendreSym p (u.val : ℤ) : ℤ) : ℂ) * ((legendreSym p ((t * u).val : ℤ) : ℤ) : ℂ) =
          ((legendreSym p (t.val : ℤ) : ℤ) : ℂ) := by
        have h1 : legendreSym p (u.val : ℤ) * legendreSym p ((t * u).val : ℤ) =
            legendreSym p ((u.val : ℤ) ^ 2 * (t.val : ℤ)) := by
          rw [← legendreSym.mul]
          apply legendreSym_eq_of_zmod_eq; simp; ring
        have h2 : legendreSym p ((u.val : ℤ) ^ 2 * (t.val : ℤ)) = legendreSym p (t.val : ℤ) := by
          rw [legendreSym.mul]
          have husq : legendreSym p ((u.val : ℤ) ^ 2) = 1 := by
            rw [legendreSym.eq_one_iff]
            · simpa using IsSquare.sq u
            · simpa [sq_eq_zero_iff] using hune
          rw [husq, one_mul]
        exact_mod_cast h1.trans h2
      have hph : e2pi ((((1 : ZMod p).val * u.val : ℤ) : ℝ) / (p : ℝ)) *
          e2pi ((((-1 : ZMod p).val * (t * u).val : ℤ) : ℝ) / (p : ℝ)) =
          e2pi ((((1 - t).val * u.val : ℤ) : ℝ) / (p : ℝ)) := by
        rw [← e2pi_add, ← add_div, ← Int.cast_add]
        refine e2pi_mod_eq (NeZero.ne p) ?_
        rw [← ZMod.intCast_eq_intCast_iff]; simp; ring
      calc ((legendreSym p (u.val : ℤ) : ℤ) : ℂ) *
            e2pi ((((1 : ZMod p).val * u.val : ℤ) : ℝ) / (p : ℝ)) *
          (((legendreSym p ((t * u).val : ℤ) : ℤ) : ℂ) *
            e2pi ((((-1 : ZMod p).val * (t * u).val : ℤ) : ℝ) / (p : ℝ)))
          = (((legendreSym p (u.val : ℤ) : ℤ) : ℂ) * ((legendreSym p ((t * u).val : ℤ) : ℤ) : ℂ)) *
            (e2pi ((((1 : ZMod p).val * u.val : ℤ) : ℝ) / (p : ℝ)) *
              e2pi ((((-1 : ZMod p).val * (t * u).val : ℤ) : ℝ) / (p : ℝ))) := by ring
        _ = _ := by rw [hleg, hph]
    rw [Finset.sum_congr rfl hinner, Finset.sum_comm]
    have hsum_t : (∑ t : ZMod p, ∑ u ∈ Finset.univ.erase (0 : ZMod p),
        ((legendreSym p (t.val : ℤ) : ℤ) : ℂ) * e2pi ((((1 - t).val * u.val : ℤ) : ℝ) / (p : ℝ))) =
        ∑ t : ZMod p, ((legendreSym p (t.val : ℤ) : ℤ) : ℂ) *
          (if t = 1 then (p : ℂ) - 1 else -1) := by
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [← Finset.mul_sum, zmod_char_sum_units (1 - t)]
      have hiff : (1 - t = 0) ↔ t = 1 := sub_eq_zero.trans eq_comm
      simp [hiff]
    rw [hsum_t]
    have hsplit : ∀ t : ZMod p,
        ((legendreSym p (t.val : ℤ) : ℤ) : ℂ) * (if t = 1 then (p : ℂ) - 1 else -1) =
        -((legendreSym p (t.val : ℤ) : ℤ) : ℂ) +
          (if t = 1 then (p : ℂ) * ((legendreSym p ((1 : ZMod p).val : ℤ) : ℤ) : ℂ) else 0) := fun t => by
      split_ifs with ht
      · subst ht; ring
      · ring
    simp_rw [hsplit]
    rw [Finset.sum_add_distrib, Finset.sum_neg_distrib, sum_legendreSym_eq_zero hp2,
      Finset.sum_ite_eq' Finset.univ (1 : ZMod p)]
    simp only [Finset.mem_univ, if_true]
    have hleg1 : legendreSym p ((1 : ZMod p).val : ℤ) = 1 := by
      rw [ZMod.val_one p]; simp
    rw [hleg1]; push_cast; ring
  calc (∑ u : ZMod p, ((legendreSym p (u.val : ℤ) : ℤ) : ℂ) *
          e2pi (((u.val : ℤ) : ℝ) / (p : ℝ))) ^ 2
      = G 1 * G 1 := by rw [← hG1, sq]
    _ = G 1 * G (-1) := by rw [hG_neg1]
    _ = (p : ℂ) := hprod

private lemma gauss2D_prime_one_mod_four {p : ℕ} [hp : Fact p.Prime] (hp4 : p % 4 = 1)
    (g1 g2 : ℤ) :
    gauss2D p g1 g2 = (p : ℂ) * ((jacobiSym (g1 ^ 2 + g2 ^ 2) p : ℤ) : ℂ) := by
  have hp2 : p ≠ 2 := by omega
  have h2ne : (2 : ZMod p) ≠ 0 := by
    intro h
    have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h)
    have hle : p ≤ 2 := Nat.le_of_dvd (by decide) hdvd
    have hge : 2 ≤ p := hp.out.two_le
    omega
  obtain ⟨j, hj⟩ := (ZMod.exists_sq_eq_neg_one_iff (p := p)).mpr (by omega)
  have hj2 : j ^ 2 = -1 := by rw [sq]; exact hj.symm
  have hjne : j ≠ 0 := fun h => by
    rw [h, zero_pow two_ne_zero] at hj2
    exact one_ne_zero (neg_eq_zero.mp hj2.symm)
  let a1 : ZMod p := (g1 : ZMod p)
  let a2 : ZMod p := (g2 : ZMod p)
  let A : ZMod p := (a1 - j * a2) * (2 : ZMod p)⁻¹
  let B : ZMod p := (a1 + j * a2) * (2 : ZMod p)⁻¹
  let G : ZMod p → ℂ := fun c =>
    ∑ u : ZMod p, ((legendreSym p (u.val : ℤ) : ℤ) : ℂ) *
      e2pi (((c.val * u.val : ℤ) : ℝ) / (p : ℝ))
  have hG_scale : ∀ c : ZMod p, G c = ((legendreSym p (c.val : ℤ) : ℤ) : ℂ) * G 1 := fun c => by
    by_cases hc : c = 0
    · subst hc
      have hleg0 : legendreSym p ((0 : ZMod p).val : ℤ) = 0 := by simp
      rw [hleg0]; push_cast; rw [zero_mul]
      dsimp only [G]
      have hzero : ∀ u : ZMod p, e2pi ((((0 : ZMod p).val * u.val : ℤ) : ℝ) / (p : ℝ)) = 1 := fun u => by
        simp [e2pi_zero]
      simp_rw [hzero, mul_one]
      exact sum_legendreSym_eq_zero hp2
    · let e : ZMod p ≃ ZMod p := Equiv.mulLeft₀ c⁻¹ (inv_ne_zero hc)
      dsimp only [G]
      rw [← Equiv.sum_comp e, Finset.mul_sum]
      refine Finset.sum_congr rfl fun u _ => ?_
      have he : e u = c⁻¹ * u := rfl
      rw [he]
      have hleg : legendreSym p ((c⁻¹ * u).val : ℤ) =
          legendreSym p (c.val : ℤ) * legendreSym p (u.val : ℤ) := by
        have h1 : legendreSym p (c.val : ℤ) * legendreSym p ((c⁻¹ * u).val : ℤ) =
            legendreSym p (u.val : ℤ) := by
          rw [← legendreSym.mul]
          apply legendreSym_eq_of_zmod_eq
          simp [← mul_assoc, mul_inv_cancel₀ hc]
        have hcsq : legendreSym p (c.val : ℤ) * legendreSym p (c.val : ℤ) = 1 := by
          rw [← legendreSym.mul, ← sq, legendreSym.eq_one_iff]
          · simpa using IsSquare.sq c
          · simpa [sq_eq_zero_iff] using hc
        calc legendreSym p ((c⁻¹ * u).val : ℤ)
            = (legendreSym p (c.val : ℤ) * legendreSym p (c.val : ℤ)) *
                legendreSym p ((c⁻¹ * u).val : ℤ) := by rw [hcsq, one_mul]
          _ = legendreSym p (c.val : ℤ) *
                (legendreSym p (c.val : ℤ) * legendreSym p ((c⁻¹ * u).val : ℤ)) := by ring
          _ = legendreSym p (c.val : ℤ) * legendreSym p (u.val : ℤ) := by rw [h1]
      have hph : e2pi (((c.val * (c⁻¹ * u).val : ℤ) : ℝ) / (p : ℝ)) =
          e2pi ((((1 : ZMod p).val * u.val : ℤ) : ℝ) / (p : ℝ)) := by
        refine e2pi_mod_eq (NeZero.ne p) ?_
        rw [← ZMod.intCast_eq_intCast_iff]; simp [← mul_assoc, mul_inv_cancel₀ hc]
      rw [hleg, hph]; push_cast; ring
  have h21 : (2 : ZMod p) * (2 : ZMod p)⁻¹ = 1 := mul_inv_cancel₀ h2ne
  let Φ : ZMod p × ZMod p ≃ ZMod p × ZMod p :=
    { toFun := fun uv => ((uv.1 + uv.2) * (2 : ZMod p)⁻¹, (uv.2 - uv.1) * j * (2 : ZMod p)⁻¹)
      invFun := fun xy => (xy.1 + j * xy.2, xy.1 - j * xy.2)
      left_inv := fun uv => by
        ext <;> dsimp
        · have h : (uv.1 + uv.2) * (2 : ZMod p)⁻¹ + j * ((uv.2 - uv.1) * j * (2 : ZMod p)⁻¹) =
              uv.1 * (2 : ZMod p)⁻¹ * (1 - j ^ 2) + uv.2 * (2 : ZMod p)⁻¹ * (1 + j ^ 2) := by ring
          rw [h, hj2]; ring_nf; rw [mul_assoc, mul_comm (2 : ZMod p)⁻¹, h21, mul_one]
        · calc (uv.1 + uv.2) * (2 : ZMod p)⁻¹ - j * ((uv.2 - uv.1) * j * (2 : ZMod p)⁻¹)
              = uv.1 * (2 : ZMod p)⁻¹ * (1 + j ^ 2) + uv.2 * (2 : ZMod p)⁻¹ * (1 - j ^ 2) := by ring
            _ = uv.2 * ((2 : ZMod p) * (2 : ZMod p)⁻¹) := by rw [hj2]; ring
            _ = uv.2 := by rw [h21, mul_one]
      right_inv := fun xy => by
        ext <;> dsimp
        · have h : (xy.1 + j * xy.2 + (xy.1 - j * xy.2)) * (2 : ZMod p)⁻¹ =
              xy.1 * ((2 : ZMod p) * (2 : ZMod p)⁻¹) := by ring
          rw [h, h21, mul_one]
        · have h : (xy.1 - j * xy.2 - (xy.1 + j * xy.2)) * j * (2 : ZMod p)⁻¹ =
              -(xy.2 * j ^ 2 * ((2 : ZMod p) * (2 : ZMod p)⁻¹)) := by ring
          rw [h, hj2, h21]; ring }
  have hrew : gauss2D p g1 g2 = G A * G B := by
    dsimp only [gauss2D, G]
    rw [← Fintype.sum_prod_type', ← Equiv.sum_comp Φ, Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    rw [← Fintype.sum_prod_type']
    refine Finset.sum_congr rfl fun uv _ => ?_
    let x := (Φ uv).1
    let y := (Φ uv).2
    have hx_def : x = (uv.1 + uv.2) * (2 : ZMod p)⁻¹ := rfl
    have hy_def : y = (uv.2 - uv.1) * j * (2 : ZMod p)⁻¹ := rfl
    have hxy_sq : x ^ 2 + y ^ 2 = uv.1 * uv.2 := by
      rw [hx_def, hy_def]
      have h : ((uv.1 + uv.2) * (2 : ZMod p)⁻¹) ^ 2 + ((uv.2 - uv.1) * j * (2 : ZMod p)⁻¹) ^ 2 =
          ((uv.1 + uv.2) ^ 2 + j ^ 2 * (uv.2 - uv.1) ^ 2) * ((2 : ZMod p)⁻¹) ^ 2 := by ring
      rw [h, hj2]
      have h4 : ((uv.1 + uv.2) ^ 2 + (-1 : ZMod p) * (uv.2 - uv.1) ^ 2) * ((2 : ZMod p)⁻¹) ^ 2 =
          uv.1 * uv.2 * ((2 : ZMod p) * (2 : ZMod p)⁻¹) ^ 2 := by ring
      rw [h4, h21, one_pow, mul_one]
    have hxy_lin : a1 * x + a2 * y = A * uv.1 + B * uv.2 := by
      rw [hx_def, hy_def]; dsimp only [A, B]; ring
    have hleg : jacobiSym ((x.val : ℤ) ^ 2 + (y.val : ℤ) ^ 2) p =
        legendreSym p (uv.1.val : ℤ) * legendreSym p (uv.2.val : ℤ) := by
      rw [← jacobiSym.legendreSym.to_jacobiSym p, ← legendreSym.mul]
      apply legendreSym_eq_of_zmod_eq
      simpa using hxy_sq
    have hph : e2pi ((((g1 * (x.val : ℤ) + g2 * (y.val : ℤ) : ℤ) : ℝ)) / (p : ℝ)) =
        e2pi (((A.val * uv.1.val : ℤ) : ℝ) / (p : ℝ)) *
          e2pi (((B.val * uv.2.val : ℤ) : ℝ) / (p : ℝ)) := by
      rw [← e2pi_add, ← add_div, ← Int.cast_add]
      refine e2pi_mod_eq (NeZero.ne p) ?_
      rw [← ZMod.intCast_eq_intCast_iff]
      simpa [a1, a2] using hxy_lin
    change ((jacobiSym ((x.val : ℤ) ^ 2 + (y.val : ℤ) ^ 2) p : ℤ) : ℂ) *
        e2pi ((((g1 * (x.val : ℤ) + g2 * (y.val : ℤ) : ℤ) : ℝ)) / (p : ℝ)) = _
    rw [hleg, hph]; push_cast; ring
  rw [hrew, hG_scale A, hG_scale B]
  have hG1sq : G 1 ^ 2 = (p : ℂ) := by
    have hG1 : G 1 = ∑ u : ZMod p, ((legendreSym p (u.val : ℤ) : ℤ) : ℂ) *
        e2pi (((u.val : ℤ) : ℝ) / (p : ℝ)) := by
      dsimp only [G]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [ZMod.val_one p]; simp
    rw [hG1]
    exact gauss1D_sq_one_mod_four hp4
  have hAB : legendreSym p (A.val : ℤ) * legendreSym p (B.val : ℤ) =
      jacobiSym (g1 ^ 2 + g2 ^ 2) p := by
    rw [← jacobiSym.legendreSym.to_jacobiSym p, ← legendreSym.mul]
    have h4AB : (4 : ZMod p) * (A * B) = a1 ^ 2 + a2 ^ 2 := by
      dsimp only [A, B]
      have h : (4 : ZMod p) * ((a1 - j * a2) * (2 : ZMod p)⁻¹ * ((a1 + j * a2) * (2 : ZMod p)⁻¹)) =
          (a1 ^ 2 - j ^ 2 * a2 ^ 2) * ((2 : ZMod p) * (2 : ZMod p)⁻¹) ^ 2 := by ring
      rw [h, hj2, h21]; ring
    have hleg4 : legendreSym p 4 = 1 := by
      rw [legendreSym.eq_one_iff]
      · exact ⟨(2 : ZMod p), by norm_num⟩
      · simpa [show (4 : ZMod p) = (2 : ZMod p) ^ 2 by norm_num, sq_eq_zero_iff] using h2ne
    calc legendreSym p ((A.val : ℤ) * (B.val : ℤ))
        = legendreSym p 4 * legendreSym p ((A.val : ℤ) * (B.val : ℤ)) := by rw [hleg4, one_mul]
      _ = legendreSym p (4 * ((A.val : ℤ) * (B.val : ℤ))) := (legendreSym.mul p _ _).symm
      _ = legendreSym p (g1 ^ 2 + g2 ^ 2) := by
          apply legendreSym_eq_of_zmod_eq
          simpa [a1, a2] using h4AB
  calc ((legendreSym p (A.val : ℤ) : ℤ) : ℂ) * G 1 *
        (((legendreSym p (B.val : ℤ) : ℤ) : ℂ) * G 1)
      = G 1 ^ 2 * (((legendreSym p (A.val : ℤ) * legendreSym p (B.val : ℤ) : ℤ) : ℂ)) := by
        push_cast; ring
    _ = (p : ℂ) * ((jacobiSym (g1 ^ 2 + g2 ^ 2) p : ℤ) : ℂ) := by rw [hG1sq, hAB]

private lemma gauss2D_prime {p : ℕ} [hp : Fact p.Prime] (hp2 : p ≠ 2) (g1 g2 : ℤ) :
    gauss2D p g1 g2 = (p : ℂ) * ((jacobiSym (g1 ^ 2 + g2 ^ 2) p : ℤ) : ℂ) := by
  have hodd : p % 2 = 1 := hp.out.odd_of_ne_two hp2 |> Nat.odd_iff.mp
  have hmod4 : p % 4 = 1 ∨ p % 4 = 3 := by omega
  rcases hmod4 with h1 | h3
  · exact gauss2D_prime_one_mod_four h1 g1 g2
  · exact gauss2D_prime_three_mod_four h3 g1 g2

private lemma bezout_zmod_equiv {m1 m2 : ℕ} [NeZero m1] [NeZero m2] (hcop : m1.Coprime m2) :
    ∃ Φ : ZMod m1 × ZMod m2 ≃ ZMod (m1 * m2),
      ∀ p : ZMod m1 × ZMod m2,
        Φ p = (m2 : ZMod (m1 * m2)) * (p.1.val : ZMod (m1 * m2)) +
          (m1 : ZMod (m1 * m2)) * (p.2.val : ZMod (m1 * m2)) := by
  let f : ZMod m1 × ZMod m2 → ZMod (m1 * m2) := fun p =>
    (m2 : ZMod (m1 * m2)) * (p.1.val : ZMod (m1 * m2)) +
      (m1 : ZMod (m1 * m2)) * (p.2.val : ZMod (m1 * m2))
  have hinj : Function.Injective f := fun p q hpq => by
    have hZ : ((m2 : ℤ) * (p.1.val : ℤ) + (m1 : ℤ) * (p.2.val : ℤ)) ≡
        ((m2 : ℤ) * (q.1.val : ℤ) + (m1 : ℤ) * (q.2.val : ℤ)) [ZMOD ((m1 * m2 : ℕ) : ℤ)] := by
      rw [← ZMod.intCast_eq_intCast_iff]
      simpa [f] using hpq
    rw [Int.modEq_iff_dvd] at hZ
    obtain ⟨k, hk⟩ := hZ
    have hdvd1 : (m1 : ℤ) ∣ (m2 : ℤ) * ((q.1.val : ℤ) - (p.1.val : ℤ)) := by
      refine ⟨(m2 : ℤ) * k - ((q.2.val : ℤ) - (p.2.val : ℤ)), ?_⟩
      push_cast at hk; linarith
    have hdvd1' : (m1 : ℤ) ∣ (q.1.val : ℤ) - (p.1.val : ℤ) :=
      (Int.isCoprime_iff_nat_coprime.mpr (by simpa using hcop)).dvd_of_dvd_mul_left hdvd1
    have hdvd2 : (m2 : ℤ) ∣ (m1 : ℤ) * ((q.2.val : ℤ) - (p.2.val : ℤ)) := by
      refine ⟨(m1 : ℤ) * k - ((q.1.val : ℤ) - (p.1.val : ℤ)), ?_⟩
      push_cast at hk; linarith
    have hdvd2' : (m2 : ℤ) ∣ (q.2.val : ℤ) - (p.2.val : ℤ) :=
      (Int.isCoprime_iff_nat_coprime.mpr (by simpa using hcop.symm)).dvd_of_dvd_mul_left hdvd2
    have h1 : p.1 = q.1 := by
      have : (p.1.val : ZMod m1) = (q.1.val : ZMod m1) := by
        rw [← Int.cast_natCast (p.1.val), ← Int.cast_natCast (q.1.val),
          ZMod.intCast_eq_intCast_iff, Int.modEq_iff_dvd]
        exact hdvd1'
      simpa using this
    have h2 : p.2 = q.2 := by
      have : (p.2.val : ZMod m2) = (q.2.val : ZMod m2) := by
        rw [← Int.cast_natCast (p.2.val), ← Int.cast_natCast (q.2.val),
          ZMod.intCast_eq_intCast_iff, Int.modEq_iff_dvd]
        exact hdvd2'
      simpa using this
    exact Prod.ext h1 h2
  have hbij : Function.Bijective f := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨hinj, ?_⟩
    simp [ZMod.card]
  exact ⟨Equiv.ofBijective f hbij, fun _ => rfl⟩

private lemma jacobiSym_sq_eq_one_of_coprime {a m : ℕ} (hcop : a.Coprime m) :
    jacobiSym ((a : ℤ) ^ 2) m = 1 := by
  by_cases hm0 : m = 0
  · subst hm0
    simp
  · rw [sq, jacobiSym.mul_left]
    have hne : jacobiSym (a : ℤ) m ≠ 0 := by
      intro h0
      rw [jacobiSym.eq_zero_iff] at h0
      have hgcd : (a : ℤ).gcd (m : ℤ) = 1 := by
        simpa [Int.gcd_natCast_natCast] using hcop
      exact h0.2 hgcd
    rcases jacobiSym.trichotomy (a : ℤ) m with h | h | h
    · exact absurd h hne
    · rw [h]; norm_num
    · rw [h]; norm_num

private lemma gauss2D_mul {m1 m2 : ℕ} [NeZero m1] [NeZero m2] (hcop : m1.Coprime m2) (g1 g2 : ℤ) :
    gauss2D (m1 * m2) g1 g2 = gauss2D m1 g1 g2 * gauss2D m2 g1 g2 := by
  obtain ⟨Φ, hΦ⟩ := bezout_zmod_equiv hcop
  let Ψ : (ZMod m1 × ZMod m2) × (ZMod m1 × ZMod m2) ≃ ZMod (m1 * m2) × ZMod (m1 * m2) :=
    Equiv.prodCongr Φ Φ
  dsimp only [gauss2D]
  rw [← Fintype.sum_prod_type', ← Equiv.sum_comp Ψ]
  have hrhs : (∑ x1 : ZMod m1, ∑ y1 : ZMod m1,
        ((jacobiSym ((x1.val : ℤ) ^ 2 + (y1.val : ℤ) ^ 2) m1 : ℤ) : ℂ) *
          e2pi ((((g1 * (x1.val : ℤ) + g2 * (y1.val : ℤ) : ℤ) : ℝ)) / (m1 : ℝ))) *
      (∑ x2 : ZMod m2, ∑ y2 : ZMod m2,
        ((jacobiSym ((x2.val : ℤ) ^ 2 + (y2.val : ℤ) ^ 2) m2 : ℤ) : ℂ) *
          e2pi ((((g1 * (x2.val : ℤ) + g2 * (y2.val : ℤ) : ℤ) : ℝ)) / (m2 : ℝ))) =
      ∑ p : (ZMod m1 × ZMod m2) × (ZMod m1 × ZMod m2),
        (((jacobiSym ((p.1.1.val : ℤ) ^ 2 + (p.2.1.val : ℤ) ^ 2) m1 : ℤ) : ℂ) *
          ((jacobiSym ((p.1.2.val : ℤ) ^ 2 + (p.2.2.val : ℤ) ^ 2) m2 : ℤ) : ℂ)) *
        (e2pi ((((g1 * (p.1.1.val : ℤ) + g2 * (p.2.1.val : ℤ) : ℤ) : ℝ)) / (m1 : ℝ)) *
          e2pi ((((g1 * (p.1.2.val : ℤ) + g2 * (p.2.2.val : ℤ) : ℤ) : ℝ)) / (m2 : ℝ))) := by
    symm
    rw [Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type]
    rw [Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x1 _ => ?_
    refine Finset.sum_congr rfl fun x2 _ => ?_
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y1 _ => ?_
    refine Finset.sum_congr rfl fun y2 _ => ?_
    ring
  rw [hrhs]
  refine Finset.sum_congr rfl fun p _ => ?_
  let x := Φ p.1
  let y := Φ p.2
  have hxmod : (x.val : ℤ) ≡ (m2 : ℤ) * (p.1.1.val : ℤ) + (m1 : ℤ) * (p.1.2.val : ℤ) [ZMOD ((m1 * m2 : ℕ) : ℤ)] := by
    rw [← ZMod.intCast_eq_intCast_iff]
    simp [x, hΦ p.1]
  have hymod : (y.val : ℤ) ≡ (m2 : ℤ) * (p.2.1.val : ℤ) + (m1 : ℤ) * (p.2.2.val : ℤ) [ZMOD ((m1 * m2 : ℕ) : ℤ)] := by
    rw [← ZMod.intCast_eq_intCast_iff]
    simp [y, hΦ p.2]
  have hjac : jacobiSym ((x.val : ℤ) ^ 2 + (y.val : ℤ) ^ 2) (m1 * m2) =
      jacobiSym ((p.1.1.val : ℤ) ^ 2 + (p.2.1.val : ℤ) ^ 2) m1 *
      jacobiSym ((p.1.2.val : ℤ) ^ 2 + (p.2.2.val : ℤ) ^ 2) m2 := by
    rw [jacobiSym.mul_right]
    congr 1
    · rw [jacobiSym.mod_left, jacobiSym.mod_left (((p.1.1.val : ℤ) ^ 2 + (p.2.1.val : ℤ) ^ 2))]
      have h1 : (x.val : ℤ) ^ 2 + (y.val : ℤ) ^ 2 ≡
          (m2 : ℤ) ^ 2 * ((p.1.1.val : ℤ) ^ 2 + (p.2.1.val : ℤ) ^ 2) [ZMOD (m1 : ℤ)] := by
        have hx1 : (x.val : ℤ) ≡ (m2 : ℤ) * (p.1.1.val : ℤ) [ZMOD (m1 : ℤ)] := by
          have := hxmod.of_dvd (Int.natCast_dvd_natCast.mpr (dvd_mul_right m1 m2))
          exact this.trans (by rw [Int.modEq_iff_dvd]; exact ⟨-(p.1.2.val : ℤ), by ring⟩)
        have hy1 : (y.val : ℤ) ≡ (m2 : ℤ) * (p.2.1.val : ℤ) [ZMOD (m1 : ℤ)] := by
          have := hymod.of_dvd (Int.natCast_dvd_natCast.mpr (dvd_mul_right m1 m2))
          exact this.trans (by rw [Int.modEq_iff_dvd]; exact ⟨-(p.2.2.val : ℤ), by ring⟩)
        have hsq := (hx1.pow 2).add (hy1.pow 2)
        exact hsq.trans (by rw [Int.modEq_iff_dvd]; exact ⟨0, by ring⟩)
      rw [h1, ← jacobiSym.mod_left, jacobiSym.mul_left, jacobiSym_sq_eq_one_of_coprime hcop.symm,
        one_mul, jacobiSym.mod_left]
    · rw [jacobiSym.mod_left, jacobiSym.mod_left (((p.1.2.val : ℤ) ^ 2 + (p.2.2.val : ℤ) ^ 2))]
      have h2 : (x.val : ℤ) ^ 2 + (y.val : ℤ) ^ 2 ≡
          (m1 : ℤ) ^ 2 * ((p.1.2.val : ℤ) ^ 2 + (p.2.2.val : ℤ) ^ 2) [ZMOD (m2 : ℤ)] := by
        have hx2 : (x.val : ℤ) ≡ (m1 : ℤ) * (p.1.2.val : ℤ) [ZMOD (m2 : ℤ)] := by
          have := hxmod.of_dvd (Int.natCast_dvd_natCast.mpr (dvd_mul_left m2 m1))
          exact this.trans (by rw [Int.modEq_iff_dvd]; exact ⟨-(p.1.1.val : ℤ), by ring⟩)
        have hy2 : (y.val : ℤ) ≡ (m1 : ℤ) * (p.2.2.val : ℤ) [ZMOD (m2 : ℤ)] := by
          have := hymod.of_dvd (Int.natCast_dvd_natCast.mpr (dvd_mul_left m2 m1))
          exact this.trans (by rw [Int.modEq_iff_dvd]; exact ⟨-(p.2.1.val : ℤ), by ring⟩)
        have hsq := (hx2.pow 2).add (hy2.pow 2)
        exact hsq.trans (by rw [Int.modEq_iff_dvd]; exact ⟨0, by ring⟩)
      rw [h2, ← jacobiSym.mod_left, jacobiSym.mul_left, jacobiSym_sq_eq_one_of_coprime hcop,
        one_mul, jacobiSym.mod_left]
  have hph : e2pi ((((g1 * (x.val : ℤ) + g2 * (y.val : ℤ) : ℤ) : ℝ)) / ((m1 * m2 : ℕ) : ℝ)) =
      e2pi ((((g1 * (p.1.1.val : ℤ) + g2 * (p.2.1.val : ℤ) : ℤ) : ℝ)) / (m1 : ℝ)) *
        e2pi ((((g1 * (p.1.2.val : ℤ) + g2 * (p.2.2.val : ℤ) : ℤ) : ℝ)) / (m2 : ℝ)) := by
    have hm1R : (m1 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m1)
    have hm2R : (m2 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m2)
    have hmod_lin : g1 * (x.val : ℤ) + g2 * (y.val : ℤ) ≡
        (m2 : ℤ) * (g1 * (p.1.1.val : ℤ) + g2 * (p.2.1.val : ℤ)) +
        (m1 : ℤ) * (g1 * (p.1.2.val : ℤ) + g2 * (p.2.2.val : ℤ)) [ZMOD ((m1 * m2 : ℕ) : ℤ)] := by
      have := (hxmod.mul_left g1).add (hymod.mul_left g2)
      exact this.trans (by rw [Int.modEq_iff_dvd]; exact ⟨0, by ring⟩)
    rw [e2pi_mod_eq (NeZero.ne (m1 * m2)) hmod_lin, ← e2pi_add]
    congr 1; push_cast; field_simp [hm1R, hm2R]
  change ((jacobiSym ((x.val : ℤ) ^ 2 + (y.val : ℤ) ^ 2) (m1 * m2) : ℤ) : ℂ) *
      e2pi ((((g1 * (x.val : ℤ) + g2 * (y.val : ℤ) : ℤ) : ℝ)) / ((m1 * m2 : ℕ) : ℝ)) = _
  rw [hjac, hph]; push_cast; rfl

private lemma gauss2D_congr {a b : ℕ} [NeZero a] [NeZero b] (h : a = b) (g1 g2 : ℤ) :
    gauss2D a g1 g2 = gauss2D b g1 g2 := by
  subst h; rfl

private lemma gauss2D_squarefree_odd :
    ∀ n : ℕ, [NeZero n] → Odd n → Squarefree n → ∀ g1 g2 : ℤ,
      gauss2D n g1 g2 = (n : ℂ) * ((jacobiSym (g1 ^ 2 + g2 ^ 2) n : ℤ) : ℂ) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hne hodd hsf g1 g2
    have hn_pos : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
    by_cases hn1 : n = 1
    · subst hn1
      dsimp only [gauss2D]
      have hz : ∀ x : ZMod 1, x.val = 0 := fun x => Nat.lt_one_iff.mp x.val_lt
      simp [hz, e2pi_zero, jacobiSym.one_right]
    · let p := n.minFac
      have hp : p.Prime := Nat.minFac_prime hn1
      have hpdvd : p ∣ n := Nat.minFac_dvd n
      obtain ⟨m, hnm⟩ := hpdvd
      have hp2 : p ≠ 2 := by
        intro h2
        rw [h2] at hnm
        rcases hodd with ⟨k, hk⟩
        omega
      have hm_pos : 0 < m := by
        rcases Nat.eq_zero_or_pos m with rfl | hm
        · simp at hnm; exact absurd hnm (NeZero.ne n)
        · exact hm
      have hm_lt : m < n := by
        have h2p : 2 ≤ p := hp.two_le
        nlinarith
      have hcop : p.Coprime m := by
        rw [hp.coprime_iff_not_dvd]
        intro hpm
        obtain ⟨r, hr⟩ := hpm
        have hsq : p * p ∣ n := ⟨r, by rw [hnm, hr]; ring⟩
        have hunit : IsUnit p := hsf p hsq
        exact hp.ne_one (Nat.isUnit_iff.mp hunit)
      have hm_odd : Odd m := by
        rw [hnm] at hodd
        exact (Nat.odd_mul.mp hodd).2
      have hm_sf : Squarefree m := by
        rw [hnm] at hsf
        exact Squarefree.of_mul_right hsf
      have _ : Fact p.Prime := ⟨hp⟩
      have _ : NeZero p := ⟨hp.ne_zero⟩
      have _ : NeZero m := ⟨hm_pos.ne'⟩
      have hmul_eq : gauss2D (p * m) g1 g2 = gauss2D n g1 g2 := gauss2D_congr hnm.symm g1 g2
      rw [← hmul_eq, gauss2D_mul hcop, gauss2D_prime hp2, ih m hm_lt hm_odd hm_sf]
      have hjac_mul : jacobiSym (g1 ^ 2 + g2 ^ 2) n =
          jacobiSym (g1 ^ 2 + g2 ^ 2) p * jacobiSym (g1 ^ 2 + g2 ^ 2) m := by
        rw [hnm, jacobiSym.mul_right]
      have hnC : (n : ℂ) = (p : ℂ) * (m : ℂ) := by rw [hnm]; push_cast; rfl
      rw [hjac_mul, hnC]; push_cast; ring

private noncomputable def fullGauss (n : ℕ) [NeZero (4 * n)] (g1 g2 : ℤ) : ℂ :=
  ∑ v : ZMod (4 * n) × ZMod (4 * n),
    ((chi n ⟨v.1.val, v.2.val⟩ : ℤ) : ℂ) *
      e2pi ((((g1 * (v.1.val : ℤ) + g2 * (v.2.val : ℤ) : ℤ) : ℝ)) / ((4 * n : ℕ) : ℝ))

private lemma fullGauss_eval {n : ℕ} [NeZero n] [NeZero (4 * n)]
    (hodd : Odd n) (hsf : Squarefree n) (g1 g2 : ℤ) :
    fullGauss n g1 g2 =
      (n : ℂ) * ((jacobiSym (g1 ^ 2 + g2 ^ 2) n : ℤ) : ℂ) *
        e2pi ((((n : ℤ) * g1 : ℤ) : ℝ) / 4) *
        (1 + e2pi (((g1 + g2 : ℤ) : ℝ) / 2)) := by
  classical
  have hcop : (4 : ℕ).Coprime n := by
    rcases hodd with ⟨k, rfl⟩
    rw [show (4 : ℕ) = 2 ^ 2 by norm_num]
    exact (Nat.coprime_two_left.mpr (by exact ⟨k, rfl⟩)).pow_left 2
  obtain ⟨Φ, hΦ⟩ := bezout_zmod_equiv hcop
  let Ψ : (ZMod 4 × ZMod n) × (ZMod 4 × ZMod n) ≃ ZMod (4 * n) × ZMod (4 * n) :=
    Equiv.prodCongr Φ Φ
  dsimp only [fullGauss]
  rw [← Equiv.sum_comp Ψ]
  let mod4Sum : ℂ :=
    ∑ x4 : ZMod 4, ∑ y4 : ZMod 4,
      (if (⟨2, 2⟩ : GaussianInt) ∣ (⟨(n : ℤ) * (x4.val : ℤ), (n : ℤ) * (y4.val : ℤ)⟩ : GaussianInt) - 1
        then (1 : ℂ) else 0) *
      e2pi ((((g1 * (x4.val : ℤ) + g2 * (y4.val : ℤ) : ℤ) : ℝ)) / 4)
  have hfact : (∑ p : (ZMod 4 × ZMod n) × (ZMod 4 × ZMod n),
      ((chi n ⟨(Ψ p).1.val, (Ψ p).2.val⟩ : ℤ) : ℂ) *
        e2pi ((((g1 * ((Ψ p).1.val : ℤ) + g2 * ((Ψ p).2.val : ℤ) : ℤ) : ℝ)) / ((4 * n : ℕ) : ℝ))) =
      mod4Sum * gauss2D n g1 g2 := by
    symm
    dsimp only [mod4Sum, gauss2D]
    rw [Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type]
    rw [Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x4 _ => ?_
    refine Finset.sum_congr rfl fun xn _ => ?_
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y4 _ => ?_
    refine Finset.sum_congr rfl fun yn _ => ?_
    let x := Φ (x4, xn)
    let y := Φ (y4, yn)
    have hxmod : (x.val : ℤ) ≡ (n : ℤ) * (x4.val : ℤ) + 4 * (xn.val : ℤ) [ZMOD ((4 * n : ℕ) : ℤ)] := by
      rw [← ZMod.intCast_eq_intCast_iff]
      simp [x, hΦ (x4, xn)]
    have hymod : (y.val : ℤ) ≡ (n : ℤ) * (y4.val : ℤ) + 4 * (yn.val : ℤ) [ZMOD ((4 * n : ℕ) : ℤ)] := by
      rw [← ZMod.intCast_eq_intCast_iff]
      simp [y, hΦ (y4, yn)]
    have hchi : ((chi n ⟨x.val, y.val⟩ : ℤ) : ℂ) =
        (if (⟨2, 2⟩ : GaussianInt) ∣ (⟨(n : ℤ) * (x4.val : ℤ), (n : ℤ) * (y4.val : ℤ)⟩ : GaussianInt) - 1
          then (1 : ℂ) else 0) *
        ((jacobiSym ((xn.val : ℤ) ^ 2 + (yn.val : ℤ) ^ 2) n : ℤ) : ℂ) := by
      rw [chi_eq_jacobi_mod_n hodd]
      have hdvd_iff : (⟨2, 2⟩ : GaussianInt) ∣ (⟨x.val, y.val⟩ : GaussianInt) - 1 ↔
          (⟨2, 2⟩ : GaussianInt) ∣ (⟨(n : ℤ) * (x4.val : ℤ), (n : ℤ) * (y4.val : ℤ)⟩ : GaussianInt) - 1 := by
        rw [dvd_two_add_two_I_iff, dvd_two_add_two_I_iff]
        dsimp
        have hx4 : (x.val : ℤ) ≡ (n : ℤ) * (x4.val : ℤ) [ZMOD 4] := by
          have := hxmod.of_dvd (Int.natCast_dvd_natCast.mpr (dvd_mul_right 4 n))
          exact this.trans (by rw [Int.modEq_iff_dvd]; exact ⟨-(xn.val : ℤ), by ring⟩)
        have hy4 : (y.val : ℤ) ≡ (n : ℤ) * (y4.val : ℤ) [ZMOD 4] := by
          have := hymod.of_dvd (Int.natCast_dvd_natCast.mpr (dvd_mul_right 4 n))
          exact this.trans (by rw [Int.modEq_iff_dvd]; exact ⟨-(yn.val : ℤ), by ring⟩)
        rw [Int.modEq_iff_dvd] at hx4 hy4
        obtain ⟨k1, hk1⟩ := hx4
        obtain ⟨k2, hk2⟩ := hy4
        omega
      rw [hdvd_iff]
      split_ifs with h1
      · rw [one_mul]
        congr 1
        rw [jacobiSym.mod_left, jacobiSym.mod_left ((xn.val : ℤ) ^ 2 + (yn.val : ℤ) ^ 2)]
        have hsq : (x.val : ℤ) ^ 2 + (y.val : ℤ) ^ 2 ≡
            (4 : ℤ) ^ 2 * ((xn.val : ℤ) ^ 2 + (yn.val : ℤ) ^ 2) [ZMOD (n : ℤ)] := by
          have hxn : (x.val : ℤ) ≡ 4 * (xn.val : ℤ) [ZMOD (n : ℤ)] := by
            have := hxmod.of_dvd (Int.natCast_dvd_natCast.mpr (dvd_mul_left n 4))
            exact this.trans (by rw [Int.modEq_iff_dvd]; exact ⟨-(x4.val : ℤ), by ring⟩)
          have hyn : (y.val : ℤ) ≡ 4 * (yn.val : ℤ) [ZMOD (n : ℤ)] := by
            have := hymod.of_dvd (Int.natCast_dvd_natCast.mpr (dvd_mul_left n 4))
            exact this.trans (by rw [Int.modEq_iff_dvd]; exact ⟨-(y4.val : ℤ), by ring⟩)
          exact ((hxn.pow 2).add (hyn.pow 2)).trans (by rw [Int.modEq_iff_dvd]; exact ⟨0, by ring⟩)
        have h4sq : jacobiSym ((4 : ℤ) ^ 2) n = 1 := by
          simpa using jacobiSym_sq_eq_one_of_coprime hcop
        rw [hsq, ← jacobiSym.mod_left, jacobiSym.mul_left, h4sq, one_mul, jacobiSym.mod_left]
      · simp
    have hph : e2pi ((((g1 * (x.val : ℤ) + g2 * (y.val : ℤ) : ℤ) : ℝ)) / ((4 * n : ℕ) : ℝ)) =
        e2pi ((((g1 * (x4.val : ℤ) + g2 * (y4.val : ℤ) : ℤ) : ℝ)) / 4) *
          e2pi ((((g1 * (xn.val : ℤ) + g2 * (yn.val : ℤ) : ℤ) : ℝ)) / (n : ℝ)) := by
      have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
      have hmod_lin : g1 * (x.val : ℤ) + g2 * (y.val : ℤ) ≡
          (n : ℤ) * (g1 * (x4.val : ℤ) + g2 * (y4.val : ℤ)) +
          4 * (g1 * (xn.val : ℤ) + g2 * (yn.val : ℤ)) [ZMOD ((4 * n : ℕ) : ℤ)] :=
        ((hxmod.mul_left g1).add (hymod.mul_left g2)).trans
          (by rw [Int.modEq_iff_dvd]; exact ⟨0, by ring⟩)
      rw [e2pi_mod_eq (NeZero.ne (4 * n)) hmod_lin, ← e2pi_add]
      congr 1; push_cast; field_simp [hnR]
    change _ = ((chi n ⟨x.val, y.val⟩ : ℤ) : ℂ) *
        e2pi ((((g1 * (x.val : ℤ) + g2 * (y.val : ℤ) : ℤ) : ℝ)) / ((4 * n : ℕ) : ℝ))
    rw [hchi, hph]; ring
  have hmod4_eval : mod4Sum =
      e2pi ((((n : ℤ) * g1 : ℤ) : ℝ) / 4) * (1 + e2pi (((g1 + g2 : ℤ) : ℝ) / 2)) := by
    dsimp only [mod4Sum]
    rw [← Fintype.sum_prod_type']
    have h4 : n % 4 = 1 ∨ n % 4 = 3 := by
      rcases hodd with ⟨k, rfl⟩; omega
    rcases h4 with hn1 | hn3
    · obtain ⟨q, hnq⟩ : ∃ q : ℤ, (n : ℤ) = 4 * q + 1 := ⟨(n / 4 : ℕ), by omega⟩
      have hcond : ∀ p : ZMod 4 × ZMod 4,
          ((⟨2, 2⟩ : GaussianInt) ∣ (⟨(n : ℤ) * (p.1.val : ℤ), (n : ℤ) * (p.2.val : ℤ)⟩ : GaussianInt) - 1) ↔
            (p = (1, 0) ∨ p = (3, 2)) := fun p => by
        rcases p with ⟨x4, y4⟩
        rw [dvd_two_add_two_I_iff]
        dsimp
        have hx2 : ((n : ℤ) * (x4.val : ℤ)) % 2 = (x4.val : ℤ) % 2 := by
          rw [show (n : ℤ) * (x4.val : ℤ) = (x4.val : ℤ) + 2 * (2 * q * (x4.val : ℤ)) by rw [hnq]; ring,
            Int.add_mul_emod_self_left]
        have hy2 : ((n : ℤ) * (y4.val : ℤ)) % 2 = (y4.val : ℤ) % 2 := by
          rw [show (n : ℤ) * (y4.val : ℤ) = (y4.val : ℤ) + 2 * (2 * q * (y4.val : ℤ)) by rw [hnq]; ring,
            Int.add_mul_emod_self_left]
        have hxy4 : ((n : ℤ) * (x4.val : ℤ) - 1 - (n : ℤ) * (y4.val : ℤ)) % 4 =
            ((x4.val : ℤ) - 1 - (y4.val : ℤ)) % 4 := by
          rw [show (n : ℤ) * (x4.val : ℤ) - 1 - (n : ℤ) * (y4.val : ℤ) =
              ((x4.val : ℤ) - 1 - (y4.val : ℤ)) + 4 * (q * ((x4.val : ℤ) - (y4.val : ℤ))) by rw [hnq]; ring,
            Int.add_mul_emod_self_left]
        rw [hx2, hy2, hxy4]
        have hxlt : x4.val < 4 := x4.val_lt
        have hylt : y4.val < 4 := y4.val_lt
        have hval_iff : ∀ a b : ZMod 4, a = b ↔ a.val = b.val := fun a b =>
          ⟨fun h => by rw [h], fun h => ZMod.val_injective 4 h⟩
        simp only [Prod.mk.injEq, hval_iff]
        have hv0 : (0 : ZMod 4).val = 0 := rfl
        have hv1 : (1 : ZMod 4).val = 1 := rfl
        have hv2 : (2 : ZMod 4).val = 2 := rfl
        have hv3 : (3 : ZMod 4).val = 3 := rfl
        rw [hv0, hv1, hv2, hv3]
        omega
      have hsub : (∑ p : ZMod 4 × ZMod 4,
          (if (⟨2, 2⟩ : GaussianInt) ∣ (⟨(n : ℤ) * (p.1.val : ℤ), (n : ℤ) * (p.2.val : ℤ)⟩ : GaussianInt) - 1
            then (1 : ℂ) else 0) *
          e2pi ((((g1 * (p.1.val : ℤ) + g2 * (p.2.val : ℤ) : ℤ) : ℝ)) / 4)) =
          ∑ p ∈ ({((1 : ZMod 4), (0 : ZMod 4)), ((3 : ZMod 4), (2 : ZMod 4))} : Finset (ZMod 4 × ZMod 4)),
            (if (⟨2, 2⟩ : GaussianInt) ∣ (⟨(n : ℤ) * (p.1.val : ℤ), (n : ℤ) * (p.2.val : ℤ)⟩ : GaussianInt) - 1
              then (1 : ℂ) else 0) *
            e2pi ((((g1 * (p.1.val : ℤ) + g2 * (p.2.val : ℤ) : ℤ) : ℝ)) / 4) := by
        symm
        refine Finset.sum_subset (Finset.subset_univ _) fun p _ hp => ?_
        have hnot : ¬ ((⟨2, 2⟩ : GaussianInt) ∣ (⟨(n : ℤ) * (p.1.val : ℤ), (n : ℤ) * (p.2.val : ℤ)⟩ : GaussianInt) - 1) := by
          rw [hcond p]
          simpa using hp
        rw [if_neg hnot, zero_mul]
      rw [hsub, Finset.sum_pair (by decide)]
      rw [if_pos ((hcond (1, 0)).mpr (Or.inl rfl)), if_pos ((hcond (3, 2)).mpr (Or.inr rfl)),
        one_mul, one_mul]
      have hv0 : ((0 : ZMod 4).val : ℤ) = 0 := rfl
      have hv1 : ((1 : ZMod 4).val : ℤ) = 1 := rfl
      have hv2 : ((2 : ZMod 4).val : ℤ) = 2 := rfl
      have hv3 : ((3 : ZMod 4).val : ℤ) = 3 := rfl
      rw [hv0, hv1, hv2, hv3]
      have h1 : e2pi ((((g1 * 1 + g2 * 0 : ℤ) : ℝ)) / 4) = e2pi ((((n : ℤ) * g1 : ℤ) : ℝ) / 4) := by
        refine e2pi_mod_eq (by decide) ?_
        rw [Int.modEq_iff_dvd]
        exact ⟨q * g1, by rw [hnq]; ring⟩
      have h2 : e2pi ((((g1 * 3 + g2 * 2 : ℤ) : ℝ)) / 4) =
          e2pi ((((n : ℤ) * g1 : ℤ) : ℝ) / 4) * e2pi (((g1 + g2 : ℤ) : ℝ) / 2) := by
        rw [← h1, ← e2pi_add]
        congr 1; push_cast; ring
      rw [h1, h2]; ring
    · obtain ⟨q, hnq⟩ : ∃ q : ℤ, (n : ℤ) = 4 * q + 3 := ⟨(n / 4 : ℕ), by omega⟩
      have hcond : ∀ p : ZMod 4 × ZMod 4,
          ((⟨2, 2⟩ : GaussianInt) ∣ (⟨(n : ℤ) * (p.1.val : ℤ), (n : ℤ) * (p.2.val : ℤ)⟩ : GaussianInt) - 1) ↔
            (p = (3, 0) ∨ p = (1, 2)) := fun p => by
        rcases p with ⟨x4, y4⟩
        rw [dvd_two_add_two_I_iff]
        dsimp
        have hx2 : ((n : ℤ) * (x4.val : ℤ)) % 2 = (x4.val : ℤ) % 2 := by
          rw [show (n : ℤ) * (x4.val : ℤ) = (x4.val : ℤ) + 2 * ((2 * q + 1) * (x4.val : ℤ)) by rw [hnq]; ring,
            Int.add_mul_emod_self_left]
        have hy2 : ((n : ℤ) * (y4.val : ℤ)) % 2 = (y4.val : ℤ) % 2 := by
          rw [show (n : ℤ) * (y4.val : ℤ) = (y4.val : ℤ) + 2 * ((2 * q + 1) * (y4.val : ℤ)) by rw [hnq]; ring,
            Int.add_mul_emod_self_left]
        have hxy4 : ((n : ℤ) * (x4.val : ℤ) - 1 - (n : ℤ) * (y4.val : ℤ)) % 4 =
            (3 * (x4.val : ℤ) - 1 - 3 * (y4.val : ℤ)) % 4 := by
          rw [show (n : ℤ) * (x4.val : ℤ) - 1 - (n : ℤ) * (y4.val : ℤ) =
              (3 * (x4.val : ℤ) - 1 - 3 * (y4.val : ℤ)) + 4 * (q * ((x4.val : ℤ) - (y4.val : ℤ))) by rw [hnq]; ring,
            Int.add_mul_emod_self_left]
        rw [hx2, hy2, hxy4]
        have hxlt : x4.val < 4 := x4.val_lt
        have hylt : y4.val < 4 := y4.val_lt
        have hval_iff : ∀ a b : ZMod 4, a = b ↔ a.val = b.val := fun a b =>
          ⟨fun h => by rw [h], fun h => ZMod.val_injective 4 h⟩
        simp only [Prod.mk.injEq, hval_iff]
        have hv0 : (0 : ZMod 4).val = 0 := rfl
        have hv1 : (1 : ZMod 4).val = 1 := rfl
        have hv2 : (2 : ZMod 4).val = 2 := rfl
        have hv3 : (3 : ZMod 4).val = 3 := rfl
        rw [hv0, hv1, hv2, hv3]
        omega
      have hsub : (∑ p : ZMod 4 × ZMod 4,
          (if (⟨2, 2⟩ : GaussianInt) ∣ (⟨(n : ℤ) * (p.1.val : ℤ), (n : ℤ) * (p.2.val : ℤ)⟩ : GaussianInt) - 1
            then (1 : ℂ) else 0) *
          e2pi ((((g1 * (p.1.val : ℤ) + g2 * (p.2.val : ℤ) : ℤ) : ℝ)) / 4)) =
          ∑ p ∈ ({((3 : ZMod 4), (0 : ZMod 4)), ((1 : ZMod 4), (2 : ZMod 4))} : Finset (ZMod 4 × ZMod 4)),
            (if (⟨2, 2⟩ : GaussianInt) ∣ (⟨(n : ℤ) * (p.1.val : ℤ), (n : ℤ) * (p.2.val : ℤ)⟩ : GaussianInt) - 1
              then (1 : ℂ) else 0) *
            e2pi ((((g1 * (p.1.val : ℤ) + g2 * (p.2.val : ℤ) : ℤ) : ℝ)) / 4) := by
        symm
        refine Finset.sum_subset (Finset.subset_univ _) fun p _ hp => ?_
        have hnot : ¬ ((⟨2, 2⟩ : GaussianInt) ∣ (⟨(n : ℤ) * (p.1.val : ℤ), (n : ℤ) * (p.2.val : ℤ)⟩ : GaussianInt) - 1) := by
          rw [hcond p]
          simpa using hp
        rw [if_neg hnot, zero_mul]
      rw [hsub, Finset.sum_pair (by decide)]
      rw [if_pos ((hcond (3, 0)).mpr (Or.inl rfl)), if_pos ((hcond (1, 2)).mpr (Or.inr rfl)),
        one_mul, one_mul]
      have hv0 : ((0 : ZMod 4).val : ℤ) = 0 := rfl
      have hv1 : ((1 : ZMod 4).val : ℤ) = 1 := rfl
      have hv2 : ((2 : ZMod 4).val : ℤ) = 2 := rfl
      have hv3 : ((3 : ZMod 4).val : ℤ) = 3 := rfl
      rw [hv0, hv1, hv2, hv3]
      have h1 : e2pi ((((g1 * 3 + g2 * 0 : ℤ) : ℝ)) / 4) = e2pi ((((n : ℤ) * g1 : ℤ) : ℝ) / 4) := by
        refine e2pi_mod_eq (by decide) ?_
        rw [Int.modEq_iff_dvd]
        exact ⟨q * g1, by rw [hnq]; ring⟩
      have h2 : e2pi ((((g1 * 1 + g2 * 2 : ℤ) : ℝ)) / 4) =
          e2pi ((((n : ℤ) * g1 : ℤ) : ℝ) / 4) * e2pi (((g1 + g2 : ℤ) : ℝ) / 2) := by
        rw [← h1, ← e2pi_add]
        have hadd : ((((g1 * 3 + g2 * 0 : ℤ) : ℝ)) / 4) + (((g1 + g2 : ℤ) : ℝ) / 2) =
            ((((g1 * 5 + g2 * 2 : ℤ) : ℝ)) / 4) := by push_cast; ring
        rw [hadd]
        refine e2pi_mod_eq (by decide) ?_
        rw [Int.modEq_iff_dvd]; exact ⟨g1, by ring⟩
      rw [h1, h2]; ring
  rw [hfact, hmod4_eval, gauss2D_squarefree_odd n hodd hsf g1 g2]
  ring

/- Section 3B: Theta Series thetaN and Exact Functional Equation -/

private noncomputable def thetaN (n : ℕ) (t : ℝ) : ℂ :=
  ∑' α : ℤ × ℤ, ((chi n ⟨α.1, α.2⟩ : ℤ) : ℂ) * ((α.1 : ℂ) + (α.2 : ℂ) * Complex.I) *
    Complex.exp (-((Real.pi * t : ℝ) : ℂ) * ((α.1 : ℂ) ^ 2 + (α.2 : ℂ) ^ 2))

private lemma chi_norm_le_one (n : ℕ) (b : GaussianInt) : ‖((chi n b : ℤ) : ℂ)‖ ≤ 1 := by
  classical
  dsimp only [chi]
  split_ifs
  · rw [Complex.norm_intCast]
    rcases jacobiSym.trichotomy (n : ℤ) b.norm.natAbs with h | h | h <;> rw [h] <;> norm_num
  · simp
  · simp

private lemma norm_cexp_neg_sum_sq (c : ℝ) (a b : ℤ) :
    ‖Complex.exp (-(c : ℂ) * ((a : ℂ) ^ 2 + (b : ℂ) ^ 2))‖ =
      Real.exp (-c * (a : ℝ) ^ 2) * Real.exp (-c * (b : ℝ) ^ 2) := by
  have hexp : Complex.exp (-(c : ℂ) * ((a : ℂ) ^ 2 + (b : ℂ) ^ 2)) =
      ((Real.exp (-c * (a : ℝ) ^ 2) * Real.exp (-c * (b : ℝ) ^ 2) : ℝ) : ℂ) := by
    rw [Complex.ofReal_mul, Complex.ofReal_exp, Complex.ofReal_exp, ← Complex.exp_add]
    congr 1
    rw [Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_neg,
      Complex.ofReal_pow, Complex.ofReal_pow, Complex.ofReal_intCast, Complex.ofReal_intCast]
    ring
  rw [hexp, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (mul_pos (Real.exp_pos _) (Real.exp_pos _))]

private lemma summable_prod_mul_real {α β : Type*} {f : α → ℝ} {g : β → ℝ}
    (hf : Summable f) (hg : Summable g) (hf0 : ∀ a, 0 ≤ f a) (hg0 : ∀ b, 0 ≤ g b) :
    Summable fun p : α × β => f p.1 * g p.2 :=
  hf.mul_of_nonneg hg hf0 hg0

private lemma summable_prod_add_mul_real {α : Type*} {f0 f1 : α → ℝ}
    (h0 : Summable f0) (h1 : Summable f1) (h0nn : ∀ a, 0 ≤ f0 a) (h1nn : ∀ a, 0 ≤ f1 a) :
    Summable fun m : α × α => f1 m.1 * f0 m.2 + f0 m.1 * f1 m.2 :=
  (summable_prod_mul_real h1 h0 h1nn h0nn).add (summable_prod_mul_real h0 h1 h0nn h1nn)

private lemma summable_prod_lin_exp_neg_sq {c : ℝ} (hc : 0 < c) :
    Summable fun m : ℤ × ℤ =>
      ‖((m.1 : ℂ) + (m.2 : ℂ) * Complex.I) *
        Complex.exp (-(c : ℂ) * ((m.1 : ℂ) ^ 2 + (m.2 : ℂ) ^ 2))‖ := by
  have h0 : Summable fun k : ℤ => Real.exp (-c * (k : ℝ) ^ 2) := by
    refine (summable_int_pow_exp_neg_sq hc 0).congr fun k => ?_
    rw [pow_zero, one_mul]
  have h1 : Summable fun k : ℤ => |(k : ℝ)| * Real.exp (-c * (k : ℝ) ^ 2) := by
    refine (summable_int_pow_exp_neg_sq hc 1).congr fun k => ?_
    rw [pow_one]
  have hsum := summable_prod_add_mul_real h0 h1
    (fun _ => (Real.exp_pos _).le)
    (fun k => mul_nonneg (abs_nonneg _) (Real.exp_pos _).le)
  have hle : ∀ m : ℤ × ℤ,
      ‖((m.1 : ℂ) + (m.2 : ℂ) * Complex.I) *
        Complex.exp (-(c : ℂ) * ((m.1 : ℂ) ^ 2 + (m.2 : ℂ) ^ 2))‖ ≤
      (|(m.1 : ℝ)| * Real.exp (-c * (m.1 : ℝ) ^ 2)) * Real.exp (-c * (m.2 : ℝ) ^ 2) +
      Real.exp (-c * (m.1 : ℝ) ^ 2) * (|(m.2 : ℝ)| * Real.exp (-c * (m.2 : ℝ) ^ 2)) := fun m => by
    rw [norm_mul, norm_cexp_neg_sum_sq]
    have hlin : ‖(m.1 : ℂ) + (m.2 : ℂ) * Complex.I‖ ≤ |(m.1 : ℝ)| + |(m.2 : ℝ)| := by
      calc ‖(m.1 : ℂ) + (m.2 : ℂ) * Complex.I‖
          ≤ ‖(m.1 : ℂ)‖ + ‖(m.2 : ℂ) * Complex.I‖ := norm_add_le _ _
        _ = |(m.1 : ℝ)| + |(m.2 : ℝ)| := by
            rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_intCast, Complex.norm_intCast]
    have hmul : ‖(m.1 : ℂ) + (m.2 : ℂ) * Complex.I‖ *
          (Real.exp (-c * (m.1 : ℝ) ^ 2) * Real.exp (-c * (m.2 : ℝ) ^ 2)) ≤
        (|(m.1 : ℝ)| + |(m.2 : ℝ)|) *
          (Real.exp (-c * (m.1 : ℝ) ^ 2) * Real.exp (-c * (m.2 : ℝ) ^ 2)) :=
      mul_le_mul_of_nonneg_right hlin (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
    have halg : (|(m.1 : ℝ)| + |(m.2 : ℝ)|) *
          (Real.exp (-c * (m.1 : ℝ) ^ 2) * Real.exp (-c * (m.2 : ℝ) ^ 2)) =
        (|(m.1 : ℝ)| * Real.exp (-c * (m.1 : ℝ) ^ 2)) * Real.exp (-c * (m.2 : ℝ) ^ 2) +
        Real.exp (-c * (m.1 : ℝ) ^ 2) * (|(m.2 : ℝ)| * Real.exp (-c * (m.2 : ℝ) ^ 2)) := by
      rw [add_mul, ← mul_assoc, mul_left_comm (|(m.2 : ℝ)|)]
    exact hmul.trans_eq halg
  exact Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hle hsum

private lemma summable_thetaN_terms (n : ℕ) {t : ℝ} (ht : 0 < t) :
    Summable fun α : ℤ × ℤ =>
      ‖((chi n ⟨α.1, α.2⟩ : ℤ) : ℂ) * ((α.1 : ℂ) + (α.2 : ℂ) * Complex.I) *
        Complex.exp (-((Real.pi * t : ℝ) : ℂ) * ((α.1 : ℂ) ^ 2 + (α.2 : ℂ) ^ 2))‖ := by
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun α => ?_)
    (summable_prod_lin_exp_neg_sq (mul_pos Real.pi_pos ht))
  rw [mul_assoc, norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (chi_norm_le_one n ⟨α.1, α.2⟩)

private lemma zmod_int_sub_equiv (M : ℕ) [NeZero M] :
    ∃ Φ : ZMod M × ℤ ≃ ℤ, ∀ p : ZMod M × ℤ, Φ p = (p.1.val : ℤ) - (M : ℤ) * p.2 := by
  have hM : 0 < M := Nat.pos_of_ne_zero (NeZero.ne M)
  have hMZ : (0 : ℤ) < (M : ℤ) := by exact_mod_cast hM
  refine ⟨{
    toFun := fun p => (p.1.val : ℤ) - (M : ℤ) * p.2
    invFun := fun a => ((((a % (M : ℤ)).toNat : ℕ) : ZMod M), -(a / (M : ℤ)))
    left_inv := fun p => by
      have hlt : p.1.val < M := p.1.val_lt
      have hrem : ((p.1.val : ℤ) - (M : ℤ) * p.2) % (M : ℤ) = (p.1.val : ℤ) := by
        rw [show (p.1.val : ℤ) - (M : ℤ) * p.2 = (p.1.val : ℤ) + (M : ℤ) * (-p.2) by ring,
          Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by omega) (by omega)]
      have hdiv : ((p.1.val : ℤ) - (M : ℤ) * p.2) / (M : ℤ) = -p.2 := by
        rw [show (p.1.val : ℤ) - (M : ℤ) * p.2 = (p.1.val : ℤ) + (M : ℤ) * (-p.2) by ring,
          Int.add_mul_ediv_left _ _ hMZ.ne', Int.ediv_eq_zero_of_lt (by omega) (by omega), zero_add]
      apply Prod.ext
      · dsimp
        rw [hrem, Int.toNat_natCast, ZMod.natCast_zmod_val]
      · dsimp
        rw [hdiv, neg_neg]
    right_inv := fun a => by
      have h0 : 0 ≤ a % (M : ℤ) := Int.emod_nonneg a hMZ.ne'
      have hlt : a % (M : ℤ) < (M : ℤ) := Int.emod_lt_of_pos a hMZ
      have htoNat_lt : (a % (M : ℤ)).toNat < M := by omega
      have hval : ((((a % (M : ℤ)).toNat : ℕ) : ZMod M).val : ℤ) = a % (M : ℤ) := by
        rw [ZMod.val_natCast_of_lt htoNat_lt]
        exact Int.toNat_of_nonneg h0
      dsimp
      rw [hval, mul_neg, sub_neg_eq_add]
      exact Int.emod_add_mul_ediv a (M : ℤ) }, fun _ => rfl⟩

private lemma thetaN_eq_sum_cosets {n : ℕ} [NeZero (4 * n)] (hodd : Odd n) {t : ℝ} (ht : 0 < t) :
    thetaN n t =
      ∑ v : ZMod (4 * n) × ZMod (4 * n),
        ((chi n ⟨v.1.val, v.2.val⟩ : ℤ) : ℂ) *
          ∑' k : ℤ × ℤ,
            (((v.1.val : ℂ) + (v.2.val : ℂ) * Complex.I) -
              ((4 * n : ℕ) : ℂ) * ((k.1 : ℂ) + (k.2 : ℂ) * Complex.I)) *
            Complex.exp (-((Real.pi * t : ℝ) : ℂ) *
              (‖((v.1.val : ℂ) + (v.2.val : ℂ) * Complex.I) -
                ((4 * n : ℕ) : ℂ) * ((k.1 : ℂ) + (k.2 : ℂ) * Complex.I)‖ : ℂ) ^ 2) := by
  obtain ⟨Φ, hΦ⟩ := zmod_int_sub_equiv (4 * n)
  let Ψ : (ZMod (4 * n) × ZMod (4 * n)) × (ℤ × ℤ) ≃ ℤ × ℤ :=
    { toFun := fun p => (Φ (p.1.1, p.2.1), Φ (p.1.2, p.2.2))
      invFun := fun α => (((Φ.symm α.1).1, (Φ.symm α.2).1), ((Φ.symm α.1).2, (Φ.symm α.2).2))
      left_inv := fun p => by ext <;> simp
      right_inv := fun α => by ext <;> simp }
  let g : ℤ × ℤ → ℂ := fun α =>
    ((chi n ⟨α.1, α.2⟩ : ℤ) : ℂ) * ((α.1 : ℂ) + (α.2 : ℂ) * Complex.I) *
      Complex.exp (-((Real.pi * t : ℝ) : ℂ) * ((α.1 : ℂ) ^ 2 + (α.2 : ℂ) ^ 2))
  have hg_sum : Summable g := (summable_thetaN_terms n ht).of_norm
  have hΨ_sum : Summable fun p : (ZMod (4 * n) × ZMod (4 * n)) × (ℤ × ℤ) => g (Ψ p) :=
    (Ψ.summable_iff).mpr hg_sum
  change ∑' α : ℤ × ℤ, g α = _
  rw [← Ψ.tsum_eq, hΨ_sum.tsum_prod, tsum_fintype]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [← tsum_mul_left]
  congr 1; ext k
  have h1 : (Ψ (v, k)).1 = (v.1.val : ℤ) - ((4 * n : ℕ) : ℤ) * k.1 := hΦ (v.1, k.1)
  have h2 : (Ψ (v, k)).2 = (v.2.val : ℤ) - ((4 * n : ℕ) : ℤ) * k.2 := hΦ (v.2, k.2)
  have hchi : chi n ⟨(Ψ (v, k)).1, (Ψ (v, k)).2⟩ = chi n ⟨v.1.val, v.2.val⟩ := by
    rw [h1, h2]
    simpa [sub_eq_add_neg, mul_neg] using chi_periodic_int hodd (v.1.val : ℤ) (v.2.val : ℤ) (-k.1) (-k.2)
  have hlin : (((Ψ (v, k)).1 : ℂ) + ((Ψ (v, k)).2 : ℂ) * Complex.I) =
      ((v.1.val : ℂ) + (v.2.val : ℂ) * Complex.I) -
        ((4 * n : ℕ) : ℂ) * ((k.1 : ℂ) + (k.2 : ℂ) * Complex.I) := by
    rw [h1, h2]; push_cast; ring
  have hnsq : (‖((v.1.val : ℂ) + (v.2.val : ℂ) * Complex.I) -
      ((4 * n : ℕ) : ℂ) * ((k.1 : ℂ) + (k.2 : ℂ) * Complex.I)‖ : ℂ) ^ 2 =
      ((Ψ (v, k)).1 : ℂ) ^ 2 + ((Ψ (v, k)).2 : ℂ) ^ 2 := by
    rw [← hlin, ← Complex.ofReal_pow, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    have hre : (((Ψ (v, k)).1 : ℂ) + ((Ψ (v, k)).2 : ℂ) * Complex.I).re = ((Ψ (v, k)).1 : ℝ) := by simp
    have him : (((Ψ (v, k)).1 : ℂ) + ((Ψ (v, k)).2 : ℂ) * Complex.I).im = ((Ψ (v, k)).2 : ℝ) := by simp
    rw [hre, him]; push_cast; ring
  dsimp only [g]
  rw [hchi, hlin, hnsq, mul_assoc]

private lemma thetaN_eq_dual {n : ℕ} [NeZero (4 * n)] (hodd : Odd n) {t : ℝ} (ht : 0 < t) :
    thetaN n t =
      (-Complex.I / (((4 * n : ℕ) : ℂ) ^ 3 * (t : ℂ) ^ 2)) *
        ∑' m : ℤ × ℤ, fullGauss n m.1 m.2 * ((m.1 : ℂ) + (m.2 : ℂ) * Complex.I) *
          Complex.exp (-((Real.pi / (((4 * n : ℕ) : ℝ) ^ 2 * t) : ℝ) : ℂ) *
            ((m.1 : ℂ) ^ 2 + (m.2 : ℂ) ^ 2)) := by
  have hf_pos : (0 : ℝ) < ((4 * n : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne (4 * n)))
  rw [thetaN_eq_sum_cosets hodd ht]
  have hterm : ∀ v : ZMod (4 * n) × ZMod (4 * n),
      ((chi n ⟨v.1.val, v.2.val⟩ : ℤ) : ℂ) *
        (∑' k : ℤ × ℤ,
          (((v.1.val : ℂ) + (v.2.val : ℂ) * Complex.I) -
            ((4 * n : ℕ) : ℂ) * ((k.1 : ℂ) + (k.2 : ℂ) * Complex.I)) *
          Complex.exp (-((Real.pi * t : ℝ) : ℂ) *
            (‖((v.1.val : ℂ) + (v.2.val : ℂ) * Complex.I) -
              ((4 * n : ℕ) : ℂ) * ((k.1 : ℂ) + (k.2 : ℂ) * Complex.I)‖ : ℂ) ^ 2)) =
      (-Complex.I / (((4 * n : ℕ) : ℂ) ^ 3 * (t : ℂ) ^ 2)) *
        ∑' m : ℤ × ℤ,
          (((chi n ⟨v.1.val, v.2.val⟩ : ℤ) : ℂ) *
            e2pi ((((m.1 * (v.1.val : ℤ) + m.2 * (v.2.val : ℤ) : ℤ) : ℝ)) / ((4 * n : ℕ) : ℝ))) *
          ((m.1 : ℂ) + (m.2 : ℂ) * Complex.I) *
          Complex.exp (-((Real.pi / (((4 * n : ℕ) : ℝ) ^ 2 * t) : ℝ) : ℂ) *
            ((m.1 : ℂ) ^ 2 + (m.2 : ℂ) ^ 2)) := fun v => by
    let z : ℂ := (v.1.val : ℂ) + (v.2.val : ℂ) * Complex.I
    have hpois := lattice_poisson_2d hf_pos ht z
    have hre : z.re = (v.1.val : ℝ) := by
      simp only [z, Complex.add_re, Complex.mul_re, Complex.natCast_re, Complex.natCast_im,
        Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_zero, add_zero]
    have him : z.im = (v.2.val : ℝ) := by
      simp only [z, Complex.add_im, Complex.mul_im, Complex.natCast_re, Complex.natCast_im,
        Complex.I_re, Complex.I_im, mul_zero, mul_one, zero_add, add_zero]
    have hpois' : (∑' k : ℤ × ℤ, (z - ((4 * n : ℕ) : ℂ) * ((k.1 : ℂ) + (k.2 : ℂ) * Complex.I)) *
        Complex.exp (-((Real.pi * t : ℝ) : ℂ) *
          (‖z - ((4 * n : ℕ) : ℂ) * ((k.1 : ℂ) + (k.2 : ℂ) * Complex.I)‖ : ℂ) ^ 2)) =
      (-Complex.I / (((4 * n : ℕ) : ℂ) ^ 3 * (t : ℂ) ^ 2)) *
        ∑' m : ℤ × ℤ, ((m.1 : ℂ) + (m.2 : ℂ) * Complex.I) *
          Complex.exp (-((Real.pi / (((4 * n : ℕ) : ℝ) ^ 2 * t) : ℝ) : ℂ) *
            ((m.1 : ℂ) ^ 2 + (m.2 : ℂ) ^ 2)) *
          e2pi ((((m.1 * (v.1.val : ℤ) + m.2 * (v.2.val : ℤ) : ℤ) : ℝ)) / ((4 * n : ℕ) : ℝ)) := by
      simpa [e2pi, hre, him] using hpois
    change ((chi n ⟨v.1.val, v.2.val⟩ : ℤ) : ℂ) * _ = _
    rw [hpois']
    rw [← mul_assoc, mul_comm ((chi n ⟨v.1.val, v.2.val⟩ : ℤ) : ℂ), mul_assoc, ← tsum_mul_left]
    congr 1; congr 1; ext m; ring
  simp_rw [hterm, ← Finset.mul_sum]
  congr 1
  have hsum_v : ∀ v : ZMod (4 * n) × ZMod (4 * n),
      Summable fun m : ℤ × ℤ =>
        (((chi n ⟨v.1.val, v.2.val⟩ : ℤ) : ℂ) *
          e2pi ((((m.1 * (v.1.val : ℤ) + m.2 * (v.2.val : ℤ) : ℤ) : ℝ)) / ((4 * n : ℕ) : ℝ))) *
        ((m.1 : ℂ) + (m.2 : ℂ) * Complex.I) *
        Complex.exp (-((Real.pi / (((4 * n : ℕ) : ℝ) ^ 2 * t) : ℝ) : ℂ) *
          ((m.1 : ℂ) ^ 2 + (m.2 : ℂ) ^ 2)) := fun v => by
    refine Summable.of_norm ?_
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun m => ?_)
      (summable_prod_lin_exp_neg_sq (div_pos Real.pi_pos (mul_pos (pow_pos hf_pos 2) ht)))
    rw [mul_assoc, norm_mul, norm_mul, norm_e2pi, mul_one]
    exact mul_le_of_le_one_left (norm_nonneg _) (chi_norm_le_one n ⟨v.1.val, v.2.val⟩)
  rw [← Summable.tsum_finsetSum (fun v _ => hsum_v v)]
  congr 1; ext m
  dsimp only [fullGauss]
  rw [Finset.sum_mul, Finset.sum_mul]

private def oddStep (u : Fin 4) (α : ℤ × ℤ) : ℤ × ℤ :=
  match u with
  | ⟨0, _⟩ => (α.1 - α.2, α.1 + α.2)
  | ⟨1, _⟩ => (-(α.1 - α.2), -(α.1 + α.2))
  | ⟨2, _⟩ => (-(α.1 + α.2), α.1 - α.2)
  | ⟨3, _⟩ => (α.1 + α.2, -(α.1 - α.2))

private lemma oddStep_mem (u : Fin 4) (α : ℤ × ℤ)
    (hα : α.1 % 2 = 1 ∧ α.2 % 2 = 0 ∧ (α.1 - 1 - α.2) % 4 = 0) :
    (oddStep u α).1 % 2 = 1 ∧ (oddStep u α).2 % 2 = 1 := by
  fin_cases u <;> dsimp [oddStep] <;> omega

private def oddInv (m : ℤ × ℤ) : Fin 4 × (ℤ × ℤ) :=
  if m.1 % 4 = 1 ∧ m.2 % 4 = 1 then (0, ((m.1 + m.2) / 2, (m.2 - m.1) / 2))
  else if m.1 % 4 = 3 ∧ m.2 % 4 = 3 then (1, ((-m.1 - m.2) / 2, (m.1 - m.2) / 2))
  else if m.1 % 4 = 3 ∧ m.2 % 4 = 1 then (2, ((m.2 - m.1) / 2, (-m.1 - m.2) / 2))
  else (3, ((m.1 - m.2) / 2, (m.1 + m.2) / 2))

private lemma oddInv_mem (m : ℤ × ℤ) (hm : m.1 % 2 = 1 ∧ m.2 % 2 = 1) :
    (oddInv m).2.1 % 2 = 1 ∧ (oddInv m).2.2 % 2 = 0 ∧ ((oddInv m).2.1 - 1 - (oddInv m).2.2) % 4 = 0 := by
  dsimp only [oddInv]
  split_ifs <;> dsimp <;> omega

private lemma oddInv_oddStep (u : Fin 4) (α : ℤ × ℤ)
    (hα : α.1 % 2 = 1 ∧ α.2 % 2 = 0 ∧ (α.1 - 1 - α.2) % 4 = 0) :
    oddInv (oddStep u α) = (u, α) := by
  rcases α with ⟨a, b⟩
  dsimp at hα
  fin_cases u <;> dsimp [oddStep, oddInv]
  · rw [if_pos (by omega)]; ext <;> dsimp <;> omega
  · rw [if_neg (by omega), if_pos (by omega)]; ext <;> dsimp <;> omega
  · rw [if_neg (by omega), if_neg (by omega), if_pos (by omega)]; ext <;> dsimp <;> omega
  · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]; ext <;> dsimp <;> omega

private lemma oddStep_oddInv (m : ℤ × ℤ) (hm : m.1 % 2 = 1 ∧ m.2 % 2 = 1) :
    oddStep (oddInv m).1 (oddInv m).2 = m := by
  rcases m with ⟨m1, m2⟩
  dsimp at hm
  dsimp only [oddInv]
  split_ifs <;> dsimp [oddStep] <;> ext <;> dsimp <;> omega

private def oddEquiv :
    Fin 4 × {α : ℤ × ℤ // α.1 % 2 = 1 ∧ α.2 % 2 = 0 ∧ (α.1 - 1 - α.2) % 4 = 0} ≃
      {m : ℤ × ℤ // m.1 % 2 = 1 ∧ m.2 % 2 = 1} where
  toFun p := ⟨oddStep p.1 p.2.1, oddStep_mem p.1 p.2.1 p.2.2⟩
  invFun m := ((oddInv m.1).1, ⟨(oddInv m.1).2, oddInv_mem m.1 m.2⟩)
  left_inv p := by
    have h := oddInv_oddStep p.1 p.2.1 p.2.2
    apply Prod.ext
    · dsimp; exact congrArg Prod.fst h
    · apply Subtype.ext; dsimp; exact congrArg Prod.snd h
  right_inv m := Subtype.ext (oddStep_oddInv m.1 m.2)

private lemma e2pi_half_int (k : ℤ) :
    e2pi ((k : ℝ) / 2) = if k % 2 = 0 then 1 else -1 := by
  by_cases hk : k % 2 = 0
  · rw [if_pos hk]
    have h : (k : ℝ) / 2 = ((k / 2 : ℤ) : ℝ) := by
      have : k = 2 * (k / 2) := by omega
      have hR : (k : ℝ) = 2 * ((k / 2 : ℤ) : ℝ) := by exact_mod_cast this
      linarith
    rw [h, e2pi_int]
  · rw [if_neg hk]
    have h : (k : ℝ) / 2 = (1 / 2 : ℝ) + ((k / 2 : ℤ) : ℝ) := by
      have : k = 2 * (k / 2) + 1 := by omega
      have hR : (k : ℝ) = 2 * ((k / 2 : ℤ) : ℝ) + 1 := by exact_mod_cast this
      linarith
    rw [h, e2pi_add_int, e2pi_half]

private lemma e2pi_quarter_mod_four (n : ℕ) (hodd : Odd n) (g : ℤ) :
    (g % 4 = 1 → e2pi ((((n : ℤ) * g : ℤ) : ℝ) / 4) = e2pi ((n : ℝ) / 4)) ∧
    (g % 4 = 3 → e2pi ((((n : ℤ) * g : ℤ) : ℝ) / 4) = -e2pi ((n : ℝ) / 4)) := by
  constructor
  · intro hg
    obtain ⟨q, rfl⟩ : ∃ q : ℤ, g = 4 * q + 1 := ⟨g / 4, by omega⟩
    have hmod : (n : ℤ) * (4 * q + 1) ≡ (n : ℤ) [ZMOD ((4 : ℕ) : ℤ)] := by
      rw [Int.modEq_iff_dvd]
      exact ⟨-((n : ℤ) * q), by push_cast; ring⟩
    simpa using e2pi_mod_eq (m := 4) (by decide) hmod
  · intro hg
    obtain ⟨q, rfl⟩ : ∃ q : ℤ, g = 4 * q + 3 := ⟨g / 4, by omega⟩
    have hadd : (n : ℤ) * (4 * q + 3) ≡ (n : ℤ) + 2 * (n : ℤ) [ZMOD ((4 : ℕ) : ℤ)] := by
      rw [Int.modEq_iff_dvd]
      exact ⟨-((n : ℤ) * q), by push_cast; ring⟩
    have hm := e2pi_mod_eq (m := 4) (by decide) hadd
    rw [show ((4 : ℕ) : ℝ) = 4 by norm_num] at hm
    rw [hm]
    have hsplit : ((((n : ℤ) + 2 * (n : ℤ) : ℤ) : ℝ)) / 4 = (n : ℝ) / 4 + ((n : ℤ) : ℝ) / 2 := by
      push_cast; ring
    rw [hsplit, e2pi_add, e2pi_half_int]
    have hn2 : (n : ℤ) % 2 ≠ 0 := by
      rcases hodd with ⟨k, rfl⟩; omega
    rw [if_neg hn2]; ring

private lemma root_number_five_or_seven {n : ℕ} (hodd : Odd n) (hn8 : n % 8 = 5 ∨ n % 8 = 7) :
    (-Complex.I) * e2pi ((n : ℝ) / 4) * ((jacobiSym 2 n : ℤ) : ℂ) = -1 := by
  have hn2 : n % 2 = 1 := Nat.odd_iff.mp hodd
  rw [jacobiSym.at_two hodd, ZMod.χ₈_nat_eq_if_mod_eight]
  rcases hn8 with h5 | h7
  · have hmod : (n : ℤ) ≡ 1 [ZMOD ((4 : ℕ) : ℤ)] := by
      rw [Int.modEq_iff_dvd]; exact ⟨-((n / 4 : ℕ) : ℤ), by push_cast; omega⟩
    have hm := e2pi_mod_eq (m := 4) (by decide) hmod
    rw [show ((4 : ℕ) : ℝ) = 4 by norm_num, Int.cast_natCast, Int.cast_one] at hm
    have he : e2pi ((n : ℝ) / 4) = Complex.I := by
      rw [hm, e2pi_quarter]
    rw [he]
    have hχ : (if n % 2 = 0 then (0 : ℤ) else if n % 8 = 1 ∨ n % 8 = 7 then 1 else -1) = -1 := by
      omega
    rw [hχ]; push_cast; norm_num
  · have hmod : (n : ℤ) ≡ 3 [ZMOD ((4 : ℕ) : ℤ)] := by
      rw [Int.modEq_iff_dvd]; exact ⟨-((n / 4 : ℕ) : ℤ), by push_cast; omega⟩
    have hm := e2pi_mod_eq (m := 4) (by decide) hmod
    have h3 : (3 : ℝ) / 4 = (1 / 4 : ℝ) + (1 / 2 : ℝ) := by norm_num
    have h2 : e2pi ((3 : ℝ) / 4) = -Complex.I := by
      rw [h3, e2pi_add, e2pi_quarter, e2pi_half]; ring
    have he : e2pi ((n : ℝ) / 4) = -Complex.I := by
      simpa [h2] using hm
    rw [he]
    have hχ : (if n % 2 = 0 then (0 : ℤ) else if n % 8 = 1 ∨ n % 8 = 7 then 1 else -1) = 1 := by
      omega
    rw [hχ]; push_cast; norm_num

private lemma four_unit_sum_eval {n : ℕ} [NeZero n] [NeZero (4 * n)]
    (hodd : Odd n) (hsf : Squarefree n) {t : ℝ} (ht : 0 < t)
    (α : ℤ × ℤ) (hα : α.1 % 2 = 1 ∧ α.2 % 2 = 0 ∧ (α.1 - 1 - α.2) % 4 = 0) :
    (∑ u : Fin 4,
      fullGauss n (oddStep u α).1 (oddStep u α).2 *
        (((oddStep u α).1 : ℂ) + ((oddStep u α).2 : ℂ) * Complex.I) *
        Complex.exp (-((Real.pi / (((4 * n : ℕ) : ℝ) ^ 2 * t) : ℝ) : ℂ) *
          (((oddStep u α).1 : ℂ) ^ 2 + ((oddStep u α).2 : ℂ) ^ 2))) =
    (8 * (n : ℂ) * e2pi ((n : ℝ) / 4) * ((jacobiSym 2 n : ℤ) : ℂ)) *
      (((chi n ⟨α.1, α.2⟩ : ℤ) : ℂ) * ((α.1 : ℂ) + (α.2 : ℂ) * Complex.I) *
        Complex.exp (-((Real.pi * (1 / (8 * (n : ℝ) ^ 2 * t)) : ℝ) : ℂ) *
          ((α.1 : ℂ) ^ 2 + (α.2 : ℂ) ^ 2))) := by
  have hchi : chi n ⟨α.1, α.2⟩ = jacobiSym (α.1 ^ 2 + α.2 ^ 2) n := by
    classical
    rw [chi_eq_jacobi_mod_n hodd, if_pos ((dvd_two_add_two_I_iff ⟨α.1, α.2⟩).mpr hα)]
  have hstep_sq : ∀ u : Fin 4,
      (oddStep u α).1 ^ 2 + (oddStep u α).2 ^ 2 = 2 * (α.1 ^ 2 + α.2 ^ 2) := fun u => by
    fin_cases u <;> dsimp [oddStep] <;> ring
  have hstep_even : ∀ u : Fin 4, ((oddStep u α).1 + (oddStep u α).2) % 2 = 0 := fun u => by
    fin_cases u <;> dsimp [oddStep] <;> omega
  have hterm : ∀ u : Fin 4,
      fullGauss n (oddStep u α).1 (oddStep u α).2 *
        (((oddStep u α).1 : ℂ) + ((oddStep u α).2 : ℂ) * Complex.I) *
        Complex.exp (-((Real.pi / (((4 * n : ℕ) : ℝ) ^ 2 * t) : ℝ) : ℂ) *
          (((oddStep u α).1 : ℂ) ^ 2 + ((oddStep u α).2 : ℂ) ^ 2)) =
      (2 * (n : ℂ) * ((jacobiSym 2 n : ℤ) : ℂ) * ((chi n ⟨α.1, α.2⟩ : ℤ) : ℂ) *
        Complex.exp (-((Real.pi * (1 / (8 * (n : ℝ) ^ 2 * t)) : ℝ) : ℂ) *
          ((α.1 : ℂ) ^ 2 + (α.2 : ℂ) ^ 2))) *
      (e2pi ((((n : ℤ) * (oddStep u α).1 : ℤ) : ℝ) / 4) *
        (((oddStep u α).1 : ℂ) + ((oddStep u α).2 : ℂ) * Complex.I)) := fun u => by
    rw [fullGauss_eval hodd hsf, hstep_sq u, jacobiSym.mul_left, ← hchi, e2pi_half_int,
      if_pos (hstep_even u)]
    have hexp_eq :
        Complex.exp (-((Real.pi / (((4 * n : ℕ) : ℝ) ^ 2 * t) : ℝ) : ℂ) *
          (((oddStep u α).1 : ℂ) ^ 2 + ((oddStep u α).2 : ℂ) ^ 2)) =
        Complex.exp (-((Real.pi * (1 / (8 * (n : ℝ) ^ 2 * t)) : ℝ) : ℂ) *
          ((α.1 : ℂ) ^ 2 + (α.2 : ℂ) ^ 2)) := by
      congr 1
      have hsqC : (((oddStep u α).1 : ℂ) ^ 2 + ((oddStep u α).2 : ℂ) ^ 2) =
          2 * ((α.1 : ℂ) ^ 2 + (α.2 : ℂ) ^ 2) := by exact_mod_cast hstep_sq u
      rw [hsqC]
      have hnC : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
      have htC : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
      push_cast
      field_simp [hnC, htC]
      ring
    rw [hexp_eq]; push_cast; ring
  simp_rw [hterm, ← Finset.mul_sum]
  rw [Fin.sum_univ_four]
  have hq := e2pi_quarter_mod_four n hodd
  have h0 : e2pi ((((n : ℤ) * (oddStep 0 α).1 : ℤ) : ℝ) / 4) = e2pi ((n : ℝ) / 4) :=
    (hq _).1 (by dsimp [oddStep]; omega)
  have h1 : e2pi ((((n : ℤ) * (oddStep 1 α).1 : ℤ) : ℝ) / 4) = -e2pi ((n : ℝ) / 4) :=
    (hq _).2 (by dsimp [oddStep]; omega)
  have h2 : e2pi ((((n : ℤ) * (oddStep 2 α).1 : ℤ) : ℝ) / 4) = -e2pi ((n : ℝ) / 4) :=
    (hq _).2 (by dsimp [oddStep]; omega)
  have h3 : e2pi ((((n : ℤ) * (oddStep 3 α).1 : ℤ) : ℝ) / 4) = e2pi ((n : ℝ) / 4) :=
    (hq _).1 (by dsimp [oddStep]; omega)
  rw [h0, h1, h2, h3]
  have hs0 : oddStep 0 α = (α.1 - α.2, α.1 + α.2) := rfl
  have hs1 : oddStep 1 α = (-(α.1 - α.2), -(α.1 + α.2)) := rfl
  have hs2 : oddStep 2 α = (-(α.1 + α.2), α.1 - α.2) := rfl
  have hs3 : oddStep 3 α = (α.1 + α.2, -(α.1 - α.2)) := rfl
  rw [hs0, hs1, hs2, hs3]
  push_cast
  ring

private lemma fullGauss_norm_le {n : ℕ} [NeZero n] [NeZero (4 * n)]
    (hodd : Odd n) (hsf : Squarefree n) (g1 g2 : ℤ) :
    ‖fullGauss n g1 g2‖ ≤ 2 * (n : ℝ) := by
  rw [fullGauss_eval hodd hsf]
  rw [norm_mul, norm_mul, norm_mul, Complex.norm_natCast, Complex.norm_intCast, norm_e2pi, mul_one]
  have hj : |((jacobiSym (g1 ^ 2 + g2 ^ 2) n : ℤ) : ℝ)| ≤ 1 := by
    rcases jacobiSym.trichotomy (g1 ^ 2 + g2 ^ 2) n with h | h | h <;> rw [h] <;> norm_num
  have h1e : ‖(1 : ℂ) + e2pi (((g1 + g2 : ℤ) : ℝ) / 2)‖ ≤ 2 := by
    calc ‖(1 : ℂ) + e2pi (((g1 + g2 : ℤ) : ℝ) / 2)‖
        ≤ ‖(1 : ℂ)‖ + ‖e2pi (((g1 + g2 : ℤ) : ℝ) / 2)‖ := norm_add_le _ _
      _ = 2 := by rw [norm_one, norm_e2pi]; norm_num
  calc (n : ℝ) * |((jacobiSym (g1 ^ 2 + g2 ^ 2) n : ℤ) : ℝ)| *
        ‖(1 : ℂ) + e2pi (((g1 + g2 : ℤ) : ℝ) / 2)‖
      ≤ (n : ℝ) * 1 * 2 := by gcongr
    _ = 2 * (n : ℝ) := by ring

private lemma fullGauss_even_neg {n : ℕ} [NeZero n] [NeZero (4 * n)]
    (hodd : Odd n) (hsf : Squarefree n) {m1 m2 : ℤ} (hm1 : m1 % 2 = 0) (hm2 : m2 % 2 = 0) :
    fullGauss n (-m1) (-m2) = fullGauss n m1 m2 := by
  rw [fullGauss_eval hodd hsf, fullGauss_eval hodd hsf]
  have hsq : (-m1) ^ 2 + (-m2) ^ 2 = m1 ^ 2 + m2 ^ 2 := by ring
  obtain ⟨k, rfl⟩ : ∃ k : ℤ, m1 = 2 * k := ⟨m1 / 2, by omega⟩
  have hq4 : e2pi ((((n : ℤ) * (-(2 * k)) : ℤ) : ℝ) / 4) =
      e2pi ((((n : ℤ) * (2 * k) : ℤ) : ℝ) / 4) := by
    have hmod : (n : ℤ) * (-(2 * k)) ≡ (n : ℤ) * (2 * k) [ZMOD ((4 : ℕ) : ℤ)] := by
      rw [Int.modEq_iff_dvd]; exact ⟨(n : ℤ) * k, by push_cast; ring⟩
    simpa using e2pi_mod_eq (m := 4) (by decide) hmod
  have h2a : (-(2 * k) + -m2) % 2 = 0 := by omega
  have h2b : (2 * k + m2) % 2 = 0 := by omega
  rw [hsq, hq4, e2pi_half_int, e2pi_half_int, if_pos h2a, if_pos h2b]

private lemma tsum_odd_symm_zero {F : ℤ × ℤ → ℂ}
    (hneg : ∀ m : ℤ × ℤ, F (-m.1, -m.2) = -F m) :
    (∑' m : ℤ × ℤ, F m) = 0 := by
  let negE : ℤ × ℤ ≃ ℤ × ℤ :=
    ⟨fun m => (-m.1, -m.2), fun m => (-m.1, -m.2), fun m => by ext <;> simp, fun m => by ext <;> simp⟩
  have hts : (∑' m : ℤ × ℤ, F m) = -(∑' m : ℤ × ℤ, F m) := by
    calc (∑' m : ℤ × ℤ, F m)
        = ∑' m : ℤ × ℤ, F (negE m) := (negE.tsum_eq F).symm
      _ = ∑' m : ℤ × ℤ, -F m := by simp_rw [show ∀ m, F (negE m) = -F m from hneg]
      _ = -(∑' m : ℤ × ℤ, F m) := tsum_neg
  linear_combination hts / 2

private noncomputable def dualTerm (n : ℕ) [NeZero (4 * n)] (t : ℝ) (m : ℤ × ℤ) : ℂ :=
  fullGauss n m.1 m.2 * ((m.1 : ℂ) + (m.2 : ℂ) * Complex.I) *
    Complex.exp (-((Real.pi / (((4 * n : ℕ) : ℝ) ^ 2 * t) : ℝ) : ℂ) *
      ((m.1 : ℂ) ^ 2 + (m.2 : ℂ) ^ 2))

private lemma summable_dualTerm_norm {n : ℕ} [NeZero n] [NeZero (4 * n)]
    (hodd : Odd n) (hsf : Squarefree n) {t : ℝ} (ht : 0 < t) :
    Summable fun m : ℤ × ℤ => ‖dualTerm n t m‖ := by
  have hf_pos : (0 : ℝ) < ((4 * n : ℕ) : ℝ) :=
    Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne (4 * n)))
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun m => ?_)
    ((summable_prod_lin_exp_neg_sq (div_pos Real.pi_pos (mul_pos (pow_pos hf_pos 2) ht))).mul_left (2 * (n : ℝ)))
  dsimp only [dualTerm]
  rw [mul_assoc, norm_mul]
  exact mul_le_mul_of_nonneg_right (fullGauss_norm_le hodd hsf m.1 m.2) (norm_nonneg _)

private lemma tsum_dualTerm_eq_odd {n : ℕ} [NeZero n] [NeZero (4 * n)]
    (hodd : Odd n) (hsf : Squarefree n) {t : ℝ} (ht : 0 < t) :
    (∑' m : ℤ × ℤ, dualTerm n t m) =
      ∑' m : {m : ℤ × ℤ // m.1 % 2 = 1 ∧ m.2 % 2 = 1}, dualTerm n t m.1 := by
  have hF_sum := summable_dualTerm_norm hodd hsf ht
  let Feven : ℤ × ℤ → ℂ := fun m => if m.1 % 2 = 0 ∧ m.2 % 2 = 0 then dualTerm n t m else 0
  let Fodd : ℤ × ℤ → ℂ := fun m => if m.1 % 2 = 1 ∧ m.2 % 2 = 1 then dualTerm n t m else 0
  have hF_split : ∀ m : ℤ × ℤ, dualTerm n t m = Feven m + Fodd m := fun m => by
    dsimp only [Feven, Fodd]
    by_cases he : m.1 % 2 = 0 ∧ m.2 % 2 = 0
    · have ho : ¬ (m.1 % 2 = 1 ∧ m.2 % 2 = 1) := by omega
      rw [if_pos he, if_neg ho, add_zero]
    · by_cases ho : m.1 % 2 = 1 ∧ m.2 % 2 = 1
      · rw [if_neg he, if_pos ho, zero_add]
      · rw [if_neg he, if_neg ho, add_zero]
        have hsum_odd : (m.1 + m.2) % 2 ≠ 0 := by omega
        dsimp only [dualTerm]
        rw [fullGauss_eval hodd hsf, e2pi_half_int, if_neg hsum_odd]
        ring
  have hFeven_sum : Summable Feven := by
    refine Summable.of_norm ?_
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun m => ?_) hF_sum
    dsimp only [Feven]
    split_ifs
    · exact le_rfl
    · rw [norm_zero]; exact norm_nonneg _
  have hFodd_sum : Summable Fodd := by
    refine Summable.of_norm ?_
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun m => ?_) hF_sum
    dsimp only [Fodd]
    split_ifs
    · exact le_rfl
    · rw [norm_zero]; exact norm_nonneg _
  have hFeven_zero : (∑' m : ℤ × ℤ, Feven m) = 0 := by
    refine tsum_odd_symm_zero fun m => ?_
    dsimp only [Feven]
    have hiff : (-m.1) % 2 = 0 ∧ (-m.2) % 2 = 0 ↔ m.1 % 2 = 0 ∧ m.2 % 2 = 0 := by omega
    by_cases he : m.1 % 2 = 0 ∧ m.2 % 2 = 0
    · rw [if_pos (hiff.mpr he), if_pos he]
      dsimp only [dualTerm]
      rw [fullGauss_even_neg hodd hsf he.1 he.2]
      have hcast : (((-m.1 : ℤ) : ℂ) ^ 2 + ((-m.2 : ℤ) : ℂ) ^ 2) =
          (m.1 : ℂ) ^ 2 + (m.2 : ℂ) ^ 2 := by push_cast; ring
      rw [hcast]; push_cast; ring
    · rw [if_neg (mt hiff.mp he), if_neg he, neg_zero]
  have hF_eq_odd : (∑' m : ℤ × ℤ, dualTerm n t m) = ∑' m : ℤ × ℤ, Fodd m := by
    have : (∑' m : ℤ × ℤ, dualTerm n t m) = (∑' m : ℤ × ℤ, Feven m) + (∑' m : ℤ × ℤ, Fodd m) := by
      simp_rw [hF_split]
      exact hFeven_sum.tsum_add hFodd_sum
    rw [this, hFeven_zero, zero_add]
  rw [hF_eq_odd]
  let s : Set (ℤ × ℤ) := {m | m.1 % 2 = 1 ∧ m.2 % 2 = 1}
  change (∑' m : ℤ × ℤ, Fodd m) = ∑' m : s, dualTerm n t m.1
  rw [tsum_subtype s]
  congr 1; ext m
  dsimp only [Fodd]
  by_cases hm : m ∈ s
  · rw [Set.indicator_of_mem hm]; exact if_pos hm
  · rw [Set.indicator_of_notMem hm]; exact if_neg hm

private lemma thetaN_functional_eq {n : ℕ} [NeZero n] [NeZero (4 * n)]
    (hodd : Odd n) (hsf : Squarefree n) (hn8 : n % 8 = 5 ∨ n % 8 = 7) {t : ℝ} (ht : 0 < t) :
    thetaN n t =
      -(1 / (8 * (n : ℂ) ^ 2 * (t : ℂ) ^ 2)) * thetaN n (1 / (8 * (n : ℝ) ^ 2 * t)) := by
  rw [thetaN_eq_dual hodd ht]
  change (-Complex.I / (((4 * n : ℕ) : ℂ) ^ 3 * (t : ℂ) ^ 2)) * (∑' m : ℤ × ℤ, dualTerm n t m) = _
  rw [tsum_dualTerm_eq_odd hodd hsf ht, ← oddEquiv.tsum_eq]
  have hcomp_sum : Summable fun p : {α : ℤ × ℤ // α.1 % 2 = 1 ∧ α.2 % 2 = 0 ∧ (α.1 - 1 - α.2) % 4 = 0} × Fin 4 =>
      dualTerm n t (oddEquiv (p.2, p.1)).1 := by
    have hsub : Summable fun m : {m : ℤ × ℤ // m.1 % 2 = 1 ∧ m.2 % 2 = 1} => dualTerm n t m.1 :=
      ((summable_dualTerm_norm hodd hsf ht).of_norm).subtype _
    have h1 : Summable fun q : Fin 4 × {α : ℤ × ℤ // α.1 % 2 = 1 ∧ α.2 % 2 = 0 ∧ (α.1 - 1 - α.2) % 4 = 0} =>
        dualTerm n t (oddEquiv q).1 :=
      (oddEquiv.summable_iff (f := fun m : {m : ℤ × ℤ // m.1 % 2 = 1 ∧ m.2 % 2 = 1} =>
        dualTerm n t m.1)).mpr hsub
    exact (Equiv.prodComm _ _).summable_iff.mpr h1
  rw [← (Equiv.prodComm _ _).tsum_eq]
  change (-Complex.I / (((4 * n : ℕ) : ℂ) ^ 3 * (t : ℂ) ^ 2)) *
      (∑' p : {α : ℤ × ℤ // α.1 % 2 = 1 ∧ α.2 % 2 = 0 ∧ (α.1 - 1 - α.2) % 4 = 0} × Fin 4,
        dualTerm n t (oddEquiv (p.2, p.1)).1) = _
  rw [hcomp_sum.tsum_prod]
  simp_rw [tsum_fintype]
  have hinner : ∀ α : {α : ℤ × ℤ // α.1 % 2 = 1 ∧ α.2 % 2 = 0 ∧ (α.1 - 1 - α.2) % 4 = 0},
      (∑ u : Fin 4, dualTerm n t (oddEquiv (u, α)).1) =
      (8 * (n : ℂ) * e2pi ((n : ℝ) / 4) * ((jacobiSym 2 n : ℤ) : ℂ)) *
        (((chi n ⟨α.1.1, α.1.2⟩ : ℤ) : ℂ) * ((α.1.1 : ℂ) + (α.1.2 : ℂ) * Complex.I) *
          Complex.exp (-((Real.pi * (1 / (8 * (n : ℝ) ^ 2 * t)) : ℝ) : ℂ) *
            ((α.1.1 : ℂ) ^ 2 + (α.1.2 : ℂ) ^ 2))) := fun α =>
    four_unit_sum_eval hodd hsf ht α.1 α.2
  simp_rw [hinner, tsum_mul_left]
  have hsub_theta : (∑' α : {α : ℤ × ℤ // α.1 % 2 = 1 ∧ α.2 % 2 = 0 ∧ (α.1 - 1 - α.2) % 4 = 0},
      ((chi n ⟨α.1.1, α.1.2⟩ : ℤ) : ℂ) * ((α.1.1 : ℂ) + (α.1.2 : ℂ) * Complex.I) *
        Complex.exp (-((Real.pi * (1 / (8 * (n : ℝ) ^ 2 * t)) : ℝ) : ℂ) *
          ((α.1.1 : ℂ) ^ 2 + (α.1.2 : ℂ) ^ 2))) =
      thetaN n (1 / (8 * (n : ℝ) ^ 2 * t)) := by
    let s : Set (ℤ × ℤ) := {α | α.1 % 2 = 1 ∧ α.2 % 2 = 0 ∧ (α.1 - 1 - α.2) % 4 = 0}
    let g : ℤ × ℤ → ℂ := fun α =>
      ((chi n ⟨α.1, α.2⟩ : ℤ) : ℂ) * ((α.1 : ℂ) + (α.2 : ℂ) * Complex.I) *
        Complex.exp (-((Real.pi * (1 / (8 * (n : ℝ) ^ 2 * t)) : ℝ) : ℂ) *
          ((α.1 : ℂ) ^ 2 + (α.2 : ℂ) ^ 2))
    change (∑' α : s, g α.1) = ∑' α : ℤ × ℤ, g α
    rw [tsum_subtype s g]
    congr 1; ext α
    by_cases hα : α ∈ s
    · rw [Set.indicator_of_mem hα]
    · rw [Set.indicator_of_notMem hα]
      have hchi0 : chi n ⟨α.1, α.2⟩ = 0 := by
        classical
        rw [chi_eq_jacobi_mod_n hodd, if_neg]
        rw [dvd_two_add_two_I_iff]
        exact hα
      dsimp only [g]
      rw [hchi0]; simp
  rw [hsub_theta]
  have hpref : (-Complex.I / (((4 * n : ℕ) : ℂ) ^ 3 * (t : ℂ) ^ 2)) *
      (8 * (n : ℂ) * e2pi ((n : ℝ) / 4) * ((jacobiSym 2 n : ℤ) : ℂ)) =
      -(1 / (8 * (n : ℂ) ^ 2 * (t : ℂ) ^ 2)) := by
    have hroot := root_number_five_or_seven hodd hn8
    have hnC : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
    have htC : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
    have h4n : (((4 * n : ℕ) : ℂ)) = 4 * (n : ℂ) := by push_cast; ring
    rw [h4n]
    calc (-Complex.I / ((4 * (n : ℂ)) ^ 3 * (t : ℂ) ^ 2)) *
          (8 * (n : ℂ) * e2pi ((n : ℝ) / 4) * ((jacobiSym 2 n : ℤ) : ℂ))
        = ((-Complex.I) * e2pi ((n : ℝ) / 4) * ((jacobiSym 2 n : ℤ) : ℂ)) *
          (8 * (n : ℂ) / ((4 * (n : ℂ)) ^ 3 * (t : ℂ) ^ 2)) := by ring
      _ = (-1) * (8 * (n : ℂ) / ((4 * (n : ℂ)) ^ 3 * (t : ℂ) ^ 2)) := by rw [hroot]
      _ = -(1 / (8 * (n : ℂ) ^ 2 * (t : ℂ) ^ 2)) := by field_simp [hnC, htC]; ring
  rw [← mul_assoc, hpref]

/- Section 4A: Lattice Bijection, Regularized Sum I_eps, and Theta Asymptotics -/

private noncomputable def latPt (f : ℝ) (k : ℤ × ℤ) : ℂ :=
  (f : ℂ) * ((k.1 : ℂ) + (k.2 : ℂ) * Complex.I)

private lemma latPt_zero (f : ℝ) : latPt f (0, 0) = 0 := by
  simp [latPt]

private lemma latPt_add (f : ℝ) (k m : ℤ × ℤ) :
    latPt f (k.1 + m.1, k.2 + m.2) = latPt f k + latPt f m := by
  dsimp only [latPt]; push_cast; ring

private lemma latPt_neg (f : ℝ) (k : ℤ × ℤ) :
    latPt f (-k.1, -k.2) = -latPt f k := by
  dsimp only [latPt]; push_cast; ring

private lemma latPt_rot (f : ℝ) (k : ℤ × ℤ) :
    latPt f (-k.2, k.1) = Complex.I * latPt f k := by
  dsimp only [latPt]; push_cast; ring_nf; rw [Complex.I_sq]; ring

private lemma latPt_norm_sq (f : ℝ) (k : ℤ × ℤ) :
    ‖latPt f k‖ ^ 2 = f ^ 2 * ((k.1 : ℝ) ^ 2 + (k.2 : ℝ) ^ 2) := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  have hre : (latPt f k).re = f * (k.1 : ℝ) := by
    simp [latPt]
  have him : (latPt f k).im = f * (k.2 : ℝ) := by
    simp [latPt]
  rw [hre, him]; ring

private lemma latPt_ne_zero {f : ℝ} (hf : 0 < f) {k : ℤ × ℤ} (hk : k ≠ (0, 0)) :
    latPt f k ≠ 0 := by
  intro h0
  have hsq : ‖latPt f k‖ ^ 2 = 0 := by rw [h0, norm_zero, zero_pow two_ne_zero]
  rw [latPt_norm_sq] at hsq
  have hsum : (k.1 : ℝ) ^ 2 + (k.2 : ℝ) ^ 2 = 0 :=
    (mul_eq_zero.mp hsq).resolve_left (pow_ne_zero 2 hf.ne')
  have h1 : (k.1 : ℝ) = 0 := by nlinarith [sq_nonneg (k.1 : ℝ), sq_nonneg (k.2 : ℝ)]
  have h2 : (k.2 : ℝ) = 0 := by nlinarith [sq_nonneg (k.1 : ℝ), sq_nonneg (k.2 : ℝ)]
  have hk1 : k.1 = 0 := by exact_mod_cast h1
  have hk2 : k.2 = 0 := by exact_mod_cast h2
  exact hk (Prod.ext hk1 hk2)

private lemma latPt_mem_span (f : ℝ) (k : ℤ × ℤ) :
    latPt f k ∈ Submodule.span ℤ ({(f : ℂ), (f : ℂ) * Complex.I} : Set ℂ) := by
  have h1 : (f : ℂ) ∈ Submodule.span ℤ ({(f : ℂ), (f : ℂ) * Complex.I} : Set ℂ) :=
    Submodule.subset_span (by simp)
  have h2 : (f : ℂ) * Complex.I ∈ Submodule.span ℤ ({(f : ℂ), (f : ℂ) * Complex.I} : Set ℂ) :=
    Submodule.subset_span (by simp)
  have heq : latPt f k = k.1 • (f : ℂ) + k.2 • ((f : ℂ) * Complex.I) := by
    dsimp only [latPt]; rw [zsmul_eq_mul, zsmul_eq_mul]; ring
  rw [heq]
  exact Submodule.add_mem _ (Submodule.smul_mem _ k.1 h1) (Submodule.smul_mem _ k.2 h2)

private noncomputable def latticeEquiv {f : ℝ} (hf : 0 < f) :
    ℤ × ℤ ≃ Submodule.span ℤ ({(f : ℂ), (f : ℂ) * Complex.I} : Set ℂ) := by
  let toF : ℤ × ℤ → Submodule.span ℤ ({(f : ℂ), (f : ℂ) * Complex.I} : Set ℂ) :=
    fun k => ⟨latPt f k, latPt_mem_span f k⟩
  have hinj : Function.Injective toF := fun k1 k2 h => by
    have hv : latPt f k1 = latPt f k2 := congrArg Subtype.val h
    have hre := congrArg Complex.re hv
    have him := congrArg Complex.im hv
    simp only [latPt, Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.intCast_re, Complex.intCast_im,
      Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_zero, zero_mul, add_zero, zero_add] at hre him
    have hk1R : (k1.1 : ℝ) = (k2.1 : ℝ) := mul_left_cancel₀ hf.ne' hre
    have hk2R : (k1.2 : ℝ) = (k2.2 : ℝ) := mul_left_cancel₀ hf.ne' him
    exact Prod.ext (by exact_mod_cast hk1R) (by exact_mod_cast hk2R)
  have hsurj : Function.Surjective toF := fun ⟨z, hz⟩ => by
    have hex : ∃ k : ℤ × ℤ, latPt f k = z := by
      refine Submodule.span_induction (p := fun w _ => ∃ k : ℤ × ℤ, latPt f k = w)
        ?_ ?_ ?_ ?_ hz
      · intro w hw
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw
        rcases hw with rfl | rfl
        · exact ⟨(1, 0), by simp [latPt]⟩
        · exact ⟨(0, 1), by simp [latPt]⟩
      · exact ⟨(0, 0), latPt_zero f⟩
      · rintro x y _ _ ⟨k1, rfl⟩ ⟨k2, rfl⟩
        exact ⟨(k1.1 + k2.1, k1.2 + k2.2), latPt_add f k1 k2⟩
      · rintro c x _ ⟨k, rfl⟩
        refine ⟨(c * k.1, c * k.2), ?_⟩
        dsimp only [latPt]; rw [zsmul_eq_mul]; push_cast; ring
    obtain ⟨k, hk⟩ := hex
    exact ⟨k, Subtype.ext hk⟩
  exact Equiv.ofBijective toF ⟨hinj, hsurj⟩

private lemma latticeEquiv_apply {f : ℝ} (hf : 0 < f) (k : ℤ × ℤ) :
    ((latticeEquiv hf k : ℂ)) = latPt f k := rfl

private lemma integral_Ioi_exp_neg_mul {a ε : ℝ} (ha : 0 < a) :
    (∫ t in Ioi ε, Real.exp (-a * t)) = Real.exp (-a * ε) / a := by
  let F : ℝ → ℝ := fun t => -Real.exp (-a * t) / a
  have hderiv : ∀ x ∈ Ici ε, HasDerivAt F (Real.exp (-a * x)) x := fun x _ => by
    dsimp only [F]
    have h1 : HasDerivAt (fun t : ℝ => -a * t) (-a) x := by
      simpa using (hasDerivAt_id x).const_mul (-a)
    have h2 : HasDerivAt (fun t : ℝ => Real.exp (-a * t)) (Real.exp (-a * x) * (-a)) x :=
      (Real.hasDerivAt_exp _).comp x h1
    refine ((h2.neg).div_const a).congr_deriv ?_
    field_simp [ha.ne']
  have hlim : Tendsto F atTop (𝓝 0) := by
    have hmul : Tendsto (fun t : ℝ => -a * t) atTop atBot :=
      Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr ha) tendsto_id
    have hexp : Tendsto (fun t : ℝ => Real.exp (-a * t)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp hmul
    simpa [F] using (hexp.neg).div_const a
  have hcont : ContinuousOn (fun t : ℝ => Real.exp (-a * t)) (Ici ε) :=
    (by fun_prop : Continuous fun t : ℝ => Real.exp (-a * t)).continuousOn
  have hi := integral_Ioi_of_hasDerivAt_of_nonneg' hderiv (fun t _ => (Real.exp_pos _).le) hlim
  simpa [F, neg_div] using hi

private lemma integrableOn_Ioi_exp_neg_mul {a ε : ℝ} (ha : 0 < a) :
    IntegrableOn (fun t : ℝ => Real.exp (-a * t)) (Ioi ε) volume := by
  let F : ℝ → ℝ := fun t => -Real.exp (-a * t) / a
  have hderiv : ∀ x ∈ Ici ε, HasDerivAt F (Real.exp (-a * x)) x := fun x _ => by
    dsimp only [F]
    have h1 : HasDerivAt (fun t : ℝ => -a * t) (-a) x := by
      simpa using (hasDerivAt_id x).const_mul (-a)
    have h2 : HasDerivAt (fun t : ℝ => Real.exp (-a * t)) (Real.exp (-a * x) * (-a)) x :=
      (Real.hasDerivAt_exp _).comp x h1
    refine ((h2.neg).div_const a).congr_deriv ?_
    field_simp [ha.ne']
  have hlim : Tendsto F atTop (𝓝 0) := by
    have hmul : Tendsto (fun t : ℝ => -a * t) atTop atBot :=
      Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr ha) tendsto_id
    simpa [F] using ((Real.tendsto_exp_atBot.comp hmul).neg).div_const a
  exact integrableOn_Ioi_deriv_of_nonneg' hderiv (fun t _ => (Real.exp_pos _).le) hlim

private lemma complex_div_norm_sq {w : ℂ} (hw : w ≠ 0) :
    w / ((‖w‖ : ℂ) ^ 2) = (conj w)⁻¹ := by
  have hnsq : ((‖w‖ : ℂ) ^ 2) = w * conj w := by
    rw [← Complex.ofReal_pow, ← Complex.normSq_eq_norm_sq, Complex.mul_conj]
  rw [hnsq, div_mul_eq_div_div, div_self hw, one_div]

private lemma pi_integral_Ioi_point {w : ℂ} (hw : w ≠ 0) (ε : ℝ) :
    (Real.pi : ℂ) * (∫ t in Ioi ε, w * Complex.exp (-((Real.pi * t : ℝ) : ℂ) * (‖w‖ : ℂ) ^ 2)) =
      ((Real.exp (-(Real.pi * ε * ‖w‖ ^ 2)) : ℝ) : ℂ) * (conj w)⁻¹ := by
  have ha : 0 < Real.pi * ‖w‖ ^ 2 := mul_pos Real.pi_pos (sq_pos_of_pos (norm_pos_iff.mpr hw))
  have hrew : ∀ t : ℝ,
      w * Complex.exp (-((Real.pi * t : ℝ) : ℂ) * (‖w‖ : ℂ) ^ 2) =
      w * ((Real.exp (-(Real.pi * ‖w‖ ^ 2) * t) : ℝ) : ℂ) := fun t => by
    congr 1
    rw [Complex.ofReal_exp]
    congr 1; push_cast; ring
  simp_rw [hrew]
  rw [integral_const_mul]
  have hintR : Integrable (fun t : ℝ => Real.exp (-(Real.pi * ‖w‖ ^ 2) * t)) (volume.restrict (Ioi ε)) :=
    integrableOn_Ioi_exp_neg_mul ha
  have hpull : (∫ t in Ioi ε, ((Real.exp (-(Real.pi * ‖w‖ ^ 2) * t) : ℝ) : ℂ)) =
      (((∫ t in Ioi ε, Real.exp (-(Real.pi * ‖w‖ ^ 2) * t)) : ℝ) : ℂ) :=
    Complex.ofRealCLM.integral_comp_comm hintR
  rw [hpull, integral_Ioi_exp_neg_mul ha]
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hnw : (‖w‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_pos_iff.mpr hw).ne'
  rw [← complex_div_norm_sq hw]
  have hexp_eq : -(Real.pi * ‖w‖ ^ 2) * ε = -(Real.pi * ε * ‖w‖ ^ 2) := by ring
  rw [hexp_eq, Complex.ofReal_div]
  push_cast
  field_simp [hpi, hnw]

private noncomputable def Ieps (f : ℝ) (z : ℂ) (ε : ℝ) : ℂ :=
  ∑' k : ℤ × ℤ, ((Real.exp (-(Real.pi * ε * ‖z - latPt f k‖ ^ 2)) : ℝ) : ℂ) * (conj (z - latPt f k))⁻¹

private lemma Ieps_add_latPt (f : ℝ) (z : ℂ) (m : ℤ × ℤ) (ε : ℝ) :
    Ieps f (z + latPt f m) ε = Ieps f z ε := by
  dsimp only [Ieps]
  let e : ℤ × ℤ ≃ ℤ × ℤ :=
    ⟨fun k => (k.1 + m.1, k.2 + m.2), fun k => (k.1 - m.1, k.2 - m.2),
      fun k => by ext <;> dsimp <;> ring, fun k => by ext <;> dsimp <;> ring⟩
  rw [← e.tsum_eq]
  congr 1; ext k
  have hsub : z + latPt f m - latPt f (e k) = z - latPt f k := by
    change z + latPt f m - latPt f (k.1 + m.1, k.2 + m.2) = z - latPt f k
    rw [latPt_add]; ring
  rw [hsub]

private lemma summable_exp_neg_shift_2d {f c : ℝ} (hf : 0 < f) (hc : 0 < c) (z : ℂ) :
    Summable fun k : ℤ × ℤ => Real.exp (-c * ‖z - latPt f k‖ ^ 2) := by
  let α : ℝ := z.re / f
  let β : ℝ := z.im / f
  have hf0 : f ≠ 0 := hf.ne'
  have hnsq : ∀ k : ℤ × ℤ,
      ‖z - latPt f k‖ ^ 2 = f ^ 2 * ((α - (k.1 : ℝ)) ^ 2 + (β - (k.2 : ℝ)) ^ 2) := fun k => by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    have hr : (z - latPt f k).re = f * (α - (k.1 : ℝ)) := by
      simp only [latPt, Complex.sub_re, Complex.mul_re, Complex.add_re, Complex.ofReal_re,
        Complex.ofReal_im, Complex.intCast_re, Complex.intCast_im, Complex.I_re, Complex.I_im,
        mul_zero, mul_one, sub_zero, zero_mul, add_zero, α]
      field_simp [hf0]
    have hi : (z - latPt f k).im = f * (β - (k.2 : ℝ)) := by
      simp only [latPt, Complex.sub_im, Complex.mul_im, Complex.add_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.intCast_re, Complex.intCast_im, Complex.I_re, Complex.I_im,
        mul_zero, mul_one, zero_mul, add_zero, zero_add, β]
      field_simp [hf0]
    rw [hr, hi]; ring
  have hcf : 0 < c * f ^ 2 := mul_pos hc (pow_pos hf 2)
  have h1 : Summable fun m : ℤ => Real.exp (-(c * f ^ 2 / 2) * (m : ℝ) ^ 2) := by
    refine (summable_int_pow_exp_neg_sq (half_pos hcf) 0).congr fun m => ?_
    rw [pow_zero, one_mul]
  have hprod := summable_prod_mul_real h1 h1 (fun _ => (Real.exp_pos _).le) (fun _ => (Real.exp_pos _).le)
  let C : ℝ := Real.exp (c * f ^ 2 * |α| ^ 2) * Real.exp (c * f ^ 2 * |β| ^ 2)
  have hdom : Summable fun k : ℤ × ℤ =>
      C * (Real.exp (-(c * f ^ 2 / 2) * (k.1 : ℝ) ^ 2) * Real.exp (-(c * f ^ 2 / 2) * (k.2 : ℝ) ^ 2)) :=
    hprod.mul_left C
  have hle : ∀ k : ℤ × ℤ, Real.exp (-c * ‖z - latPt f k‖ ^ 2) ≤
      C * (Real.exp (-(c * f ^ 2 / 2) * (k.1 : ℝ) ^ 2) * Real.exp (-(c * f ^ 2 / 2) * (k.2 : ℝ) ^ 2)) := fun k => by
    rw [hnsq k, show -c * (f ^ 2 * ((α - (k.1 : ℝ)) ^ 2 + (β - (k.2 : ℝ)) ^ 2)) =
      -(c * f ^ 2) * (α - (k.1 : ℝ)) ^ 2 + -(c * f ^ 2) * (β - (k.2 : ℝ)) ^ 2 by ring, Real.exp_add]
    have ha := exp_neg_sq_shift_le hcf (le_rfl : |α| ≤ |α|) k.1
    have hb := exp_neg_sq_shift_le hcf (le_rfl : |β| ≤ |β|) k.2
    have hmul := mul_le_mul ha hb (Real.exp_pos _).le
      (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
    refine hmul.trans_eq ?_
    dsimp only [C]; ring
  exact Summable.of_nonneg_of_le (fun _ => (Real.exp_pos _).le) hle hdom

private lemma exists_pos_lower_bound_latPt {f : ℝ} (hf : 0 < f) {z : ℂ}
    (hz : ∀ k : ℤ × ℤ, z - latPt f k ≠ 0) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ k : ℤ × ℤ, δ ≤ ‖z - latPt f k‖ := by
  let R : ℤ := ⌈(‖z‖ + 1) / f⌉ + 1
  let S : Finset (ℤ × ℤ) := Finset.Icc (-R) R ×ˢ Finset.Icc (-R) R
  have hS_ne : S.Nonempty := ⟨(0, 0), by
    have hR : 0 ≤ R := by
      have h0 : 0 ≤ (‖z‖ + 1) / f := div_nonneg (by linarith [norm_nonneg z]) hf.le
      have : (0 : ℤ) ≤ ⌈(‖z‖ + 1) / f⌉ := Int.ceil_nonneg h0
      dsimp only [R]; omega
    simp only [S, Finset.mem_product, Finset.mem_Icc]; omega⟩
  let m0 : ℝ := S.inf' hS_ne (fun k => ‖z - latPt f k‖)
  have hm0_pos : 0 < m0 := by
    rw [Finset.lt_inf'_iff]
    intro k _
    exact norm_pos_iff.mpr (hz k)
  refine ⟨min 1 m0, lt_min zero_lt_one hm0_pos, fun k => ?_⟩
  by_cases hk : k ∈ S
  · exact (min_le_right 1 m0).trans (Finset.inf'_le _ hk)
  · refine (min_le_left 1 m0).trans ?_
    have hbig : (R : ℝ) < |(k.1 : ℝ)| ∨ (R : ℝ) < |(k.2 : ℝ)| := by
      simp only [S, Finset.mem_product, Finset.mem_Icc, not_and_or, not_le] at hk
      rcases hk with (h | h) | (h | h)
      · left
        have h1 : (R : ℝ) < -(k.1 : ℝ) := by exact_mod_cast (by omega : R < -k.1)
        exact h1.trans_le (neg_le_abs _)
      · left
        have h1 : (R : ℝ) < (k.1 : ℝ) := by exact_mod_cast h
        exact h1.trans_le (le_abs_self _)
      · right
        have h1 : (R : ℝ) < -(k.2 : ℝ) := by exact_mod_cast (by omega : R < -k.2)
        exact h1.trans_le (neg_le_abs _)
      · right
        have h1 : (R : ℝ) < (k.2 : ℝ) := by exact_mod_cast h
        exact h1.trans_le (le_abs_self _)
    have hRge : (‖z‖ + 1) / f ≤ (R : ℝ) := by
      have hceil : (‖z‖ + 1) / f ≤ (⌈(‖z‖ + 1) / f⌉ : ℝ) := Int.le_ceil _
      have h1 : (⌈(‖z‖ + 1) / f⌉ : ℝ) + 1 = (R : ℝ) := by dsimp only [R]; push_cast; ring
      linarith
    have hlat_ge : ‖z‖ + 1 ≤ ‖latPt f k‖ := by
      have hsq : (‖z‖ + 1) ^ 2 ≤ ‖latPt f k‖ ^ 2 := by
        rw [latPt_norm_sq]
        have hge : ‖z‖ + 1 ≤ f * (R : ℝ) := by linarith [(div_le_iff₀ hf).mp hRge]
        have hmax : (R : ℝ) ^ 2 ≤ (k.1 : ℝ) ^ 2 + (k.2 : ℝ) ^ 2 := by
          have hR0 : 0 ≤ (R : ℝ) := le_trans (div_nonneg (by linarith [norm_nonneg z]) hf.le) hRge
          rcases hbig with h1 | h2
          · have : (R : ℝ) ^ 2 ≤ |(k.1 : ℝ)| ^ 2 := sq_le_sq' (by linarith) h1.le
            rw [sq_abs] at this; linarith [sq_nonneg (k.2 : ℝ)]
          · have : (R : ℝ) ^ 2 ≤ |(k.2 : ℝ)| ^ 2 := sq_le_sq' (by linarith) h2.le
            rw [sq_abs] at this; linarith [sq_nonneg (k.1 : ℝ)]
        have hfr : (‖z‖ + 1) ^ 2 ≤ (f * (R : ℝ)) ^ 2 :=
          sq_le_sq' (by linarith [norm_nonneg z]) hge
        have hfr2 : (f * (R : ℝ)) ^ 2 = f ^ 2 * (R : ℝ) ^ 2 := by ring
        nlinarith [sq_nonneg f]
      nlinarith [norm_nonneg z, norm_nonneg (latPt f k)]
    have htri := norm_sub_norm_le (latPt f k) z
    rw [norm_sub_rev] at htri
    linarith

private lemma integral_Ioi_lattice_theta {f ε : ℝ} (hf : 0 < f) (hε : 0 < ε) {z : ℂ}
    (hz : ∀ k : ℤ × ℤ, z - latPt f k ≠ 0) :
    (Real.pi : ℂ) * (∫ t in Ioi ε,
      ∑' k : ℤ × ℤ, (z - latPt f k) *
        Complex.exp (-((Real.pi * t : ℝ) : ℂ) * (‖z - latPt f k‖ : ℂ) ^ 2)) =
    Ieps f z ε := by
  obtain ⟨δ, hδ_pos, hδ⟩ := exists_pos_lower_bound_latPt hf hz
  have hterm_int : ∀ k : ℤ × ℤ,
      Integrable (fun t : ℝ => (z - latPt f k) *
        Complex.exp (-((Real.pi * t : ℝ) : ℂ) * (‖z - latPt f k‖ : ℂ) ^ 2))
        (volume.restrict (Ioi ε)) := fun k => by
    have ha : 0 < Real.pi * ‖z - latPt f k‖ ^ 2 :=
      mul_pos Real.pi_pos (sq_pos_of_pos (norm_pos_iff.mpr (hz k)))
    have hreal := (integrableOn_Ioi_exp_neg_mul (ε := ε) ha).const_mul ‖z - latPt f k‖
    refine hreal.mono' (by fun_prop) (Filter.Eventually.of_forall fun t => ?_)
    rw [norm_mul]
    have hexp : Complex.exp (-((Real.pi * t : ℝ) : ℂ) * (‖z - latPt f k‖ : ℂ) ^ 2) =
        ((Real.exp (-(Real.pi * ‖z - latPt f k‖ ^ 2) * t) : ℝ) : ℂ) := by
      rw [Complex.ofReal_exp]; congr 1; push_cast; ring
    rw [hexp, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  have hterm_norm : Summable fun k : ℤ × ℤ =>
      ∫ t in Ioi ε, ‖(z - latPt f k) *
        Complex.exp (-((Real.pi * t : ℝ) : ℂ) * (‖z - latPt f k‖ : ℂ) ^ 2)‖ := by
    have hdom := (summable_exp_neg_shift_2d hf (mul_pos Real.pi_pos hε) z).mul_left (Real.pi * δ)⁻¹
    have heval : ∀ k : ℤ × ℤ,
        (∫ t in Ioi ε, ‖(z - latPt f k) *
          Complex.exp (-((Real.pi * t : ℝ) : ℂ) * (‖z - latPt f k‖ : ℂ) ^ 2)‖) =
        Real.exp (-(Real.pi * ε) * ‖z - latPt f k‖ ^ 2) / (Real.pi * ‖z - latPt f k‖) := fun k => by
      have ha : 0 < Real.pi * ‖z - latPt f k‖ ^ 2 :=
        mul_pos Real.pi_pos (sq_pos_of_pos (norm_pos_iff.mpr (hz k)))
      have hrew : ∀ t : ℝ,
          ‖(z - latPt f k) * Complex.exp (-((Real.pi * t : ℝ) : ℂ) * (‖z - latPt f k‖ : ℂ) ^ 2)‖ =
          ‖z - latPt f k‖ * Real.exp (-(Real.pi * ‖z - latPt f k‖ ^ 2) * t) := fun t => by
        rw [norm_mul]
        have hexp : Complex.exp (-((Real.pi * t : ℝ) : ℂ) * (‖z - latPt f k‖ : ℂ) ^ 2) =
            ((Real.exp (-(Real.pi * ‖z - latPt f k‖ ^ 2) * t) : ℝ) : ℂ) := by
          rw [Complex.ofReal_exp]; congr 1; push_cast; ring
        rw [hexp, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      simp_rw [hrew, integral_const_mul, integral_Ioi_exp_neg_mul ha]
      have hnw : ‖z - latPt f k‖ ≠ 0 := (norm_pos_iff.mpr (hz k)).ne'
      have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
      rw [show -(Real.pi * ‖z - latPt f k‖ ^ 2) * ε = -(Real.pi * ε) * ‖z - latPt f k‖ ^ 2 by ring]
      field_simp [hnw, hpi]
    simp_rw [heval]
    have hle : ∀ k : ℤ × ℤ,
        Real.exp (-(Real.pi * ε) * ‖z - latPt f k‖ ^ 2) / (Real.pi * ‖z - latPt f k‖) ≤
        (Real.pi * δ)⁻¹ * Real.exp (-(Real.pi * ε) * ‖z - latPt f k‖ ^ 2) := fun k => by
      rw [div_eq_inv_mul]
      refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
      exact inv_anti₀ (mul_pos Real.pi_pos hδ_pos) (mul_le_mul_of_nonneg_left (hδ k) Real.pi_pos.le)
    exact Summable.of_nonneg_of_le
      (fun k => div_nonneg (Real.exp_pos _).le (mul_pos Real.pi_pos (norm_pos_iff.mpr (hz k))).le)
      hle hdom
  rw [← integral_tsum_of_summable_integral_norm hterm_int hterm_norm, ← tsum_mul_left]
  dsimp only [Ieps]
  congr 1; ext k
  exact pi_integral_Ioi_point (hz k) ε

private lemma tendsto_theta0_zero_scaled {f : ℝ} (hf : 0 < f) :
    Tendsto (fun ε : ℝ => ((Real.sqrt ε : ℝ) : ℂ) * theta0 (ε * f ^ 2) 0)
      (𝓝[>] 0) (𝓝 (((f⁻¹ : ℝ) : ℂ))) := by
  let F : ℝ → ℤ → ℂ := fun ε m =>
    Complex.exp (-((Real.pi / (ε * f ^ 2) : ℝ) : ℂ) * (m : ℂ) ^ 2)
  let limF : ℤ → ℂ := fun m => if m = 0 then 1 else 0
  have hbound_sum : Summable fun m : ℤ => Real.exp (-(Real.pi / f ^ 2) * (m : ℝ) ^ 2) := by
    refine (summable_int_pow_exp_neg_sq (div_pos Real.pi_pos (pow_pos hf 2)) 0).congr fun m => ?_
    rw [pow_zero, one_mul]
  have hIoo : Ioo (0 : ℝ) 1 ∈ 𝓝[>] (0 : ℝ) := Ioo_mem_nhdsGT zero_lt_one
  have hbound : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ m : ℤ,
      ‖F ε m‖ ≤ Real.exp (-(Real.pi / f ^ 2) * (m : ℝ) ^ 2) := by
    filter_upwards [hIoo] with ε hε m
    dsimp only [F]
    rw [cexp_neg_int_sq, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    apply Real.exp_le_exp.mpr
    have hdiv : Real.pi / f ^ 2 ≤ Real.pi / (ε * f ^ 2) := by
      rw [div_le_div_iff₀ (pow_pos hf 2) (mul_pos hε.1 (pow_pos hf 2))]
      have h1 : ε * f ^ 2 ≤ f ^ 2 := by nlinarith [pow_pos hf 2, hε.2]
      nlinarith [Real.pi_pos]
    nlinarith [sq_nonneg (m : ℝ)]
  have hlim_m : ∀ m : ℤ, Tendsto (fun ε : ℝ => F ε m) (𝓝[>] 0) (𝓝 (limF m)) := fun m => by
    by_cases hm : m = 0
    · subst hm
      simp only [F, limF, Int.cast_zero, zero_pow two_ne_zero, mul_zero, Complex.exp_zero, if_true]
      exact tendsto_const_nhds
    · simp only [F, limF, if_neg hm]
      have hm2 : (0 : ℝ) < (m : ℝ) ^ 2 := sq_pos_of_ne_zero (Int.cast_ne_zero.mpr hm)
      have hc : 0 < Real.pi * (m : ℝ) ^ 2 / f ^ 2 := div_pos (mul_pos Real.pi_pos hm2) (pow_pos hf 2)
      have hinv : Tendsto (fun ε : ℝ => ε⁻¹) (𝓝[>] 0) atTop := tendsto_inv_nhdsGT_zero
      have harg : Tendsto (fun ε : ℝ => -(Real.pi * (m : ℝ) ^ 2 / f ^ 2) * ε⁻¹) (𝓝[>] 0) atBot :=
        Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hc) hinv
      have hreal : Tendsto (fun ε : ℝ => Real.exp (-(Real.pi * (m : ℝ) ^ 2 / f ^ 2) * ε⁻¹)) (𝓝[>] 0) (𝓝 0) :=
        Real.tendsto_exp_atBot.comp harg
      have hC : Tendsto (fun ε : ℝ => ((Real.exp (-(Real.pi * (m : ℝ) ^ 2 / f ^ 2) * ε⁻¹) : ℝ) : ℂ))
          (𝓝[>] 0) (𝓝 0) := by
        have := (Complex.continuous_ofReal.tendsto 0).comp hreal
        rw [Complex.ofReal_zero] at this
        exact this
      refine hC.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
      rw [cexp_neg_int_sq]; congr 2; field_simp [hf.ne', hε.ne']
  have htsum_lim := tendsto_tsum_of_bound hbound_sum hbound hlim_m
  have hlim_val : (∑' m : ℤ, limF m) = 1 := by
    dsimp only [limF]; rw [tsum_ite_eq]
  rw [hlim_val] at htsum_lim
  have hmul : Tendsto (fun ε : ℝ => (((f⁻¹ : ℝ) : ℂ)) * ∑' m : ℤ, F ε m) (𝓝[>] 0) (𝓝 (((f⁻¹ : ℝ) : ℂ))) := by
    simpa using htsum_lim.const_mul (((f⁻¹ : ℝ) : ℂ))
  refine hmul.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  rw [poisson_theta0 (mul_pos hε (pow_pos hf 2)) 0]
  have hsqrt : Real.sqrt (ε * f ^ 2) = Real.sqrt ε * f := by
    rw [Real.sqrt_mul hε.le, Real.sqrt_sq hf.le]
  have hsq_ne : (Real.sqrt ε : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hε).ne'
  have hfC : (f : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hf.ne'
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one]
  rw [hsqrt, mul_inv, Complex.ofReal_mul, ← mul_assoc]
  have hcancel : (Real.sqrt ε : ℂ) * ((((Real.sqrt ε)⁻¹ : ℝ) : ℂ) * (((f⁻¹ : ℝ) : ℂ))) = (((f⁻¹ : ℝ) : ℂ)) := by
    push_cast; field_simp [hsq_ne, hfC]
  rw [hcancel]

private lemma inv_latPt_exp_row_le {f c : ℝ} (hf : 0 < f) (hc : 0 < c) (a : ℤ) :
    (∑' b : ℤ, if |b| ≤ |a| then
        (if (a, b) = (0, 0) then (0 : ℝ) else ‖latPt f (a, b)‖⁻¹ * Real.exp (-c * ‖latPt f (a, b)‖ ^ 2))
      else 0) ≤
    (3 / f) * Real.exp (-(c * f ^ 2) * (a : ℝ) ^ 2) := by
  by_cases ha : a = 0
  · subst ha
    have hz : ∀ b : ℤ,
        (if |b| ≤ |(0 : ℤ)| then
          (if ((0 : ℤ), b) = (0, 0) then (0 : ℝ) else ‖latPt f (0, b)‖⁻¹ * Real.exp (-c * ‖latPt f (0, b)‖ ^ 2))
        else 0) = 0 := fun b => by
      by_cases hb : |b| ≤ |(0 : ℤ)|
      · have hb0 : b = 0 := by simp at hb; exact hb
        subst hb0; simp
      · rw [if_neg hb]
    simp_rw [hz, tsum_zero]
    exact mul_nonneg (div_nonneg (by norm_num) hf.le) (Real.exp_pos _).le
  · let S : Finset ℤ := Finset.Icc (-|a|) |a|
    have hfin : (∑' b : ℤ, if |b| ≤ |a| then
        (if (a, b) = (0, 0) then (0 : ℝ) else ‖latPt f (a, b)‖⁻¹ * Real.exp (-c * ‖latPt f (a, b)‖ ^ 2))
      else 0) =
      ∑ b ∈ S, if |b| ≤ |a| then
        (if (a, b) = (0, 0) then (0 : ℝ) else ‖latPt f (a, b)‖⁻¹ * Real.exp (-c * ‖latPt f (a, b)‖ ^ 2))
      else 0 := by
      refine tsum_eq_sum fun b hb => ?_
      rw [if_neg]
      intro hle
      apply hb
      simp only [S, Finset.mem_Icc]
      exact abs_le.mp hle
    rw [hfin]
    have hterm_le : ∀ b ∈ S,
        (if |b| ≤ |a| then
          (if (a, b) = (0, 0) then (0 : ℝ) else ‖latPt f (a, b)‖⁻¹ * Real.exp (-c * ‖latPt f (a, b)‖ ^ 2))
        else 0) ≤
        (f * |(a : ℝ)|)⁻¹ * Real.exp (-(c * f ^ 2) * (a : ℝ) ^ 2) := fun b _ => by
      split_ifs with h1 h2
      · exact mul_nonneg (inv_nonneg.mpr (mul_nonneg hf.le (abs_nonneg _))) (Real.exp_pos _).le
      · have hnorm_ge : f * |(a : ℝ)| ≤ ‖latPt f (a, b)‖ := by
          have hsq : (f * |(a : ℝ)|) ^ 2 ≤ ‖latPt f (a, b)‖ ^ 2 := by
            rw [latPt_norm_sq, mul_pow, sq_abs]
            dsimp
            nlinarith [sq_nonneg f, sq_nonneg (b : ℝ)]
          nlinarith [norm_nonneg (latPt f (a, b)), mul_nonneg hf.le (abs_nonneg (a : ℝ))]
        have ha_pos : 0 < |(a : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr ha)
        have hinv : ‖latPt f (a, b)‖⁻¹ ≤ (f * |(a : ℝ)|)⁻¹ :=
          inv_anti₀ (mul_pos hf ha_pos) hnorm_ge
        have hexp : Real.exp (-c * ‖latPt f (a, b)‖ ^ 2) ≤ Real.exp (-(c * f ^ 2) * (a : ℝ) ^ 2) := by
          apply Real.exp_le_exp.mpr
          rw [latPt_norm_sq]
          dsimp
          have hcf0 : 0 ≤ c * f ^ 2 := mul_nonneg hc.le (sq_nonneg f)
          nlinarith [sq_nonneg (b : ℝ)]
        exact mul_le_mul hinv hexp (Real.exp_pos _).le (inv_nonneg.mpr (mul_nonneg hf.le ha_pos.le))
      · exact mul_nonneg (inv_nonneg.mpr (mul_nonneg hf.le (abs_nonneg _))) (Real.exp_pos _).le
    calc (∑ b ∈ S, if |b| ≤ |a| then
            (if (a, b) = (0, 0) then (0 : ℝ) else ‖latPt f (a, b)‖⁻¹ * Real.exp (-c * ‖latPt f (a, b)‖ ^ 2))
          else 0)
        ≤ ∑ _b ∈ S, (f * |(a : ℝ)|)⁻¹ * Real.exp (-(c * f ^ 2) * (a : ℝ) ^ 2) :=
          Finset.sum_le_sum hterm_le
      _ = (S.card : ℝ) * ((f * |(a : ℝ)|)⁻¹ * Real.exp (-(c * f ^ 2) * (a : ℝ) ^ 2)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (3 * |(a : ℝ)|) * ((f * |(a : ℝ)|)⁻¹ * Real.exp (-(c * f ^ 2) * (a : ℝ) ^ 2)) := by
          have hcard : (S.card : ℝ) ≤ 3 * |(a : ℝ)| := by
            have h1 : (S.card : ℤ) = 2 * |a| + 1 := by
              dsimp only [S]
              rw [Int.card_Icc]
              have : 0 ≤ |a| := abs_nonneg a
              omega
            have h2 : (1 : ℤ) ≤ |a| := Int.one_le_abs ha
            have h3 : (S.card : ℤ) ≤ 3 * |a| := by omega
            have h3R : (S.card : ℝ) ≤ 3 * ((|a| : ℤ) : ℝ) := by exact_mod_cast h3
            simpa [Int.cast_abs] using h3R
          exact mul_le_mul_of_nonneg_right hcard
            (mul_nonneg (inv_nonneg.mpr (mul_nonneg hf.le (abs_nonneg _))) (Real.exp_pos _).le)
      _ = (3 / f) * Real.exp (-(c * f ^ 2) * (a : ℝ) ^ 2) := by
          have ha0 : |(a : ℝ)| ≠ 0 := (abs_pos.mpr (Int.cast_ne_zero.mpr ha)).ne'
          field_simp [hf.ne', ha0]

private noncomputable def invLatExp (f c : ℝ) (k : ℤ × ℤ) : ℝ :=
  if k = (0, 0) then 0 else ‖latPt f k‖⁻¹ * Real.exp (-c * ‖latPt f k‖ ^ 2)

private lemma invLatExp_nonneg (f c : ℝ) (k : ℤ × ℤ) : 0 ≤ invLatExp f c k := by
  dsimp only [invLatExp]; split_ifs
  · exact le_rfl
  · exact mul_nonneg (inv_nonneg.mpr (norm_nonneg _)) (Real.exp_pos _).le

private lemma invLatExp_summable {f c : ℝ} (hf : 0 < f) (hc : 0 < c) :
    Summable (invLatExp f c) := by
  have h2D : Summable fun k : ℤ × ℤ => Real.exp (-c * ‖latPt f k‖ ^ 2) := by
    refine (summable_exp_neg_shift_2d hf hc 0).congr fun k => ?_
    rw [zero_sub, norm_neg]
  have hle : ∀ k : ℤ × ℤ, invLatExp f c k ≤ f⁻¹ * Real.exp (-c * ‖latPt f k‖ ^ 2) := fun k => by
    dsimp only [invLatExp]
    by_cases hk : k = (0, 0)
    · rw [if_pos hk]; exact mul_nonneg (inv_nonneg.mpr hf.le) (Real.exp_pos _).le
    · rw [if_neg hk]
      refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
      have h1 : f ≤ ‖latPt f k‖ := by
        have hsq : f ^ 2 ≤ ‖latPt f k‖ ^ 2 := by
          rw [latPt_norm_sq]
          have hge1 : (1 : ℝ) ≤ (k.1 : ℝ) ^ 2 + (k.2 : ℝ) ^ 2 := by
            have hne : k.1 ≠ 0 ∨ k.2 ≠ 0 := by
              by_contra h
              exact hk (Prod.ext (by_contra fun h1 => h (Or.inl h1))
                (by_contra fun h2 => h (Or.inr h2)))
            rcases hne with h1 | h2
            · have habs : (1 : ℤ) ≤ |k.1| := Int.one_le_abs h1
              have hsq1 : (1 : ℤ) ≤ k.1 ^ 2 := by rw [← sq_abs]; nlinarith
              have h1R : (1 : ℝ) ≤ (k.1 : ℝ) ^ 2 := by exact_mod_cast hsq1
              linarith [sq_nonneg (k.2 : ℝ)]
            · have habs : (1 : ℤ) ≤ |k.2| := Int.one_le_abs h2
              have hsq2 : (1 : ℤ) ≤ k.2 ^ 2 := by rw [← sq_abs]; nlinarith
              have h2R : (1 : ℝ) ≤ (k.2 : ℝ) ^ 2 := by exact_mod_cast hsq2
              linarith [sq_nonneg (k.1 : ℝ)]
          nlinarith [sq_nonneg f]
        nlinarith [norm_nonneg (latPt f k)]
      exact inv_anti₀ hf h1
  exact Summable.of_nonneg_of_le (invLatExp_nonneg f c) hle (h2D.mul_left f⁻¹)

private lemma inv_latPt_exp_sum_le {f c : ℝ} (hf : 0 < f) (hc : 0 < c) :
    (∑' k : ℤ × ℤ, if k = (0, 0) then (0 : ℝ) else ‖latPt f k‖⁻¹ * Real.exp (-c * ‖latPt f k‖ ^ 2)) ≤
      (6 / f) * ∑' a : ℤ, Real.exp (-(c * f ^ 2) * (a : ℝ) ^ 2) := by
  change (∑' k : ℤ × ℤ, invLatExp f c k) ≤ _
  have h1D : Summable fun a : ℤ => Real.exp (-(c * f ^ 2) * (a : ℝ) ^ 2) := by
    refine (summable_int_pow_exp_neg_sq (mul_pos hc (pow_pos hf 2)) 0).congr fun a => ?_
    rw [pow_zero, one_mul]
  have hg_sum : Summable (invLatExp f c) := invLatExp_summable hf hc
  let gA : ℤ × ℤ → ℝ := fun k => if |k.2| ≤ |k.1| then invLatExp f c k else 0
  let gB : ℤ × ℤ → ℝ := fun k => if |k.1| < |k.2| then invLatExp f c k else 0
  have hgA_nn : ∀ k, 0 ≤ gA k := fun k => by
    dsimp only [gA]; split_ifs; exact invLatExp_nonneg f c k; exact le_rfl
  have hgB_nn : ∀ k, 0 ≤ gB k := fun k => by
    dsimp only [gB]; split_ifs; exact invLatExp_nonneg f c k; exact le_rfl
  have hgA_sum : Summable gA :=
    Summable.of_nonneg_of_le hgA_nn
      (fun k => by dsimp only [gA]; split_ifs; exact le_rfl; exact invLatExp_nonneg f c k) hg_sum
  have hgB_sum : Summable gB :=
    Summable.of_nonneg_of_le hgB_nn
      (fun k => by dsimp only [gB]; split_ifs; exact le_rfl; exact invLatExp_nonneg f c k) hg_sum
  have hsplit : (∑' k : ℤ × ℤ, invLatExp f c k) = (∑' k : ℤ × ℤ, gA k) + (∑' k : ℤ × ℤ, gB k) := by
    rw [← hgA_sum.tsum_add hgB_sum]
    congr 1; ext k
    dsimp only [gA, gB]
    by_cases h : |k.2| ≤ |k.1|
    · rw [if_pos h, if_neg (not_lt.mpr h), add_zero]
    · rw [if_neg h, if_pos (not_le.mp h), zero_add]
  have hA_le : (∑' k : ℤ × ℤ, gA k) ≤ (3 / f) * ∑' a : ℤ, Real.exp (-(c * f ^ 2) * (a : ℝ) ^ 2) := by
    rw [hgA_sum.tsum_prod, ← tsum_mul_left]
    have hrow : ∀ a : ℤ, (∑' b : ℤ, gA (a, b)) ≤ (3 / f) * Real.exp (-(c * f ^ 2) * (a : ℝ) ^ 2) :=
      fun a => inv_latPt_exp_row_le hf hc a
    have hsum_row : Summable fun a : ℤ => ∑' b : ℤ, gA (a, b) :=
      Summable.of_nonneg_of_le (fun a => tsum_nonneg fun b => hgA_nn (a, b)) hrow (h1D.mul_left (3 / f))
    exact Summable.tsum_le_tsum hrow hsum_row (h1D.mul_left (3 / f))
  have hB_le : (∑' k : ℤ × ℤ, gB k) ≤ (3 / f) * ∑' a : ℤ, Real.exp (-(c * f ^ 2) * (a : ℝ) ^ 2) := by
    let sw : ℤ × ℤ ≃ ℤ × ℤ :=
      ⟨fun k => (k.2, k.1), fun k => (k.2, k.1), fun _ => rfl, fun _ => rfl⟩
    have hsw : (∑' k : ℤ × ℤ, gB k) = ∑' k : ℤ × ℤ, gB (sw k) := (sw.tsum_eq gB).symm
    rw [hsw]
    have hle_AB : ∀ k : ℤ × ℤ, gB (sw k) ≤ gA k := fun k => by
      rcases k with ⟨a, b⟩
      change (if |b| < |a| then invLatExp f c (b, a) else 0) ≤ if |b| ≤ |a| then invLatExp f c (a, b) else 0
      have hsym : invLatExp f c (b, a) = invLatExp f c (a, b) := by
        dsimp only [invLatExp]
        have hiff : (b, a) = (0, 0) ↔ (a, b) = (0, 0) := by simp [and_comm]
        by_cases hk : (a, b) = (0, 0)
        · rw [if_pos (hiff.mpr hk), if_pos hk]
        · rw [if_neg (mt hiff.mp hk), if_neg hk]
          have hnsq : ‖latPt f (b, a)‖ ^ 2 = ‖latPt f (a, b)‖ ^ 2 := by
            rw [latPt_norm_sq, latPt_norm_sq]; dsimp; ring
          have hn : ‖latPt f (b, a)‖ = ‖latPt f (a, b)‖ := by
            nlinarith [norm_nonneg (latPt f (b, a)), norm_nonneg (latPt f (a, b))]
          rw [hn]
      by_cases h : |b| < |a|
      · rw [if_pos h, if_pos h.le, hsym]
      · rw [if_neg h]; split_ifs; exact invLatExp_nonneg f c (a, b); exact le_rfl
    have hsw_sum : Summable fun k : ℤ × ℤ => gB (sw k) :=
      Summable.of_nonneg_of_le (fun k => hgB_nn (sw k)) hle_AB hgA_sum
    exact (Summable.tsum_le_tsum hle_AB hsw_sum hgA_sum).trans hA_le
  rw [hsplit]
  calc (∑' k : ℤ × ℤ, gA k) + (∑' k : ℤ × ℤ, gB k)
      ≤ (3 / f) * (∑' a : ℤ, Real.exp (-(c * f ^ 2) * (a : ℝ) ^ 2)) +
        (3 / f) * (∑' a : ℤ, Real.exp (-(c * f ^ 2) * (a : ℝ) ^ 2)) := add_le_add hA_le hB_le
    _ = (6 / f) * (∑' a : ℤ, Real.exp (-(c * f ^ 2) * (a : ℝ) ^ 2)) := by ring

private lemma tendsto_eps_mul_inv_latPt_exp {f c0 : ℝ} (hf : 0 < f) (hc0 : 0 < c0) :
    Tendsto (fun ε : ℝ =>
      ε * ∑' k : ℤ × ℤ, if k = (0, 0) then (0 : ℝ) else
        ‖latPt f k‖⁻¹ * Real.exp (-(c0 * ε) * ‖latPt f k‖ ^ 2))
      (𝓝[>] 0) (𝓝 0) := by
  have hsqrt_lim : Tendsto (fun ε : ℝ => Real.sqrt ε) (𝓝[>] 0) (𝓝 0) := by
    simpa using (Real.continuous_sqrt.tendsto 0).mono_left nhdsWithin_le_nhds
  have hscale : Tendsto (fun ε : ℝ => (c0 / Real.pi) * ε) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have h1 : Tendsto (fun ε : ℝ => (c0 / Real.pi) * ε) (𝓝 0) (𝓝 0) := by
        simpa using (tendsto_id (x := 𝓝 (0 : ℝ))).const_mul (c0 / Real.pi)
      exact h1.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
      exact mul_pos (div_pos hc0 Real.pi_pos) hε
  have hth := (tendsto_theta0_zero_scaled hf).comp hscale
  have hth_norm : Tendsto (fun ε : ℝ =>
      ‖((Real.sqrt ((c0 / Real.pi) * ε) : ℝ) : ℂ) * theta0 ((c0 / Real.pi) * ε * f ^ 2) 0‖)
      (𝓝[>] 0) (𝓝 f⁻¹) := by
    have := hth.norm
    have hn : ‖((f⁻¹ : ℝ) : ℂ)‖ = f⁻¹ := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hf)]
    rw [hn] at this
    exact this
  have hupper_lim : Tendsto (fun ε : ℝ =>
      (6 / f) * (Real.sqrt (Real.pi / c0) * Real.sqrt ε) *
        ‖((Real.sqrt ((c0 / Real.pi) * ε) : ℝ) : ℂ) * theta0 ((c0 / Real.pi) * ε * f ^ 2) 0‖)
      (𝓝[>] 0) (𝓝 0) := by
    have h1 : Tendsto (fun ε : ℝ => (6 / f) * (Real.sqrt (Real.pi / c0) * Real.sqrt ε))
        (𝓝[>] 0) (𝓝 0) := by
      simpa using (hsqrt_lim.const_mul (Real.sqrt (Real.pi / c0))).const_mul (6 / f)
    simpa using h1.mul hth_norm
  refine squeeze_zero' ?_ ?_ hupper_lim
  · filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    refine mul_nonneg hε.le (tsum_nonneg fun k => ?_)
    split_ifs
    · exact le_rfl
    · exact mul_nonneg (inv_nonneg.mpr (norm_nonneg _)) (Real.exp_pos _).le
  · filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    have hle := inv_latPt_exp_sum_le hf (mul_pos hc0 hε)
    have hth_eq : ‖((Real.sqrt ((c0 / Real.pi) * ε) : ℝ) : ℂ) * theta0 ((c0 / Real.pi) * ε * f ^ 2) 0‖ =
        Real.sqrt ((c0 / Real.pi) * ε) * ∑' a : ℤ, Real.exp (-(c0 * ε * f ^ 2) * (a : ℝ) ^ 2) := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
      congr 1
      dsimp only [theta0]
      have hterm : ∀ k : ℤ,
          Complex.exp (-((Real.pi * ((c0 / Real.pi) * ε * f ^ 2) : ℝ) : ℂ) * ((0 - (k : ℝ) : ℝ) : ℂ) ^ 2) =
          ((Real.exp (-(c0 * ε * f ^ 2) * (k : ℝ) ^ 2) : ℝ) : ℂ) := fun k => by
        rw [cexp_neg_real_sq]; congr 2
        have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
        field_simp [hpi]; ring
      simp_rw [hterm]
      rw [← Complex.ofReal_tsum, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (tsum_nonneg fun _ => (Real.exp_pos _).le)]
    rw [hth_eq]
    have hsq_cancel : (Real.sqrt (Real.pi / c0) * Real.sqrt ε) * Real.sqrt ((c0 / Real.pi) * ε) = ε := by
      rw [Real.sqrt_mul (div_pos hc0 Real.pi_pos).le, ← mul_assoc,
        mul_right_comm (Real.sqrt (Real.pi / c0)),
        ← Real.sqrt_mul (div_pos Real.pi_pos hc0).le,
        show (Real.pi / c0) * (c0 / Real.pi) = 1 by field_simp [Real.pi_ne_zero, hc0.ne'],
        Real.sqrt_one, one_mul, Real.mul_self_sqrt hε.le]
    calc ε * (∑' k : ℤ × ℤ, if k = (0, 0) then (0 : ℝ) else
            ‖latPt f k‖⁻¹ * Real.exp (-(c0 * ε) * ‖latPt f k‖ ^ 2))
        ≤ ε * ((6 / f) * ∑' a : ℤ, Real.exp (-(c0 * ε * f ^ 2) * (a : ℝ) ^ 2)) :=
          mul_le_mul_of_nonneg_left hle hε.le
      _ = (6 / f) * ((Real.sqrt (Real.pi / c0) * Real.sqrt ε) * Real.sqrt ((c0 / Real.pi) * ε)) *
            ∑' a : ℤ, Real.exp (-(c0 * ε * f ^ 2) * (a : ℝ) ^ 2) := by rw [hsq_cancel]; ring
      _ = _ := by ring

/- Section 4B: Regularized Limit Ieps(f, z, ε) - conj(ζ(z)) → -(π / f²) z -/

private lemma exp_sub_one_sub_le (u : ℝ) : |Real.exp u - 1 - u| ≤ u ^ 2 * Real.exp |u| := by
  by_cases hu : 0 ≤ u
  · rw [abs_of_nonneg hu]
    have hnn : 0 ≤ Real.exp u - 1 - u := by linarith [Real.add_one_le_exp u]
    rw [abs_of_nonneg hnn]
    have hftc : (∫ s in (0 : ℝ)..u, (Real.exp s - 1)) = Real.exp u - 1 - u := by
      have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun s : ℝ => Real.exp s - s) (f' := fun s : ℝ => Real.exp s - 1)
        (fun s _ => (Real.hasDerivAt_exp s).sub (hasDerivAt_id s))
        ((by fun_prop : Continuous fun s : ℝ => Real.exp s - 1).intervalIntegrable 0 u)
      rw [Real.exp_zero, sub_zero] at h
      linarith
    rw [← hftc]
    have hle : ∀ s ∈ Icc (0 : ℝ) u, Real.exp s - 1 ≤ u * Real.exp u := fun s hs => by
      have h1 : 1 - s ≤ Real.exp (-s) := by linarith [Real.add_one_le_exp (-s)]
      have h2 : (1 - s) * Real.exp s ≤ 1 := by
        have := mul_le_mul_of_nonneg_right h1 (Real.exp_pos s).le
        rwa [← Real.exp_add, neg_add_cancel, Real.exp_zero] at this
      have h3 : Real.exp s - 1 ≤ s * Real.exp s := by linarith
      have h4 : s * Real.exp s ≤ u * Real.exp u :=
        mul_le_mul hs.2 (Real.exp_le_exp.mpr hs.2) (Real.exp_pos s).le hu
      exact h3.trans h4
    have hi := intervalIntegral.integral_mono_on hu
      ((by fun_prop : Continuous fun s : ℝ => Real.exp s - 1).intervalIntegrable 0 u)
      (continuous_const.intervalIntegrable (μ := volume) 0 u) hle
    simpa [sq, mul_assoc] using hi
  · push Not at hu
    obtain ⟨v, rfl⟩ : ∃ v : ℝ, u = -v := ⟨-u, (neg_neg u).symm⟩
    have hv : 0 < v := by linarith
    rw [abs_of_neg hu, neg_sq, neg_neg]
    have hnn : 0 ≤ Real.exp (-v) - 1 - (-v) := by linarith [Real.add_one_le_exp (-v)]
    rw [abs_of_nonneg hnn]
    have hftc : (∫ s in (0 : ℝ)..v, (1 - Real.exp (-s))) = Real.exp (-v) - 1 - (-v) := by
      have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun s : ℝ => s + Real.exp (-s)) (f' := fun s : ℝ => 1 - Real.exp (-s))
        (fun s _ => by
          have hd : HasDerivAt (fun t : ℝ => Real.exp (-t)) (-Real.exp (-s)) s := by
            simpa [Function.comp_def] using (Real.hasDerivAt_exp (-s)).comp s (hasDerivAt_neg s)
          simpa [Pi.add_def, sub_eq_add_neg] using (hasDerivAt_id s).add hd)
        ((by fun_prop : Continuous fun s : ℝ => 1 - Real.exp (-s)).intervalIntegrable 0 v)
      rw [neg_zero, Real.exp_zero] at h
      linarith
    rw [← hftc]
    have hle : ∀ s ∈ Icc (0 : ℝ) v, 1 - Real.exp (-s) ≤ v := fun s hs => by
      have h1 : 1 - s ≤ Real.exp (-s) := by linarith [Real.add_one_le_exp (-s)]
      linarith [hs.2]
    have hi := intervalIntegral.integral_mono_on hv.le
      ((by fun_prop : Continuous fun s : ℝ => 1 - Real.exp (-s)).intervalIntegrable 0 v)
      (continuous_const.intervalIntegrable (μ := volume) 0 v) hle
    have hv2 : (∫ s in (0 : ℝ)..v, (1 - Real.exp (-s))) ≤ v ^ 2 := by
      simpa [sq] using hi
    have hexp1 : (1 : ℝ) ≤ Real.exp v := Real.one_le_exp hv.le
    calc (∫ s in (0 : ℝ)..v, (1 - Real.exp (-s))) ≤ v ^ 2 := hv2
      _ = v ^ 2 * 1 := (mul_one _).symm
      _ ≤ v ^ 2 * Real.exp v := mul_le_mul_of_nonneg_left hexp1 (sq_nonneg v)

private lemma summable_inv_latPt_cube {f : ℝ} (hf : 0 < f) :
    Summable fun k : ℤ × ℤ => if k = (0, 0) then (0 : ℝ) else ‖latPt f k‖⁻¹ ^ 3 := by
  have hnat : Summable fun n : ℕ => (((n : ℝ) + 1) ^ (3 / 2 : ℝ))⁻¹ := by
    have hp : Summable fun n : ℕ => (1 : ℝ) / (n : ℝ) ^ (3 / 2 : ℝ) :=
      Real.summable_one_div_nat_rpow.mpr (by norm_num)
    have hshift := (summable_nat_add_iff 1).mpr hp
    refine hshift.congr fun n => ?_
    rw [one_div, Nat.cast_add, Nat.cast_one]
  have hint : Summable fun a : ℤ => ((|(a : ℝ)| + 1) ^ (3 / 2 : ℝ))⁻¹ := by
    refine summable_int_of_nat ?_ ?_
    · refine hnat.congr fun n => ?_
      simp
    · have hshift := (summable_nat_add_iff 1).mpr hnat
      refine hshift.congr fun n => ?_
      have h1 : |((-((n : ℤ) + 1) : ℤ) : ℝ)| = ((n : ℝ) + 1) := by
        rw [Int.cast_neg, abs_neg, Int.cast_add, Int.cast_natCast, Int.cast_one,
          abs_of_nonneg (by positivity)]
      rw [h1, Nat.cast_add, Nat.cast_one]
  have hprod := summable_prod_mul_real hint hint
    (fun a => inv_nonneg.mpr (Real.rpow_nonneg (by linarith [abs_nonneg (a : ℝ)]) _))
    (fun b => inv_nonneg.mpr (Real.rpow_nonneg (by linarith [abs_nonneg (b : ℝ)]) _))
  let C : ℝ := 27 / f ^ 3
  have hdom : Summable fun k : ℤ × ℤ =>
      C * (((|(k.1 : ℝ)| + 1) ^ (3 / 2 : ℝ))⁻¹ * ((|(k.2 : ℝ)| + 1) ^ (3 / 2 : ℝ))⁻¹) :=
    hprod.mul_left C
  have hle : ∀ k : ℤ × ℤ,
      (if k = (0, 0) then (0 : ℝ) else ‖latPt f k‖⁻¹ ^ 3) ≤
      C * (((|(k.1 : ℝ)| + 1) ^ (3 / 2 : ℝ))⁻¹ * ((|(k.2 : ℝ)| + 1) ^ (3 / 2 : ℝ))⁻¹) := fun k => by
    by_cases hk : k = (0, 0)
    · rw [if_pos hk]
      exact mul_nonneg (div_nonneg (by norm_num) (pow_pos hf 3).le)
        (mul_nonneg (inv_nonneg.mpr (Real.rpow_nonneg (by linarith [abs_nonneg (k.1 : ℝ)]) _))
          (inv_nonneg.mpr (Real.rpow_nonneg (by linarith [abs_nonneg (k.2 : ℝ)]) _)))
    · rw [if_neg hk]
      have ha1 : 0 < |(k.1 : ℝ)| + 1 := by linarith [abs_nonneg (k.1 : ℝ)]
      have hb1 : 0 < |(k.2 : ℝ)| + 1 := by linarith [abs_nonneg (k.2 : ℝ)]
      have hne : k.1 ≠ 0 ∨ k.2 ≠ 0 := by
        by_contra h
        exact hk (Prod.ext (by_contra fun h1 => h (Or.inl h1))
          (by_contra fun h2 => h (Or.inr h2)))
      have hsum1 : (1 : ℝ) ≤ |(k.1 : ℝ)| + |(k.2 : ℝ)| := by
        rcases hne with h1 | h2
        · have h1Z : (1 : ℤ) ≤ |k.1| := Int.one_le_abs h1
          have h1R : (1 : ℝ) ≤ ((|k.1| : ℤ) : ℝ) := by exact_mod_cast h1Z
          rw [Int.cast_abs] at h1R
          linarith [abs_nonneg (k.2 : ℝ)]
        · have h2Z : (1 : ℤ) ≤ |k.2| := Int.one_le_abs h2
          have h2R : (1 : ℝ) ≤ ((|k.2| : ℤ) : ℝ) := by exact_mod_cast h2Z
          rw [Int.cast_abs] at h2R
          linarith [abs_nonneg (k.1 : ℝ)]
      have hamgm : (|(k.1 : ℝ)| + 1) * (|(k.2 : ℝ)| + 1) ≤ 9 * ((k.1 : ℝ) ^ 2 + (k.2 : ℝ) ^ 2) := by
        have h1 : 4 * ((|(k.1 : ℝ)| + 1) * (|(k.2 : ℝ)| + 1)) ≤
            ((|(k.1 : ℝ)| + 1) + (|(k.2 : ℝ)| + 1)) ^ 2 := by
          nlinarith [sq_nonneg ((|(k.1 : ℝ)| + 1) - (|(k.2 : ℝ)| + 1))]
        have h2 : (|(k.1 : ℝ)| + 1) + (|(k.2 : ℝ)| + 1) ≤ 3 * (|(k.1 : ℝ)| + |(k.2 : ℝ)|) := by
          linarith
        have h3 : (|(k.1 : ℝ)| + |(k.2 : ℝ)|) ^ 2 ≤ 2 * ((k.1 : ℝ) ^ 2 + (k.2 : ℝ) ^ 2) := by
          rw [← sq_abs (k.1 : ℝ), ← sq_abs (k.2 : ℝ)]
          nlinarith [sq_nonneg (|(k.1 : ℝ)| - |(k.2 : ℝ)|)]
        have h4 : ((|(k.1 : ℝ)| + 1) + (|(k.2 : ℝ)| + 1)) ^ 2 ≤
            (3 * (|(k.1 : ℝ)| + |(k.2 : ℝ)|)) ^ 2 :=
          sq_le_sq' (by linarith) h2
        nlinarith
      have hrpow_le : ((|(k.1 : ℝ)| + 1) ^ (3 / 2 : ℝ)) * ((|(k.2 : ℝ)| + 1) ^ (3 / 2 : ℝ)) ≤
          27 * (‖latPt f k‖ / f) ^ 3 := by
        rw [← Real.mul_rpow ha1.le hb1.le]
        have hsq_pos : 0 ≤ (k.1 : ℝ) ^ 2 + (k.2 : ℝ) ^ 2 := by positivity
        have h32 : ((|(k.1 : ℝ)| + 1) * (|(k.2 : ℝ)| + 1)) ^ (3 / 2 : ℝ) ≤
            (9 * ((k.1 : ℝ) ^ 2 + (k.2 : ℝ) ^ 2)) ^ (3 / 2 : ℝ) :=
          Real.rpow_le_rpow (mul_nonneg ha1.le hb1.le) hamgm (by norm_num)
        have h9 : (9 : ℝ) ^ (3 / 2 : ℝ) = 27 := by
          rw [show (9 : ℝ) = (3 : ℝ) ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
          norm_num
        have hnorm_eq : (‖latPt f k‖ / f) ^ 3 = ((k.1 : ℝ) ^ 2 + (k.2 : ℝ) ^ 2) ^ (3 / 2 : ℝ) := by
          have h1 : ‖latPt f k‖ / f = Real.sqrt ((k.1 : ℝ) ^ 2 + (k.2 : ℝ) ^ 2) := by
            have hsq : (‖latPt f k‖ / f) ^ 2 = (k.1 : ℝ) ^ 2 + (k.2 : ℝ) ^ 2 := by
              rw [div_pow, latPt_norm_sq]; field_simp [hf.ne']
            rw [← hsq, Real.sqrt_sq (div_nonneg (norm_nonneg _) hf.le)]
          rw [h1, Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hsq_pos]
          norm_num
        rw [Real.mul_rpow (by norm_num) hsq_pos, h9, ← hnorm_eq] at h32
        exact h32
      have hlat_pos : 0 < ‖latPt f k‖ := norm_pos_iff.mpr (latPt_ne_zero hf hk)
      have hprod_pos : 0 < ((|(k.1 : ℝ)| + 1) ^ (3 / 2 : ℝ)) * ((|(k.2 : ℝ)| + 1) ^ (3 / 2 : ℝ)) :=
        mul_pos (Real.rpow_pos_of_pos ha1 _) (Real.rpow_pos_of_pos hb1 _)
      have hinv := inv_anti₀ hprod_pos hrpow_le
      have hrew : (27 * (‖latPt f k‖ / f) ^ 3)⁻¹ = (f ^ 3 / 27) * ‖latPt f k‖⁻¹ ^ 3 := by
        rw [mul_inv, div_pow, inv_div, inv_pow]; ring
      rw [hrew, mul_inv] at hinv
      have hmul := mul_le_mul_of_nonneg_left hinv (div_nonneg (by norm_num : (0 : ℝ) ≤ 27) (pow_pos hf 3).le)
      have hcancel : (27 / f ^ 3) * (f ^ 3 / 27 * ‖latPt f k‖⁻¹ ^ 3) = ‖latPt f k‖⁻¹ ^ 3 := by
        field_simp [hf.ne']
      rw [hcancel] at hmul
      exact hmul
  exact Summable.of_nonneg_of_le (fun k => by
    split_ifs; exact le_rfl; exact pow_nonneg (inv_nonneg.mpr (norm_nonneg _)) 3) hle hdom

private lemma tsum_rot_symm_zero {F : ℤ × ℤ → ℂ}
    (hrot : ∀ k : ℤ × ℤ, F (-k.2, k.1) = -F k) :
    (∑' k : ℤ × ℤ, F k) = 0 := by
  let rotE : ℤ × ℤ ≃ ℤ × ℤ :=
    ⟨fun k => (-k.2, k.1), fun k => (k.2, -k.1),
      fun k => by ext <;> simp, fun k => by ext <;> simp⟩
  have hts : (∑' k : ℤ × ℤ, F k) = -(∑' k : ℤ × ℤ, F k) := by
    calc (∑' k : ℤ × ℤ, F k)
        = ∑' k : ℤ × ℤ, F (rotE k) := (rotE.tsum_eq F).symm
      _ = ∑' k : ℤ × ℤ, -F k := by simp_rw [show ∀ k, F (rotE k) = -F k from hrot]
      _ = -(∑' k : ℤ × ℤ, F k) := tsum_neg
  linear_combination hts / 2

private lemma tsum_latPt_inv_exp_zero (f ε : ℝ) :
    (∑' k : ℤ × ℤ, if k = (0, 0) then (0 : ℂ) else
      ((Real.exp (-(Real.pi * ε * ‖latPt f k‖ ^ 2)) : ℝ) : ℂ) * (conj (latPt f k))⁻¹) = 0 := by
  refine tsum_odd_symm_zero fun k => ?_
  have hiff : (-k.1, -k.2) = (0, 0) ↔ k = (0, 0) := by
    rcases k with ⟨a, b⟩; simp
  by_cases hk : k = (0, 0)
  · rw [if_pos (hiff.mpr hk), if_pos hk, neg_zero]
  · rw [if_neg (mt hiff.mp hk), if_neg hk, latPt_neg, norm_neg, map_neg, inv_neg, mul_neg]

private lemma tsum_latPt_sq_inv_exp_zero (f ε : ℝ) :
    (∑' k : ℤ × ℤ, if k = (0, 0) then (0 : ℂ) else
      ((Real.exp (-(Real.pi * ε * ‖latPt f k‖ ^ 2)) : ℝ) : ℂ) * (conj (latPt f k) ^ 2)⁻¹) = 0 := by
  refine tsum_rot_symm_zero fun k => ?_
  have hiff : (-k.2, k.1) = (0, 0) ↔ k = (0, 0) := by
    rcases k with ⟨a, b⟩; simp [and_comm]
  by_cases hk : k = (0, 0)
  · rw [if_pos (hiff.mpr hk), if_pos hk, neg_zero]
  · rw [if_neg (mt hiff.mp hk), if_neg hk, latPt_rot, norm_mul, Complex.norm_I, one_mul,
      map_mul, Complex.conj_I, mul_pow, neg_sq, Complex.I_sq, neg_one_mul, inv_neg, mul_neg]

private lemma tsum_latPt_ratio_exp_zero (f ε : ℝ) :
    (∑' k : ℤ × ℤ, if k = (0, 0) then (0 : ℂ) else
      (latPt f k / conj (latPt f k)) * ((Real.exp (-(Real.pi * ε * ‖latPt f k‖ ^ 2)) : ℝ) : ℂ)) = 0 := by
  refine tsum_rot_symm_zero fun k => ?_
  have hiff : (-k.2, k.1) = (0, 0) ↔ k = (0, 0) := by
    rcases k with ⟨a, b⟩; simp [and_comm]
  by_cases hk : k = (0, 0)
  · rw [if_pos (hiff.mpr hk), if_pos hk, neg_zero]
  · rw [if_neg (mt hiff.mp hk), if_neg hk, latPt_rot, norm_mul, Complex.norm_I, one_mul,
      map_mul, Complex.conj_I]
    have hI : Complex.I ≠ 0 := Complex.I_ne_zero
    have hdiv : (Complex.I * latPt f k) / (-Complex.I * conj (latPt f k)) =
        -(latPt f k / conj (latPt f k)) := by
      rw [neg_mul, div_neg, mul_div_mul_left _ _ hI]
    rw [hdiv, neg_mul]

private noncomputable def zetaLat (f : ℝ) (z : ℂ) : ℂ :=
  ∑' k : ℤ × ℤ, ((z - latPt f k)⁻¹ + (latPt f k)⁻¹ + z / (latPt f k) ^ 2)

private lemma summable_zetaLat_terms {f : ℝ} (hf : 0 < f) {z : ℂ}
    (hz : ∀ k : ℤ × ℤ, z - latPt f k ≠ 0) :
    Summable fun k : ℤ × ℤ => ‖(z - latPt f k)⁻¹ + (latPt f k)⁻¹ + z / (latPt f k) ^ 2‖ := by
  obtain ⟨δ, hδ_pos, hδ⟩ := exists_pos_lower_bound_latPt hf hz
  let C : ℝ := ‖z‖ ^ 2 * max 2 (2 * ‖z‖ / δ + 1)
  have hdom := (summable_inv_latPt_cube hf).mul_left C
  have hnz_k : ∀ k : ℤ × ℤ, k ≠ (0, 0) →
      (z - latPt f k)⁻¹ + (latPt f k)⁻¹ + z / (latPt f k) ^ 2 =
        z ^ 2 / ((latPt f k) ^ 2 * (z - latPt f k)) := fun k hk => by
    have hw : latPt f k ≠ 0 := latPt_ne_zero hf hk
    have hzw : z - latPt f k ≠ 0 := hz k
    field_simp [hw, hzw]; ring
  have hle : ∀ k : ℤ × ℤ,
      ‖if k = (0, 0) then (0 : ℂ) else (z - latPt f k)⁻¹ + (latPt f k)⁻¹ + z / (latPt f k) ^ 2‖ ≤
      C * (if k = (0, 0) then (0 : ℝ) else ‖latPt f k‖⁻¹ ^ 3) := fun k => by
    by_cases hk : k = (0, 0)
    · rw [if_pos hk, if_pos hk, norm_zero, mul_zero]
    · rw [if_neg hk, if_neg hk, hnz_k k hk, norm_div, norm_pow, norm_mul, norm_pow]
      have hw_pos : 0 < ‖latPt f k‖ := norm_pos_iff.mpr (latPt_ne_zero hf hk)
      have hzw_pos : 0 < ‖z - latPt f k‖ := norm_pos_iff.mpr (hz k)
      have hrat : ‖latPt f k‖ / ‖z - latPt f k‖ ≤ max 2 (2 * ‖z‖ / δ + 1) := by
        by_cases hbig : 2 * ‖z‖ ≤ ‖latPt f k‖
        · refine le_trans ?_ (le_max_left 2 _)
          have hsub : ‖latPt f k‖ / 2 ≤ ‖z - latPt f k‖ := by
            have htri := norm_sub_norm_le (latPt f k) z
            rw [norm_sub_rev] at htri
            linarith
          rw [div_le_iff₀ hzw_pos]; linarith
        · refine le_trans ?_ (le_max_right 2 _)
          have hlt : ‖latPt f k‖ < 2 * ‖z‖ := not_le.mp hbig
          have hd : δ ≤ ‖z - latPt f k‖ := hδ k
          have hdiv1 : ‖latPt f k‖ / ‖z - latPt f k‖ ≤ 2 * ‖z‖ / δ :=
            div_le_div₀ (by linarith [norm_nonneg z]) hlt.le hδ_pos hd
          linarith
      calc ‖z‖ ^ 2 / (‖latPt f k‖ ^ 2 * ‖z - latPt f k‖)
          = ‖z‖ ^ 2 * (‖latPt f k‖ / ‖z - latPt f k‖) * ‖latPt f k‖⁻¹ ^ 3 := by
            field_simp [hw_pos.ne', hzw_pos.ne']
        _ ≤ ‖z‖ ^ 2 * max 2 (2 * ‖z‖ / δ + 1) * ‖latPt f k‖⁻¹ ^ 3 := by
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hrat (sq_nonneg ‖z‖))
              (pow_nonneg (inv_nonneg.mpr hw_pos.le) 3)
        _ = C * ‖latPt f k‖⁻¹ ^ 3 := rfl
  have hsum_nz : Summable fun k : ℤ × ℤ =>
      ‖if k = (0, 0) then (0 : ℂ) else (z - latPt f k)⁻¹ + (latPt f k)⁻¹ + z / (latPt f k) ^ 2‖ :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hle hdom
  have hpt : Summable fun k : ℤ × ℤ =>
      if k = (0, 0) then ‖(z - latPt f (0, 0))⁻¹ + (latPt f (0, 0))⁻¹ + z / (latPt f (0, 0)) ^ 2‖ else 0 :=
    summable_of_ne_finset_zero (s := {(0, 0)}) fun k hk => by
      simp only [Finset.mem_singleton] at hk; rw [if_neg hk]
  refine (hsum_nz.add hpt).congr fun k => ?_
  by_cases hk : k = (0, 0)
  · subst hk; simp
  · simp [hk]

private lemma tendsto_S1_zero {f : ℝ} (hf : 0 < f) {z : ℂ}
    (hz : ∀ k : ℤ × ℤ, z - latPt f k ≠ 0) :
    Tendsto (fun ε : ℝ =>
      ∑' k : ℤ × ℤ, if k = (0, 0) then (0 : ℂ) else
        (((Real.exp (-(Real.pi * ε * ‖latPt f k‖ ^ 2)) : ℝ) : ℂ) - 1) *
          conj ((z - latPt f k)⁻¹ + (latPt f k)⁻¹ + z / (latPt f k) ^ 2))
      (𝓝[>] 0) (𝓝 0) := by
  let bound : ℤ × ℤ → ℝ := fun k =>
    ‖(z - latPt f k)⁻¹ + (latPt f k)⁻¹ + z / (latPt f k) ^ 2‖
  have hbound_sum : Summable bound := summable_zetaLat_terms hf hz
  have hbound : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ k : ℤ × ℤ,
      ‖if k = (0, 0) then (0 : ℂ) else
        (((Real.exp (-(Real.pi * ε * ‖latPt f k‖ ^ 2)) : ℝ) : ℂ) - 1) *
          conj ((z - latPt f k)⁻¹ + (latPt f k)⁻¹ + z / (latPt f k) ^ 2)‖ ≤ bound k := by
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε) k
    by_cases hk : k = (0, 0)
    · rw [if_pos hk, norm_zero]; exact norm_nonneg _
    · rw [if_neg hk, norm_mul, Complex.norm_conj]
      have harg : -(Real.pi * ε * ‖latPt f k‖ ^ 2) ≤ 0 := by
        have : 0 ≤ Real.pi * ε * ‖latPt f k‖ ^ 2 :=
          mul_nonneg (mul_nonneg Real.pi_pos.le hε.le) (sq_nonneg _)
        linarith
      have hexp_le1 : Real.exp (-(Real.pi * ε * ‖latPt f k‖ ^ 2)) ≤ 1 := Real.exp_le_one_iff.mpr harg
      have hexp_pos : 0 < Real.exp (-(Real.pi * ε * ‖latPt f k‖ ^ 2)) := Real.exp_pos _
      have hdiff : ‖((Real.exp (-(Real.pi * ε * ‖latPt f k‖ ^ 2)) : ℝ) : ℂ) - 1‖ ≤ 1 := by
        rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
          abs_le]
        constructor <;> linarith
      exact mul_le_of_le_one_left (norm_nonneg _) hdiff
  have hlim_k : ∀ k : ℤ × ℤ,
      Tendsto (fun ε : ℝ => if k = (0, 0) then (0 : ℂ) else
        (((Real.exp (-(Real.pi * ε * ‖latPt f k‖ ^ 2)) : ℝ) : ℂ) - 1) *
          conj ((z - latPt f k)⁻¹ + (latPt f k)⁻¹ + z / (latPt f k) ^ 2))
        (𝓝[>] 0) (𝓝 0) := fun k => by
    by_cases hk : k = (0, 0)
    · simp [hk]
    · simp only [if_neg hk]
      have hcont : Continuous fun ε : ℝ =>
          (((Real.exp (-(Real.pi * ε * ‖latPt f k‖ ^ 2)) : ℝ) : ℂ) - 1) *
            conj ((z - latPt f k)⁻¹ + (latPt f k)⁻¹ + z / (latPt f k) ^ 2) := by fun_prop
      have h0 := (hcont.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
      simpa using h0
  simpa using tendsto_tsum_of_bound hbound_sum hbound hlim_k

private lemma tendsto_Lsum {f : ℝ} (hf : 0 < f) (z : ℂ) :
    Tendsto (fun ε : ℝ =>
      -((Real.pi * ε : ℝ) : ℂ) * z *
        ∑' k : ℤ × ℤ, if k = (0, 0) then (0 : ℂ) else
          ((Real.exp (-(Real.pi * ε * ‖latPt f k‖ ^ 2)) : ℝ) : ℂ))
      (𝓝[>] 0) (𝓝 (-(((Real.pi / f ^ 2 : ℝ) : ℂ)) * z)) := by
  have hth := tendsto_theta0_zero_scaled hf
  have hsq : Tendsto (fun ε : ℝ => (((Real.sqrt ε : ℝ) : ℂ) * theta0 (ε * f ^ 2) 0) ^ 2)
      (𝓝[>] 0) (𝓝 ((((f⁻¹ : ℝ) : ℂ)) ^ 2)) := hth.pow 2
  have heps0 : Tendsto (fun ε : ℝ => (ε : ℂ)) (𝓝[>] 0) (𝓝 0) := by
    have := (Complex.continuous_ofReal.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    simpa using this
  have hcomb : Tendsto (fun ε : ℝ =>
      -(Real.pi : ℂ) * z * ((((Real.sqrt ε : ℝ) : ℂ) * theta0 (ε * f ^ 2) 0) ^ 2 - (ε : ℂ)))
      (𝓝[>] 0) (𝓝 (-(Real.pi : ℂ) * z * ((((f⁻¹ : ℝ) : ℂ)) ^ 2 - 0))) :=
    (hsq.sub heps0).const_mul (-(Real.pi : ℂ) * z)
  have hlim_eq : -(Real.pi : ℂ) * z * ((((f⁻¹ : ℝ) : ℂ)) ^ 2 - 0) =
      -(((Real.pi / f ^ 2 : ℝ) : ℂ)) * z := by
    push_cast; field_simp [hf.ne']; ring
  rw [hlim_eq] at hcomb
  refine hcomb.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  have h1D_sum : Summable fun m : ℤ =>
      ‖Complex.exp (-((Real.pi * (ε * f ^ 2) : ℝ) : ℂ) * ((0 - (m : ℝ) : ℝ) : ℂ) ^ 2)‖ := by
    refine (summable_int_pow_exp_neg_sq (mul_pos Real.pi_pos (mul_pos hε (pow_pos hf 2))) 0).congr fun m => ?_
    rw [pow_zero, one_mul, zero_sub, cexp_neg_real_sq, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (Real.exp_pos _), neg_sq]
  have h2D_eq : theta0 (ε * f ^ 2) 0 * theta0 (ε * f ^ 2) 0 =
      ∑' k : ℤ × ℤ, ((Real.exp (-(Real.pi * ε * ‖latPt f k‖ ^ 2)) : ℝ) : ℂ) := by
    dsimp only [theta0]
    rw [tsum_prod_mul h1D_sum h1D_sum]
    congr 1; ext k
    rw [cexp_neg_real_sq, cexp_neg_real_sq, ← Complex.ofReal_mul, ← Real.exp_add, latPt_norm_sq]
    congr 2; ring
  have hsub0 : (∑' k : ℤ × ℤ, ((Real.exp (-(Real.pi * ε * ‖latPt f k‖ ^ 2)) : ℝ) : ℂ)) =
      1 + ∑' k : ℤ × ℤ, if k = (0, 0) then (0 : ℂ) else
        ((Real.exp (-(Real.pi * ε * ‖latPt f k‖ ^ 2)) : ℝ) : ℂ) := by
    have hsum_all : Summable fun k : ℤ × ℤ =>
        ((Real.exp (-(Real.pi * ε * ‖latPt f k‖ ^ 2)) : ℝ) : ℂ) := by
      refine Summable.of_norm ?_
      refine (summable_exp_neg_shift_2d hf (mul_pos Real.pi_pos hε) 0).congr fun k => ?_
      rw [zero_sub, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      congr 1; ring
    have hsum_nz : Summable fun k : ℤ × ℤ =>
        if k = (0, 0) then (0 : ℂ) else ((Real.exp (-(Real.pi * ε * ‖latPt f k‖ ^ 2)) : ℝ) : ℂ) := by
      refine Summable.of_norm ?_
      refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => ?_) hsum_all.norm
      split_ifs; rw [norm_zero]; exact norm_nonneg _; exact le_rfl
    have hsum_pt : Summable fun k : ℤ × ℤ => if k = (0, 0) then (1 : ℂ) else 0 :=
      summable_of_ne_finset_zero (s := {(0, 0)}) fun k hk => by
        simp only [Finset.mem_singleton] at hk; rw [if_neg hk]
    have hadd := hsum_pt.tsum_add hsum_nz
    rw [tsum_ite_eq] at hadd
    rw [← hadd]
    congr 1; ext k
    by_cases hk : k = (0, 0)
    · subst hk; simp [latPt_zero]
    · simp [hk]
  have hsq_eps : ((Real.sqrt ε : ℝ) : ℂ) ^ 2 = (ε : ℂ) := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt hε.le]
  rw [mul_pow, hsq_eps, sq, h2D_eq, hsub0]
  push_cast; ring

private noncomputable def remTerm (f : ℝ) (z : ℂ) (ε : ℝ) (k : ℤ × ℤ) : ℂ :=
  if k = (0, 0) then 0 else
    (((Real.exp (-(Real.pi * ε * ‖z - latPt f k‖ ^ 2)) : ℝ) : ℂ) -
      ((Real.exp (-(Real.pi * ε * ‖latPt f k‖ ^ 2)) : ℝ) : ℂ)) * (conj (z - latPt f k))⁻¹ -
    (-((Real.pi * ε : ℝ) : ℂ) * z -
      ((Real.pi * ε : ℝ) : ℂ) * conj z * (latPt f k / conj (latPt f k))) *
      ((Real.exp (-(Real.pi * ε * ‖latPt f k‖ ^ 2)) : ℝ) : ℂ)

private lemma remTerm_tail_bound {f : ℝ} (hf : 0 < f) (z : ℂ) {ε : ℝ} (hε : 0 < ε)
    {k : ℤ × ℤ} (hk : k ≠ (0, 0)) (hbig : 6 * ‖z‖ ≤ ‖latPt f k‖) :
    ‖remTerm f z ε k‖ ≤
      ((72 * Real.pi * ‖z‖ ^ 2) * ε) *
        (‖latPt f k‖⁻¹ * Real.exp (-((Real.pi / 4) * ε) * ‖latPt f k‖ ^ 2)) +
      ((7 * Real.pi * ‖z‖ ^ 2) * ε) *
        (‖latPt f k‖⁻¹ * Real.exp (-(Real.pi * ε) * ‖latPt f k‖ ^ 2)) := by
  let w : ℂ := latPt f k
  have hw0 : w ≠ 0 := latPt_ne_zero hf hk
  have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw0
  have hzw_ge : ‖w‖ / 2 ≤ ‖z - w‖ := by
    have htri := norm_sub_norm_le w z
    rw [norm_sub_rev] at htri
    linarith [norm_nonneg z]
  have hzw_pos : 0 < ‖z - w‖ := lt_of_lt_of_le (half_pos hw_pos) hzw_ge
  have hzw0 : z - w ≠ 0 := norm_pos_iff.mp hzw_pos
  have hc_zw0 : conj (z - w) ≠ 0 := by rwa [map_ne_zero]
  have hc_w0 : conj w ≠ 0 := by rwa [map_ne_zero]
  let Δ : ℝ := Real.pi * ε * (‖z - w‖ ^ 2 - ‖w‖ ^ 2)
  have hnsq_diff : (‖z - w‖ ^ 2 - ‖w‖ ^ 2 : ℝ) = ‖z‖ ^ 2 - 2 * (conj z * w).re := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
      Complex.normSq_sub]
    have hre : (z * conj w).re = (conj z * w).re := by
      have : conj (z * conj w) = conj z * w := by simp
      rw [← this, Complex.conj_re]
    rw [hre]; ring
  have hnsq_diffC : ((‖z - w‖ ^ 2 - ‖w‖ ^ 2 : ℝ) : ℂ) =
      ((‖z‖ ^ 2 : ℝ) : ℂ) - (conj z * w + z * conj w) := by
    rw [hnsq_diff]
    have hsum : conj z * w + z * conj w = ((2 * (conj z * w).re : ℝ) : ℂ) := by
      have hconj : z * conj w = conj (conj z * w) := by simp
      rw [hconj, Complex.add_conj]
    rw [hsum]; push_cast; ring
  have hΔ_abs : |Δ| ≤ 3 * Real.pi * ε * ‖z‖ * ‖w‖ := by
    dsimp only [Δ]
    rw [hnsq_diff, abs_mul, abs_of_pos (mul_pos Real.pi_pos hε)]
    have h1 : |‖z‖ ^ 2 - 2 * (conj z * w).re| ≤ ‖z‖ ^ 2 + 2 * ‖z‖ * ‖w‖ := by
      calc |‖z‖ ^ 2 - 2 * (conj z * w).re|
          ≤ |‖z‖ ^ 2| + |2 * (conj z * w).re| := abs_sub _ _
        _ = ‖z‖ ^ 2 + 2 * |(conj z * w).re| := by
            rw [abs_of_nonneg (sq_nonneg _), abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        _ ≤ ‖z‖ ^ 2 + 2 * ‖conj z * w‖ := by
            gcongr; exact Complex.abs_re_le_norm _
        _ = ‖z‖ ^ 2 + 2 * ‖z‖ * ‖w‖ := by rw [norm_mul, Complex.norm_conj]; ring
    have h2 : ‖z‖ ^ 2 + 2 * ‖z‖ * ‖w‖ ≤ 3 * ‖z‖ * ‖w‖ := by
      have : ‖z‖ ≤ ‖w‖ := by linarith [norm_nonneg z]
      nlinarith [norm_nonneg z]
    have h3 : Real.pi * ε * |‖z‖ ^ 2 - 2 * (conj z * w).re| ≤ Real.pi * ε * (3 * ‖z‖ * ‖w‖) :=
      mul_le_mul_of_nonneg_left (h1.trans h2) (mul_pos Real.pi_pos hε).le
    linarith
  have hΔ_half : |Δ| ≤ (Real.pi * ε / 2) * ‖w‖ ^ 2 := by
    have hpi_e : 0 ≤ Real.pi * ε := (mul_pos Real.pi_pos hε).le
    have : 3 * ‖z‖ * ‖w‖ ≤ (1 / 2) * ‖w‖ ^ 2 := by nlinarith [norm_nonneg z, hw_pos]
    nlinarith
  let E : ℝ := Real.exp (-(Real.pi * ε * ‖w‖ ^ 2))
  have hE_pos : 0 < E := Real.exp_pos _
  have hexp_split : Real.exp (-(Real.pi * ε * ‖z - w‖ ^ 2)) - E = E * (Real.exp (-Δ) - 1) := by
    dsimp only [E, Δ]
    rw [mul_sub, mul_one, ← Real.exp_add]
    congr 2; ring
  have halg : remTerm f z ε k =
      ((E * (Real.exp (-Δ) - 1 + Δ) : ℝ) : ℂ) * (conj (z - w))⁻¹ +
      ((E * (-Δ) : ℝ) : ℂ) * ((conj (z - w))⁻¹ + (conj w)⁻¹) +
      ((E * (Real.pi * ε * ‖z‖ ^ 2) : ℝ) : ℂ) * (conj w)⁻¹ := by
    dsimp only [remTerm]
    rw [if_neg hk]
    change (((Real.exp (-(Real.pi * ε * ‖z - w‖ ^ 2)) : ℝ) : ℂ) - ((E : ℝ) : ℂ)) * (conj (z - w))⁻¹ -
        (-((Real.pi * ε : ℝ) : ℂ) * z - ((Real.pi * ε : ℝ) : ℂ) * conj z * (w / conj w)) * ((E : ℝ) : ℂ) = _
    rw [← Complex.ofReal_sub, hexp_split]
    have hΔC : (Δ : ℂ) = ((Real.pi * ε : ℝ) : ℂ) * (((‖z‖ ^ 2 : ℝ) : ℂ) - (conj z * w + z * conj w)) := by
      dsimp only [Δ]; rw [Complex.ofReal_mul, hnsq_diffC]
    have hlin_id : -((Real.pi * ε : ℝ) : ℂ) * z - ((Real.pi * ε : ℝ) : ℂ) * conj z * (w / conj w) =
        ((Δ : ℂ) - ((Real.pi * ε * ‖z‖ ^ 2 : ℝ) : ℂ)) * (conj w)⁻¹ := by
      rw [hΔC]
      push_cast
      field_simp [hc_w0]
      ring
    rw [hlin_id]
    push_cast; ring
  rw [halg]
  have hp1 : ‖((E * (Real.exp (-Δ) - 1 + Δ) : ℝ) : ℂ) * (conj (z - w))⁻¹‖ ≤
      ((72 * Real.pi * ‖z‖ ^ 2) * ε) *
        (‖w‖⁻¹ * Real.exp (-((Real.pi / 4) * ε) * ‖w‖ ^ 2)) := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos hE_pos,
      norm_inv, Complex.norm_conj]
    have hrem : |Real.exp (-Δ) - 1 + Δ| ≤ Δ ^ 2 * Real.exp |Δ| := by
      have h := exp_sub_one_sub_le (-Δ)
      rw [abs_neg, neg_sq, sub_neg_eq_add] at h
      exact h
    have hinv_zw : ‖z - w‖⁻¹ ≤ 2 * ‖w‖⁻¹ := by
      have h := inv_anti₀ (half_pos hw_pos) hzw_ge
      rw [div_eq_mul_inv, mul_inv, inv_inv] at h
      linarith
    have hE_abs : E * Real.exp |Δ| ≤ Real.exp (-(Real.pi * ε / 2) * ‖w‖ ^ 2) := by
      dsimp only [E]
      rw [← Real.exp_add]
      exact Real.exp_le_exp.mpr (by linarith)
    have hxe : ((Real.pi / 4) * ε * ‖w‖ ^ 2) * Real.exp (-((Real.pi / 4) * ε) * ‖w‖ ^ 2) ≤ 1 := by
      have hx : 0 ≤ (Real.pi / 4) * ε * ‖w‖ ^ 2 := by positivity
      have h1 : (Real.pi / 4) * ε * ‖w‖ ^ 2 ≤ Real.exp ((Real.pi / 4) * ε * ‖w‖ ^ 2) := by
        linarith [Real.add_one_le_exp ((Real.pi / 4) * ε * ‖w‖ ^ 2)]
      have h2 := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (-((Real.pi / 4) * ε) * ‖w‖ ^ 2)).le
      have h3 : Real.exp ((Real.pi / 4) * ε * ‖w‖ ^ 2) * Real.exp (-((Real.pi / 4) * ε) * ‖w‖ ^ 2) = 1 := by
        rw [← Real.exp_add, show (Real.pi / 4) * ε * ‖w‖ ^ 2 + -((Real.pi / 4) * ε) * ‖w‖ ^ 2 = 0 by ring,
          Real.exp_zero]
      rwa [h3] at h2
    have hΔsq : Δ ^ 2 ≤ (3 * Real.pi * ε * ‖z‖ * ‖w‖) ^ 2 := by
      rw [← sq_abs Δ]
      exact sq_le_sq' (by linarith [abs_nonneg Δ]) hΔ_abs
    have hE_split : Real.exp (-(Real.pi * ε / 2) * ‖w‖ ^ 2) =
        Real.exp (-((Real.pi / 4) * ε) * ‖w‖ ^ 2) * Real.exp (-((Real.pi / 4) * ε) * ‖w‖ ^ 2) := by
      rw [← Real.exp_add]; congr 1; ring
    calc E * |Real.exp (-Δ) - 1 + Δ| * ‖z - w‖⁻¹
        ≤ E * (Δ ^ 2 * Real.exp |Δ|) * (2 * ‖w‖⁻¹) := by
          gcongr
      _ = 2 * Δ ^ 2 * (E * Real.exp |Δ|) * ‖w‖⁻¹ := by ring
      _ ≤ 2 * (3 * Real.pi * ε * ‖z‖ * ‖w‖) ^ 2 *
            Real.exp (-(Real.pi * ε / 2) * ‖w‖ ^ 2) * ‖w‖⁻¹ := by
          gcongr
      _ = ((72 * Real.pi * ‖z‖ ^ 2) * ε) *
            (((Real.pi / 4) * ε * ‖w‖ ^ 2) * Real.exp (-((Real.pi / 4) * ε) * ‖w‖ ^ 2)) *
            (‖w‖⁻¹ * Real.exp (-((Real.pi / 4) * ε) * ‖w‖ ^ 2)) := by
          rw [hE_split]; field_simp [hw_pos.ne']; ring
      _ ≤ ((72 * Real.pi * ‖z‖ ^ 2) * ε) * 1 *
            (‖w‖⁻¹ * Real.exp (-((Real.pi / 4) * ε) * ‖w‖ ^ 2)) := by
          have hc1 : 0 ≤ (72 * Real.pi * ‖z‖ ^ 2) * ε := by positivity
          have hc2 : 0 ≤ ‖w‖⁻¹ * Real.exp (-((Real.pi / 4) * ε) * ‖w‖ ^ 2) := by positivity
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hxe hc1) hc2
      _ = _ := by ring
  have hp2 : ‖((E * (-Δ) : ℝ) : ℂ) * ((conj (z - w))⁻¹ + (conj w)⁻¹)‖ ≤
      ((6 * Real.pi * ‖z‖ ^ 2) * ε) * (‖w‖⁻¹ * E) := by
    have hsum_inv : (conj (z - w))⁻¹ + (conj w)⁻¹ = conj z / (conj (z - w) * conj w) := by
      have hczw : conj (z - w) = conj z - conj w := map_sub _ z w
      field_simp [hc_zw0, hc_w0]
      rw [hczw]; ring
    rw [hsum_inv, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos hE_pos,
      abs_neg, norm_div, norm_mul, Complex.norm_conj, Complex.norm_conj, Complex.norm_conj]
    have hinv_zw : ‖z - w‖⁻¹ ≤ 2 * ‖w‖⁻¹ := by
      have h := inv_anti₀ (half_pos hw_pos) hzw_ge
      rw [div_eq_mul_inv, mul_inv, inv_inv] at h
      linarith
    have hdiv_le : ‖z‖ / (‖z - w‖ * ‖w‖) ≤ 2 * ‖z‖ / ‖w‖ ^ 2 := by
      rw [div_eq_mul_inv, mul_inv, show ‖z‖ * (‖z - w‖⁻¹ * ‖w‖⁻¹) = ‖z‖ * ‖w‖⁻¹ * ‖z - w‖⁻¹ by ring]
      have hmul := mul_le_mul_of_nonneg_left hinv_zw (mul_nonneg (norm_nonneg z) (inv_nonneg.mpr hw_pos.le))
      refine hmul.trans_eq ?_
      field_simp [hw_pos.ne']
    calc E * |Δ| * (‖z‖ / (‖z - w‖ * ‖w‖))
        ≤ E * (3 * Real.pi * ε * ‖z‖ * ‖w‖) * (2 * ‖z‖ / ‖w‖ ^ 2) := by gcongr
      _ = ((6 * Real.pi * ‖z‖ ^ 2) * ε) * (‖w‖⁻¹ * E) := by
          field_simp [hw_pos.ne']; ring
  have hp3 : ‖((E * (Real.pi * ε * ‖z‖ ^ 2) : ℝ) : ℂ) * (conj w)⁻¹‖ ≤
      ((Real.pi * ‖z‖ ^ 2) * ε) * (‖w‖⁻¹ * E) := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos hE_pos,
      abs_of_nonneg (by positivity : 0 ≤ Real.pi * ε * ‖z‖ ^ 2), norm_inv, Complex.norm_conj]
    exact le_of_eq (by ring)
  have htri1 := norm_add_le
    (((E * (Real.exp (-Δ) - 1 + Δ) : ℝ) : ℂ) * (conj (z - w))⁻¹ +
      ((E * (-Δ) : ℝ) : ℂ) * ((conj (z - w))⁻¹ + (conj w)⁻¹))
    (((E * (Real.pi * ε * ‖z‖ ^ 2) : ℝ) : ℂ) * (conj w)⁻¹)
  have htri2 := norm_add_le
    (((E * (Real.exp (-Δ) - 1 + Δ) : ℝ) : ℂ) * (conj (z - w))⁻¹)
    (((E * (-Δ) : ℝ) : ℂ) * ((conj (z - w))⁻¹ + (conj w)⁻¹))
  have hE_def : E = Real.exp (-(Real.pi * ε) * ‖w‖ ^ 2) := by dsimp only [E]; congr 1; ring
  have hsum_bound :
      ‖((E * (Real.exp (-Δ) - 1 + Δ) : ℝ) : ℂ) * (conj (z - w))⁻¹ +
          ((E * (-Δ) : ℝ) : ℂ) * ((conj (z - w))⁻¹ + (conj w)⁻¹) +
        ((E * (Real.pi * ε * ‖z‖ ^ 2) : ℝ) : ℂ) * (conj w)⁻¹‖ ≤
      ((72 * Real.pi * ‖z‖ ^ 2) * ε) *
        (‖w‖⁻¹ * Real.exp (-((Real.pi / 4) * ε) * ‖w‖ ^ 2)) +
      ((7 * Real.pi * ‖z‖ ^ 2) * ε) * (‖w‖⁻¹ * E) := by
    linarith
  rw [← hE_def]
  exact hsum_bound

private lemma tendsto_remTerm_sum_zero {f : ℝ} (hf : 0 < f) (z : ℂ) :
    Tendsto (fun ε : ℝ => ∑' k : ℤ × ℤ, remTerm f z ε k) (𝓝[>] 0) (𝓝 0) := by
  let R : ℤ := ⌈6 * ‖z‖ / f⌉ + 1
  let S : Finset (ℤ × ℤ) := Finset.Icc (-R) R ×ˢ Finset.Icc (-R) R
  have hbig_out : ∀ k : ℤ × ℤ, k ∉ S → 6 * ‖z‖ ≤ ‖latPt f k‖ := fun k hk => by
    have hRge : 6 * ‖z‖ / f ≤ (R : ℝ) := by
      have hceil : 6 * ‖z‖ / f ≤ (⌈6 * ‖z‖ / f⌉ : ℝ) := Int.le_ceil _
      have h1 : (⌈6 * ‖z‖ / f⌉ : ℝ) + 1 = (R : ℝ) := by dsimp only [R]; push_cast; ring
      linarith
    have hR0 : 0 ≤ (R : ℝ) := le_trans (div_nonneg (by positivity) hf.le) hRge
    have hbig : (R : ℝ) < |(k.1 : ℝ)| ∨ (R : ℝ) < |(k.2 : ℝ)| := by
      simp only [S, Finset.mem_product, Finset.mem_Icc, not_and_or, not_le] at hk
      rcases hk with (h | h) | (h | h)
      · left
        have h1 : (R : ℝ) < -(k.1 : ℝ) := by exact_mod_cast (by omega : R < -k.1)
        exact h1.trans_le (neg_le_abs _)
      · left
        have h1 : (R : ℝ) < (k.1 : ℝ) := by exact_mod_cast h
        exact h1.trans_le (le_abs_self _)
      · right
        have h1 : (R : ℝ) < -(k.2 : ℝ) := by exact_mod_cast (by omega : R < -k.2)
        exact h1.trans_le (neg_le_abs _)
      · right
        have h1 : (R : ℝ) < (k.2 : ℝ) := by exact_mod_cast h
        exact h1.trans_le (le_abs_self _)
    have hsq : (6 * ‖z‖) ^ 2 ≤ ‖latPt f k‖ ^ 2 := by
      rw [latPt_norm_sq]
      have hge : 6 * ‖z‖ ≤ f * (R : ℝ) := by linarith [(div_le_iff₀ hf).mp hRge]
      have hmax : (R : ℝ) ^ 2 ≤ (k.1 : ℝ) ^ 2 + (k.2 : ℝ) ^ 2 := by
        rcases hbig with h1 | h2
        · have : (R : ℝ) ^ 2 ≤ |(k.1 : ℝ)| ^ 2 := sq_le_sq' (by linarith) h1.le
          rw [sq_abs] at this; linarith [sq_nonneg (k.2 : ℝ)]
        · have : (R : ℝ) ^ 2 ≤ |(k.2 : ℝ)| ^ 2 := sq_le_sq' (by linarith) h2.le
          rw [sq_abs] at this; linarith [sq_nonneg (k.1 : ℝ)]
      have hfr : (6 * ‖z‖) ^ 2 ≤ (f * (R : ℝ)) ^ 2 := sq_le_sq' (by linarith [norm_nonneg z]) hge
      have hfr2 : (f * (R : ℝ)) ^ 2 = f ^ 2 * (R : ℝ) ^ 2 := by ring
      nlinarith [sq_nonneg f]
    nlinarith [norm_nonneg z, norm_nonneg (latPt f k)]
  have h0S : (0, 0) ∈ S := by
    have hR : 0 ≤ R := by
      have : (0 : ℤ) ≤ ⌈6 * ‖z‖ / f⌉ := Int.ceil_nonneg (div_nonneg (by positivity) hf.le)
      dsimp only [R]; omega
    simp only [S, Finset.mem_product, Finset.mem_Icc]; omega
  let A : ℝ → ℂ := fun ε => ∑ k ∈ S, remTerm f z ε k
  let B : ℝ → ℂ := fun ε => ∑' k : ℤ × ℤ, if k ∈ S then 0 else remTerm f z ε k
  have hA_lim : Tendsto A (𝓝[>] 0) (𝓝 0) := by
    have hfin : ∀ k ∈ S, Tendsto (fun ε : ℝ => remTerm f z ε k) (𝓝[>] 0) (𝓝 0) := fun k _ => by
      dsimp only [remTerm]
      by_cases hk : k = (0, 0)
      · simp [hk]
      · simp only [if_neg hk]
        have hcont : Continuous fun ε : ℝ =>
            (((Real.exp (-(Real.pi * ε * ‖z - latPt f k‖ ^ 2)) : ℝ) : ℂ) -
              ((Real.exp (-(Real.pi * ε * ‖latPt f k‖ ^ 2)) : ℝ) : ℂ)) * (conj (z - latPt f k))⁻¹ -
            (-((Real.pi * ε : ℝ) : ℂ) * z -
              ((Real.pi * ε : ℝ) : ℂ) * conj z * (latPt f k / conj (latPt f k))) *
              ((Real.exp (-(Real.pi * ε * ‖latPt f k‖ ^ 2)) : ℝ) : ℂ) := by fun_prop
        have h0 := (hcont.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
        simpa using h0
    simpa [A] using tendsto_finsetSum S hfin
  have hB_lim : Tendsto B (𝓝[>] 0) (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hlim1 := (tendsto_eps_mul_inv_latPt_exp hf (by positivity : 0 < Real.pi / 4)).const_mul
      (72 * Real.pi * ‖z‖ ^ 2)
    have hlim2 := (tendsto_eps_mul_inv_latPt_exp hf Real.pi_pos).const_mul
      (7 * Real.pi * ‖z‖ ^ 2)
    have hupper : Tendsto (fun ε : ℝ =>
        (72 * Real.pi * ‖z‖ ^ 2) * (ε * ∑' k : ℤ × ℤ, invLatExp f ((Real.pi / 4) * ε) k) +
        (7 * Real.pi * ‖z‖ ^ 2) * (ε * ∑' k : ℤ × ℤ, invLatExp f (Real.pi * ε) k))
        (𝓝[>] 0) (𝓝 0) := by
      simpa [invLatExp] using hlim1.add hlim2
    refine squeeze_zero' (Filter.Eventually.of_forall fun _ => norm_nonneg _) ?_ hupper
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    have hs1 := (invLatExp_summable hf (mul_pos (by positivity : 0 < Real.pi / 4) hε)).mul_left
      ((72 * Real.pi * ‖z‖ ^ 2) * ε)
    have hs2 := (invLatExp_summable hf (mul_pos Real.pi_pos hε)).mul_left
      ((7 * Real.pi * ‖z‖ ^ 2) * ε)
    have hle_k : ∀ k : ℤ × ℤ,
        ‖if k ∈ S then (0 : ℂ) else remTerm f z ε k‖ ≤
        ((72 * Real.pi * ‖z‖ ^ 2) * ε) * invLatExp f ((Real.pi / 4) * ε) k +
        ((7 * Real.pi * ‖z‖ ^ 2) * ε) * invLatExp f (Real.pi * ε) k := fun k => by
      by_cases hk : k ∈ S
      · rw [if_pos hk, norm_zero]
        exact add_nonneg
          (mul_nonneg (by positivity) (invLatExp_nonneg _ _ k))
          (mul_nonneg (by positivity) (invLatExp_nonneg _ _ k))
      · rw [if_neg hk]
        have hk0 : k ≠ (0, 0) := fun h => hk (h ▸ h0S)
        have hb := remTerm_tail_bound hf z hε hk0 (hbig_out k hk)
        simpa [invLatExp, hk0] using hb
    have hsum_norm : Summable fun k : ℤ × ℤ => ‖if k ∈ S then (0 : ℂ) else remTerm f z ε k‖ :=
      Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hle_k (hs1.add hs2)
    calc ‖B ε‖
        ≤ ∑' k : ℤ × ℤ, ‖if k ∈ S then (0 : ℂ) else remTerm f z ε k‖ := norm_tsum_le_tsum_norm hsum_norm
      _ ≤ ∑' k : ℤ × ℤ, (((72 * Real.pi * ‖z‖ ^ 2) * ε) * invLatExp f ((Real.pi / 4) * ε) k +
            ((7 * Real.pi * ‖z‖ ^ 2) * ε) * invLatExp f (Real.pi * ε) k) :=
          Summable.tsum_le_tsum hle_k hsum_norm (hs1.add hs2)
      _ = (72 * Real.pi * ‖z‖ ^ 2) * (ε * ∑' k : ℤ × ℤ, invLatExp f ((Real.pi / 4) * ε) k) +
            (7 * Real.pi * ‖z‖ ^ 2) * (ε * ∑' k : ℤ × ℤ, invLatExp f (Real.pi * ε) k) := by
          rw [hs1.tsum_add hs2, tsum_mul_left, tsum_mul_left]; ring
  have hAB : Tendsto (fun ε : ℝ => A ε + B ε) (𝓝[>] 0) (𝓝 0) := by
    simpa using hA_lim.add hB_lim
  refine hAB.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  have hsum_B : Summable fun k : ℤ × ℤ => if k ∈ S then (0 : ℂ) else remTerm f z ε k := by
    have hs1 := (invLatExp_summable hf (mul_pos (by positivity : 0 < Real.pi / 4) hε)).mul_left
      ((72 * Real.pi * ‖z‖ ^ 2) * ε)
    have hs2 := (invLatExp_summable hf (mul_pos Real.pi_pos hε)).mul_left
      ((7 * Real.pi * ‖z‖ ^ 2) * ε)
    refine Summable.of_norm ?_
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => ?_) (hs1.add hs2)
    by_cases hk : k ∈ S
    · rw [if_pos hk, norm_zero]
      exact add_nonneg (mul_nonneg (by positivity) (invLatExp_nonneg _ _ k))
        (mul_nonneg (by positivity) (invLatExp_nonneg _ _ k))
    · rw [if_neg hk]
      have hk0 : k ≠ (0, 0) := fun h => hk (h ▸ h0S)
      simpa [invLatExp, hk0] using remTerm_tail_bound hf z hε hk0 (hbig_out k hk)
  have hsum_A : Summable fun k : ℤ × ℤ => if k ∈ S then remTerm f z ε k else 0 :=
    summable_of_ne_finset_zero (s := S) fun k hk => if_neg hk
  have hA_eq : A ε = ∑' k : ℤ × ℤ, if k ∈ S then remTerm f z ε k else 0 := by
    rw [tsum_eq_sum (s := S) (fun k hk => if_neg hk)]
    dsimp only [A]
    exact Finset.sum_congr rfl fun k hk => (if_pos hk).symm
  rw [hA_eq]
  dsimp only [B]
  rw [← hsum_A.tsum_add hsum_B]
  congr 1; ext k
  by_cases hk : k ∈ S <;> simp [hk]

private lemma tendsto_Ieps_sub_conj_zeta {f : ℝ} (hf : 0 < f) {z : ℂ}
    (hz : ∀ k : ℤ × ℤ, z - latPt f k ≠ 0) :
    Tendsto (fun ε : ℝ => Ieps f z ε - conj (zetaLat f z))
      (𝓝[>] 0) (𝓝 (-(((Real.pi / f ^ 2 : ℝ) : ℂ)) * z)) := by
  have h0_lim : Tendsto (fun ε : ℝ =>
      (((Real.exp (-(Real.pi * ε * ‖z‖ ^ 2)) : ℝ) : ℂ) - 1) * (conj z)⁻¹)
      (𝓝[>] 0) (𝓝 0) := by
    have hcont : Continuous fun ε : ℝ =>
        (((Real.exp (-(Real.pi * ε * ‖z‖ ^ 2)) : ℝ) : ℂ) - 1) * (conj z)⁻¹ := by fun_prop
    simpa using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
  have hS1_lim := tendsto_S1_zero hf hz
  have hR_lim := tendsto_remTerm_sum_zero hf z
  have hL_lim := tendsto_Lsum hf z
  have htotal : Tendsto (fun ε : ℝ =>
      (((Real.exp (-(Real.pi * ε * ‖z‖ ^ 2)) : ℝ) : ℂ) - 1) * (conj z)⁻¹ +
      (∑' k : ℤ × ℤ, if k = (0, 0) then (0 : ℂ) else
        (((Real.exp (-(Real.pi * ε * ‖latPt f k‖ ^ 2)) : ℝ) : ℂ) - 1) *
          conj ((z - latPt f k)⁻¹ + (latPt f k)⁻¹ + z / (latPt f k) ^ 2)) +
      (∑' k : ℤ × ℤ, remTerm f z ε k) +
      (-((Real.pi * ε : ℝ) : ℂ) * z *
        ∑' k : ℤ × ℤ, if k = (0, 0) then (0 : ℂ) else
          ((Real.exp (-(Real.pi * ε * ‖latPt f k‖ ^ 2)) : ℝ) : ℂ)))
      (𝓝[>] 0) (𝓝 (-(((Real.pi / f ^ 2 : ℝ) : ℂ)) * z)) := by
    simpa using ((h0_lim.add hS1_lim).add hR_lim).add hL_lim
  refine htotal.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  obtain ⟨δ, hδ_pos, hδ⟩ := exists_pos_lower_bound_latPt hf hz
  have hIeps_sum : Summable fun k : ℤ × ℤ =>
      ((Real.exp (-(Real.pi * ε * ‖z - latPt f k‖ ^ 2)) : ℝ) : ℂ) * (conj (z - latPt f k))⁻¹ := by
    refine Summable.of_norm ?_
    have hdom := (summable_exp_neg_shift_2d hf (mul_pos Real.pi_pos hε) z).mul_left δ⁻¹
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => ?_) hdom
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), norm_inv,
      Complex.norm_conj, mul_comm, show -(Real.pi * ε * ‖z - latPt f k‖ ^ 2) =
        -(Real.pi * ε) * ‖z - latPt f k‖ ^ 2 by ring]
    exact mul_le_mul_of_nonneg_right (inv_anti₀ hδ_pos (hδ k)) (Real.exp_pos _).le
  have hzeta_sum : Summable fun k : ℤ × ℤ =>
      conj ((z - latPt f k)⁻¹ + (latPt f k)⁻¹ + z / (latPt f k) ^ 2) := by
    refine Summable.of_norm ?_
    simpa only [Complex.norm_conj] using summable_zetaLat_terms hf hz
  have hexp0_sum : Summable fun k : ℤ × ℤ =>
      if k = (0, 0) then (0 : ℂ) else ((Real.exp (-(Real.pi * ε * ‖latPt f k‖ ^ 2)) : ℝ) : ℂ) := by
    refine Summable.of_norm ?_
    have hdom : Summable fun k : ℤ × ℤ => Real.exp (-(Real.pi * ε) * ‖latPt f k‖ ^ 2) := by
      refine (summable_exp_neg_shift_2d hf (mul_pos Real.pi_pos hε) 0).congr fun k => ?_
      rw [zero_sub, norm_neg]
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => ?_) hdom
    split_ifs
    · rw [norm_zero]; exact (Real.exp_pos _).le
    · rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      exact le_of_eq (by congr 1; ring)
  have hratio_sum : Summable fun k : ℤ × ℤ =>
      if k = (0, 0) then (0 : ℂ) else
        (latPt f k / conj (latPt f k)) * ((Real.exp (-(Real.pi * ε * ‖latPt f k‖ ^ 2)) : ℝ) : ℂ) := by
    refine Summable.of_norm ?_
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => ?_) hexp0_sum.norm
    split_ifs with hk
    · rw [norm_zero]
    · rw [norm_mul, norm_div, Complex.norm_conj,
        div_self (norm_pos_iff.mpr (latPt_ne_zero hf hk)).ne', one_mul]
  have hinv1_sum : Summable fun k : ℤ × ℤ =>
      if k = (0, 0) then (0 : ℂ) else
        ((Real.exp (-(Real.pi * ε * ‖latPt f k‖ ^ 2)) : ℝ) : ℂ) * (conj (latPt f k))⁻¹ := by
    refine Summable.of_norm ?_
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => ?_)
      (invLatExp_summable hf (mul_pos Real.pi_pos hε))
    split_ifs with hk
    · rw [norm_zero]; exact invLatExp_nonneg _ _ k
    · dsimp only [invLatExp]; rw [if_neg hk, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (Real.exp_pos _), norm_inv, Complex.norm_conj, mul_comm]
      exact le_of_eq (by congr 2; ring)
  have hinv2_sum : Summable fun k : ℤ × ℤ =>
      if k = (0, 0) then (0 : ℂ) else
        ((Real.exp (-(Real.pi * ε * ‖latPt f k‖ ^ 2)) : ℝ) : ℂ) * (conj (latPt f k) ^ 2)⁻¹ := by
    refine Summable.of_norm ?_
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => ?_)
      ((invLatExp_summable hf (mul_pos Real.pi_pos hε)).mul_left f⁻¹)
    split_ifs with hk
    · rw [norm_zero]; exact mul_nonneg (inv_nonneg.mpr hf.le) (invLatExp_nonneg _ _ k)
    · dsimp only [invLatExp]
      rw [if_neg hk, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
        norm_inv, norm_pow, Complex.norm_conj]
      have h1 : f ≤ ‖latPt f k‖ := by
        have hsq : f ^ 2 ≤ ‖latPt f k‖ ^ 2 := by
          rw [latPt_norm_sq]
          have hne : k.1 ≠ 0 ∨ k.2 ≠ 0 := by
            by_contra h
            exact hk (Prod.ext (by_contra fun h1 => h (Or.inl h1))
              (by_contra fun h2 => h (Or.inr h2)))
          have hge1 : (1 : ℝ) ≤ (k.1 : ℝ) ^ 2 + (k.2 : ℝ) ^ 2 := by
            rcases hne with h1 | h2
            · have habs : (1 : ℤ) ≤ |k.1| := Int.one_le_abs h1
              have hsq1 : (1 : ℤ) ≤ k.1 ^ 2 := by rw [← sq_abs]; nlinarith
              have h1R : (1 : ℝ) ≤ (k.1 : ℝ) ^ 2 := by exact_mod_cast hsq1
              linarith [sq_nonneg (k.2 : ℝ)]
            · have habs : (1 : ℤ) ≤ |k.2| := Int.one_le_abs h2
              have hsq2 : (1 : ℤ) ≤ k.2 ^ 2 := by rw [← sq_abs]; nlinarith
              have h2R : (1 : ℝ) ≤ (k.2 : ℝ) ^ 2 := by exact_mod_cast hsq2
              linarith [sq_nonneg (k.1 : ℝ)]
          nlinarith [sq_nonneg f]
        nlinarith [norm_nonneg (latPt f k)]
      have hinv := inv_anti₀ hf h1
      calc Real.exp (-(Real.pi * ε * ‖latPt f k‖ ^ 2)) * (‖latPt f k‖ ^ 2)⁻¹
          = ‖latPt f k‖⁻¹ * (‖latPt f k‖⁻¹ * Real.exp (-(Real.pi * ε) * ‖latPt f k‖ ^ 2)) := by
            rw [show -(Real.pi * ε * ‖latPt f k‖ ^ 2) = -(Real.pi * ε) * ‖latPt f k‖ ^ 2 by ring,
              sq, mul_inv]
            ring
        _ ≤ f⁻¹ * (‖latPt f k‖⁻¹ * Real.exp (-(Real.pi * ε) * ‖latPt f k‖ ^ 2)) :=
            mul_le_mul_of_nonneg_right hinv (mul_nonneg (inv_nonneg.mpr (norm_nonneg _)) (Real.exp_pos _).le)
  have hS1_sum : Summable fun k : ℤ × ℤ =>
      if k = (0, 0) then (0 : ℂ) else
        (((Real.exp (-(Real.pi * ε * ‖latPt f k‖ ^ 2)) : ℝ) : ℂ) - 1) *
          conj ((z - latPt f k)⁻¹ + (latPt f k)⁻¹ + z / (latPt f k) ^ 2) := by
    refine Summable.of_norm ?_
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => ?_) hzeta_sum.norm
    split_ifs
    · rw [norm_zero]; exact norm_nonneg _
    · rw [norm_mul]
      have harg : -(Real.pi * ε * ‖latPt f k‖ ^ 2) ≤ 0 := by
        have : 0 ≤ Real.pi * ε * ‖latPt f k‖ ^ 2 := by positivity
        linarith
      have hdiff : ‖((Real.exp (-(Real.pi * ε * ‖latPt f k‖ ^ 2)) : ℝ) : ℂ) - 1‖ ≤ 1 := by
        rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_le]
        constructor <;> linarith [Real.exp_pos (-(Real.pi * ε * ‖latPt f k‖ ^ 2)),
          Real.exp_le_one_iff.mpr harg]
      exact mul_le_of_le_one_left (norm_nonneg _) hdiff
  have hrem_sum : Summable fun k : ℤ × ℤ => remTerm f z ε k := by
    have hpt0 : Summable fun k : ℤ × ℤ =>
        if k = (0, 0) then (0 : ℂ) else
          ((Real.exp (-(Real.pi * ε * ‖z - latPt f k‖ ^ 2)) : ℝ) : ℂ) * (conj (z - latPt f k))⁻¹ := by
      refine Summable.of_norm ?_
      refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => ?_) hIeps_sum.norm
      split_ifs; rw [norm_zero]; exact norm_nonneg _; exact le_rfl
    have hpt1 : Summable fun k : ℤ × ℤ =>
        if k = (0, 0) then (0 : ℂ) else
          ((Real.exp (-(Real.pi * ε * ‖latPt f k‖ ^ 2)) : ℝ) : ℂ) * (conj (z - latPt f k))⁻¹ := by
      refine Summable.of_norm ?_
      refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => ?_) (hexp0_sum.norm.mul_left δ⁻¹)
      split_ifs with hk
      · rw [norm_zero, mul_zero]
      · rw [norm_mul, norm_inv, Complex.norm_conj, mul_comm]
        exact mul_le_mul_of_nonneg_right (inv_anti₀ hδ_pos (hδ k)) (norm_nonneg _)
    have hcomb := (hpt0.sub hpt1).sub
      ((hexp0_sum.mul_left (-((Real.pi * ε : ℝ) : ℂ) * z)).sub
        (hratio_sum.mul_left (((Real.pi * ε : ℝ) : ℂ) * conj z)))
    refine hcomb.congr fun k => ?_
    dsimp only [remTerm]
    by_cases hk : k = (0, 0)
    · simp [hk]
    · simp only [if_neg hk]; ring
  have h0_pt : Summable fun k : ℤ × ℤ =>
      if k = (0, 0) then (((Real.exp (-(Real.pi * ε * ‖z‖ ^ 2)) : ℝ) : ℂ) - 1) * (conj z)⁻¹ else 0 :=
    summable_of_ne_finset_zero (s := {(0, 0)}) fun k hk => by
      simp only [Finset.mem_singleton] at hk; rw [if_neg hk]
  have hconj_zeta : conj (zetaLat f z) =
      ∑' k : ℤ × ℤ, conj ((z - latPt f k)⁻¹ + (latPt f k)⁻¹ + z / (latPt f k) ^ 2) := by
    dsimp only [zetaLat]
    exact (((summable_zetaLat_terms hf hz).of_norm).hasSum.map
      Complex.conjCLE.toAddMonoidHom Complex.conjCLE.continuous).tsum_eq.symm
  rw [hconj_zeta]
  dsimp only [Ieps]
  rw [← hIeps_sum.tsum_sub hzeta_sum]
  have hlhs_add :
      (((Real.exp (-(Real.pi * ε * ‖z‖ ^ 2)) : ℝ) : ℂ) - 1) * (conj z)⁻¹ +
      (∑' k : ℤ × ℤ, if k = (0, 0) then (0 : ℂ) else
        (((Real.exp (-(Real.pi * ε * ‖latPt f k‖ ^ 2)) : ℝ) : ℂ) - 1) *
          conj ((z - latPt f k)⁻¹ + (latPt f k)⁻¹ + z / (latPt f k) ^ 2)) +
      (∑' k : ℤ × ℤ, remTerm f z ε k) +
      (-((Real.pi * ε : ℝ) : ℂ) * z *
        ∑' k : ℤ × ℤ, if k = (0, 0) then (0 : ℂ) else
          ((Real.exp (-(Real.pi * ε * ‖latPt f k‖ ^ 2)) : ℝ) : ℂ)) =
      (((Real.exp (-(Real.pi * ε * ‖z‖ ^ 2)) : ℝ) : ℂ) - 1) * (conj z)⁻¹ +
      (∑' k : ℤ × ℤ, if k = (0, 0) then (0 : ℂ) else
        (((Real.exp (-(Real.pi * ε * ‖latPt f k‖ ^ 2)) : ℝ) : ℂ) - 1) *
          conj ((z - latPt f k)⁻¹ + (latPt f k)⁻¹ + z / (latPt f k) ^ 2)) +
      (∑' k : ℤ × ℤ, remTerm f z ε k) +
      (-((Real.pi * ε : ℝ) : ℂ) * z *
        ∑' k : ℤ × ℤ, if k = (0, 0) then (0 : ℂ) else
          ((Real.exp (-(Real.pi * ε * ‖latPt f k‖ ^ 2)) : ℝ) : ℂ)) +
      ((-((Real.pi * ε : ℝ) : ℂ) * conj z) * (∑' k : ℤ × ℤ, if k = (0, 0) then (0 : ℂ) else
        (latPt f k / conj (latPt f k)) * ((Real.exp (-(Real.pi * ε * ‖latPt f k‖ ^ 2)) : ℝ) : ℂ)) -
      ((∑' k : ℤ × ℤ, if k = (0, 0) then (0 : ℂ) else
        ((Real.exp (-(Real.pi * ε * ‖latPt f k‖ ^ 2)) : ℝ) : ℂ) * (conj (latPt f k))⁻¹) +
      conj z * (∑' k : ℤ × ℤ, if k = (0, 0) then (0 : ℂ) else
        ((Real.exp (-(Real.pi * ε * ‖latPt f k‖ ^ 2)) : ℝ) : ℂ) * (conj (latPt f k) ^ 2)⁻¹))) := by
    rw [tsum_latPt_inv_exp_zero, tsum_latPt_sq_inv_exp_zero, tsum_latPt_ratio_exp_zero]
    ring
  rw [hlhs_add]
  have h0_eq : (((Real.exp (-(Real.pi * ε * ‖z‖ ^ 2)) : ℝ) : ℂ) - 1) * (conj z)⁻¹ =
      ∑' k : ℤ × ℤ, if k = ((0 : ℤ), (0 : ℤ)) then
        (((Real.exp (-(Real.pi * ε * ‖z‖ ^ 2)) : ℝ) : ℂ) - 1) * (conj z)⁻¹ else 0 :=
    (tsum_ite_eq ((0 : ℤ), (0 : ℤ))
      (fun _ => (((Real.exp (-(Real.pi * ε * ‖z‖ ^ 2)) : ℝ) : ℂ) - 1) * (conj z)⁻¹)).symm
  rw [h0_eq, ← tsum_mul_left, ← tsum_mul_left, ← tsum_mul_left]
  have hs_1 := h0_pt.add hS1_sum
  have hs_2 := hs_1.add hrem_sum
  have hs_3 := hs_2.add (hexp0_sum.mul_left (-((Real.pi * ε : ℝ) : ℂ) * z))
  have hs_4 := (hratio_sum.mul_left (-((Real.pi * ε : ℝ) : ℂ) * conj z)).sub
    (hinv1_sum.add (hinv2_sum.mul_left (conj z)))
  rw [← h0_pt.tsum_add hS1_sum, ← hs_1.tsum_add hrem_sum,
    ← hs_2.tsum_add (hexp0_sum.mul_left (-((Real.pi * ε : ℝ) : ℂ) * z)),
    ← hinv1_sum.tsum_add (hinv2_sum.mul_left (conj z)),
    ← (hratio_sum.mul_left (-((Real.pi * ε : ℝ) : ℂ) * conj z)).tsum_sub
      (hinv1_sum.add (hinv2_sum.mul_left (conj z))),
    ← hs_3.tsum_add hs_4]
  congr 1; ext k
  by_cases hk : k = (0, 0)
  · subst hk
    simp only [remTerm, latPt_zero, sub_zero, inv_zero, zero_pow two_ne_zero, div_zero, add_zero,
      if_true, map_inv₀]
    ring
  · simp only [remTerm, if_neg hk, map_add, map_inv₀, map_div₀, map_pow]
    ring

/- Section 5: Compact-Interval Fricke Inversion, Tail Vanishing, and Main Proof -/

private lemma gaussianInt_coe_complex (b : GaussianInt) :
    (b : ℂ) = (b.re : ℂ) + (b.im : ℂ) * Complex.I := by
  apply Complex.ext <;> simp

private lemma b_not_mem_latPt {n : ℕ} {b : GaussianInt}
    (hd : (⟨2, 2⟩ : GaussianInt) ∣ b - 1) (k : ℤ × ℤ) :
    (b : ℂ) - latPt ((4 * n : ℕ) : ℝ) k ≠ 0 := by
  obtain ⟨hodd, _, _⟩ := (dvd_two_add_two_I_iff b).mp hd
  intro h0
  have hre := congrArg Complex.re h0
  rw [gaussianInt_coe_complex] at hre
  simp only [latPt, Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.intCast_re,
    Complex.intCast_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.zero_re, mul_zero, mul_one, sub_zero, zero_mul, add_zero] at hre
  have hZ : b.re - ((4 * n : ℕ) : ℤ) * k.1 = 0 := by exact_mod_cast hre
  have h2 : (b.re - ((4 * n : ℕ) : ℤ) * k.1) % 2 = 0 := by rw [hZ]; norm_num
  have hmod : (b.re - ((4 * n : ℕ) : ℤ) * k.1) % 2 = b.re % 2 := by
    have : b.re - ((4 * n : ℕ) : ℤ) * k.1 = b.re + 2 * (-(2 * (n : ℤ) * k.1)) := by
      push_cast; ring
    rw [this, Int.add_mul_emod_self_left]
  omega

private lemma a_mul_b_not_mem_latPt {n : ℕ} {b : GaussianInt}
    (hd : (⟨2, 2⟩ : GaussianInt) ∣ b - 1) (k : ℤ × ℤ) :
    ((1 + 3 * (4 * n) : ℕ) : ℂ) * (b : ℂ) - latPt ((4 * n : ℕ) : ℝ) k ≠ 0 := by
  have hshift : ((1 + 3 * (4 * n) : ℕ) : ℂ) * (b : ℂ) =
      (b : ℂ) + latPt ((4 * n : ℕ) : ℝ) (3 * b.re, 3 * b.im) := by
    rw [gaussianInt_coe_complex]
    dsimp only [latPt]
    push_cast; ring
  rw [hshift]
  have hsub : (b : ℂ) + latPt ((4 * n : ℕ) : ℝ) (3 * b.re, 3 * b.im) - latPt ((4 * n : ℕ) : ℝ) k =
      (b : ℂ) - latPt ((4 * n : ℕ) : ℝ) (k.1 - 3 * b.re, k.2 - 3 * b.im) := by
    dsimp only [latPt]; push_cast; ring
  rw [hsub]
  exact b_not_mem_latPt hd (k.1 - 3 * b.re, k.2 - 3 * b.im)

private lemma integrable_tsum_of_summable_integral_norm_pair
    {μ : Measure ℝ} {F : ℤ × ℤ → ℝ → ℂ}
    (hF_int : ∀ i : ℤ × ℤ, Integrable (F i) μ)
    (hF_sum : Summable fun i : ℤ × ℤ => ∫ a, ‖F i a‖ ∂μ) :
    Integrable (fun a : ℝ => ∑' i : ℤ × ℤ, F i a) μ := by
  have hne : ∑' i : ℤ × ℤ, ∫⁻ a, ‖F i a‖ₑ ∂μ ≠ ⊤ := by
    have hEq : (fun i : ℤ × ℤ => ∫⁻ a, ‖F i a‖ₑ ∂μ) =
        fun i : ℤ × ℤ => ‖∫ a, ‖F i a‖ ∂μ‖ₑ := by
      ext i
      change ∫⁻ a, (‖F i a‖₊ : ENNReal) ∂μ = ‖∫ a, ‖F i a‖ ∂μ‖ₑ
      rw [lintegral_coe_eq_integral _ (hF_int i).norm,
        Real.enorm_eq_ofReal (integral_nonneg fun a => norm_nonneg (F i a))]
      simp only [coe_nnnorm]
    rw [hEq]
    exact ENNReal.tsum_coe_ne_top_iff_summable.2 <| NNReal.summable_coe.1 hF_sum.abs
  have hf'' : ∀ i : ℤ × ℤ, AEMeasurable (fun a => ‖F i a‖ₑ) μ := fun i =>
    (hF_int i).aestronglyMeasurable.enorm
  have hlt : ∫⁻ a, ∑' i : ℤ × ℤ, ‖F i a‖ₑ ∂μ < ⊤ := by
    rwa [lintegral_tsum hf'', lt_top_iff_ne_top]
  have hae_sum : ∀ᵐ a ∂μ, Summable fun i : ℤ × ℤ => ‖F i a‖ := by
    refine (ae_lt_top' (AEMeasurable.tsum hf'') hlt.ne).mono fun a ha => ?_
    have hcoe : Summable fun i : ℤ × ℤ => (‖F i a‖₊ : ℝ) := by
      rw [← ENNReal.tsum_coe_ne_top_iff_summable_coe]
      exact ha.ne
    simpa [coe_nnnorm] using hcoe
  have haesm : AEStronglyMeasurable (fun a : ℝ => ∑' i : ℤ × ℤ, F i a) μ := by
    let e : ℕ ≃ ℤ × ℤ := (Denumerable.eqv (ℤ × ℤ)).symm
    refine aestronglyMeasurable_of_tendsto_ae atTop
      (f := fun N a => ∑ k ∈ Finset.range N, F (e k) a)
      (fun N => Finset.aestronglyMeasurable_fun_sum _ fun k _ => (hF_int (e k)).aestronglyMeasurable) ?_
    filter_upwards [hae_sum] with a ha
    have hsumF : Summable fun i : ℤ × ℤ => F i a := ha.of_norm
    have hsum_e : HasSum (fun k : ℕ => F (e k) a) (∑' i : ℤ × ℤ, F i a) := by
      rw [← e.tsum_eq (fun i => F i a)]
      exact (e.summable_iff.mpr hsumF).hasSum
    exact hsum_e.tendsto_sum_nat
  refine ⟨haesm, ?_⟩
  dsimp [HasFiniteIntegral]
  have hle_ae : ∀ᵐ a ∂μ, ‖∑' i : ℤ × ℤ, F i a‖ₑ ≤ ∑' i : ℤ × ℤ, ‖F i a‖ₑ := by
    filter_upwards [hae_sum] with a ha
    have hle : ‖∑' i : ℤ × ℤ, F i a‖ ≤ ∑' i : ℤ × ℤ, ‖F i a‖ := norm_tsum_le_tsum_norm ha
    have htsum_coe : (↑(∑' i : ℤ × ℤ, ‖F i a‖₊) : ℝ) = ∑' i : ℤ × ℤ, ‖F i a‖ := by
      rw [NNReal.coe_tsum]; simp [coe_nnnorm]
    have h1 : ‖∑' i : ℤ × ℤ, F i a‖₊ ≤ ∑' i : ℤ × ℤ, ‖F i a‖₊ := by
      exact_mod_cast htsum_coe ▸ hle
    calc ‖∑' i : ℤ × ℤ, F i a‖ₑ = (‖∑' i : ℤ × ℤ, F i a‖₊ : ENNReal) := rfl
      _ ≤ ((∑' i : ℤ × ℤ, ‖F i a‖₊ : NNReal) : ENNReal) := ENNReal.coe_le_coe.mpr h1
      _ = ∑' i : ℤ × ℤ, (‖F i a‖₊ : ENNReal) := ENNReal.coe_tsum (by
          rw [← NNReal.summable_coe]; simpa [coe_nnnorm] using ha)
      _ = ∑' i : ℤ × ℤ, ‖F i a‖ₑ := rfl
  exact lt_of_le_of_lt (lintegral_mono_ae hle_ae) hlt

private lemma integrableOn_Ioi_thetaN (n : ℕ) {ε : ℝ} (hε : 0 < ε) :
    IntegrableOn (thetaN n) (Ioi ε) volume := by
  have hterm_int : ∀ α : ℤ × ℤ,
      Integrable (fun t : ℝ =>
        ((chi n ⟨α.1, α.2⟩ : ℤ) : ℂ) * ((α.1 : ℂ) + (α.2 : ℂ) * Complex.I) *
          Complex.exp (-((Real.pi * t : ℝ) : ℂ) * ((α.1 : ℂ) ^ 2 + (α.2 : ℂ) ^ 2)))
        (volume.restrict (Ioi ε)) := fun α => by
    by_cases hα : α = (0, 0)
    · subst hα; simp
    · have hw : (α.1 : ℂ) + (α.2 : ℂ) * Complex.I ≠ 0 := by
        simpa [latPt] using latPt_ne_zero zero_lt_one hα
      have ha : 0 < Real.pi * ((α.1 : ℝ) ^ 2 + (α.2 : ℝ) ^ 2) := by
        have hnsq : ‖(α.1 : ℂ) + (α.2 : ℂ) * Complex.I‖ ^ 2 = (α.1 : ℝ) ^ 2 + (α.2 : ℝ) ^ 2 := by
          simpa [latPt] using latPt_norm_sq 1 α
        rw [← hnsq]
        exact mul_pos Real.pi_pos (sq_pos_of_pos (norm_pos_iff.mpr hw))
      have hreal := (integrableOn_Ioi_exp_neg_mul (ε := ε) ha).const_mul
        (‖((chi n ⟨α.1, α.2⟩ : ℤ) : ℂ) * ((α.1 : ℂ) + (α.2 : ℂ) * Complex.I)‖)
      refine hreal.mono' (by fun_prop) (Filter.Eventually.of_forall fun t => ?_)
      rw [norm_mul, norm_cexp_neg_sum_sq, ← Real.exp_add]
      exact le_of_eq (by congr 2; ring)
  have hterm_norm : Summable fun α : ℤ × ℤ =>
      ∫ t in Ioi ε,
        ‖((chi n ⟨α.1, α.2⟩ : ℤ) : ℂ) * ((α.1 : ℂ) + (α.2 : ℂ) * Complex.I) *
          Complex.exp (-((Real.pi * t : ℝ) : ℂ) * ((α.1 : ℂ) ^ 2 + (α.2 : ℂ) ^ 2))‖ := by
    have hdom := (invLatExp_summable zero_lt_one (mul_pos Real.pi_pos hε)).mul_left Real.pi⁻¹
    have hle : ∀ α : ℤ × ℤ,
        (∫ t in Ioi ε,
          ‖((chi n ⟨α.1, α.2⟩ : ℤ) : ℂ) * ((α.1 : ℂ) + (α.2 : ℂ) * Complex.I) *
            Complex.exp (-((Real.pi * t : ℝ) : ℂ) * ((α.1 : ℂ) ^ 2 + (α.2 : ℂ) ^ 2))‖) ≤
        Real.pi⁻¹ * invLatExp 1 (Real.pi * ε) α := fun α => by
      by_cases hα : α = (0, 0)
      · subst hα; simp [invLatExp]
      · have hw : latPt 1 α ≠ 0 := latPt_ne_zero zero_lt_one hα
        have hlat : latPt 1 α = (α.1 : ℂ) + (α.2 : ℂ) * Complex.I := by simp [latPt]
        have hnsq : ‖latPt 1 α‖ ^ 2 = (α.1 : ℝ) ^ 2 + (α.2 : ℝ) ^ 2 := by
          simpa using latPt_norm_sq 1 α
        have ha : 0 < Real.pi * ‖latPt 1 α‖ ^ 2 :=
          mul_pos Real.pi_pos (sq_pos_of_pos (norm_pos_iff.mpr hw))
        have hrew : ∀ t : ℝ,
            ‖((chi n ⟨α.1, α.2⟩ : ℤ) : ℂ) * ((α.1 : ℂ) + (α.2 : ℂ) * Complex.I) *
              Complex.exp (-((Real.pi * t : ℝ) : ℂ) * ((α.1 : ℂ) ^ 2 + (α.2 : ℂ) ^ 2))‖ =
            (‖((chi n ⟨α.1, α.2⟩ : ℤ) : ℂ)‖ * ‖latPt 1 α‖) *
              Real.exp (-(Real.pi * ‖latPt 1 α‖ ^ 2) * t) := fun t => by
          rw [norm_mul, norm_mul, ← hlat, norm_cexp_neg_sum_sq, ← Real.exp_add, hnsq]
          congr 2; ring
        simp_rw [hrew, integral_const_mul, integral_Ioi_exp_neg_mul ha]
        dsimp only [invLatExp]
        rw [if_neg hα]
        have hchi : ‖((chi n ⟨α.1, α.2⟩ : ℤ) : ℂ)‖ ≤ 1 := chi_norm_le_one n ⟨α.1, α.2⟩
        have hnw : ‖latPt 1 α‖ ≠ 0 := (norm_pos_iff.mpr hw).ne'
        have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
        calc ‖((chi n ⟨α.1, α.2⟩ : ℤ) : ℂ)‖ * ‖latPt 1 α‖ *
              (Real.exp (-(Real.pi * ‖latPt 1 α‖ ^ 2) * ε) / (Real.pi * ‖latPt 1 α‖ ^ 2))
            ≤ 1 * ‖latPt 1 α‖ *
              (Real.exp (-(Real.pi * ‖latPt 1 α‖ ^ 2) * ε) / (Real.pi * ‖latPt 1 α‖ ^ 2)) := by
                gcongr
          _ = Real.pi⁻¹ * (‖latPt 1 α‖⁻¹ * Real.exp (-(Real.pi * ε) * ‖latPt 1 α‖ ^ 2)) := by
                rw [show -(Real.pi * ‖latPt 1 α‖ ^ 2) * ε = -(Real.pi * ε) * ‖latPt 1 α‖ ^ 2 by ring]
                field_simp [hnw, hpi]
    exact Summable.of_nonneg_of_le (fun _ => integral_nonneg fun _ => norm_nonneg _) hle hdom
  exact integrable_tsum_of_summable_integral_norm_pair hterm_int hterm_norm

private lemma thetaN_continuousOn (n : ℕ) : ContinuousOn (thetaN n) (Ioi (0 : ℝ)) := by
  intro t (ht : 0 < t)
  refine (continuous_tsum_of_bound (x₀ := t) (s := Ioo (t / 2) (2 * t))
    (Ioo_mem_nhds (by linarith) (by linarith))
    (summable_thetaN_terms n (half_pos ht)) ?_ ?_).continuousWithinAt
  · intro α x hx
    simp only [norm_mul, norm_cexp_neg_sum_sq, ← Real.exp_add]
    have hexp : Real.exp (-(Real.pi * x) * (α.1 : ℝ) ^ 2 + -(Real.pi * x) * (α.2 : ℝ) ^ 2) ≤
        Real.exp (-(Real.pi * (t / 2)) * (α.1 : ℝ) ^ 2 + -(Real.pi * (t / 2)) * (α.2 : ℝ) ^ 2) := by
      apply Real.exp_le_exp.mpr
      have hsq : 0 ≤ (α.1 : ℝ) ^ 2 + (α.2 : ℝ) ^ 2 := by positivity
      have hprod : 0 ≤ Real.pi * (x - t / 2) * ((α.1 : ℝ) ^ 2 + (α.2 : ℝ) ^ 2) :=
        mul_nonneg (mul_nonneg Real.pi_pos.le (by linarith [hx.1])) hsq
      linarith
    exact mul_le_mul_of_nonneg_left hexp (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  · intro α
    exact (by fun_prop : Continuous fun x : ℝ =>
      ((chi n ⟨α.1, α.2⟩ : ℤ) : ℂ) * ((α.1 : ℂ) + (α.2 : ℂ) * Complex.I) *
        Complex.exp (-((Real.pi * x : ℝ) : ℂ) * ((α.1 : ℂ) ^ 2 + (α.2 : ℂ) ^ 2))).continuousAt

private lemma integral_thetaN_compact_zero {n : ℕ} [NeZero n] [NeZero (4 * n)]
    (hodd : Odd n) (hsf : Squarefree n) (hn8 : n % 8 = 5 ∨ n % 8 = 7)
    {ε : ℝ} (hε : 0 < ε) (hε_lt : ε < 1 / (8 * (n : ℝ) ^ 2 * ε)) :
    (∫ t in ε..(1 / (8 * (n : ℝ) ^ 2 * ε)), thetaN n t) = 0 := by
  let c : ℝ := 1 / (8 * (n : ℝ) ^ 2)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  have hc_pos : 0 < c := by dsimp only [c]; positivity
  let b : ℝ := c / ε
  have hb_eq : b = 1 / (8 * (n : ℝ) ^ 2 * ε) := by dsimp only [b, c]; ring
  rw [← hb_eq]
  have hεb : ε < b := by rwa [hb_eq]
  have hpos_uIcc : ∀ u ∈ Set.uIcc ε b, 0 < u := fun u hu => by
    rw [Set.uIcc_of_le hεb.le] at hu
    exact lt_of_lt_of_le hε hu.1
  let φ : ℝ → ℝ := fun u => c / u
  let φ' : ℝ → ℝ := fun u => -(c / u ^ 2)
  have hφ_deriv : ∀ u ∈ Set.uIcc ε b, HasDerivAt φ (φ' u) u := fun u hu => by
    have hu0 : u ≠ 0 := (hpos_uIcc u hu).ne'
    dsimp only [φ, φ']
    have hinv : HasDerivAt (fun x : ℝ => x⁻¹) (-(u ^ 2)⁻¹) u := hasDerivAt_inv hu0
    have hmul : HasDerivAt (fun x : ℝ => c * x⁻¹) (c * -(u ^ 2)⁻¹) u := hinv.const_mul c
    have hfn : (fun x : ℝ => c * x⁻¹) = (fun x : ℝ => c / x) := by ext x; rw [div_eq_mul_inv]
    rw [hfn] at hmul
    refine hmul.congr_deriv ?_
    ring
  have hφ_cont : ContinuousOn φ (Set.uIcc ε b) := fun u hu =>
    (hφ_deriv u hu).continuousAt.continuousWithinAt
  have hφ'_cont : ContinuousOn φ' (Set.uIcc ε b) := fun u hu => by
    have hu0 : u ≠ 0 := (hpos_uIcc u hu).ne'
    dsimp only [φ']
    exact (continuousAt_const.div (continuousAt_id.pow 2) (pow_ne_zero 2 hu0)).neg.continuousWithinAt
  have himg : φ '' Set.uIcc ε b ⊆ Ioi (0 : ℝ) := by
    rintro y ⟨u, hu, rfl⟩
    exact div_pos hc_pos (hpos_uIcc u hu)
  have hsub := intervalIntegral.integral_deriv_smul_comp''
    hφ_cont
    (fun u hu => (hφ_deriv u (Set.Ioo_subset_Icc_self hu)).hasDerivWithinAt)
    hφ'_cont
    ((thetaN_continuousOn n).mono himg)
  have hφ_ε : φ ε = b := rfl
  have hφ_b : φ b = ε := by dsimp only [φ, b]; field_simp [hc_pos.ne', hε.ne']
  have hlhs : (∫ u in ε..b, φ' u • (thetaN n ∘ φ) u) = ∫ u in ε..b, thetaN n u := by
    refine intervalIntegral.integral_congr fun u hu => ?_
    have hu_pos : 0 < u := hpos_uIcc u hu
    have hfe := thetaN_functional_eq hodd hsf hn8 hu_pos
    dsimp only [φ', φ, Function.comp_def]
    rw [Complex.real_smul]
    have hφ_arg : c / u = 1 / (8 * (n : ℝ) ^ 2 * u) := by dsimp only [c]; ring
    have hc_coe : ((-(c / u ^ 2) : ℝ) : ℂ) = -(1 / (8 * (n : ℂ) ^ 2 * (u : ℂ) ^ 2)) := by
      dsimp only [c]; push_cast; ring
    rw [hφ_arg, hc_coe]
    exact hfe.symm
  have hsym : (∫ u in b..ε, thetaN n u) = -∫ u in ε..b, thetaN n u :=
    intervalIntegral.integral_symm ε b
  rw [hφ_ε, hφ_b, hsym, hlhs] at hsub
  linear_combination hsub / 2

private lemma tendsto_integral_Ioi_thetaN_zero {n : ℕ} [NeZero n] [NeZero (4 * n)]
    (hodd : Odd n) (hsf : Squarefree n) (hn8 : n % 8 = 5 ∨ n % 8 = 7) :
    Tendsto (fun ε : ℝ => ∫ t in Ioi ε, thetaN n t) (𝓝[>] 0) (𝓝 0) := by
  let c : ℝ := 1 / (8 * (n : ℝ) ^ 2)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  have hc_pos : 0 < c := by dsimp only [c]; positivity
  let C0 : ℝ := Real.pi⁻¹ * ∑' α : ℤ × ℤ, Real.exp (-Real.pi * ((α.1 : ℝ) ^ 2 + (α.2 : ℝ) ^ 2))
  have htail_bound : ∀ M : ℝ, 1 ≤ M →
      ‖∫ t in Ioi M, thetaN n t‖ ≤ C0 * Real.exp (-Real.pi * (M - 1)) := fun M hM => by
    have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one hM
    have hterm_int : ∀ α : ℤ × ℤ,
        Integrable (fun t : ℝ =>
          ((chi n ⟨α.1, α.2⟩ : ℤ) : ℂ) * ((α.1 : ℂ) + (α.2 : ℂ) * Complex.I) *
            Complex.exp (-((Real.pi * t : ℝ) : ℂ) * ((α.1 : ℂ) ^ 2 + (α.2 : ℂ) ^ 2)))
          (volume.restrict (Ioi M)) := fun α => by
      by_cases hα : α = (0, 0)
      · subst hα; simp
      · have hw : (α.1 : ℂ) + (α.2 : ℂ) * Complex.I ≠ 0 := by
          simpa [latPt] using latPt_ne_zero zero_lt_one hα
        have ha : 0 < Real.pi * ((α.1 : ℝ) ^ 2 + (α.2 : ℝ) ^ 2) := by
          have hnsq : ‖(α.1 : ℂ) + (α.2 : ℂ) * Complex.I‖ ^ 2 = (α.1 : ℝ) ^ 2 + (α.2 : ℝ) ^ 2 := by
            simpa [latPt] using latPt_norm_sq 1 α
          rw [← hnsq]; exact mul_pos Real.pi_pos (sq_pos_of_pos (norm_pos_iff.mpr hw))
        have hreal := (integrableOn_Ioi_exp_neg_mul (ε := M) ha).const_mul
          ‖((chi n ⟨α.1, α.2⟩ : ℤ) : ℂ) * ((α.1 : ℂ) + (α.2 : ℂ) * Complex.I)‖
        refine hreal.mono' (by fun_prop) (Filter.Eventually.of_forall fun t => ?_)
        rw [norm_mul, norm_cexp_neg_sum_sq, ← Real.exp_add]
        exact le_of_eq (by congr 2; ring)
    have h2D_sum : Summable fun α : ℤ × ℤ => Real.exp (-Real.pi * ((α.1 : ℝ) ^ 2 + (α.2 : ℝ) ^ 2)) := by
      refine (summable_exp_neg_shift_2d zero_lt_one Real.pi_pos 0).congr fun α => ?_
      rw [zero_sub, norm_neg, latPt_norm_sq, one_pow, one_mul]
    have hle_α : ∀ α : ℤ × ℤ,
        (∫ t in Ioi M,
          ‖((chi n ⟨α.1, α.2⟩ : ℤ) : ℂ) * ((α.1 : ℂ) + (α.2 : ℂ) * Complex.I) *
            Complex.exp (-((Real.pi * t : ℝ) : ℂ) * ((α.1 : ℂ) ^ 2 + (α.2 : ℂ) ^ 2))‖) ≤
        (Real.pi⁻¹ * Real.exp (-Real.pi * (M - 1))) *
          Real.exp (-Real.pi * ((α.1 : ℝ) ^ 2 + (α.2 : ℝ) ^ 2)) := fun α => by
      by_cases hα : α = (0, 0)
      · subst hα; simp; positivity
      · have hw : latPt 1 α ≠ 0 := latPt_ne_zero zero_lt_one hα
        have hlat : latPt 1 α = (α.1 : ℂ) + (α.2 : ℂ) * Complex.I := by simp [latPt]
        have hnsq : ‖latPt 1 α‖ ^ 2 = (α.1 : ℝ) ^ 2 + (α.2 : ℝ) ^ 2 := by
          simpa using latPt_norm_sq 1 α
        have hge1 : (1 : ℝ) ≤ (α.1 : ℝ) ^ 2 + (α.2 : ℝ) ^ 2 := by
          have hne : α.1 ≠ 0 ∨ α.2 ≠ 0 := by
            by_contra h
            exact hα (Prod.ext (by_contra fun h1 => h (Or.inl h1))
              (by_contra fun h2 => h (Or.inr h2)))
          rcases hne with h1 | h2
          · have habs : (1 : ℤ) ≤ |α.1| := Int.one_le_abs h1
            have hsq1 : (1 : ℤ) ≤ α.1 ^ 2 := by rw [← sq_abs]; nlinarith
            have h1R : (1 : ℝ) ≤ (α.1 : ℝ) ^ 2 := by exact_mod_cast hsq1
            linarith [sq_nonneg (α.2 : ℝ)]
          · have habs : (1 : ℤ) ≤ |α.2| := Int.one_le_abs h2
            have hsq2 : (1 : ℤ) ≤ α.2 ^ 2 := by rw [← sq_abs]; nlinarith
            have h2R : (1 : ℝ) ≤ (α.2 : ℝ) ^ 2 := by exact_mod_cast hsq2
            linarith [sq_nonneg (α.1 : ℝ)]
        have hnw1 : (1 : ℝ) ≤ ‖latPt 1 α‖ := by nlinarith [norm_nonneg (latPt 1 α), hnsq, hge1]
        have ha : 0 < Real.pi * ‖latPt 1 α‖ ^ 2 :=
          mul_pos Real.pi_pos (sq_pos_of_pos (norm_pos_iff.mpr hw))
        have hrew : ∀ t : ℝ,
            ‖((chi n ⟨α.1, α.2⟩ : ℤ) : ℂ) * ((α.1 : ℂ) + (α.2 : ℂ) * Complex.I) *
              Complex.exp (-((Real.pi * t : ℝ) : ℂ) * ((α.1 : ℂ) ^ 2 + (α.2 : ℂ) ^ 2))‖ =
            (‖((chi n ⟨α.1, α.2⟩ : ℤ) : ℂ)‖ * ‖latPt 1 α‖) *
              Real.exp (-(Real.pi * ‖latPt 1 α‖ ^ 2) * t) := fun t => by
          rw [norm_mul, norm_mul, ← hlat, norm_cexp_neg_sum_sq, ← Real.exp_add, hnsq]
          congr 2; ring
        simp_rw [hrew, integral_const_mul, integral_Ioi_exp_neg_mul ha]
        have hchi : ‖((chi n ⟨α.1, α.2⟩ : ℤ) : ℂ)‖ ≤ 1 := chi_norm_le_one n ⟨α.1, α.2⟩
        have hnw : ‖latPt 1 α‖ ≠ 0 := (norm_pos_iff.mpr hw).ne'
        have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
        have hexp_le : Real.exp (-(Real.pi * ‖latPt 1 α‖ ^ 2) * M) ≤
            Real.exp (-Real.pi * (M - 1)) * Real.exp (-Real.pi * ((α.1 : ℝ) ^ 2 + (α.2 : ℝ) ^ 2)) := by
          rw [← Real.exp_add, hnsq]
          apply Real.exp_le_exp.mpr
          have hprod : 0 ≤ (M - 1) * (((α.1 : ℝ) ^ 2 + (α.2 : ℝ) ^ 2) - 1) :=
            mul_nonneg (by linarith) (by linarith)
          nlinarith [Real.pi_pos, hprod]
        have hinv1 : ‖latPt 1 α‖⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hnw1
        calc ‖((chi n ⟨α.1, α.2⟩ : ℤ) : ℂ)‖ * ‖latPt 1 α‖ *
              (Real.exp (-(Real.pi * ‖latPt 1 α‖ ^ 2) * M) / (Real.pi * ‖latPt 1 α‖ ^ 2))
            ≤ 1 * ‖latPt 1 α‖ *
              (Real.exp (-(Real.pi * ‖latPt 1 α‖ ^ 2) * M) / (Real.pi * ‖latPt 1 α‖ ^ 2)) := by
                gcongr
          _ = Real.pi⁻¹ * ‖latPt 1 α‖⁻¹ * Real.exp (-(Real.pi * ‖latPt 1 α‖ ^ 2) * M) := by
                field_simp [hnw, hpi]
          _ ≤ Real.pi⁻¹ * 1 *
                (Real.exp (-Real.pi * (M - 1)) * Real.exp (-Real.pi * ((α.1 : ℝ) ^ 2 + (α.2 : ℝ) ^ 2))) := by
                gcongr
          _ = (Real.pi⁻¹ * Real.exp (-Real.pi * (M - 1))) *
                Real.exp (-Real.pi * ((α.1 : ℝ) ^ 2 + (α.2 : ℝ) ^ 2)) := by ring
    have hterm_norm : Summable fun α : ℤ × ℤ =>
        ∫ t in Ioi M,
          ‖((chi n ⟨α.1, α.2⟩ : ℤ) : ℂ) * ((α.1 : ℂ) + (α.2 : ℂ) * Complex.I) *
            Complex.exp (-((Real.pi * t : ℝ) : ℂ) * ((α.1 : ℂ) ^ 2 + (α.2 : ℂ) ^ 2))‖ :=
      Summable.of_nonneg_of_le (fun _ => integral_nonneg fun _ => norm_nonneg _) hle_α
        (h2D_sum.mul_left _)
    have htsum_eq : (∫ t in Ioi M, thetaN n t) =
        ∑' α : ℤ × ℤ, ∫ t in Ioi M,
          ((chi n ⟨α.1, α.2⟩ : ℤ) : ℂ) * ((α.1 : ℂ) + (α.2 : ℂ) * Complex.I) *
            Complex.exp (-((Real.pi * t : ℝ) : ℂ) * ((α.1 : ℂ) ^ 2 + (α.2 : ℂ) ^ 2)) := by
      dsimp only [thetaN]
      exact (integral_tsum_of_summable_integral_norm hterm_int hterm_norm).symm
    have hnorm_sum : Summable fun α : ℤ × ℤ =>
        ‖∫ t in Ioi M,
          ((chi n ⟨α.1, α.2⟩ : ℤ) : ℂ) * ((α.1 : ℂ) + (α.2 : ℂ) * Complex.I) *
            Complex.exp (-((Real.pi * t : ℝ) : ℂ) * ((α.1 : ℂ) ^ 2 + (α.2 : ℂ) ^ 2))‖ :=
      Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
        (fun _ => norm_integral_le_integral_norm _) hterm_norm
    rw [htsum_eq]
    calc ‖∑' α : ℤ × ℤ, ∫ t in Ioi M,
            ((chi n ⟨α.1, α.2⟩ : ℤ) : ℂ) * ((α.1 : ℂ) + (α.2 : ℂ) * Complex.I) *
              Complex.exp (-((Real.pi * t : ℝ) : ℂ) * ((α.1 : ℂ) ^ 2 + (α.2 : ℂ) ^ 2))‖
        ≤ ∑' α : ℤ × ℤ, ‖∫ t in Ioi M,
            ((chi n ⟨α.1, α.2⟩ : ℤ) : ℂ) * ((α.1 : ℂ) + (α.2 : ℂ) * Complex.I) *
              Complex.exp (-((Real.pi * t : ℝ) : ℂ) * ((α.1 : ℂ) ^ 2 + (α.2 : ℂ) ^ 2))‖ :=
          norm_tsum_le_tsum_norm hnorm_sum
      _ ≤ ∑' α : ℤ × ℤ, (Real.pi⁻¹ * Real.exp (-Real.pi * (M - 1))) *
            Real.exp (-Real.pi * ((α.1 : ℝ) ^ 2 + (α.2 : ℝ) ^ 2)) :=
          Summable.tsum_le_tsum
            (fun α => (norm_integral_le_integral_norm _).trans (hle_α α))
            hnorm_sum (h2D_sum.mul_left _)
      _ = C0 * Real.exp (-Real.pi * (M - 1)) := by rw [tsum_mul_left]; dsimp only [C0]; ring
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hupper_lim : Tendsto (fun ε : ℝ => C0 * Real.exp (-Real.pi * (c / ε - 1))) (𝓝[>] 0) (𝓝 0) := by
    have hinv : Tendsto (fun ε : ℝ => ε⁻¹) (𝓝[>] 0) atTop := tendsto_inv_nhdsGT_zero
    have hdiv : Tendsto (fun ε : ℝ => c / ε) (𝓝[>] 0) atTop := by
      simpa [div_eq_mul_inv] using Tendsto.const_mul_atTop hc_pos hinv
    have hsub : Tendsto (fun ε : ℝ => c / ε - 1) (𝓝[>] 0) atTop :=
      hdiv.atTop_add tendsto_const_nhds
    have harg : Tendsto (fun ε : ℝ => -Real.pi * (c / ε - 1)) (𝓝[>] 0) atBot :=
      Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr Real.pi_pos) hsub
    simpa using (Real.tendsto_exp_atBot.comp harg).const_mul C0
  refine squeeze_zero' (Filter.Eventually.of_forall fun _ => norm_nonneg _) ?_ hupper_lim
  have hsmall : Ioo (0 : ℝ) (min (Real.sqrt c) c) ∈ 𝓝[>] (0 : ℝ) :=
    Ioo_mem_nhdsGT (lt_min (Real.sqrt_pos.mpr hc_pos) hc_pos)
  filter_upwards [hsmall] with ε hε
  have hε_pos : 0 < ε := hε.1
  have hε_lt_c : ε < c := lt_of_lt_of_le hε.2 (min_le_right _ _)
  have hε_lt_sq : ε < Real.sqrt c := lt_of_lt_of_le hε.2 (min_le_left _ _)
  have hM1 : 1 ≤ c / ε := (one_le_div hε_pos).mpr hε_lt_c.le
  have hε_lt_M : ε < c / ε := by
    rw [lt_div_iff₀ hε_pos]
    have hsq : ε ^ 2 < (Real.sqrt c) ^ 2 := sq_lt_sq' (by linarith [Real.sqrt_pos.mpr hc_pos]) hε_lt_sq
    rw [Real.sq_sqrt hc_pos.le, sq] at hsq
    exact hsq
  have hsplit : (∫ t in Ioi ε, thetaN n t) =
      (∫ t in ε..(c / ε), thetaN n t) + (∫ t in Ioi (c / ε), thetaN n t) := by
    have hint_ε : IntegrableOn (thetaN n) (Ioi ε) volume := integrableOn_Ioi_thetaN n hε_pos
    have hsub1 : Ioc ε (c / ε) ⊆ Ioi ε := Ioc_subset_Ioi_self
    have hsub2 : Ioi (c / ε) ⊆ Ioi ε := Ioi_subset_Ioi hε_lt_M.le
    rw [intervalIntegral.integral_of_le hε_lt_M.le,
      ← setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
        (hint_ε.mono_set hsub1) (hint_ε.mono_set hsub2),
      Ioc_union_Ioi_eq_Ioi hε_lt_M.le]
  have hcompact : (∫ t in ε..(c / ε), thetaN n t) = 0 := by
    have hrew : c / ε = 1 / (8 * (n : ℝ) ^ 2 * ε) := by dsimp only [c]; ring
    rw [hrew] at hε_lt_M ⊢
    exact integral_thetaN_compact_zero hodd hsf hn8 hε_pos hε_lt_M
  rw [hsplit, hcompact, zero_add]
  exact htail_bound (c / ε) hM1

private lemma gaussian_trace_eq_zero {n : ℕ} (hn : 0 < n) (hodd : Odd n) (hsf : Squarefree n)
    (hn8 : n % 8 = 5 ∨ n % 8 = 7) :
    let _ : NeZero (4 * n) := ⟨Nat.ne_of_gt (Nat.mul_pos (by decide) hn)⟩
    let f : ℂ := (4 * n : ℕ)
    let a : ℂ := (1 + 3 * (4 * n) : ℕ)
    let Λ : Submodule ℤ ℂ := Submodule.span ℤ {f, f * Complex.I}
    let ζ (z : ℂ) := ∑' w : Λ, ((z - (w : ℂ))⁻¹ + (w : ℂ)⁻¹ + z / (w : ℂ) ^ 2)
    let U := ∑ v : ZMod (4 * n) × ZMod (4 * n),
      let b : GaussianInt := ⟨v.1.val, v.2.val⟩
      let m := b.norm.natAbs
      let χ : ℤ := open Classical in
        if (⟨2, 2⟩ : GaussianInt) ∣ b - 1 then
          (if Odd m then jacobiSym n m else 0) else 0
      (χ : ℂ) * (-conj (a * ζ (a * (b : ℂ)) - a ^ 2 * ζ (b : ℂ)))
    U = 0 := by
  classical
  have _ : NeZero n := ⟨hn.ne'⟩
  have _ : NeZero (4 * n) := ⟨Nat.ne_of_gt (Nat.mul_pos (by decide) hn)⟩
  dsimp only
  let fR : ℝ := ((4 * n : ℕ) : ℝ)
  have hf_pos : 0 < fR := Nat.cast_pos.mpr (Nat.mul_pos (by decide) hn)
  let a : ℂ := ((1 + 3 * (4 * n) : ℕ) : ℂ)
  let Λ : Submodule ℤ ℂ := Submodule.span ℤ {((4 * n : ℕ) : ℂ), ((4 * n : ℕ) : ℂ) * Complex.I}
  let ζ : ℂ → ℂ := fun z => ∑' w : Λ, ((z - (w : ℂ))⁻¹ + (w : ℂ)⁻¹ + z / (w : ℂ) ^ 2)
  have hζ_eq : ∀ z : ℂ, ζ z = zetaLat fR z := fun z => by
    have hcast : ((4 * n : ℕ) : ℂ) = (fR : ℂ) := by dsimp only [fR]; push_cast; rfl
    dsimp only [ζ, zetaLat, Λ]
    rw [hcast]
    have heq := (latticeEquiv hf_pos).tsum_eq
      (fun w : Submodule.span ℤ ({(fR : ℂ), (fR : ℂ) * Complex.I} : Set ℂ) =>
        ((z - (w : ℂ))⁻¹ + (w : ℂ)⁻¹ + z / (w : ℂ) ^ 2))
    simpa only [latticeEquiv_apply] using heq.symm
  let U : ℂ := ∑ v : ZMod (4 * n) × ZMod (4 * n),
    ((chi n ⟨v.1.val, v.2.val⟩ : ℤ) : ℂ) *
      (-conj (a * ζ (a * ((⟨v.1.val, v.2.val⟩ : GaussianInt) : ℂ)) -
        a ^ 2 * ζ ((⟨v.1.val, v.2.val⟩ : GaussianInt) : ℂ)))
  have hlim_U : Tendsto (fun ε : ℝ => (a ^ 2 - a) * (Real.pi : ℂ) * ∫ t in Ioi ε, thetaN n t)
      (𝓝[>] 0) (𝓝 U) := by
    have hterm_lim : ∀ v : ZMod (4 * n) × ZMod (4 * n),
        Tendsto (fun ε : ℝ =>
          ((chi n ⟨v.1.val, v.2.val⟩ : ℤ) : ℂ) * ((a ^ 2 - a) * Ieps fR ((⟨v.1.val, v.2.val⟩ : GaussianInt) : ℂ) ε))
          (𝓝[>] 0)
          (𝓝 (((chi n ⟨v.1.val, v.2.val⟩ : ℤ) : ℂ) *
            (-conj (a * ζ (a * ((⟨v.1.val, v.2.val⟩ : GaussianInt) : ℂ)) -
              a ^ 2 * ζ ((⟨v.1.val, v.2.val⟩ : GaussianInt) : ℂ))))) := fun v => by
      let b : GaussianInt := ⟨v.1.val, v.2.val⟩
      by_cases hd : (⟨2, 2⟩ : GaussianInt) ∣ b - 1
      · have hzb : ∀ k : ℤ × ℤ, (b : ℂ) - latPt fR k ≠ 0 := b_not_mem_latPt hd
        have hzab : ∀ k : ℤ × ℤ, a * (b : ℂ) - latPt fR k ≠ 0 := a_mul_b_not_mem_latPt hd
        have h1 := tendsto_Ieps_sub_conj_zeta hf_pos hzab
        have h2 := tendsto_Ieps_sub_conj_zeta hf_pos hzb
        have hcomb := (h1.const_mul a).sub (h2.const_mul (a ^ 2))
        have hlim_zero : a * (-(((Real.pi / fR ^ 2 : ℝ) : ℂ)) * (a * (b : ℂ))) -
            a ^ 2 * (-(((Real.pi / fR ^ 2 : ℝ) : ℂ)) * (b : ℂ)) = 0 := by ring
        rw [hlim_zero] at hcomb
        have hneg := hcomb.neg
        rw [neg_zero] at hneg
        have hadd := hneg.add_const (-conj (a * ζ (a * (b : ℂ)) - a ^ 2 * ζ (b : ℂ)))
        rw [zero_add] at hadd
        have hmul := hadd.const_mul ((chi n b : ℤ) : ℂ)
        refine hmul.congr fun ε => ?_
        have hIeps_ab : Ieps fR (a * (b : ℂ)) ε = Ieps fR (b : ℂ) ε := by
          have hshift : a * (b : ℂ) = (b : ℂ) + latPt fR (3 * b.re, 3 * b.im) := by
            rw [gaussianInt_coe_complex]
            dsimp only [a, latPt, fR]
            push_cast; ring
          rw [hshift]
          exact Ieps_add_latPt fR (b : ℂ) (3 * b.re, 3 * b.im) ε
        have hconj_a : conj a = a := by
          dsimp only [a]; exact Complex.conj_natCast _
        rw [hIeps_ab, hζ_eq (a * (b : ℂ)), hζ_eq (b : ℂ)]
        simp only [map_sub, map_mul, map_pow, hconj_a]
        ring
      · have hchi0 : chi n b = 0 := by
          dsimp only [chi]; rw [if_neg hd]
        have hfn0 : (fun ε : ℝ => ((chi n ⟨v.1.val, v.2.val⟩ : ℤ) : ℂ) *
            ((a ^ 2 - a) * Ieps fR ((⟨v.1.val, v.2.val⟩ : GaussianInt) : ℂ) ε)) = fun _ => 0 := by
          ext ε; change ((chi n b : ℤ) : ℂ) * _ = 0; rw [hchi0]; simp
        have hlim0 : ((chi n ⟨v.1.val, v.2.val⟩ : ℤ) : ℂ) *
            (-conj (a * ζ (a * ((⟨v.1.val, v.2.val⟩ : GaussianInt) : ℂ)) -
              a ^ 2 * ζ ((⟨v.1.val, v.2.val⟩ : GaussianInt) : ℂ))) = 0 := by
          change ((chi n b : ℤ) : ℂ) * _ = 0; rw [hchi0]; simp
        rw [hfn0, hlim0]
        exact tendsto_const_nhds
    have hsum_lim : Tendsto (fun ε : ℝ =>
        ∑ v : ZMod (4 * n) × ZMod (4 * n),
          ((chi n ⟨v.1.val, v.2.val⟩ : ℤ) : ℂ) *
            ((a ^ 2 - a) * Ieps fR ((⟨v.1.val, v.2.val⟩ : GaussianInt) : ℂ) ε))
        (𝓝[>] 0) (𝓝 U) :=
      tendsto_finsetSum Finset.univ fun v _ => hterm_lim v
    refine hsum_lim.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    have hcosets : (∫ t in Ioi ε, thetaN n t) =
        ∑ v : ZMod (4 * n) × ZMod (4 * n),
          ((chi n ⟨v.1.val, v.2.val⟩ : ℤ) : ℂ) *
            ∫ t in Ioi ε,
              ∑' k : ℤ × ℤ,
                ((((⟨v.1.val, v.2.val⟩ : GaussianInt) : ℂ)) - latPt fR k) *
                Complex.exp (-((Real.pi * t : ℝ) : ℂ) *
                  (‖(((⟨v.1.val, v.2.val⟩ : GaussianInt) : ℂ)) - latPt fR k‖ : ℂ) ^ 2) := by
      have hfn : ∀ t ∈ Ioi ε,
          thetaN n t =
          ∑ v : ZMod (4 * n) × ZMod (4 * n),
            ((chi n ⟨v.1.val, v.2.val⟩ : ℤ) : ℂ) *
              ∑' k : ℤ × ℤ,
                ((((⟨v.1.val, v.2.val⟩ : GaussianInt) : ℂ)) - latPt fR k) *
                Complex.exp (-((Real.pi * t : ℝ) : ℂ) *
                  (‖(((⟨v.1.val, v.2.val⟩ : GaussianInt) : ℂ)) - latPt fR k‖ : ℂ) ^ 2) := fun t (ht : ε < t) => by
        rw [thetaN_eq_sum_cosets hodd (lt_trans hε ht)]
        refine Finset.sum_congr rfl fun v _ => ?_
        have hb : ((⟨v.1.val, v.2.val⟩ : GaussianInt) : ℂ) = (v.1.val : ℂ) + (v.2.val : ℂ) * Complex.I := by
          rw [gaussianInt_coe_complex]; simp
        have hlat : ∀ k : ℤ × ℤ, latPt fR k = ((4 * n : ℕ) : ℂ) * ((k.1 : ℂ) + (k.2 : ℂ) * Complex.I) := fun k => by
          dsimp only [latPt, fR]; push_cast; rfl
        simp_rw [hb, hlat]
      rw [setIntegral_congr_fun measurableSet_Ioi hfn]
      have hint_v : ∀ v : ZMod (4 * n) × ZMod (4 * n),
          Integrable (fun t : ℝ =>
            ((chi n ⟨v.1.val, v.2.val⟩ : ℤ) : ℂ) *
              ∑' k : ℤ × ℤ,
                ((((⟨v.1.val, v.2.val⟩ : GaussianInt) : ℂ)) - latPt fR k) *
                Complex.exp (-((Real.pi * t : ℝ) : ℂ) *
                  (‖(((⟨v.1.val, v.2.val⟩ : GaussianInt) : ℂ)) - latPt fR k‖ : ℂ) ^ 2))
            (volume.restrict (Ioi ε)) := fun v => by
        let b : GaussianInt := ⟨v.1.val, v.2.val⟩
        by_cases hd : (⟨2, 2⟩ : GaussianInt) ∣ b - 1
        · have hzb : ∀ k : ℤ × ℤ, (b : ℂ) - latPt fR k ≠ 0 := b_not_mem_latPt hd
          obtain ⟨δ, hδ_pos, hδ⟩ := exists_pos_lower_bound_latPt hf_pos hzb
          have hterm_int : ∀ k : ℤ × ℤ,
              Integrable (fun t : ℝ => ((b : ℂ) - latPt fR k) *
                Complex.exp (-((Real.pi * t : ℝ) : ℂ) * (‖(b : ℂ) - latPt fR k‖ : ℂ) ^ 2))
                (volume.restrict (Ioi ε)) := fun k => by
            have ha : 0 < Real.pi * ‖(b : ℂ) - latPt fR k‖ ^ 2 :=
              mul_pos Real.pi_pos (sq_pos_of_pos (norm_pos_iff.mpr (hzb k)))
            have hreal := (integrableOn_Ioi_exp_neg_mul (ε := ε) ha).const_mul ‖(b : ℂ) - latPt fR k‖
            refine hreal.mono' (by fun_prop) (Filter.Eventually.of_forall fun t => ?_)
            rw [norm_mul]
            have hexp : Complex.exp (-((Real.pi * t : ℝ) : ℂ) * (‖(b : ℂ) - latPt fR k‖ : ℂ) ^ 2) =
                ((Real.exp (-(Real.pi * ‖(b : ℂ) - latPt fR k‖ ^ 2) * t) : ℝ) : ℂ) := by
              rw [Complex.ofReal_exp]; congr 1; push_cast; ring
            rw [hexp, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
          have hterm_norm : Summable fun k : ℤ × ℤ =>
              ∫ t in Ioi ε, ‖((b : ℂ) - latPt fR k) *
                Complex.exp (-((Real.pi * t : ℝ) : ℂ) * (‖(b : ℂ) - latPt fR k‖ : ℂ) ^ 2)‖ := by
            have hdom := (summable_exp_neg_shift_2d hf_pos (mul_pos Real.pi_pos hε) (b : ℂ)).mul_left
              (Real.pi * δ)⁻¹
            have heval : ∀ k : ℤ × ℤ,
                (∫ t in Ioi ε, ‖((b : ℂ) - latPt fR k) *
                  Complex.exp (-((Real.pi * t : ℝ) : ℂ) * (‖(b : ℂ) - latPt fR k‖ : ℂ) ^ 2)‖) ≤
                (Real.pi * δ)⁻¹ * Real.exp (-(Real.pi * ε) * ‖(b : ℂ) - latPt fR k‖ ^ 2) := fun k => by
              have ha : 0 < Real.pi * ‖(b : ℂ) - latPt fR k‖ ^ 2 :=
                mul_pos Real.pi_pos (sq_pos_of_pos (norm_pos_iff.mpr (hzb k)))
              have hrew : ∀ t : ℝ,
                  ‖((b : ℂ) - latPt fR k) *
                    Complex.exp (-((Real.pi * t : ℝ) : ℂ) * (‖(b : ℂ) - latPt fR k‖ : ℂ) ^ 2)‖ =
                  ‖(b : ℂ) - latPt fR k‖ * Real.exp (-(Real.pi * ‖(b : ℂ) - latPt fR k‖ ^ 2) * t) := fun t => by
                rw [norm_mul]
                have hexp : Complex.exp (-((Real.pi * t : ℝ) : ℂ) * (‖(b : ℂ) - latPt fR k‖ : ℂ) ^ 2) =
                    ((Real.exp (-(Real.pi * ‖(b : ℂ) - latPt fR k‖ ^ 2) * t) : ℝ) : ℂ) := by
                  rw [Complex.ofReal_exp]; congr 1; push_cast; ring
                rw [hexp, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
              simp_rw [hrew, integral_const_mul, integral_Ioi_exp_neg_mul ha]
              have hnw : ‖(b : ℂ) - latPt fR k‖ ≠ 0 := (norm_pos_iff.mpr (hzb k)).ne'
              have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
              rw [show -(Real.pi * ‖(b : ℂ) - latPt fR k‖ ^ 2) * ε = -(Real.pi * ε) * ‖(b : ℂ) - latPt fR k‖ ^ 2 by ring,
                show ‖(b : ℂ) - latPt fR k‖ * (Real.exp (-(Real.pi * ε) * ‖(b : ℂ) - latPt fR k‖ ^ 2) /
                  (Real.pi * ‖(b : ℂ) - latPt fR k‖ ^ 2)) =
                  (Real.pi * ‖(b : ℂ) - latPt fR k‖)⁻¹ * Real.exp (-(Real.pi * ε) * ‖(b : ℂ) - latPt fR k‖ ^ 2) by
                    field_simp [hnw, hpi]]
              exact mul_le_mul_of_nonneg_right
                (inv_anti₀ (mul_pos Real.pi_pos hδ_pos) (mul_le_mul_of_nonneg_left (hδ k) Real.pi_pos.le))
                (Real.exp_pos _).le
            exact Summable.of_nonneg_of_le (fun _ => integral_nonneg fun _ => norm_nonneg _) heval hdom
          exact (integrable_tsum_of_summable_integral_norm_pair hterm_int hterm_norm).const_mul _
        · have hchi0 : chi n b = 0 := by dsimp only [chi]; rw [if_neg hd]
          have hfn0 : (fun t : ℝ => ((chi n ⟨v.1.val, v.2.val⟩ : ℤ) : ℂ) *
              ∑' k : ℤ × ℤ, ((((⟨v.1.val, v.2.val⟩ : GaussianInt) : ℂ)) - latPt fR k) *
                Complex.exp (-((Real.pi * t : ℝ) : ℂ) *
                  (‖(((⟨v.1.val, v.2.val⟩ : GaussianInt) : ℂ)) - latPt fR k‖ : ℂ) ^ 2)) = fun _ => 0 := by
            ext t; change ((chi n b : ℤ) : ℂ) * _ = 0; rw [hchi0]; simp
          rw [hfn0]; exact integrable_zero _ _ _
      rw [integral_finsetSum Finset.univ fun v _ => hint_v v]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [integral_const_mul]
    rw [hcosets, Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    let b : GaussianInt := ⟨v.1.val, v.2.val⟩
    by_cases hd : (⟨2, 2⟩ : GaussianInt) ∣ b - 1
    · have hzb : ∀ k : ℤ × ℤ, (b : ℂ) - latPt fR k ≠ 0 := b_not_mem_latPt hd
      have hi := integral_Ioi_lattice_theta hf_pos hε hzb
      calc ((chi n b : ℤ) : ℂ) * ((a ^ 2 - a) * Ieps fR (b : ℂ) ε)
          = (a ^ 2 - a) * ((chi n b : ℤ) : ℂ) *
              ((Real.pi : ℂ) * ∫ t in Ioi ε,
                ∑' k : ℤ × ℤ, ((b : ℂ) - latPt fR k) *
                  Complex.exp (-((Real.pi * t : ℝ) : ℂ) * (‖(b : ℂ) - latPt fR k‖ : ℂ) ^ 2)) := by
            rw [hi]; ring
        _ = _ := by ring
    · have hchi0 : chi n b = 0 := by dsimp only [chi]; rw [if_neg hd]
      change ((chi n b : ℤ) : ℂ) * _ = _ * (((chi n b : ℤ) : ℂ) * _)
      rw [hchi0]; simp
  have hlim_zero : Tendsto (fun ε : ℝ => (a ^ 2 - a) * (Real.pi : ℂ) * ∫ t in Ioi ε, thetaN n t)
      (𝓝[>] 0) (𝓝 0) := by
    simpa using (tendsto_integral_Ioi_thetaN_zero hodd hsf hn8).const_mul ((a ^ 2 - a) * (Real.pi : ℂ))
  have hU0 : U = 0 := tendsto_nhds_unique hlim_U hlim_zero
  exact hU0

end WeakBSDGaussianTraceSub2

theorem OMA.solution :
    OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H2_R2_H2_R1_H2_R1_H3_R1_H3_R1.H2 := by
  intro n hn
  dsimp only
  intro hprop _ hn8
  exact WeakBSDGaussianTraceSub2.gaussian_trace_eq_zero hn hprop.1 hprop.2.1 (Or.inr hn8)
