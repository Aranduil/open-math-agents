import OMAReductions.R_wp_brumer_stark_conjecture_R1_H1_R1_H2_R1
import Mathlib.Analysis.Fourier.PoissonSummation
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.Gamma.Deligne
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.PSeries
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.NumberTheory.LSeries.Deriv
import Mathlib.NumberTheory.NumberField.DedekindZeta
import Mathlib.NumberTheory.NumberField.Units.DirichletTheorem
import Mathlib.NumberTheory.NumberField.Discriminant.Different
import Mathlib.NumberTheory.NumberField.CanonicalEmbedding.Basic
import Mathlib.NumberTheory.NumberField.FractionalIdeal

/-
Proof of `wp-brumer-stark-conjecture.R1.H1.R1.H2.R1.H1`: vanishing at `s = 0` of the
`S`-imprimitive Dedekind zeta function `ζ_{k, S}(s)` for every number field `k` of degree
`2 < [k : ℚ]`.

Uses Hecke's entire analytic continuation `heckePhi k` of `(s - 1) * NumberField.dedekindZeta k s`
(from the same author's `ERHHeckeFunctionalEqH1` development), together with the Dedekind-domain
Euler product for `dedekindZeta k` on `Re(s) > 1` and the identity theorem on `ℂ \ {1}`.
Because `2 < [k : ℚ] = r₁ + 2 r₂`, we have `r₁ + r₂ ≥ 2`, so at least one extra Gamma factor
`(Gammaℝ 0)⁻¹` or `(Gammaℂ 0)⁻¹` vanishes at `s = 0`, forcing `heckePhi k 0 = 0` and hence `F 0 = 0`.

Author: Xavier Butler (with AI research assistance).
-/

namespace BrumerStarkTrivialChar

section HeckeDedekindZeta

open scoped Real Topology BigOperators Matrix FourierTransform ENNReal
open Complex MeasureTheory Filter Metric Set

/- ### Section 1: Multivariate Gaussian Poisson Summation -/

/-- Real exponential decay dominates `|x|^(-2)` at `cocompact ℝ`. -/
private lemma isBigO_cexp_neg_sq_cocompact {a : ℝ} (ha : 0 < a) (η : ℝ) :
    (fun x : ℝ => cexp (-(Real.pi : ℂ) * (a : ℂ) * (x : ℂ) ^ 2 +
      2 * (Real.pi : ℂ) * I * (η : ℂ) * (x : ℂ)))
      =O[cocompact ℝ] (fun x : ℝ => |x| ^ (-(2 : ℝ))) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨(Real.pi * a)⁻¹, ?_⟩
  rw [Filter.Eventually, mem_cocompact]
  refine ⟨Set.Icc (-1) 1, isCompact_Icc, fun x hx => ?_⟩
  have h1 : 1 < |x| := by
    by_contra hle
    push Not at hle
    exact hx (abs_le.mp hle)
  have hx0 : 0 < |x| := lt_trans zero_lt_one h1
  have hre : (-(Real.pi : ℂ) * (a : ℂ) * (x : ℂ) ^ 2 +
      2 * (Real.pi : ℂ) * I * (η : ℂ) * (x : ℂ)).re = -(Real.pi * a * x ^ 2) := by
    have h1' : -(Real.pi : ℂ) * (a : ℂ) * (x : ℂ) ^ 2 = ((-(Real.pi * a * x ^ 2) : ℝ) : ℂ) := by
      push_cast; ring
    have h2' : 2 * (Real.pi : ℂ) * I * (η : ℂ) * (x : ℂ) = ((2 * Real.pi * η * x : ℝ) : ℂ) * I := by
      push_cast; ring
    rw [h1', h2', add_re, ofReal_re, mul_I_re, ofReal_im, neg_zero, add_zero]
  show ‖cexp (-(Real.pi : ℂ) * (a : ℂ) * (x : ℂ) ^ 2 +
      2 * (Real.pi : ℂ) * I * (η : ℂ) * (x : ℂ))‖ ≤ (Real.pi * a)⁻¹ * ‖|x| ^ (-(2 : ℝ))‖
  rw [Complex.norm_exp, hre, Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg x) _)]
  have hx2 : 0 < x ^ 2 := sq_pos_of_ne_zero (abs_pos.mp hx0)
  have hexp : Real.exp (-(Real.pi * a * x ^ 2)) ≤ (Real.pi * a * x ^ 2)⁻¹ := by
    have hpos : 0 < Real.pi * a * x ^ 2 := by positivity
    rw [Real.exp_neg]
    exact inv_anti₀ hpos (by linarith [Real.add_one_le_exp (Real.pi * a * x ^ 2)])
  have hrpow : |x| ^ (-(2 : ℝ)) = (x ^ 2)⁻¹ := by
    rw [Real.rpow_neg (abs_nonneg x), Real.rpow_two, sq_abs]
  rw [hrpow, ← mul_inv]
  exact hexp

/-- Shifted Gaussian decay at `cocompact ℝ`. -/
private lemma isBigO_cexp_neg_shift_sq_cocompact {a : ℝ} (ha : 0 < a) (η : ℝ) :
    (fun t : ℝ => (1 / (a : ℂ) ^ (1 / 2 : ℂ)) *
      cexp (-(Real.pi : ℂ) / (a : ℂ) * ((t : ℂ) + I * (I * (η : ℂ))) ^ 2))
      =O[cocompact ℝ] (fun t : ℝ => |t| ^ (-(2 : ℝ))) := by
  have hc : 0 < Real.pi / a := div_pos Real.pi_pos ha
  rw [Asymptotics.isBigO_iff]
  refine ⟨‖(1 / (a : ℂ) ^ (1 / 2 : ℂ))‖ * (4 / (Real.pi / a)), ?_⟩
  rw [Filter.Eventually, mem_cocompact]
  let R : ℝ := max 1 (2 * |η|)
  refine ⟨Set.Icc (-R) R, isCompact_Icc, fun t ht => ?_⟩
  have htR : R < |t| := by
    by_contra hle
    push Not at hle
    exact ht (abs_le.mp hle)
  have ht1 : 1 < |t| := lt_of_le_of_lt (le_max_left _ _) htR
  have htη : 2 * |η| < |t| := lt_of_le_of_lt (le_max_right _ _) htR
  have hshift : |t| / 2 ≤ |t - η| := by
    have := abs_sub_abs_le_abs_sub t η
    linarith
  have hsq : t ^ 2 / 4 ≤ (t - η) ^ 2 := by
    have h0 : 0 ≤ |t| / 2 := by positivity
    have hmul := mul_le_mul hshift hshift h0 (abs_nonneg _)
    calc t ^ 2 / 4 = (|t| / 2) * (|t| / 2) := by rw [← sq, div_pow, sq_abs]; norm_num
      _ ≤ |t - η| * |t - η| := hmul
      _ = (t - η) ^ 2 := by rw [← sq, sq_abs]
  have harg : ((t : ℂ) + I * (I * (η : ℂ))) ^ 2 = (((t - η) ^ 2 : ℝ) : ℂ) := by
    have : (t : ℂ) + I * (I * (η : ℂ)) = ((t - η : ℝ) : ℂ) := by
      push_cast; rw [← mul_assoc, I_mul_I]; ring
    rw [this]; push_cast; ring
  show ‖(1 / (a : ℂ) ^ (1 / 2 : ℂ)) *
      cexp (-(Real.pi : ℂ) / (a : ℂ) * ((t : ℂ) + I * (I * (η : ℂ))) ^ 2)‖ ≤
      ‖(1 / (a : ℂ) ^ (1 / 2 : ℂ))‖ * (4 / (Real.pi / a)) * ‖|t| ^ (-(2 : ℝ))‖
  rw [norm_mul, harg, Complex.norm_exp]
  have hre : (-(Real.pi : ℂ) / (a : ℂ) * (((t - η) ^ 2 : ℝ) : ℂ)).re =
      -(Real.pi / a * (t - η) ^ 2) := by
    have : -(Real.pi : ℂ) / (a : ℂ) * (((t - η) ^ 2 : ℝ) : ℂ) =
        ((-(Real.pi / a * (t - η) ^ 2) : ℝ) : ℂ) := by push_cast; ring
    rw [this, ofReal_re]
  rw [hre, Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg t) _)]
  have hrpow : |t| ^ (-(2 : ℝ)) = (t ^ 2)⁻¹ := by
    rw [Real.rpow_neg (abs_nonneg t), Real.rpow_two, sq_abs]
  rw [hrpow, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  have ht2_pos : 0 < t ^ 2 := sq_pos_of_ne_zero (abs_pos.mp (lt_trans zero_lt_one ht1))
  have hpos : 0 < Real.pi / a * (t ^ 2 / 4) := by positivity
  have hle1 : Real.pi / a * (t ^ 2 / 4) ≤ Real.pi / a * (t - η) ^ 2 :=
    mul_le_mul_of_nonneg_left hsq hc.le
  calc Real.exp (-(Real.pi / a * (t - η) ^ 2))
      ≤ Real.exp (-(Real.pi / a * (t ^ 2 / 4))) := Real.exp_le_exp.mpr (neg_le_neg hle1)
    _ ≤ (Real.pi / a * (t ^ 2 / 4))⁻¹ := by
        rw [Real.exp_neg]
        exact inv_anti₀ hpos (by linarith [Real.add_one_le_exp (Real.pi / a * (t ^ 2 / 4))])
    _ = 4 / (Real.pi / a) * (t ^ 2)⁻¹ := by
        have hpa : Real.pi / a ≠ 0 := hc.ne'
        have ht2 : t ^ 2 ≠ 0 := ht2_pos.ne'
        field_simp

/-- 1D shifted and phased Gaussian Poisson summation formula. -/
private lemma gaussian_poisson_1d {a : ℝ} (ha : 0 < a) (θ η : ℝ) :
    (∑' k : ℤ, cexp (-(Real.pi : ℂ) * (a : ℂ) * (((k : ℝ) + θ : ℝ) : ℂ) ^ 2 +
        2 * (Real.pi : ℂ) * I * (η : ℂ) * (((k : ℝ) + θ : ℝ) : ℂ))) =
      ((a ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
        ∑' m : ℤ, cexp (-(Real.pi : ℂ) / (a : ℂ) * (((m : ℝ) - η : ℝ) : ℂ) ^ 2 +
          2 * (Real.pi : ℂ) * I * (m : ℂ) * (θ : ℂ)) := by
  let f : ℝ → ℂ := fun x =>
    cexp (-(Real.pi : ℂ) * (a : ℂ) * (x : ℂ) ^ 2 + 2 * (Real.pi : ℂ) * (I * (η : ℂ)) * (x : ℂ))
  have hf_eq : ∀ x : ℝ, f x = cexp (-(Real.pi : ℂ) * (a : ℂ) * (x : ℂ) ^ 2 +
      2 * (Real.pi : ℂ) * I * (η : ℂ) * (x : ℂ)) := by
    intro x; simp only [f]; congr 1; ring
  have hFf : (𝓕 f) = fun t : ℝ =>
      1 / (a : ℂ) ^ (1 / 2 : ℂ) *
        cexp (-(Real.pi : ℂ) / (a : ℂ) * ((t : ℂ) + I * (I * (η : ℂ))) ^ 2) := by
    have ha_re : 0 < ((a : ℂ)).re := by simpa using ha
    simpa only [f] using fourier_gaussian_pi' ha_re (I * (η : ℂ))
  have hcont : Continuous f := by
    unfold f; fun_prop
  have hdec1 : f =O[cocompact ℝ] (fun x : ℝ => |x| ^ (-(2 : ℝ))) := by
    have hfun : f = fun x : ℝ => cexp (-(Real.pi : ℂ) * (a : ℂ) * (x : ℂ) ^ 2 +
        2 * (Real.pi : ℂ) * I * (η : ℂ) * (x : ℂ)) := funext hf_eq
    rw [hfun]; exact isBigO_cexp_neg_sq_cocompact ha η
  have hdec2 : (𝓕 f) =O[cocompact ℝ] (fun t : ℝ => |t| ^ (-(2 : ℝ))) := by
    rw [hFf]; exact isBigO_cexp_neg_shift_sq_cocompact ha η
  have hpois := Real.tsum_eq_tsum_fourier_of_rpow_decay hcont one_lt_two hdec1 hdec2 θ
  have hlhs : (∑' k : ℤ, cexp (-(Real.pi : ℂ) * (a : ℂ) * (((k : ℝ) + θ : ℝ) : ℂ) ^ 2 +
      2 * (Real.pi : ℂ) * I * (η : ℂ) * (((k : ℝ) + θ : ℝ) : ℂ))) =
      ∑' k : ℤ, f (θ + k) := by
    refine tsum_congr fun k => ?_
    rw [hf_eq, add_comm θ (k : ℝ)]
  rw [hlhs, hpois, hFf]
  have hpow : (1 / (a : ℂ) ^ (1 / 2 : ℂ)) = ((a ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) := by
    rw [one_div, ← Complex.cpow_neg, Complex.ofReal_cpow ha.le]
    push_cast
    rfl
  rw [← tsum_mul_left]
  refine tsum_congr fun m => ?_
  have hfour : fourier m (θ : UnitAddCircle) = cexp (2 * (Real.pi : ℂ) * I * (m : ℂ) * (θ : ℂ)) := by
    rw [fourier_coe_apply]
    congr 1
    push_cast
    ring
  rw [hpow, hfour, mul_assoc, ← Complex.exp_add]
  congr 2
  have hsub : (((m : ℝ) : ℂ) + I * (I * (η : ℂ))) = (((m : ℝ) - η : ℝ) : ℂ) := by
    push_cast; rw [← mul_assoc, I_mul_I]; ring
  rw [hsub]

/-- Summability of 1D shifted Gaussian over `ℤ`. -/
private lemma summable_exp_neg_sq_shift {a : ℝ} (ha : 0 < a) (θ : ℝ) :
    Summable fun k : ℤ => Real.exp (-(Real.pi * a * ((k : ℝ) + θ) ^ 2)) := by
  have hdec := isBigO_cexp_neg_shift_sq_cocompact (div_pos one_pos ha) (-θ)
  have h1 : Summable (fun k : ℤ => |(k : ℝ)| ^ (-(2 : ℝ))) :=
    Real.summable_abs_int_rpow one_lt_two
  refine Summable.of_nonneg_of_le (fun _ => (Real.exp_pos _).le) (fun k => ?_)
    (h1.mul_left (4 / (Real.pi * a) + 1) |>.add (summable_of_ne_finset_zero (s := Finset.Icc (-⌈max 1 (2 * |θ|)⌉) ⌈max 1 (2 * |θ|)⌉) (f := fun k : ℤ => if k ∈ Finset.Icc (-⌈max 1 (2 * |θ|)⌉) ⌈max 1 (2 * |θ|)⌉ then (1 : ℝ) else 0) (fun k hk => if_neg hk)))
  by_cases hmem : k ∈ Finset.Icc (-⌈max 1 (2 * |θ|)⌉) ⌈max 1 (2 * |θ|)⌉
  · rw [if_pos hmem]
    have hle1 : Real.exp (-(Real.pi * a * ((k : ℝ) + θ) ^ 2)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
    have hnn : 0 ≤ (4 / (Real.pi * a) + 1) * |(k : ℝ)| ^ (-(2 : ℝ)) := by positivity
    linarith
  · rw [if_neg hmem, add_zero]
    have h1_le : (1 : ℝ) ≤ max 1 (2 * |θ|) := le_max_left _ _
    have hR : max 1 (2 * |θ|) < |(k : ℝ)| := by
      simp only [Finset.mem_Icc, not_and_or, not_le] at hmem
      rcases hmem with hlt | hgt
      · have h1' : (k : ℝ) < -(⌈max 1 (2 * |θ|)⌉ : ℝ) := by exact_mod_cast hlt
        have h2' : max 1 (2 * |θ|) ≤ (⌈max 1 (2 * |θ|)⌉ : ℝ) := Int.le_ceil _
        have hkneg : (k : ℝ) < 0 := by linarith
        rw [abs_of_neg hkneg]
        linarith
      · have h1' : (⌈max 1 (2 * |θ|)⌉ : ℝ) < (k : ℝ) := by exact_mod_cast hgt
        have h2' : max 1 (2 * |θ|) ≤ (⌈max 1 (2 * |θ|)⌉ : ℝ) := Int.le_ceil _
        have hkpos : 0 < (k : ℝ) := by linarith
        rw [abs_of_pos hkpos]
        linarith
    have hk1 : 1 < |(k : ℝ)| := lt_of_le_of_lt (le_max_left _ _) hR
    have hkθ : 2 * |θ| < |(k : ℝ)| := lt_of_le_of_lt (le_max_right _ _) hR
    have hsh : |(k : ℝ)| / 2 ≤ |(k : ℝ) + θ| := by
      have := abs_sub_abs_le_abs_sub (k : ℝ) (-θ)
      simp only [sub_neg_eq_add, abs_neg] at this
      linarith
    have hsq : (k : ℝ) ^ 2 / 4 ≤ ((k : ℝ) + θ) ^ 2 := by
      have h0 : 0 ≤ |(k : ℝ)| / 2 := by positivity
      have hm := mul_le_mul hsh hsh h0 (abs_nonneg _)
      calc (k : ℝ) ^ 2 / 4 = (|(k : ℝ)| / 2) * (|(k : ℝ)| / 2) := by rw [← sq, div_pow, sq_abs]; norm_num
        _ ≤ |(k : ℝ) + θ| * |(k : ℝ) + θ| := hm
        _ = ((k : ℝ) + θ) ^ 2 := by rw [← sq, sq_abs]
    have hk2_pos : 0 < (k : ℝ) ^ 2 := sq_pos_of_ne_zero (abs_pos.mp (lt_trans zero_lt_one hk1))
    have hpos : 0 < Real.pi * a * ((k : ℝ) ^ 2 / 4) := by positivity
    have hle : Real.pi * a * ((k : ℝ) ^ 2 / 4) ≤ Real.pi * a * ((k : ℝ) + θ) ^ 2 :=
      mul_le_mul_of_nonneg_left hsq (by positivity)
    have hrpow : |(k : ℝ)| ^ (-(2 : ℝ)) = ((k : ℝ) ^ 2)⁻¹ := by
      rw [Real.rpow_neg (abs_nonneg _), Real.rpow_two, sq_abs]
    rw [hrpow]
    calc Real.exp (-(Real.pi * a * ((k : ℝ) + θ) ^ 2))
        ≤ Real.exp (-(Real.pi * a * ((k : ℝ) ^ 2 / 4))) := Real.exp_le_exp.mpr (neg_le_neg hle)
      _ ≤ (Real.pi * a * ((k : ℝ) ^ 2 / 4))⁻¹ := by
          rw [Real.exp_neg]
          exact inv_anti₀ hpos (by linarith [Real.add_one_le_exp (Real.pi * a * ((k : ℝ) ^ 2 / 4))])
      _ = (4 / (Real.pi * a)) * ((k : ℝ) ^ 2)⁻¹ := by
          have hpa : Real.pi * a ≠ 0 := by positivity
          have hk2 : (k : ℝ) ^ 2 ≠ 0 := hk2_pos.ne'
          field_simp
      _ ≤ (4 / (Real.pi * a) + 1) * ((k : ℝ) ^ 2)⁻¹ := by
          refine mul_le_mul_of_nonneg_right (by linarith) (by positivity)

/-- Lower bound for a positive definite real quadratic form `xᵀ M x ≥ c ∑ x_i^2`. -/
private lemma posDef_quad_lower_bound {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hMs : M.IsSymm) (hMp : ∀ x : Fin n → ℝ, x ≠ 0 → 0 < x ⬝ᵥ M.mulVec x) :
    ∃ c : ℝ, 0 < c ∧ ∀ x : Fin n → ℝ, c * (∑ i, x i ^ 2) ≤ x ⬝ᵥ M.mulVec x := by
  by_cases hn : n = 0
  · subst hn; exact ⟨1, one_pos, fun x => by simp⟩
  · have hS_comp : IsCompact (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :=
      isCompact_sphere 0 1
    have hS_ne : (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1).Nonempty := by
      let i0 : Fin n := ⟨0, Nat.pos_of_ne_zero hn⟩
      refine ⟨EuclideanSpace.single i0 1, ?_⟩
      simp [PiLp.norm_single]
    let Q : EuclideanSpace ℝ (Fin n) → ℝ := fun x => x.ofLp ⬝ᵥ M.mulVec x.ofLp
    have hQ_cont : Continuous Q := by
      unfold Q
      simp only [dotProduct, Matrix.mulVec]
      fun_prop
    obtain ⟨x₀, hx₀_mem, hx₀_min⟩ := hS_comp.exists_isMinOn hS_ne hQ_cont.continuousOn
    have hx₀_ne : x₀.ofLp ≠ 0 := by
      intro h0
      have hnorm : ‖x₀‖ = 1 := by simpa [Metric.mem_sphere] using hx₀_mem
      have : x₀ = 0 := by ext i; exact congrFun h0 i
      rw [this, norm_zero] at hnorm
      norm_num at hnorm
    have hc_pos : 0 < Q x₀ := hMp x₀.ofLp hx₀_ne
    refine ⟨Q x₀, hc_pos, fun x => ?_⟩
    by_cases hx : x = 0
    · subst hx; simp
    · let v : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 x
      have hv_ne : v ≠ 0 := by
        intro h0; apply hx; ext i; exact congrFun (congrArg WithLp.ofLp h0) i
      have hv_norm : 0 < ‖v‖ := norm_pos_iff.mpr hv_ne
      let u : EuclideanSpace ℝ (Fin n) := (‖v‖⁻¹) • v
      have hu_mem : u ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 := by
        simp [u, norm_smul, inv_mul_cancel₀ hv_norm.ne']
      have hmin : Q x₀ ≤ Q u := hx₀_min hu_mem
      have hQu : Q u = ‖v‖⁻¹ ^ 2 * (x ⬝ᵥ M.mulVec x) := by
        simp only [Q, u, WithLp.ofLp_smul, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct,
          smul_eq_mul, v]
        ring
      have hv_sq : ‖v‖ ^ 2 = ∑ i, x i ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        simp [v, Real.norm_eq_abs, sq_abs]
      rw [hQu] at hmin
      have hmul := mul_le_mul_of_nonneg_left hmin (sq_nonneg ‖v‖)
      rw [← mul_assoc, ← mul_pow, mul_inv_cancel₀ hv_norm.ne', one_pow, one_mul, hv_sq] at hmul
      linarith

/-- Product of nonneg summable functions over `Fin n → ℤ` is summable. -/
private lemma summable_fin_prod : ∀ {n : ℕ} (f : Fin n → ℤ → ℝ),
    (∀ i k, 0 ≤ f i k) → (∀ i, Summable (f i)) →
    Summable fun u : Fin n → ℤ => ∏ i : Fin n, f i (u i) := by
  intro n
  induction n with
  | zero =>
    intro f _ _
    have : Finite (Fin 0 → ℤ) := inferInstance
    exact Summable.of_finite
  | succ n ih =>
    intro f hnn hsum
    let e : (Fin n → ℤ) × ℤ ≃ (Fin (n + 1) → ℤ) :=
      { toFun := fun p => Fin.snoc p.1 p.2
        invFun := fun u => (fun i => u (Fin.castSucc i), u (Fin.last n))
        left_inv := fun ⟨u', k⟩ => by ext i <;> simp
        right_inv := fun u => by
          ext i; refine Fin.lastCases ?_ (fun i' => ?_) i <;> simp }
    rw [← e.summable_iff]
    have hprod := (ih (fun i => f (Fin.castSucc i)) (fun i => hnn _) (fun i => hsum _)).mul_of_nonneg
      (hsum (Fin.last n)) (fun u' => Finset.prod_nonneg fun i _ => hnn _ _) (hnn _)
    refine hprod.congr fun ⟨u', k⟩ => ?_
    simp [e, Fin.prod_univ_castSucc]

/-- Absolute summability of `n`-dimensional shifted Gaussian over `ℤ^n`. -/
private lemma summable_cexp_posDef_nd {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hMs : M.IsSymm) (hMp : ∀ x : Fin n → ℝ, x ≠ 0 → 0 < x ⬝ᵥ M.mulVec x) (θ η : Fin n → ℝ) :
    Summable fun u : Fin n → ℤ =>
      cexp (-(Real.pi : ℂ) * (((fun i => (u i : ℝ) + θ i) ⬝ᵥ M.mulVec (fun i => (u i : ℝ) + θ i) : ℝ) : ℂ) +
        2 * (Real.pi : ℂ) * I * (((η ⬝ᵥ fun i => (u i : ℝ) + θ i : ℝ) : ℂ))) := by
  obtain ⟨c, hc, hlb⟩ := posDef_quad_lower_bound hMs hMp
  refine Summable.of_norm_bounded (g := fun u : Fin n → ℤ =>
      ∏ i : Fin n, Real.exp (-(Real.pi * c * ((u i : ℝ) + θ i) ^ 2))) ?_ ?_
  · exact summable_fin_prod (fun i k => Real.exp (-(Real.pi * c * ((k : ℝ) + θ i) ^ 2)))
      (fun _ _ => (Real.exp_pos _).le) (fun i => summable_exp_neg_sq_shift hc (θ i))
  · intro u
    have hre : (-(Real.pi : ℂ) * (((fun i => (u i : ℝ) + θ i) ⬝ᵥ M.mulVec (fun i => (u i : ℝ) + θ i) : ℝ) : ℂ) +
        2 * (Real.pi : ℂ) * I * (((η ⬝ᵥ fun i => (u i : ℝ) + θ i : ℝ) : ℂ))).re =
        -(Real.pi * ((fun i => (u i : ℝ) + θ i) ⬝ᵥ M.mulVec (fun i => (u i : ℝ) + θ i))) := by
      have h1 : -(Real.pi : ℂ) * (((fun i => (u i : ℝ) + θ i) ⬝ᵥ M.mulVec (fun i => (u i : ℝ) + θ i) : ℝ) : ℂ) =
          ((-(Real.pi * ((fun i => (u i : ℝ) + θ i) ⬝ᵥ M.mulVec (fun i => (u i : ℝ) + θ i))) : ℝ) : ℂ) := by
        push_cast; ring
      have h2 : 2 * (Real.pi : ℂ) * I * (((η ⬝ᵥ fun i => (u i : ℝ) + θ i : ℝ) : ℂ)) =
          ((2 * Real.pi * (η ⬝ᵥ fun i => (u i : ℝ) + θ i) : ℝ) : ℂ) * I := by
        push_cast; ring
      rw [h1, h2, add_re, ofReal_re, mul_I_re, ofReal_im, neg_zero, add_zero]
    rw [Complex.norm_exp, hre, ← Real.exp_sum]
    apply Real.exp_le_exp.mpr
    have hsum : ∑ i : Fin n, -(Real.pi * c * ((u i : ℝ) + θ i) ^ 2) =
        -(Real.pi * (c * ∑ i : Fin n, ((u i : ℝ) + θ i) ^ 2)) := by
      rw [Finset.sum_neg_distrib, ← Finset.mul_sum]; ring
    rw [hsum]
    exact neg_le_neg (mul_le_mul_of_nonneg_left (hlb (fun i => (u i : ℝ) + θ i)) Real.pi_pos.le)

/-- Schur-complement decomposition of a symmetric positive definite `(n+1) × (n+1)` real matrix. -/
private lemma schur_decomp {n : ℕ} (M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (hMs : M.IsSymm) (hMp : ∀ x : Fin (n + 1) → ℝ, x ≠ 0 → 0 < x ⬝ᵥ M.mulVec x) :
    ∃ (a : ℝ) (b : Fin n → ℝ) (S : Matrix (Fin n) (Fin n) ℝ),
      0 < a ∧ S.IsSymm ∧ (∀ x' : Fin n → ℝ, x' ≠ 0 → 0 < x' ⬝ᵥ S.mulVec x') ∧
      0 < S.det ∧ M.det = a * S.det ∧
      (∀ (x' : Fin n → ℝ) (xn : ℝ),
        Fin.snoc x' xn ⬝ᵥ M.mulVec (Fin.snoc x' xn) = a * (xn + b ⬝ᵥ x') ^ 2 + x' ⬝ᵥ S.mulVec x') ∧
      (∀ (w' : Fin n → ℝ) (wn : ℝ),
        Fin.snoc w' wn ⬝ᵥ M⁻¹.mulVec (Fin.snoc w' wn) =
          wn ^ 2 / a + (w' - wn • b) ⬝ᵥ S⁻¹.mulVec (w' - wn • b)) ∧
      M⁻¹.IsSymm ∧ (∀ w : Fin (n + 1) → ℝ, w ≠ 0 → 0 < w ⬝ᵥ M⁻¹.mulVec w) := by
    let last : Fin (n + 1) := Fin.last n
    let a : ℝ := M last last
    have ha : 0 < a := by
      have h := hMp (Pi.single last 1) (by
        intro h0
        have := congrFun h0 last
        simp at this)
      simpa [a, dotProduct, Matrix.mulVec, Pi.single_apply] using h
    let c : Fin n → ℝ := fun i => M (Fin.castSucc i) last
    let b : Fin n → ℝ := fun i => a⁻¹ * c i
    let A : Matrix (Fin n) (Fin n) ℝ := fun i j => M (Fin.castSucc i) (Fin.castSucc j)
    let S : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j => A i j - a * b i * b j
    have hM_sym : ∀ i j, M i j = M j i := fun i j => congrFun (congrFun hMs j) i
    have hSs : S.IsSymm := by
      ext i j
      simp only [S, A, Matrix.transpose_apply, Matrix.of_apply]
      rw [hM_sym (Fin.castSucc j) (Fin.castSucc i)]
      ring
    have hquad_split : ∀ (x' : Fin n → ℝ) (xn : ℝ),
        let x : Fin (n + 1) → ℝ := Fin.snoc x' xn
        x ⬝ᵥ M.mulVec x = a * (xn + b ⬝ᵥ x') ^ 2 + x' ⬝ᵥ S.mulVec x' := by
      intro x' xn
      dsimp only
      simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last]
      have hcross : ∀ i : Fin n, M (Fin.last n) (Fin.castSucc i) = a * b i := by
        intro i; rw [hM_sym (Fin.last n) (Fin.castSucc i)]; dsimp only [b, c, last]; exact (mul_inv_cancel_left₀ ha.ne' _).symm
      have hcross2 : ∀ i : Fin n, M (Fin.castSucc i) (Fin.last n) = a * b i := by
        intro i; dsimp only [b, c, last]; exact (mul_inv_cancel_left₀ ha.ne' _).symm
      have hS_expand : ∑ i : Fin n, x' i * ∑ j : Fin n, S i j * x' j =
          (∑ i : Fin n, x' i * ∑ j : Fin n, M (Fin.castSucc i) (Fin.castSucc j) * x' j) -
            a * (∑ i : Fin n, b i * x' i) ^ 2 := by
        have hS_entry : ∀ i j : Fin n, S i j * x' j =
            M (Fin.castSucc i) (Fin.castSucc j) * x' j - a * b i * b j * x' j :=
          fun i j => by change (M (Fin.castSucc i) (Fin.castSucc j) - a * b i * b j) * x' j = _; ring
        have hsq_term : ∑ i : Fin n, x' i * ∑ j : Fin n, a * b i * b j * x' j =
            a * (∑ i : Fin n, b i * x' i) ^ 2 := by
          rw [sq, Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => by ring
        simp_rw [hS_entry, Finset.sum_sub_distrib, mul_sub, Finset.sum_sub_distrib, hsq_term]
      rw [hS_expand]
      have h1 : ∑ i : Fin n, x' i * ((∑ j : Fin n, M (Fin.castSucc i) (Fin.castSucc j) * x' j) + M (Fin.castSucc i) (Fin.last n) * xn) =
          (∑ i : Fin n, x' i * ∑ j : Fin n, M (Fin.castSucc i) (Fin.castSucc j) * x' j) +
            a * xn * (∑ i : Fin n, b i * x' i) := by
        have h1' : ∀ i : Fin n, M (Fin.castSucc i) (Fin.last n) * xn = a * b i * xn := fun i => by rw [hcross2 i]
        simp_rw [h1', mul_add, Finset.sum_add_distrib, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun i _ => ?_
        ring
      have h2 : xn * ((∑ j : Fin n, M (Fin.last n) (Fin.castSucc j) * x' j) + M (Fin.last n) (Fin.last n) * xn) =
          a * xn * (∑ j : Fin n, b j * x' j) + a * xn ^ 2 := by
        have : ∑ j : Fin n, M (Fin.last n) (Fin.castSucc j) * x' j = a * ∑ j : Fin n, b j * x' j := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by rw [hcross j]; ring
        rw [this]
        have ha_eq : M (Fin.last n) (Fin.last n) = a := rfl
        rw [ha_eq]
        ring
      rw [h1, h2]
      ring
    have hSp : ∀ x' : Fin n → ℝ, x' ≠ 0 → 0 < x' ⬝ᵥ S.mulVec x' := by
      intro x' hx'
      let x : Fin (n + 1) → ℝ := Fin.snoc x' (-(b ⬝ᵥ x'))
      have hx_ne : x ≠ 0 := by
        intro h0; apply hx'; ext i
        have := congrFun h0 (Fin.castSucc i)
        simpa [x] using this
      have hpos := hMp x hx_ne
      have hsp := hquad_split x' (-(b ⬝ᵥ x'))
      simp only [neg_add_cancel, sq, mul_zero, zero_add] at hsp
      linarith
    -- Invertibility & determinant of S and M
    have hS_det_pos : 0 < S.det := by
      have hposdef : S.PosDef := by
        rw [Matrix.posDef_iff_dotProduct_mulVec]
        refine ⟨?_, fun x hx => by simpa [star_trivial] using hSp x hx⟩
        rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
        exact hSs
      exact hposdef.det_pos
    have hS_unit : IsUnit S.det := isUnit_iff_ne_zero.mpr hS_det_pos.ne'
    -- Block inverse formula: verify M * B = 1 directly!
    let B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ := Matrix.of fun i j =>
      Fin.lastCases
        (Fin.lastCases (a⁻¹ + b ⬝ᵥ S⁻¹.mulVec b) (fun j' => -(S⁻¹.mulVec b) j') j)
        (fun i' => Fin.lastCases (-(S⁻¹.mulVec b) i') (fun j' => S⁻¹ i' j') j)
        i
    have hS_inv_sym : S⁻¹.IsSymm := by
      rw [Matrix.IsSymm, Matrix.transpose_nonsing_inv, hSs]
    have hMB : M * B = 1 := by
      have hSS : S * S⁻¹ = 1 := Matrix.mul_nonsing_inv S hS_unit
      have hSS_entry : ∀ i' j' : Fin n, ∑ k' : Fin n, S i' k' * S⁻¹ k' j' = if i' = j' then 1 else 0 := by
        intro i' j'
        have := congrFun (congrFun hSS i') j'
        simpa [Matrix.mul_apply, Matrix.one_apply] using this
      have hS_Sb : ∀ i' : Fin n, ∑ k' : Fin n, S i' k' * (S⁻¹.mulVec b) k' = b i' := by
        intro i'
        have := congrFun (by rw [Matrix.mulVec_mulVec, hSS, Matrix.one_mulVec] : S.mulVec (S⁻¹.mulVec b) = b) i'
        simpa [Matrix.mulVec, dotProduct] using this
      ext i j
      refine Fin.lastCases ?_ (fun i' => ?_) i
      · refine Fin.lastCases ?_ (fun j' => ?_) j
        · simp only [Matrix.mul_apply, Matrix.one_apply_eq, Fin.sum_univ_castSucc, B, Matrix.of_apply,
            Fin.lastCases_castSucc, Fin.lastCases_last]
          have hdot : ∑ k' : Fin n, M (Fin.last n) (Fin.castSucc k') * -(S⁻¹.mulVec b k') =
              -(a * (b ⬝ᵥ S⁻¹.mulVec b)) := by
            simp only [dotProduct, Finset.mul_sum, ← Finset.sum_neg_distrib]
            refine Finset.sum_congr rfl fun k' _ => ?_
            have hk : M (Fin.last n) (Fin.castSucc k') = a * b k' := by
              rw [hM_sym (Fin.last n) (Fin.castSucc k')]; dsimp only [b, c, last]; exact (mul_inv_cancel_left₀ ha.ne' _).symm
            rw [hk]; ring
          rw [hdot]
          change -(a * (b ⬝ᵥ S⁻¹.mulVec b)) + a * (a⁻¹ + b ⬝ᵥ S⁻¹.mulVec b) = 1
          have ha' : a ≠ 0 := ha.ne'
          field_simp
          ring
        · simp only [Matrix.mul_apply, Matrix.one_apply_ne (Fin.castSucc_ne_last j').symm,
            Fin.sum_univ_castSucc, B, Matrix.of_apply, Fin.lastCases_castSucc, Fin.lastCases_last]
          have hsym : ∑ k' : Fin n, M (Fin.last n) (Fin.castSucc k') * S⁻¹ k' j' = a * (S⁻¹.mulVec b j') := by
            simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
            refine Finset.sum_congr rfl fun k' _ => ?_
            have hk : M (Fin.last n) (Fin.castSucc k') = a * b k' := by
              rw [hM_sym (Fin.last n) (Fin.castSucc k')]; dsimp only [b, c, last]; exact (mul_inv_cancel_left₀ ha.ne' _).symm
            have hs := congrFun (congrFun hS_inv_sym k') j'
            simp only [Matrix.transpose_apply] at hs
            rw [hk, hs]; ring
          rw [hsym]; change a * (S⁻¹.mulVec b j') + a * -(S⁻¹.mulVec b j') = 0; ring
      · refine Fin.lastCases ?_ (fun j' => ?_) j
        · simp only [Matrix.mul_apply, Matrix.one_apply_ne (Fin.castSucc_ne_last i'),
            Fin.sum_univ_castSucc, B, Matrix.of_apply, Fin.lastCases_castSucc, Fin.lastCases_last]
          have hsplit : ∑ k' : Fin n, M (Fin.castSucc i') (Fin.castSucc k') * -(S⁻¹.mulVec b k') =
              -(∑ k' : Fin n, S i' k' * (S⁻¹.mulVec b k')) - a * b i' * (b ⬝ᵥ S⁻¹.mulVec b) := by
            simp only [dotProduct, Finset.mul_sum, ← Finset.sum_neg_distrib, sub_eq_add_neg,
              ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun k' _ => ?_
            have hM_eq : M (Fin.castSucc i') (Fin.castSucc k') = S i' k' + a * b i' * b k' := by
              change M (Fin.castSucc i') (Fin.castSucc k') =
                (M (Fin.castSucc i') (Fin.castSucc k') - a * b i' * b k') + a * b i' * b k'; ring
            rw [hM_eq]; ring
          have hcross : M (Fin.castSucc i') (Fin.last n) = a * b i' := by
            dsimp only [b, c, last]; exact (mul_inv_cancel_left₀ ha.ne' _).symm
          rw [hsplit, hcross, hS_Sb i']
          have ha' : a ≠ 0 := ha.ne'
          field_simp
          ring
        · simp only [Matrix.mul_apply, Matrix.one_apply, Fin.castSucc_inj,
            Fin.sum_univ_castSucc, B, Matrix.of_apply, Fin.lastCases_castSucc, Fin.lastCases_last]
          have hsplit : ∑ k' : Fin n, M (Fin.castSucc i') (Fin.castSucc k') * S⁻¹ k' j' =
              (∑ k' : Fin n, S i' k' * S⁻¹ k' j') + a * b i' * (S⁻¹.mulVec b j') := by
            simp only [Matrix.mulVec, dotProduct, Finset.mul_sum, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun k' _ => ?_
            have hM_eq : M (Fin.castSucc i') (Fin.castSucc k') = S i' k' + a * b i' * b k' := by
              change M (Fin.castSucc i') (Fin.castSucc k') =
                (M (Fin.castSucc i') (Fin.castSucc k') - a * b i' * b k') + a * b i' * b k'; ring
            have hs := congrFun (congrFun hS_inv_sym k') j'
            simp only [Matrix.transpose_apply] at hs
            rw [hM_eq, hs]; ring
          have hcross : M (Fin.castSucc i') (Fin.last n) = a * b i' := by
            dsimp only [b, c, last]; exact (mul_inv_cancel_left₀ ha.ne' _).symm
          rw [hsplit, hcross, hSS_entry i' j']
          ring
    have hMinv : M⁻¹ = B := Matrix.inv_eq_right_inv hMB
    -- Compute M.det = a * S.det via congruence Lᵀ * D * L = M
    let L : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ := Matrix.of fun i j =>
      Fin.lastCases
        (Fin.lastCases 1 (fun j' => b j') j)
        (fun i' => Fin.lastCases 0 (fun j' => if i' = j' then 1 else 0) j)
        i
    let D : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ := Matrix.of fun i j =>
      Fin.lastCases
        (Fin.lastCases a (fun _ => 0) j)
        (fun i' => Fin.lastCases 0 (fun j' => S i' j') j)
        i
    have hM_LDL : M = Lᵀ * D * L := by
      ext i j
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_castSucc, L, D, Matrix.of_apply]
      refine Fin.lastCases ?_ (fun i' => ?_) i <;> refine Fin.lastCases ?_ (fun j' => ?_) j
      · simp only [Fin.lastCases_castSucc, Fin.lastCases_last, mul_zero, zero_mul, add_zero,
          Finset.sum_const_zero, zero_add, one_mul, mul_one]; rfl
      · simp only [Fin.lastCases_castSucc, Fin.lastCases_last, mul_zero, zero_mul, add_zero,
          Finset.sum_const_zero, zero_add, one_mul]
        rw [hM_sym (Fin.last n) (Fin.castSucc j')]; dsimp only [b, c, last]
        exact (mul_inv_cancel_left₀ ha.ne' _).symm
      · simp only [Fin.lastCases_castSucc, Fin.lastCases_last, mul_zero, add_zero,
          Finset.sum_const_zero, zero_add, mul_one]
        dsimp only [b, c, last]
        have ha' : a ≠ 0 := ha.ne'
        field_simp
      · simp only [Fin.lastCases_castSucc, Fin.lastCases_last, mul_zero, add_zero,
          Finset.sum_const_zero, zero_add]
        have hsum1 : ∑ x : Fin n, (∑ k : Fin n, (if k = i' then (1 : ℝ) else 0) * S k x) *
            (if x = j' then (1 : ℝ) else 0) = S i' j' := by
          simp
        rw [hsum1]
        change M (Fin.castSucc i') (Fin.castSucc j') =
          (M (Fin.castSucc i') (Fin.castSucc j') - a * b i' * b j') + b i' * a * b j'
        ring
    have hdetL : L.det = 1 := by
      have hlow : L.IsLowerTriangular := by
        intro i j hij
        refine Fin.lastCases (fun hij' => ?_) (fun i' hij' => ?_) i hij
        · exact absurd hij' (not_lt_of_ge (Fin.le_last j))
        · refine Fin.lastCases (fun _ => by simp [L]) (fun j' hij'' => ?_) j hij'
          have hne : i' ≠ j' := ne_of_lt (by simpa using hij'')
          simp [L, hne]
      rw [Matrix.det_of_isLowerTriangular L hlow]
      simp [Fin.prod_univ_castSucc, L]
    have hdetD : D.det = a * S.det := by
      rw [Matrix.det_succ_row D last]
      rw [Finset.sum_eq_single last]
      · have hsub : D.submatrix last.succAbove last.succAbove = S := by
          ext i j
          simp [D, last, Fin.succAbove_last]
        rw [hsub]
        simp [D, last]
      · intro j _ hne
        refine Fin.lastCases (fun hne' => absurd rfl hne') (fun j' _ => ?_) j hne
        simp [D, last]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hdetM : M.det = a * S.det := by
      rw [hM_LDL, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, hdetL, hdetD]
      ring
    -- Dual quadratic form identity for `M⁻¹ = B`
    have hdual_quad : ∀ (w' : Fin n → ℝ) (wn : ℝ),
        let w : Fin (n + 1) → ℝ := Fin.snoc w' wn
        w ⬝ᵥ M⁻¹.mulVec w =
          wn ^ 2 / a + (w' - wn • b) ⬝ᵥ S⁻¹.mulVec (w' - wn • b) := by
      intro w' wn
      dsimp only
      rw [hMinv]
      simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last,
        B, Matrix.of_apply, Fin.lastCases_castSucc, Fin.lastCases_last, Pi.sub_apply, Pi.smul_apply,
        smul_eq_mul]
      have hsym_cross : ∑ i : Fin n, w' i * (-(S⁻¹.mulVec b i) * wn) =
          -(wn * ∑ i : Fin n, w' i * (S⁻¹.mulVec b i)) := by
        rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun i _ => by ring
      have hsym_cross2 : ∑ j : Fin n, -(S⁻¹.mulVec b j) * w' j =
          -(∑ i : Fin n, w' i * (S⁻¹.mulVec b i)) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun i _ => by ring
      have hsym_S : ∀ u v : Fin n → ℝ, ∑ i : Fin n, u i * ∑ j : Fin n, S⁻¹ i j * v j =
          ∑ i : Fin n, v i * ∑ j : Fin n, S⁻¹ i j * u j := by
        intro u v
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        have hs := congrFun (congrFun hS_inv_sym j) i
        simp only [Matrix.transpose_apply] at hs
        rw [hs]; ring
      have hexp : ∑ i : Fin n, (w' i - wn * b i) * ∑ j : Fin n, S⁻¹ i j * (w' j - wn * b j) =
          (∑ i : Fin n, w' i * ∑ j : Fin n, S⁻¹ i j * w' j) -
            2 * wn * (∑ i : Fin n, w' i * (S⁻¹.mulVec b i)) +
            wn ^ 2 * (b ⬝ᵥ S⁻¹.mulVec b) := by
        have hinner : ∀ i : Fin n, ∑ j : Fin n, S⁻¹ i j * (w' j - wn * b j) =
            (∑ j : Fin n, S⁻¹ i j * w' j) - wn * (S⁻¹.mulVec b i) := by
          intro i
          simp only [mul_sub, Finset.sum_sub_distrib, Matrix.mulVec, dotProduct, Finset.mul_sum]
          congr 1
          refine Finset.sum_congr rfl fun j _ => by ring
        simp_rw [hinner, sub_mul, mul_sub, Finset.sum_sub_distrib]
        have h1 : ∑ i : Fin n, w' i * (wn * S⁻¹.mulVec b i) =
            wn * ∑ i : Fin n, w' i * S⁻¹.mulVec b i := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
        have h2 : ∑ i : Fin n, wn * b i * ∑ j : Fin n, S⁻¹ i j * w' j =
            wn * ∑ i : Fin n, w' i * S⁻¹.mulVec b i := by
          have : ∑ i : Fin n, wn * b i * ∑ j : Fin n, S⁻¹ i j * w' j =
              wn * ∑ i : Fin n, b i * ∑ j : Fin n, S⁻¹ i j * w' j := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
          rw [this, hsym_S b w']
          rfl
        have h3 : ∑ i : Fin n, wn * b i * (wn * S⁻¹.mulVec b i) =
            wn ^ 2 * (b ⬝ᵥ S⁻¹.mulVec b) := by
          simp only [dotProduct, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => by ring
        rw [h1, h2, h3]
        ring
      have h1_lhs : ∑ i : Fin n, w' i * ((∑ j : Fin n, S⁻¹ i j * w' j) + -(∑ j : Fin n, S⁻¹ i j * b j) * wn) =
          (∑ i : Fin n, w' i * ∑ j : Fin n, S⁻¹ i j * w' j) -
            wn * (∑ i : Fin n, w' i * (S⁻¹.mulVec b i)) := by
        simp_rw [mul_add, Finset.sum_add_distrib]
        have hc : ∑ i : Fin n, w' i * (-(∑ j : Fin n, S⁻¹ i j * b j) * wn) =
            -(wn * ∑ i : Fin n, w' i * (S⁻¹.mulVec b i)) := by
          simpa only [Matrix.mulVec, dotProduct] using hsym_cross
        rw [hc]; ring
      have h2_lhs : ∑ j : Fin n, -(∑ k : Fin n, S⁻¹ j k * b k) * w' j =
          -(∑ i : Fin n, w' i * (S⁻¹.mulVec b i)) := by
        simpa only [Matrix.mulVec, dotProduct] using hsym_cross2
      have h3_lhs : ∑ i : Fin n, b i * ∑ j : Fin n, S⁻¹ i j * b j = b ⬝ᵥ S⁻¹.mulVec b := rfl
      rw [h1_lhs, h2_lhs, h3_lhs, hexp]
      ring
    have hM_inv_sym : M⁻¹.IsSymm := by
      rw [Matrix.IsSymm, Matrix.transpose_nonsing_inv, hMs]
    have hM_inv_pos : ∀ w : Fin (n + 1) → ℝ, w ≠ 0 → 0 < w ⬝ᵥ M⁻¹.mulVec w := by
      intro w hw
      have hSinv_pos : ∀ v' : Fin n → ℝ, v' ≠ 0 → 0 < v' ⬝ᵥ S⁻¹.mulVec v' := by
        intro v' hv'
        have hSv : S⁻¹.mulVec v' ≠ 0 := by
          intro h0
          have := congrArg S.mulVec h0
          rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv S hS_unit, Matrix.one_mulVec,
            Matrix.mulVec_zero] at this
          exact hv' this
        have hp := hSp (S⁻¹.mulVec v') hSv
        have heq : S⁻¹.mulVec v' ⬝ᵥ S.mulVec (S⁻¹.mulVec v') = v' ⬝ᵥ S⁻¹.mulVec v' := by
          rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv S hS_unit, Matrix.one_mulVec, dotProduct_comm]
        linarith
      let w' : Fin n → ℝ := fun i => w (Fin.castSucc i)
      let wn : ℝ := w last
      have hw_eq : w = Fin.snoc w' wn := by
        ext i; refine Fin.lastCases ?_ (fun i' => ?_) i <;> simp [w', wn, last]
      rw [hw_eq, hdual_quad w' wn]
      by_cases hwn : wn = 0
      · have hw'_ne : w' ≠ 0 := by
          intro h0; apply hw; rw [hw_eq, h0, hwn]
          ext i; refine Fin.lastCases ?_ (fun i' => ?_) i <;> simp
        simpa [hwn] using hSinv_pos w' hw'_ne
      · have h1 : 0 < wn ^ 2 / a := div_pos (sq_pos_of_ne_zero hwn) ha
        have h2 : 0 ≤ (w' - wn • b) ⬝ᵥ S⁻¹.mulVec (w' - wn • b) := by
          by_cases hz : w' - wn • b = 0
          · simp [hz]
          · exact (hSinv_pos _ hz).le
        linarith
    exact ⟨a, b, S, ha, hSs, hSp, hS_det_pos, hdetM, hquad_split, hdual_quad, hM_inv_sym, hM_inv_pos⟩

/-- Norm of `cexp (-π r₁ + 2π i r₂)` is `exp (-π r₁)`. -/
private lemma norm_cexp_neg_pi_add_phase (r₁ r₂ : ℝ) :
    ‖cexp (-(Real.pi : ℂ) * (r₁ : ℂ) + 2 * (Real.pi : ℂ) * I * (r₂ : ℂ))‖ =
      Real.exp (-(Real.pi * r₁)) := by
  rw [Complex.norm_exp]
  congr 1
  have ha1 : -(Real.pi : ℂ) * (r₁ : ℂ) = ((-(Real.pi * r₁) : ℝ) : ℂ) := by push_cast; ring
  have ha2 : 2 * (Real.pi : ℂ) * I * (r₂ : ℂ) = ((2 * Real.pi * r₂ : ℝ) : ℂ) * I := by push_cast; ring
  rw [ha1, ha2, add_re, ofReal_re, mul_I_re, ofReal_im, neg_zero, add_zero]

/-- `n`-dimensional shifted and phased Gaussian Poisson summation via Schur-complement induction. -/
private theorem gaussian_poisson_nd : ∀ (n : ℕ) (M : Matrix (Fin n) (Fin n) ℝ),
    M.IsSymm → (∀ x : Fin n → ℝ, x ≠ 0 → 0 < x ⬝ᵥ M.mulVec x) →
    ∀ (θ η : Fin n → ℝ),
    (∑' u : Fin n → ℤ,
      cexp (-(Real.pi : ℂ) * (((fun i => (u i : ℝ) + θ i) ⬝ᵥ M.mulVec (fun i => (u i : ℝ) + θ i) : ℝ) : ℂ) +
        2 * (Real.pi : ℂ) * I * (((η ⬝ᵥ fun i => (u i : ℝ) + θ i : ℝ) : ℂ)))) =
    ((M.det ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
      ∑' v : Fin n → ℤ,
        cexp (-(Real.pi : ℂ) * (((fun i => (v i : ℝ) - η i) ⬝ᵥ M⁻¹.mulVec (fun i => (v i : ℝ) - η i) : ℝ) : ℂ) +
          2 * (Real.pi : ℂ) * I * (((fun i => (v i : ℝ)) ⬝ᵥ θ : ℝ) : ℂ)) := by
  intro n
  induction n with
  | zero =>
    intro M _ _ θ η
    simp [Matrix.det_fin_zero]
  | succ n ih =>
    intro M hMs hMp θ η
    obtain ⟨a, b, S, ha, hSs, hSp, hS_det_pos, hdetM, hquad_split, hdual_quad, hM_inv_sym, hM_inv_pos⟩ :=
      schur_decomp M hMs hMp
    let last : Fin (n + 1) := Fin.last n
    let e : (Fin n → ℤ) × ℤ ≃ (Fin (n + 1) → ℤ) :=
      { toFun := fun p => Fin.snoc p.1 p.2
        invFun := fun u => (fun i => u (Fin.castSucc i), u last)
        left_inv := fun ⟨u', k⟩ => by ext i <;> simp [last]
        right_inv := fun u => by
          ext i
          refine Fin.lastCases ?_ (fun i' => ?_) i <;> simp [last] }
    let θ' : Fin n → ℝ := fun i => θ (Fin.castSucc i)
    let α : ℝ := θ last
    let η' : Fin n → ℝ := fun i => η (Fin.castSucc i)
    let β : ℝ := η last
    have hsum_lhs : Summable fun u : Fin (n + 1) → ℤ =>
        cexp (-(Real.pi : ℂ) * (((fun i => (u i : ℝ) + θ i) ⬝ᵥ M.mulVec (fun i => (u i : ℝ) + θ i) : ℝ) : ℂ) +
          2 * (Real.pi : ℂ) * I * (((η ⬝ᵥ fun i => (u i : ℝ) + θ i : ℝ) : ℂ))) :=
      summable_cexp_posDef_nd hMs hMp θ η
    have hsum_rhs : Summable fun v : Fin (n + 1) → ℤ =>
        cexp (-(Real.pi : ℂ) * (((fun i => (v i : ℝ) - η i) ⬝ᵥ M⁻¹.mulVec (fun i => (v i : ℝ) - η i) : ℝ) : ℂ) +
          2 * (Real.pi : ℂ) * I * (((fun i => (v i : ℝ)) ⬝ᵥ θ : ℝ) : ℂ)) := by
      have htmp := summable_cexp_posDef_nd hM_inv_sym hM_inv_pos (-η) θ
      refine Summable.of_norm_bounded htmp.norm fun v => le_of_eq ?_
      have hveq : (fun i => (v i : ℝ) + (-η) i) = (fun i => (v i : ℝ) - η i) := by
        ext i; simp [sub_eq_add_neg]
      rw [norm_cexp_neg_pi_add_phase, norm_cexp_neg_pi_add_phase, hveq]
    -- Reindex LHS via `e` and apply `Summable.tsum_prod`
    have hsum_e : Summable fun p : (Fin n → ℤ) × ℤ =>
        cexp (-(Real.pi : ℂ) * (((fun i => (e p i : ℝ) + θ i) ⬝ᵥ M.mulVec (fun i => (e p i : ℝ) + θ i) : ℝ) : ℂ) +
          2 * (Real.pi : ℂ) * I * (((η ⬝ᵥ fun i => (e p i : ℝ) + θ i : ℝ) : ℂ))) :=
      hsum_lhs.comp_injective e.injective
    rw [← e.tsum_eq, hsum_e.tsum_prod]
    have hstep1 : ∀ u' : Fin n → ℤ,
        (∑' k : ℤ, cexp (-(Real.pi : ℂ) * (((fun i => (e (u', k) i : ℝ) + θ i) ⬝ᵥ
            M.mulVec (fun i => (e (u', k) i : ℝ) + θ i) : ℝ) : ℂ) +
            2 * (Real.pi : ℂ) * I * (((η ⬝ᵥ fun i => (e (u', k) i : ℝ) + θ i : ℝ) : ℂ)))) =
        ((a ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
          ∑' m : ℤ, cexp (-(Real.pi : ℂ) * ((((m : ℝ) - β) ^ 2 / a : ℝ) : ℂ) +
            2 * (Real.pi : ℂ) * I * ((m : ℂ) * (α : ℂ))) *
          cexp (-(Real.pi : ℂ) * (((fun i => (u' i : ℝ) + θ' i) ⬝ᵥ S.mulVec (fun i => (u' i : ℝ) + θ' i) : ℝ) : ℂ) +
            2 * (Real.pi : ℂ) * I * ((((η' + ((m : ℝ) - β) • b) ⬝ᵥ fun i => (u' i : ℝ) + θ' i : ℝ) : ℂ))) := by
      intro u'
      let x' : Fin n → ℝ := fun i => (u' i : ℝ) + θ' i
      have hfactor : ∀ k : ℤ,
          cexp (-(Real.pi : ℂ) * (((fun i => (e (u', k) i : ℝ) + θ i) ⬝ᵥ
            M.mulVec (fun i => (e (u', k) i : ℝ) + θ i) : ℝ) : ℂ) +
            2 * (Real.pi : ℂ) * I * (((η ⬝ᵥ fun i => (e (u', k) i : ℝ) + θ i : ℝ) : ℂ))) =
          cexp (-(Real.pi : ℂ) * (((x' ⬝ᵥ S.mulVec x' : ℝ) : ℂ)) +
            2 * (Real.pi : ℂ) * I * ((((η' - β • b) ⬝ᵥ x' : ℝ) : ℂ))) *
          cexp (-(Real.pi : ℂ) * (a : ℂ) * (((k : ℝ) + (α + b ⬝ᵥ x') : ℝ) : ℂ) ^ 2 +
            2 * (Real.pi : ℂ) * I * (β : ℂ) * (((k : ℝ) + (α + b ⬝ᵥ x') : ℝ) : ℂ)) := by
        intro k
        rw [← Complex.exp_add]
        congr 1
        have hsnoc : (fun i => (e (u', k) i : ℝ) + θ i) = Fin.snoc x' ((k : ℝ) + α) := by
          ext i; refine Fin.lastCases ?_ (fun i' => ?_) i <;> simp [e, x', θ', α, last]
        rw [hsnoc, hquad_split x' ((k : ℝ) + α)]
        have hlin : η ⬝ᵥ Fin.snoc x' ((k : ℝ) + α) =
            (η' - β • b) ⬝ᵥ x' + β * ((k : ℝ) + (α + b ⬝ᵥ x')) := by
          simp only [dotProduct, Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last,
            Pi.sub_apply, Pi.smul_apply, smul_eq_mul, sub_mul, Finset.sum_sub_distrib]
          have : ∑ i : Fin n, β * b i * x' i = β * ∑ i : Fin n, b i * x' i := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
          rw [this]; dsimp only [η', β]; ring
        rw [hlin]
        push_cast
        ring
      simp_rw [hfactor]
      rw [tsum_mul_left, gaussian_poisson_1d ha (α + b ⬝ᵥ x') β]
      rw [← mul_assoc, mul_comm (cexp _) ((a ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ), mul_assoc, ← tsum_mul_left]
      congr 1
      refine tsum_congr fun m => ?_
      rw [← Complex.exp_add, ← Complex.exp_add]
      congr 1
      have hdot : (η' + ((m : ℝ) - β) • b) ⬝ᵥ x' =
          (η' - β • b) ⬝ᵥ x' + (m : ℝ) * (b ⬝ᵥ x') := by
        simp only [dotProduct, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
          add_mul, sub_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.mul_sum,
          mul_assoc]
        ring
      rw [hdot]
      push_cast
      ring
    simp_rw [hstep1]
    rw [tsum_mul_left]
    -- Interchange sums over `u' : Fin n → ℤ` and `m : ℤ`
    let F_mid : (Fin n → ℤ) → ℤ → ℂ := fun u' m =>
      cexp (-(Real.pi : ℂ) * ((((m : ℝ) - β) ^ 2 / a : ℝ) : ℂ) +
        2 * (Real.pi : ℂ) * I * ((m : ℂ) * (α : ℂ))) *
      cexp (-(Real.pi : ℂ) * (((fun i => (u' i : ℝ) + θ' i) ⬝ᵥ S.mulVec (fun i => (u' i : ℝ) + θ' i) : ℝ) : ℂ) +
        2 * (Real.pi : ℂ) * I * ((((η' + ((m : ℝ) - β) • b) ⬝ᵥ fun i => (u' i : ℝ) + θ' i : ℝ) : ℂ)))
    have hsum_mid : Summable (Function.uncurry F_mid) := by
      let g1 : ℤ → ℝ := fun m => Real.exp (-(Real.pi * a⁻¹ * ((m : ℝ) + (-β)) ^ 2))
      let g2 : (Fin n → ℤ) → ℝ := fun u' =>
        Real.exp (-(Real.pi * ((fun i => (u' i : ℝ) + θ' i) ⬝ᵥ S.mulVec (fun i => (u' i : ℝ) + θ' i))))
      have hg1 : Summable g1 := summable_exp_neg_sq_shift (inv_pos.mpr ha) (-β)
      have hg2 : Summable g2 := by
        have htmp := (summable_cexp_posDef_nd hSs hSp θ' 0).norm
        exact htmp.congr fun u' => norm_cexp_neg_pi_add_phase _ _
      refine Summable.of_norm_bounded (g := fun p : (Fin n → ℤ) × ℤ => g2 p.1 * g1 p.2)
        (hg2.mul_of_nonneg hg1 (fun _ => (Real.exp_pos _).le) (fun _ => (Real.exp_pos _).le)) fun ⟨u', m⟩ => ?_
      change ‖F_mid u' m‖ ≤ g2 u' * g1 m
      dsimp only [F_mid, g1, g2]
      rw [norm_mul, norm_cexp_neg_pi_add_phase]
      have hcast : (m : ℂ) * (α : ℂ) = (((m : ℝ) * α : ℝ) : ℂ) := by push_cast; ring
      rw [hcast, norm_cexp_neg_pi_add_phase, mul_comm]
      refine le_of_eq (congrArg (Real.exp _ * ·) (congrArg Real.exp ?_))
      ring
    change ((a ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * ∑' u', ∑' m, F_mid u' m = _
    rw [← Summable.tsum_comm hsum_mid]
    have hstep2 : ∀ m : ℤ,
        (∑' u' : Fin n → ℤ, F_mid u' m) =
        ((S.det ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
          ∑' v' : Fin n → ℤ,
            cexp (-(Real.pi : ℂ) * (((fun i => (e (v', m) i : ℝ) - η i) ⬝ᵥ
              M⁻¹.mulVec (fun i => (e (v', m) i : ℝ) - η i) : ℝ) : ℂ) +
              2 * (Real.pi : ℂ) * I * (((fun i => (e (v', m) i : ℝ)) ⬝ᵥ θ : ℝ) : ℂ)) := by
      intro m
      rw [tsum_mul_left, ih S hSs hSp θ' (η' + ((m : ℝ) - β) • b)]
      rw [← mul_assoc, mul_comm (cexp _) ((S.det ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ), mul_assoc, ← tsum_mul_left]
      congr 1
      refine tsum_congr fun v' => ?_
      rw [← Complex.exp_add]
      congr 1
      let w' : Fin n → ℝ := fun i => (v' i : ℝ) - η' i
      let wn : ℝ := (m : ℝ) - β
      have hsnoc : (fun i => (e (v', m) i : ℝ) - η i) = Fin.snoc w' wn := by
        ext i; refine Fin.lastCases ?_ (fun i' => ?_) i <;> simp [e, w', wn, η', β, last]
      rw [hsnoc, hdual_quad w' wn]
      have hsub_eq : (fun i => (v' i : ℝ) - (η' + ((m : ℝ) - β) • b) i) = w' - wn • b := by
        ext i; simp [w', wn, sub_add_eq_sub_sub]
      rw [hsub_eq]
      have hphase : (fun i => (e (v', m) i : ℝ)) ⬝ᵥ θ = (fun i => (v' i : ℝ)) ⬝ᵥ θ' + (m : ℝ) * α := by
        simp [dotProduct, Fin.sum_univ_castSucc, e, θ', α, last]
      rw [hphase]
      dsimp only [wn]
      push_cast
      ring
    simp_rw [hstep2]
    rw [tsum_mul_left, ← mul_assoc]
    have hdet_pow : ((a ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * ((S.det ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) =
        ((M.det ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul, ← Real.mul_rpow ha.le hS_det_pos.le, hdetM]
    rw [hdet_pow]
    congr 1
    let F_rhs : (Fin n → ℤ) → ℤ → ℂ := fun v' m =>
      cexp (-(Real.pi : ℂ) * (((fun i => (e (v', m) i : ℝ) - η i) ⬝ᵥ
        M⁻¹.mulVec (fun i => (e (v', m) i : ℝ) - η i) : ℝ) : ℂ) +
        2 * (Real.pi : ℂ) * I * (((fun i => (e (v', m) i : ℝ)) ⬝ᵥ θ : ℝ) : ℂ))
    have hsum_rhs_e : Summable (Function.uncurry F_rhs) :=
      hsum_rhs.comp_injective e.injective
    rw [← e.tsum_eq]
    change ∑' m, ∑' v', F_rhs v' m = ∑' p : (Fin n → ℤ) × ℤ, Function.uncurry F_rhs p
    rw [hsum_rhs_e.tsum_prod]
    exact Summable.tsum_comm hsum_rhs_e

/- ### Section 2: Hecke Theta Functional Equation for Arbitrary Fractional Ideals -/

open NumberField NumberField.InfinitePlace Module
open scoped nonZeroDivisors Classical

private abbrev PlaceIdx (K : Type*) [Field K] :=
  {w : InfinitePlace K // IsReal w} ⊕ ({w : InfinitePlace K // IsComplex w} × Bool)

private noncomputable def placeIdxEquivEmb (K : Type*) [Field K] [NumberField K] :
    PlaceIdx K ≃ (K →+* ℂ) := by
  refine Equiv.ofBijective
    (fun idx => match idx with
      | Sum.inl w => w.1.embedding
      | Sum.inr (w, false) => w.1.embedding
      | Sum.inr (w, true) => ComplexEmbedding.conjugate w.1.embedding)
    ⟨?_, ?_⟩
  · intro a b hab
    rcases a with w1 | ⟨w1, b1⟩ <;> rcases b with w2 | ⟨w2, b2⟩
    · dsimp only at hab
      have hmk : w1.1 = w2.1 := by
        rw [← InfinitePlace.mk_embedding w1.1, ← InfinitePlace.mk_embedding w2.1, hab]
      exact congrArg Sum.inl (Subtype.ext hmk)
    · cases b2
      · dsimp only at hab
        have hmk : w1.1 = w2.1 := by
          rw [← InfinitePlace.mk_embedding w1.1, ← InfinitePlace.mk_embedding w2.1, hab]
        exact absurd (hmk ▸ w1.2) (not_isReal_iff_isComplex.mpr w2.2)
      · dsimp only at hab
        have hmk : w1.1 = w2.1 := by
          rw [← InfinitePlace.mk_embedding w1.1, ← InfinitePlace.mk_embedding w2.1,
            ← InfinitePlace.mk_conjugate_eq w2.1.embedding, hab]
        exact absurd (hmk ▸ w1.2) (not_isReal_iff_isComplex.mpr w2.2)
    · cases b1
      · dsimp only at hab
        have hmk : w1.1 = w2.1 := by
          rw [← InfinitePlace.mk_embedding w1.1, ← InfinitePlace.mk_embedding w2.1, hab]
        exact absurd (hmk ▸ w2.2) (not_isReal_iff_isComplex.mpr w1.2)
      · dsimp only at hab
        have hmk : w1.1 = w2.1 := by
          rw [← InfinitePlace.mk_embedding w1.1, ← InfinitePlace.mk_embedding w2.1,
            ← InfinitePlace.mk_conjugate_eq w1.1.embedding, hab]
        exact absurd (hmk ▸ w2.2) (not_isReal_iff_isComplex.mpr w1.2)
    · have hmk : w1.1 = w2.1 := by
        cases b1 <;> cases b2 <;> dsimp only at hab
        · rw [← InfinitePlace.mk_embedding w1.1, ← InfinitePlace.mk_embedding w2.1, hab]
        · rw [← InfinitePlace.mk_embedding w1.1, ← InfinitePlace.mk_embedding w2.1,
            ← InfinitePlace.mk_conjugate_eq w2.1.embedding, hab]
        · rw [← InfinitePlace.mk_embedding w1.1, ← InfinitePlace.mk_embedding w2.1,
            ← InfinitePlace.mk_conjugate_eq w1.1.embedding, hab]
        · rw [← InfinitePlace.mk_embedding w1.1, ← InfinitePlace.mk_embedding w2.1,
            ← InfinitePlace.mk_conjugate_eq w1.1.embedding, ← InfinitePlace.mk_conjugate_eq w2.1.embedding, hab]
      have hw : w1 = w2 := Subtype.ext hmk
      subst hw
      cases b1 <;> cases b2 <;> dsimp only at hab
      · rfl
      · exfalso
        have hr : ComplexEmbedding.IsReal w1.1.embedding :=
          ComplexEmbedding.isReal_iff.mpr hab.symm
        exact (not_isReal_iff_isComplex.mpr w1.2) (isReal_iff.mpr hr)
      · exfalso
        have hr : ComplexEmbedding.IsReal w1.1.embedding :=
          ComplexEmbedding.isReal_iff.mpr hab
        exact (not_isReal_iff_isComplex.mpr w1.2) (isReal_iff.mpr hr)
      · rfl
  · intro φ
    let w : InfinitePlace K := InfinitePlace.mk φ
    by_cases hr : IsReal w
    · refine ⟨Sum.inl ⟨w, hr⟩, ?_⟩
      have hφr : ComplexEmbedding.IsReal φ := by
        have := isReal_iff.mp hr
        rcases InfinitePlace.embedding_mk_eq φ with h | h
        · rwa [← h]
        · rw [← ComplexEmbedding.isReal_conjugate_iff, ← h]; exact this
      exact InfinitePlace.embedding_mk_eq_of_isReal hφr
    · have hc : IsComplex w := not_isReal_iff_isComplex.mp hr
      rcases InfinitePlace.embedding_mk_eq φ with h | h
      · exact ⟨Sum.inr (⟨w, hc⟩, false), h⟩
      · refine ⟨Sum.inr (⟨w, hc⟩, true), ?_⟩
        dsimp only
        rw [h, ComplexEmbedding.involutive_conjugate]

private lemma trace_rat_eq_sum_places (K : Type*) [Field K] [NumberField K] (x : K) :
    ((Algebra.trace ℚ K x : ℚ) : ℝ) =
      (∑ w : {w : InfinitePlace K // IsReal w}, (w.1.embedding x).re) +
        ∑ w : {w : InfinitePlace K // IsComplex w}, 2 * (w.1.embedding x).re := by
  have htr : ((Algebra.trace ℚ K x : ℚ) : ℂ) = ∑ φ : K →+* ℂ, φ x := by
    have h1 := trace_eq_sum_embeddings (K := ℚ) (L := K) ℂ (x := x)
    have h2 : (algebraMap ℚ ℂ) (Algebra.trace ℚ K x) = ((Algebra.trace ℚ K x : ℚ) : ℂ) := rfl
    rw [← h2, h1]
    exact Fintype.sum_equiv (RingHom.equivRatAlgHom K ℂ).symm _ _ (fun _ => rfl)
  have hre := congrArg Complex.re htr
  simp only [Complex.ratCast_re, Complex.re_sum] at hre
  rw [hre]
  rw [← (placeIdxEquivEmb K).sum_comp]
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
  congr 1
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [Fintype.sum_bool]
  change (ComplexEmbedding.conjugate w.1.embedding x).re + (w.1.embedding x).re = 2 * (w.1.embedding x).re
  rw [ComplexEmbedding.conjugate_coe_eq, Complex.conj_re]
  ring

private lemma real_embedding_im_eq_zero {K : Type*} [Field K] {w : InfinitePlace K}
    (hw : IsReal w) (x : K) : (w.embedding x).im = 0 := by
  have h := ComplexEmbedding.isReal_iff.mp (isReal_iff.mp hw)
  have hconj : starRingEnd ℂ (w.embedding x) = w.embedding x :=
    RingHom.congr_fun h x
  exact Complex.conj_eq_iff_im.mp hconj

private lemma place_sq_eq_re_im {K : Type*} [Field K] (w : InfinitePlace K) (x : K) :
    (w x) ^ 2 = (w.embedding x).re ^ 2 + (w.embedding x).im ^ 2 := by
  rw [← InfinitePlace.norm_embedding_eq w x, Complex.sq_norm, Complex.normSq_apply]
  ring

/-- Real embedding matrix `E b` indexed by `Fin n × Fin n` via `eIdx : PlaceIdx K ≃ Fin n`. -/
private noncomputable def embRealMatrix {K : Type*} [Field K] [NumberField K] {n : ℕ}
    (eIdx : PlaceIdx K ≃ Fin n) (b : Basis (Fin n) ℚ K) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun r j =>
    match eIdx.symm r with
    | Sum.inl w => (w.1.embedding (b j)).re
    | Sum.inr (w, false) => Real.sqrt 2 * (w.1.embedding (b j)).re
    | Sum.inr (w, true) => Real.sqrt 2 * (w.1.embedding (b j)).im

private noncomputable def signDiag {K : Type*} [Field K] [NumberField K] {n : ℕ}
    (eIdx : PlaceIdx K ≃ Fin n) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.diagonal fun r =>
    match eIdx.symm r with
    | Sum.inl _ => 1
    | Sum.inr (_, false) => 1
    | Sum.inr (_, true) => -1

private noncomputable def weightDiag {K : Type*} [Field K] [NumberField K] {n : ℕ}
    (eIdx : PlaceIdx K ≃ Fin n) (t : InfinitePlace K → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.diagonal fun r =>
    match eIdx.symm r with
    | Sum.inl w => t w.1
    | Sum.inr (w, _) => t w.1

private lemma embRealMatrix_mul_sign_mul {K : Type*} [Field K] [NumberField K] {n : ℕ}
    (eIdx : PlaceIdx K ≃ Fin n) (b₁ b₂ : Basis (Fin n) ℚ K) :
    (embRealMatrix eIdx b₁)ᵀ * signDiag eIdx * embRealMatrix eIdx b₂ =
      Matrix.of fun i j => ((Algebra.trace ℚ K (b₁ i * b₂ j) : ℚ) : ℝ) := by
  ext i j
  rw [Matrix.mul_apply]
  simp only [signDiag, Matrix.mul_diagonal, Matrix.transpose_apply, Matrix.of_apply]
  rw [← eIdx.sum_comp, Fintype.sum_sum_type, Fintype.sum_prod_type]
  rw [trace_rat_eq_sum_places K (b₁ i * b₂ j)]
  congr 1
  · refine Finset.sum_congr rfl fun w _ => ?_
    simp only [embRealMatrix, Matrix.of_apply, Equiv.symm_apply_apply, mul_one, map_mul,
      Complex.mul_re, real_embedding_im_eq_zero w.2, mul_zero, sub_zero]
  · refine Finset.sum_congr rfl fun w _ => ?_
    simp only [Fintype.sum_bool, embRealMatrix, Matrix.of_apply, Equiv.symm_apply_apply,
      map_mul, Complex.mul_re]
    have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    ring_nf
    rw [hsq]
    ring

private lemma embRealMatrix_quad {K : Type*} [Field K] [NumberField K] {n : ℕ}
    (eIdx : PlaceIdx K ≃ Fin n) (b : Basis (Fin n) ℚ K) (t : InfinitePlace K → ℝ)
    (u : Fin n → ℤ) :
    let x : K := ∑ i, (u i : ℚ) • b i
    let M : Matrix (Fin n) (Fin n) ℝ :=
      (embRealMatrix eIdx b)ᵀ * weightDiag eIdx t * embRealMatrix eIdx b
    (fun i => (u i : ℝ)) ⬝ᵥ M.mulVec (fun i => (u i : ℝ)) =
      ∑ w : InfinitePlace K, (InfinitePlace.mult w : ℝ) * t w * (w x) ^ 2 := by
  classical
  intro x M
  have hlin : ∀ r : Fin n,
      (embRealMatrix eIdx b).mulVec (fun i => (u i : ℝ)) r =
        match eIdx.symm r with
        | Sum.inl w => (w.1.embedding x).re
        | Sum.inr (w, false) => Real.sqrt 2 * (w.1.embedding x).re
        | Sum.inr (w, true) => Real.sqrt 2 * (w.1.embedding x).im := by
    intro r
    have hmap : ∀ (φ : K →+* ℂ), φ x = ∑ i : Fin n, (u i : ℂ) * φ (b i) := by
      intro φ
      simp only [x, map_sum, Algebra.smul_def, map_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hq : φ (algebraMap ℚ K (u i : ℚ)) = (u i : ℂ) := by
        have h1 : (algebraMap ℚ K) (u i : ℚ) = (u i : K) := by simp
        rw [h1, map_intCast]
      rw [hq]
    have hre : ∀ (φ : K →+* ℂ), (φ x).re = ∑ i : Fin n, (u i : ℝ) * (φ (b i)).re := by
      intro φ; rw [hmap φ, Complex.re_sum]
      refine Finset.sum_congr rfl fun i _ => by simp
    have him : ∀ (φ : K →+* ℂ), (φ x).im = ∑ i : Fin n, (u i : ℝ) * (φ (b i)).im := by
      intro φ; rw [hmap φ, Complex.im_sum]
      refine Finset.sum_congr rfl fun i _ => by simp
    dsimp only [Matrix.mulVec, dotProduct, embRealMatrix, Matrix.of_apply]
    cases h : eIdx.symm r with
    | inl w =>
      dsimp only
      rw [hre w.1.embedding]
      refine Finset.sum_congr rfl fun i _ => by ring
    | inr p =>
      rcases p with ⟨w, b0⟩
      cases b0 <;> dsimp only
      · rw [hre w.1.embedding, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => by ring
      · rw [him w.1.embedding, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => by ring
  have hquad : (fun i => (u i : ℝ)) ⬝ᵥ M.mulVec (fun i => (u i : ℝ)) =
      ∑ r : Fin n,
        (match eIdx.symm r with | Sum.inl w => t w.1 | Sum.inr (w, _) => t w.1) *
          ((embRealMatrix eIdx b).mulVec (fun i => (u i : ℝ)) r) ^ 2 := by
    let v : Fin n → ℝ := (embRealMatrix eIdx b).mulVec (fun i => (u i : ℝ))
    have hv : M.mulVec (fun i => (u i : ℝ)) =
        (embRealMatrix eIdx b)ᵀ.mulVec ((weightDiag eIdx t).mulVec v) := by
      simp only [M, v, Matrix.mul_assoc, Matrix.mulVec_mulVec]
    rw [hv, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
    change v ⬝ᵥ (weightDiag eIdx t).mulVec v = _
    simp only [dotProduct, weightDiag, Matrix.mulVec_diagonal]
    refine Finset.sum_congr rfl fun r _ => by ring
  rw [hquad]
  simp_rw [hlin]
  rw [← eIdx.sum_comp, Fintype.sum_sum_type, Fintype.sum_prod_type]
  have hsplit : ∑ w : InfinitePlace K, (InfinitePlace.mult w : ℝ) * t w * (w x) ^ 2 =
      (∑ w : {w : InfinitePlace K // IsReal w}, (InfinitePlace.mult w.1 : ℝ) * t w.1 * (w.1 x) ^ 2) +
        ∑ w : {w : InfinitePlace K // IsComplex w}, (InfinitePlace.mult w.1 : ℝ) * t w.1 * (w.1 x) ^ 2 := by
    have h1 := Fintype.sum_subtype_add_sum_subtype (p := fun w : InfinitePlace K => IsReal w)
      (f := fun w : InfinitePlace K => (InfinitePlace.mult w : ℝ) * t w * (w x) ^ 2)
    rw [← h1]
    congr 1
    refine Fintype.sum_equiv (Equiv.subtypeEquivRight fun w => not_isReal_iff_isComplex) _ _ (fun _ => rfl)
  rw [hsplit]
  congr 1
  · refine Finset.sum_congr rfl fun w _ => ?_
    simp only [Equiv.symm_apply_apply, InfinitePlace.mult_isReal w, Nat.cast_one, one_mul,
      place_sq_eq_re_im w.1 x, real_embedding_im_eq_zero w.2, sq, mul_zero, add_zero]
  · refine Finset.sum_congr rfl fun w _ => ?_
    simp only [Fintype.sum_bool, Equiv.symm_apply_apply, InfinitePlace.mult_isComplex w,
      Nat.cast_ofNat, place_sq_eq_re_im w.1 x]
    have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    rw [mul_pow, mul_pow, hsq]
    ring

private lemma hecke_emb_det_sq (K : Type*) [Field K] [NumberField K]
    (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) {n : ℕ}
    (eIdx : PlaceIdx K ≃ Fin n)
    (eI : Module.Free.ChooseBasisIndex ℤ I.1 ≃ Fin n) :
    (embRealMatrix eIdx ((NumberField.basisOfFractionalIdeal K I).reindex eI)).det ^ 2 =
      (FractionalIdeal.absNorm I.1 : ℝ) ^ 2 * ((discr K).natAbs : ℝ) := by
  let b : Basis (Fin n) ℚ K := (NumberField.basisOfFractionalIdeal K I).reindex eI
  let E : Matrix (Fin n) (Fin n) ℝ := embRealMatrix eIdx b
  let J : Matrix (Fin n) (Fin n) ℝ := signDiag eIdx
  have hJJ : J * J = 1 := by
    ext r s
    simp only [J, signDiag, Matrix.diagonal_mul_diagonal, Matrix.one_apply, Matrix.diagonal_apply]
    split_ifs with h
    · cases eIdx.symm r with
      | inl _ => norm_num
      | inr p => rcases p with ⟨_, b0⟩; cases b0 <;> norm_num
    · rfl
  have htr_mat : (Eᵀ * J * E).det = ((Algebra.discr ℚ b : ℚ) : ℝ) := by
    rw [embRealMatrix_mul_sign_mul]
    have h1 : Matrix.of (fun i j => ((Algebra.trace ℚ K (b i * b j) : ℚ) : ℝ)) =
        (algebraMap ℚ ℝ).mapMatrix (Algebra.traceMatrix ℚ b) := by
      ext i j; simp [Algebra.traceMatrix_apply, Algebra.traceForm_apply]
    rw [h1, ← RingHom.map_det, Algebra.discr_def]
    rfl
  have hJ_det_abs : |J.det| = 1 := by
    have h1 := congrArg Matrix.det hJJ
    rw [Matrix.det_mul, Matrix.det_one] at h1
    have h2 : |J.det| * |J.det| = 1 := by rw [← abs_mul, h1, abs_one]
    nlinarith [abs_nonneg J.det]
  have hdet_abs : E.det ^ 2 = |((Algebra.discr ℚ b : ℚ) : ℝ)| := by
    have h1 : (Eᵀ * J * E).det = E.det ^ 2 * J.det := by
      rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]; ring
    rw [← htr_mat, h1, abs_mul, hJ_det_abs, mul_one, abs_of_nonneg (sq_nonneg _)]
  rw [hdet_abs]
  have hcard_I : Fintype.card (Module.Free.ChooseBasisIndex ℤ I.1) = n := by
    rw [Fintype.card_congr eI, Fintype.card_fin]
  have hcard_O : Fintype.card (Module.Free.ChooseBasisIndex ℤ (𝓞 K)) = n := by
    rw [← Module.finrank_eq_card_chooseBasisIndex, ← NumberField.fractionalIdeal_rank K I,
      Module.finrank_eq_card_chooseBasisIndex, hcard_I]
  let eO : Module.Free.ChooseBasisIndex ℤ (𝓞 K) ≃ Module.Free.ChooseBasisIndex ℤ I.1 :=
    Fintype.equivOfCardEq (by rw [hcard_O, hcard_I])
  let b' := (NumberField.basisOfFractionalIdeal K I).reindex eO.symm
  have hdiscr_change : Algebra.discr ℚ b =
      ((NumberField.integralBasis K).det b') ^ 2 * Algebra.discr ℚ (NumberField.integralBasis K) := by
    have hre : b = b'.reindex (eO.trans eI) := by ext i; simp [b, b']
    let P := (NumberField.integralBasis K).toMatrix b'
    have htr_eq : Algebra.traceMatrix ℚ b' = Pᵀ * Algebra.traceMatrix ℚ (NumberField.integralBasis K) * P := by
      ext i j
      have hi := ((NumberField.integralBasis K).sum_repr (b' i)).symm
      have hj := ((NumberField.integralBasis K).sum_repr (b' j)).symm
      simp only [Algebra.traceMatrix_apply, Algebra.traceForm_apply, Matrix.mul_apply,
        Matrix.transpose_apply, P, Basis.toMatrix_apply]
      conv_lhs => rw [hi, hj]
      simp only [Finset.sum_mul, Finset.mul_sum, map_sum, Algebra.smul_mul_assoc,
        Algebra.mul_smul_comm, map_smul, smul_eq_mul]
      refine Finset.sum_congr rfl fun k _ => ?_
      refine Finset.sum_congr rfl fun l _ => by ring
    rw [hre, Basis.coe_reindex, Algebra.discr_reindex, Algebra.discr_def, Algebra.discr_def, htr_eq,
      Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
    simp only [P, Basis.det_apply]
    ring
  have hdet_norm := NumberField.det_basisOfFractionalIdeal_eq_absNorm K I eO
  have hdiscr_K : (Algebra.discr ℚ (NumberField.integralBasis K) : ℚ) = (discr K : ℚ) := by
    rw [NumberField.discr, ← NumberField.coe_discr]
  rw [hdiscr_change, hdiscr_K]
  push_cast
  rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
  have habs_sq : (((NumberField.integralBasis K).det b' : ℝ)) ^ 2 =
      (FractionalIdeal.absNorm I.1 : ℝ) ^ 2 := by
    have h1 : |((NumberField.integralBasis K).det b' : ℝ)| = (FractionalIdeal.absNorm I.1 : ℝ) := by
      exact_mod_cast hdet_norm
    rw [← sq_abs, h1]
  rw [habs_sq]
  congr 1
  rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]

private noncomputable def hecke_ideal_equiv (K : Type*) [Field K] [NumberField K]
    (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) {n : ℕ}
    (eI : Module.Free.ChooseBasisIndex ℤ I.1 ≃ Fin n) :
    (Fin n → ℤ) ≃ {x : K // x ∈ I.1} :=
  let b : Basis (Fin n) ℚ K := (NumberField.basisOfFractionalIdeal K I).reindex eI
  { toFun := fun u => ⟨∑ i, (u i : ℚ) • b i, by
      have hmem : ∑ i, (u i : ℚ) • b i ∈ (I.1 : Set K) := by
        rw [← NumberField.mem_span_basisOfFractionalIdeal (I := I)]
        refine Submodule.sum_mem _ fun i _ => ?_
        have hbi : b i ∈ Set.range (NumberField.basisOfFractionalIdeal K I) := ⟨eI.symm i, by simp [b]⟩
        have hz : (u i : ℚ) • b i = (u i) • b i := by simp [Algebra.smul_def]
        rw [hz]
        exact Submodule.smul_mem _ _ (Submodule.subset_span hbi)
      exact hmem⟩
    invFun := fun x => fun i =>
      (NumberField.fractionalIdealBasis K I.1).repr x (eI.symm i)
    left_inv := fun u => by
      ext i
      dsimp only
      have hx : (⟨∑ j, (u j : ℚ) • b j, by
          have hmem : ∑ j, (u j : ℚ) • b j ∈ (I.1 : Set K) := by
            rw [← NumberField.mem_span_basisOfFractionalIdeal (I := I)]
            refine Submodule.sum_mem _ fun j _ => ?_
            have hbj : b j ∈ Set.range (NumberField.basisOfFractionalIdeal K I) := ⟨eI.symm j, by simp [b]⟩
            have hz : (u j : ℚ) • b j = (u j) • b j := by simp [Algebra.smul_def]
            rw [hz]
            exact Submodule.smul_mem _ _ (Submodule.subset_span hbj)
          exact hmem⟩ : I.1) =
          ∑ j : Fin n, (u j) • NumberField.fractionalIdealBasis K I.1 (eI.symm j) := by
        apply Subtype.ext
        simp only [AddSubmonoidClass.coe_finsetSum, Algebra.smul_def, b, Basis.reindex_apply,
          NumberField.basisOfFractionalIdeal_apply]
        refine Finset.sum_congr rfl fun j _ => ?_
        have hcoe : (((u j) • NumberField.fractionalIdealBasis K I.1 (eI.symm j) : I.1) : K) =
            (u j : ℤ) • ((NumberField.fractionalIdealBasis K I.1 (eI.symm j) : I.1) : K) := rfl
        rw [hcoe, zsmul_eq_mul]
        simp
      rw [hx, map_sum]
      simp only [map_zsmul, Basis.repr_self, Finsupp.smul_apply, Finsupp.single_apply,
        smul_eq_mul, Finset.sum_apply']
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hji; simp [eI.symm.injective.ne hji]
      · intro h; exact absurd (Finset.mem_univ i) h
    right_inv := fun x => by
      apply Subtype.ext
      have hx := (NumberField.fractionalIdealBasis K I.1).sum_repr x
      have hval := congrArg Subtype.val hx
      simp only [AddSubmonoidClass.coe_finsetSum] at hval
      rw [← hval]
      refine Fintype.sum_equiv eI.symm _ _ fun i => ?_
      simp only [b, Basis.reindex_apply, NumberField.basisOfFractionalIdeal_apply,
        Algebra.smul_def, map_intCast]
      have hcoe : ((((NumberField.fractionalIdealBasis K I.1).repr x (eI.symm i)) •
          NumberField.fractionalIdealBasis K I.1 (eI.symm i) : I.1) : K) =
          (((NumberField.fractionalIdealBasis K I.1).repr x (eI.symm i) : ℤ)) •
          ((NumberField.fractionalIdealBasis K I.1 (eI.symm i) : I.1) : K) := rfl
      rw [hcoe, zsmul_eq_mul] }

private noncomputable def hecke_dual_equiv (K : Type*) [Field K] [NumberField K]
    (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) {n : ℕ}
    (eI : Module.Free.ChooseBasisIndex ℤ I.1 ≃ Fin n) :
    (Fin n → ℤ) ≃ {y : K // y ∈ FractionalIdeal.dual ℤ ℚ I.1} :=
  let b : Basis (Fin n) ℚ K := (NumberField.basisOfFractionalIdeal K I).reindex eI
  let bDual : Basis (Fin n) ℚ K := b.traceDual
  let eLat := hecke_ideal_equiv K I eI
  have hb_mem : ∀ j : Fin n, b j ∈ I.1 := by
    intro j
    have h1 := (eLat (Pi.single j 1)).2
    have h2 : (eLat (Pi.single j 1) : K) = b j := by
      simp [eLat, hecke_ideal_equiv, Pi.single_apply, b]
    exact h2 ▸ h1
  have hmem_dual : ∀ v : Fin n → ℤ,
      ∑ j, (v j : ℚ) • bDual j ∈ FractionalIdeal.dual ℤ ℚ I.1 := by
    intro v
    rw [FractionalIdeal.mem_dual I.ne_zero]
    intro a ha
    obtain ⟨u, hu⟩ := eLat.surjective ⟨a, ha⟩
    have ha_eq : a = ∑ i, (u i : ℚ) • b i := congrArg Subtype.val hu.symm
    rw [ha_eq]
    have htr : Algebra.traceForm ℚ K (∑ j, (v j : ℚ) • bDual j) (∑ i, (u i : ℚ) • b i) =
        ∑ i : Fin n, ((v i * u i : ℤ) : ℚ) := by
      rw [Algebra.traceForm_apply]
      simp only [Finset.sum_mul, Finset.mul_sum, map_sum,
        Algebra.smul_mul_assoc, Algebra.mul_smul_comm, map_smul, smul_eq_mul]
      rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_eq_single i]
      · have h1 : Algebra.trace ℚ K (bDual i * b i) = 1 := by
          have h2 := b.traceDual_repr_apply (bDual i) i
          rw [Basis.repr_self] at h2
          simpa using h2.symm
        rw [h1]; push_cast; ring
      · intro j _ hji
        have h1 : Algebra.trace ℚ K (bDual i * b j) = 0 := by
          have h2 := b.traceDual_repr_apply (bDual i) j
          rw [Basis.repr_self] at h2
          simpa [Finsupp.single_apply, hji.symm] using h2.symm
        rw [h1]; ring
      · intro h; exact absurd (Finset.mem_univ i) h
    rw [htr]
    exact ⟨∑ i : Fin n, v i * u i, by simp⟩
  { toFun := fun v => ⟨∑ j, (v j : ℚ) • bDual j, hmem_dual v⟩
    invFun := fun y => fun j =>
      ((FractionalIdeal.mem_dual I.ne_zero).mp y.2 (b j) (hb_mem j)).choose
    left_inv := fun v => by
      ext j
      dsimp only
      have hspec := ((FractionalIdeal.mem_dual I.ne_zero).mp (hmem_dual v) (b j) (hb_mem j)).choose_spec
      have htr : Algebra.traceForm ℚ K (∑ k, (v k : ℚ) • bDual k) (b j) = (v j : ℚ) := by
        rw [Algebra.traceForm_apply]
        simp only [Finset.sum_mul, map_sum, Algebra.smul_mul_assoc, map_smul, smul_eq_mul]
        rw [Finset.sum_eq_single j]
        · have h1 : Algebra.trace ℚ K (bDual j * b j) = 1 := by
            have h2 := b.traceDual_repr_apply (bDual j) j
            rw [Basis.repr_self] at h2
            simpa using h2.symm
          rw [h1, mul_one]
        · intro k _ hkj
          have h1 : Algebra.trace ℚ K (bDual k * b j) = 0 := by
            have h2 := b.traceDual_repr_apply (bDual k) j
            rw [Basis.repr_self] at h2
            simpa [Finsupp.single_apply, hkj] using h2.symm
          rw [h1, mul_zero]
        · intro h; exact absurd (Finset.mem_univ j) h
      have hq : ((((FractionalIdeal.mem_dual I.ne_zero).mp (hmem_dual v) (b j) (hb_mem j)).choose : ℤ) : ℚ) = (v j : ℚ) :=
        hspec.trans htr
      exact_mod_cast hq
    right_inv := fun y => by
      apply Subtype.ext
      dsimp only
      conv_rhs => rw [← bDual.sum_repr y.1]
      refine Finset.sum_congr rfl fun j _ => ?_
      congr 1
      have hspec := ((FractionalIdeal.mem_dual I.ne_zero).mp y.2 (b j) (hb_mem j)).choose_spec
      have hrepr : bDual.repr y.1 j = Algebra.trace ℚ K (y.1 * b j) := b.traceDual_repr_apply y.1 j
      rw [hrepr]
      exact hspec }

private lemma weightDiag_det (K : Type*) [Field K] [NumberField K]
    (t : InfinitePlace K → ℝ) {n : ℕ} (eIdx : PlaceIdx K ≃ Fin n) :
    (weightDiag eIdx t).det = ∏ w : InfinitePlace K, (t w) ^ (InfinitePlace.mult w) := by
  dsimp only [weightDiag]
  rw [Matrix.det_diagonal, ← eIdx.prod_comp, Fintype.prod_sum_type, Fintype.prod_prod_type]
  have hsplit : ∏ w : InfinitePlace K, (t w) ^ (InfinitePlace.mult w) =
      (∏ w : {w : InfinitePlace K // IsReal w}, (t w.1) ^ (InfinitePlace.mult w.1)) *
        ∏ w : {w : InfinitePlace K // IsComplex w}, (t w.1) ^ (InfinitePlace.mult w.1) := by
    have h1 := Fintype.prod_subtype_mul_prod_subtype (p := fun w : InfinitePlace K => IsReal w)
      (f := fun w : InfinitePlace K => (t w) ^ (InfinitePlace.mult w))
    rw [← h1]
    congr 1
    refine Fintype.prod_equiv (Equiv.subtypeEquivRight fun w => not_isReal_iff_isComplex) _ _ (fun _ => rfl)
  rw [hsplit]
  congr 1
  · refine Finset.prod_congr rfl fun w _ => ?_
    simp [Equiv.symm_apply_apply, InfinitePlace.mult_isReal w]
  · refine Finset.prod_congr rfl fun w _ => ?_
    simp [Equiv.symm_apply_apply, InfinitePlace.mult_isComplex w, sq]

private lemma hecke_gram_props (K : Type*) [Field K] [NumberField K]
    (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) (t : InfinitePlace K → ℝ) (ht : ∀ w, 0 < t w)
    {n : ℕ} (eIdx : PlaceIdx K ≃ Fin n)
    (eI : Module.Free.ChooseBasisIndex ℤ I.1 ≃ Fin n) :
    let b : Basis (Fin n) ℚ K := (NumberField.basisOfFractionalIdeal K I).reindex eI
    let E : Matrix (Fin n) (Fin n) ℝ := embRealMatrix eIdx b
    let Ed : Matrix (Fin n) (Fin n) ℝ := embRealMatrix eIdx b.traceDual
    let M : Matrix (Fin n) (Fin n) ℝ := Eᵀ * weightDiag eIdx t * E
    let Md : Matrix (Fin n) (Fin n) ℝ := Edᵀ * weightDiag eIdx (fun w => (t w)⁻¹) * Ed
    M⁻¹ = Md ∧ M.IsSymm ∧ (∀ x : Fin n → ℝ, x ≠ 0 → 0 < x ⬝ᵥ M.mulVec x) ∧
      M.det = ((FractionalIdeal.absNorm I.1 : ℝ) * Real.sqrt ((discr K).natAbs : ℝ) *
        ∏ w : InfinitePlace K, (t w) ^ ((InfinitePlace.mult w : ℝ) / 2)) ^ 2 := by
  intro b E Ed M Md
  let J : Matrix (Fin n) (Fin n) ℝ := signDiag eIdx
  let Dt : Matrix (Fin n) (Fin n) ℝ := weightDiag eIdx t
  let Dti : Matrix (Fin n) (Fin n) ℝ := weightDiag eIdx (fun w => (t w)⁻¹)
  have hEJEd : Eᵀ * J * Ed = 1 := by
    rw [embRealMatrix_mul_sign_mul]
    ext i j
    simp only [Matrix.of_apply, Matrix.one_apply]
    have htr : Algebra.trace ℚ K (b i * b.traceDual j) = if i = j then 1 else 0 := by
      have h1 := b.traceDual_repr_apply (b.traceDual j) i
      rw [Basis.repr_self] at h1
      rw [mul_comm]
      have h2 : (Finsupp.single j (1 : ℚ)) i = if i = j then 1 else 0 := by
        simp [Finsupp.single_apply, eq_comm]
      exact h1.symm.trans h2
    rw [htr]
    split_ifs <;> simp
  have hJJ : J * J = 1 := by
    ext r s
    simp only [J, signDiag, Matrix.diagonal_mul_diagonal, Matrix.one_apply, Matrix.diagonal_apply]
    split_ifs with h
    · cases eIdx.symm r with
      | inl _ => norm_num
      | inr p => rcases p with ⟨_, b0⟩; cases b0 <;> norm_num
    · rfl
  have hDt_Dti : Dt * Dti = 1 := by
    ext r s
    simp only [Dt, Dti, weightDiag, Matrix.diagonal_mul_diagonal, Matrix.one_apply, Matrix.diagonal_apply]
    split_ifs with h
    · cases eIdx.symm r with
      | inl w => exact mul_inv_cancel₀ (ht w.1).ne'
      | inr p => exact mul_inv_cancel₀ (ht p.1.1).ne'
    · rfl
  have hDtJ : Dt * J = J * Dt := by
    ext r s
    simp only [Dt, J, weightDiag, signDiag, Matrix.diagonal_mul_diagonal]
    congr 1; ext k; ring
  have hJ_sym : Jᵀ = J := Matrix.diagonal_transpose _
  have hDt_sym : Dtᵀ = Dt := Matrix.diagonal_transpose _
  have hE_det_ne : E.det ≠ 0 := by
    intro h0
    have h1 := congrArg Matrix.det hEJEd
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, h0, zero_mul, zero_mul, Matrix.det_one] at h1
    exact zero_ne_one h1
  have hEd_E : E * Edᵀ = J := by
    have h1 : (Edᵀ * J) * E = 1 := by
      have ht1 := congrArg Matrix.transpose hEJEd
      simp only [Matrix.transpose_mul, Matrix.transpose_transpose, hJ_sym, Matrix.transpose_one,
        Matrix.mul_assoc] at ht1
      simpa [Matrix.mul_assoc] using ht1
    have hEinv : E⁻¹ = Edᵀ * J := Matrix.inv_eq_left_inv h1
    have h2 : E * (Edᵀ * J) = 1 := by
      rw [← hEinv]; exact Matrix.mul_nonsing_inv E (isUnit_iff_ne_zero.mpr hE_det_ne)
    calc E * Edᵀ = E * Edᵀ * (J * J) := by rw [hJJ, Matrix.mul_one]
      _ = E * (Edᵀ * J) * J := by simp only [Matrix.mul_assoc]
      _ = J := by rw [h2, Matrix.one_mul]
  have hM_Md : M * Md = 1 := by
    calc M * Md = Eᵀ * Dt * (E * Edᵀ) * Dti * Ed := by simp only [M, Md, Dt, Dti, Matrix.mul_assoc]
      _ = Eᵀ * Dt * J * Dti * Ed := by rw [hEd_E]
      _ = Eᵀ * (J * (Dt * Dti)) * Ed := by
            rw [Matrix.mul_assoc Eᵀ Dt J, hDtJ]
            simp only [Matrix.mul_assoc]
      _ = Eᵀ * J * Ed := by rw [hDt_Dti, Matrix.mul_one]
      _ = 1 := hEJEd
  have hMinv : M⁻¹ = Md := Matrix.inv_eq_right_inv hM_Md
  have hMs : M.IsSymm := by
    rw [Matrix.IsSymm]
    simp only [M, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
    change Eᵀ * (Dtᵀ * E) = Eᵀ * (Dt * E)
    rw [hDt_sym]
  have hMp : ∀ x : Fin n → ℝ, x ≠ 0 → 0 < x ⬝ᵥ M.mulVec x := by
    intro x hx
    let v : Fin n → ℝ := E.mulVec x
    have hv_ne : v ≠ 0 := by
      intro h0
      have h2 := congrArg E⁻¹.mulVec h0
      rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul E (isUnit_iff_ne_zero.mpr hE_det_ne),
        Matrix.one_mulVec, Matrix.mulVec_zero] at h2
      exact hx h2
    have hq : x ⬝ᵥ M.mulVec x = ∑ r : Fin n,
        (match eIdx.symm r with | Sum.inl w => t w.1 | Sum.inr (w, _) => t w.1) * (v r) ^ 2 := by
      have hv : M.mulVec x = Eᵀ.mulVec (Dt.mulVec v) := by
        simp only [M, Dt, v, Matrix.mul_assoc, Matrix.mulVec_mulVec]
      rw [hv, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
      change v ⬝ᵥ Dt.mulVec v = _
      simp only [dotProduct, Dt, weightDiag, Matrix.mulVec_diagonal]
      refine Finset.sum_congr rfl fun r _ => by ring
    rw [hq]
    obtain ⟨r0, hr0⟩ : ∃ r0 : Fin n, v r0 ≠ 0 := Function.ne_iff.mp hv_ne
    refine Finset.sum_pos' (fun r _ => ?_) ⟨r0, Finset.mem_univ _, ?_⟩
    · cases eIdx.symm r with
      | inl w => exact mul_nonneg (ht w.1).le (sq_nonneg _)
      | inr p => exact mul_nonneg (ht p.1.1).le (sq_nonneg _)
    · cases eIdx.symm r0 with
      | inl w => exact mul_pos (ht w.1) (sq_pos_of_ne_zero hr0)
      | inr p => exact mul_pos (ht p.1.1) (sq_pos_of_ne_zero hr0)
  have hE_det_sq : E.det ^ 2 = (FractionalIdeal.absNorm I.1 : ℝ) ^ 2 * ((discr K).natAbs : ℝ) :=
    hecke_emb_det_sq K I eIdx eI
  have hDt_det : Dt.det = ∏ w : InfinitePlace K, (t w) ^ (InfinitePlace.mult w) :=
    weightDiag_det K t eIdx
  have hM_det : M.det =
      ((FractionalIdeal.absNorm I.1 : ℝ) * Real.sqrt ((discr K).natAbs : ℝ) *
        ∏ w : InfinitePlace K, (t w) ^ ((InfinitePlace.mult w : ℝ) / 2)) ^ 2 := by
    have h1 : M.det = E.det ^ 2 * Dt.det := by
      simp only [M, Dt, Matrix.det_mul, Matrix.det_transpose]; ring
    rw [h1, hE_det_sq, hDt_det, mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _),
      ← Finset.prod_pow]
    congr 1
    refine Finset.prod_congr rfl fun w _ => ?_
    rw [← Real.rpow_natCast, ← Real.rpow_natCast (t w ^ ((InfinitePlace.mult w : ℝ) / 2)) 2,
      ← Real.rpow_mul (ht w).le]
    congr 1
    push_cast
    ring
  exact ⟨hMinv, hMs, hMp, hM_det⟩

/-- Hecke's Theta Functional Equation for an arbitrary nonzero fractional ideal `𝔞` of `K`. -/
private theorem hecke_theta_eq (K : Type*) [Field K] [NumberField K]
    (𝔞 : (FractionalIdeal (𝓞 K)⁰ K)ˣ) (t : InfinitePlace K → ℝ) (ht : ∀ w, 0 < t w) :
    (∑' x : {x : K // x ∈ 𝔞.1},
      Real.exp (-Real.pi * ∑ w : InfinitePlace K, (InfinitePlace.mult w : ℝ) * t w * (w x.1) ^ 2)) =
    ((FractionalIdeal.absNorm 𝔞.1 : ℝ) * Real.sqrt ((discr K).natAbs : ℝ) *
        ∏ w : InfinitePlace K, (t w) ^ ((InfinitePlace.mult w : ℝ) / 2))⁻¹ *
      ∑' y : {y : K // y ∈ FractionalIdeal.dual ℤ ℚ 𝔞.1},
        Real.exp (-Real.pi * ∑ w : InfinitePlace K, (InfinitePlace.mult w : ℝ) * (t w)⁻¹ * (w y.1) ^ 2) := by
  let n : ℕ := Module.finrank ℚ K
  have hcard_idx : Fintype.card (PlaceIdx K) = n := by
    rw [Fintype.card_congr (placeIdxEquivEmb K), NumberField.Embeddings.card]
  let eIdx : PlaceIdx K ≃ Fin n := Fintype.equivOfCardEq (by rw [hcard_idx, Fintype.card_fin])
  have hcard_I : Fintype.card (Module.Free.ChooseBasisIndex ℤ 𝔞.1) = n := by
    rw [← Module.finrank_eq_card_chooseBasisIndex, NumberField.fractionalIdeal_rank K 𝔞,
      NumberField.RingOfIntegers.rank]
  let eI : Module.Free.ChooseBasisIndex ℤ 𝔞.1 ≃ Fin n :=
    Fintype.equivOfCardEq (by rw [hcard_I, Fintype.card_fin])
  let b : Basis (Fin n) ℚ K := (NumberField.basisOfFractionalIdeal K 𝔞).reindex eI
  let bDual : Basis (Fin n) ℚ K := b.traceDual
  let M : Matrix (Fin n) (Fin n) ℝ := (embRealMatrix eIdx b)ᵀ * weightDiag eIdx t * embRealMatrix eIdx b
  obtain ⟨hMinv, hMs, hMp, hM_det⟩ := hecke_gram_props K 𝔞 t ht eIdx eI
  let eLat := hecke_ideal_equiv K 𝔞 eI
  let eDual := hecke_dual_equiv K 𝔞 eI
  -- 6. Apply `gaussian_poisson_nd` at `θ = 0, η = 0` and take real parts!
  have hpois := gaussian_poisson_nd n M hMs hMp 0 0
  have hpois_re := congrArg Complex.re hpois
  have hlhs_eq : (∑' u : Fin n → ℤ,
      cexp (-(Real.pi : ℂ) * (((fun i => (u i : ℝ) + (0 : Fin n → ℝ) i) ⬝ᵥ
        M.mulVec (fun i => (u i : ℝ) + (0 : Fin n → ℝ) i) : ℝ) : ℂ) +
        2 * (Real.pi : ℂ) * I * (((0 ⬝ᵥ fun i => (u i : ℝ) + (0 : Fin n → ℝ) i : ℝ) : ℂ)))).re =
      ∑' x : {x : K // x ∈ 𝔞.1}, Real.exp (-Real.pi * ∑ w : InfinitePlace K,
        (InfinitePlace.mult w : ℝ) * t w * (w x.1) ^ 2) := by
    rw [← eLat.tsum_eq]
    have hterm : ∀ u : Fin n → ℤ,
        cexp (-(Real.pi : ℂ) * (((fun i => (u i : ℝ) + (0 : Fin n → ℝ) i) ⬝ᵥ
          M.mulVec (fun i => (u i : ℝ) + (0 : Fin n → ℝ) i) : ℝ) : ℂ) +
          2 * (Real.pi : ℂ) * I * (((0 ⬝ᵥ fun i => (u i : ℝ) + (0 : Fin n → ℝ) i : ℝ) : ℂ))) =
        ((Real.exp (-Real.pi * ∑ w : InfinitePlace K,
          (InfinitePlace.mult w : ℝ) * t w * (w (eLat u).1) ^ 2) : ℝ) : ℂ) := by
      intro u
      simp only [Pi.zero_apply, add_zero, zero_dotProduct, ofReal_zero, mul_zero]
      rw [embRealMatrix_quad eIdx b t u, Complex.ofReal_exp]
      have hu_eq : (eLat u).1 = ∑ i : Fin n, (u i : ℚ) • b i := rfl
      rw [hu_eq]
      congr 1; push_cast; ring
    simp_rw [hterm]
    rw [← Complex.ofReal_tsum, Complex.ofReal_re]
  have hrhs_eq : (((M.det ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
      ∑' v : Fin n → ℤ,
        cexp (-(Real.pi : ℂ) * (((fun i => (v i : ℝ) - (0 : Fin n → ℝ) i) ⬝ᵥ
          M⁻¹.mulVec (fun i => (v i : ℝ) - (0 : Fin n → ℝ) i) : ℝ) : ℂ) +
          2 * (Real.pi : ℂ) * I * (((fun i => (v i : ℝ)) ⬝ᵥ 0 : ℝ) : ℂ))).re =
      ((FractionalIdeal.absNorm 𝔞.1 : ℝ) * Real.sqrt ((discr K).natAbs : ℝ) *
        ∏ w : InfinitePlace K, (t w) ^ ((InfinitePlace.mult w : ℝ) / 2))⁻¹ *
      ∑' y : {y : K // y ∈ FractionalIdeal.dual ℤ ℚ 𝔞.1}, Real.exp (-Real.pi * ∑ w : InfinitePlace K,
        (InfinitePlace.mult w : ℝ) * (t w)⁻¹ * (w y.1) ^ 2) := by
    rw [← eDual.tsum_eq]
    have hterm : ∀ v : Fin n → ℤ,
        cexp (-(Real.pi : ℂ) * (((fun i => (v i : ℝ) - (0 : Fin n → ℝ) i) ⬝ᵥ
          M⁻¹.mulVec (fun i => (v i : ℝ) - (0 : Fin n → ℝ) i) : ℝ) : ℂ) +
          2 * (Real.pi : ℂ) * I * (((fun i => (v i : ℝ)) ⬝ᵥ 0 : ℝ) : ℂ)) =
        ((Real.exp (-Real.pi * ∑ w : InfinitePlace K,
          (InfinitePlace.mult w : ℝ) * (t w)⁻¹ * (w (eDual v).1) ^ 2) : ℝ) : ℂ) := by
      intro v
      simp only [Pi.zero_apply, sub_zero, dotProduct_zero, ofReal_zero, mul_zero, add_zero]
      rw [hMinv, embRealMatrix_quad eIdx bDual (fun w => (t w)⁻¹) v, Complex.ofReal_exp]
      have hv_eq : (eDual v).1 = ∑ i : Fin n, (v i : ℚ) • bDual i := rfl
      rw [hv_eq]
      congr 1; push_cast; ring
    simp_rw [hterm]
    rw [← Complex.ofReal_tsum, ← Complex.ofReal_mul, Complex.ofReal_re]
    congr 1
    have hc_pos : 0 < (FractionalIdeal.absNorm 𝔞.1 : ℝ) * Real.sqrt ((discr K).natAbs : ℝ) *
        ∏ w : InfinitePlace K, (t w) ^ ((InfinitePlace.mult w : ℝ) / 2) := by
      have h1 : (0 : ℝ) < (FractionalIdeal.absNorm 𝔞.1 : ℝ) := by
        exact_mod_cast lt_of_le_of_ne (FractionalIdeal.absNorm_nonneg 𝔞.1)
          (Ne.symm (by simp [𝔞.ne_zero]))
      have h2 : 0 < Real.sqrt ((discr K).natAbs : ℝ) :=
        Real.sqrt_pos.mpr (by exact_mod_cast Int.natAbs_pos.mpr (NumberField.discr_ne_zero K))
      have h3 : 0 < ∏ w : InfinitePlace K, (t w) ^ ((InfinitePlace.mult w : ℝ) / 2) :=
        Finset.prod_pos fun w _ => Real.rpow_pos_of_pos (ht w) _
      positivity
    rw [hM_det, ← Real.rpow_natCast _ 2, ← Real.rpow_mul hc_pos.le]
    norm_num
    rw [Real.rpow_neg_one]
    ring
  rw [← hlhs_eq, hpois_re, hrhs_eq]

/- ### Section 3: Logarithmic Coordinates, Hecke Theta Symmetries, and Mellin Unfolding -/

open scoped nonZeroDivisors

/-- The trace-dual of a nonzero fractional ideal as a unit in `FractionalIdeal (𝓞 K)⁰ K`. -/
private noncomputable def dualUnit (K : Type*) [Field K] [NumberField K]
    (𝔞 : (FractionalIdeal (𝓞 K)⁰ K)ˣ) : (FractionalIdeal (𝓞 K)⁰ K)ˣ :=
  Units.mk0 (FractionalIdeal.dual ℤ ℚ 𝔞.1) <| by
    intro h0
    have h1 := FractionalIdeal.dual_mul_self (A := ℤ) (K := ℚ) (I := 𝔞.1) 𝔞.ne_zero
    rw [h0, zero_mul] at h1
    have h2 : (FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 K)⁰ K)) ≠ 0 := by
      have hle := FractionalIdeal.one_le_dual_one ℤ ℚ (L := K) (B := 𝓞 K)
      intro hbot
      rw [hbot] at hle
      exact one_ne_zero (le_bot_iff.mp hle)
    exact h2 h1.symm

@[simp]
private lemma dualUnit_val (K : Type*) [Field K] [NumberField K]
    (𝔞 : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
    (dualUnit K 𝔞).1 = FractionalIdeal.dual ℤ ℚ 𝔞.1 := rfl

/-- The normalized discriminant-norm scale `N(𝔞) * √|D_K|`. -/
private noncomputable def idealScale (K : Type*) [Field K] [NumberField K]
    (𝔞 : (FractionalIdeal (𝓞 K)⁰ K)ˣ) : ℝ :=
  (FractionalIdeal.absNorm 𝔞.1 : ℝ) * Real.sqrt ((discr K).natAbs : ℝ)

private lemma idealScale_pos (K : Type*) [Field K] [NumberField K]
    (𝔞 : (FractionalIdeal (𝓞 K)⁰ K)ˣ) : 0 < idealScale K 𝔞 := by
  have h1 : (0 : ℝ) < (FractionalIdeal.absNorm 𝔞.1 : ℝ) := by
    exact_mod_cast lt_of_le_of_ne (FractionalIdeal.absNorm_nonneg 𝔞.1)
      (Ne.symm (by simp [𝔞.ne_zero]))
  have h2 : 0 < Real.sqrt ((discr K).natAbs : ℝ) :=
    Real.sqrt_pos.mpr (by exact_mod_cast Int.natAbs_pos.mpr (NumberField.discr_ne_zero K))
  exact mul_pos h1 h2

private lemma idealScale_mul_dual (K : Type*) [Field K] [NumberField K]
    (𝔞 : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
    idealScale K 𝔞 * idealScale K (dualUnit K 𝔞) = 1 := by
  have hdm : FractionalIdeal.dual ℤ ℚ 𝔞.1 * 𝔞.1 =
      ((differentIdeal ℤ (𝓞 K) : FractionalIdeal (𝓞 K)⁰ K))⁻¹ := by
    rw [FractionalIdeal.dual_mul_self (A := ℤ) (K := ℚ) 𝔞.ne_zero,
      coeIdeal_differentIdeal ℤ ℚ K (𝓞 K), inv_inv]
  have hdiff_ne : (differentIdeal ℤ (𝓞 K) : FractionalIdeal (𝓞 K)⁰ K) ≠ 0 := by
    rw [ne_eq, FractionalIdeal.coeIdeal_eq_zero]
    exact differentIdeal_ne_bot
  have hprod_rat : FractionalIdeal.absNorm (FractionalIdeal.dual ℤ ℚ 𝔞.1) *
      FractionalIdeal.absNorm 𝔞.1 = ((discr K).natAbs : ℚ)⁻¹ := by
    have hmul : FractionalIdeal.absNorm (FractionalIdeal.dual ℤ ℚ 𝔞.1 * 𝔞.1) *
        FractionalIdeal.absNorm (differentIdeal ℤ (𝓞 K) : FractionalIdeal (𝓞 K)⁰ K) = 1 := by
      rw [← map_mul, hdm, inv_mul_cancel₀ hdiff_ne, FractionalIdeal.absNorm_one]
    rw [map_mul, FractionalIdeal.coeIdeal_absNorm, NumberField.absNorm_differentIdeal K (𝓞 K)] at hmul
    have hd0 : ((discr K).natAbs : ℚ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Int.natAbs_ne_zero.mpr (NumberField.discr_ne_zero K))
    exact eq_inv_of_mul_eq_one_left hmul
  have hprod_real : (FractionalIdeal.absNorm 𝔞.1 : ℝ) *
      (FractionalIdeal.absNorm (dualUnit K 𝔞).1 : ℝ) = ((discr K).natAbs : ℝ)⁻¹ := by
    have h1 := congrArg (Rat.cast (K := ℝ)) hprod_rat
    push_cast at h1
    rw [dualUnit_val, mul_comm]
    exact h1
  have hsq : Real.sqrt ((discr K).natAbs : ℝ) * Real.sqrt ((discr K).natAbs : ℝ) =
      ((discr K).natAbs : ℝ) := Real.mul_self_sqrt (Nat.cast_nonneg _)
  have hd0 : ((discr K).natAbs : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Int.natAbs_ne_zero.mpr (NumberField.discr_ne_zero K))
  unfold idealScale
  calc (FractionalIdeal.absNorm 𝔞.1 : ℝ) * Real.sqrt ((discr K).natAbs : ℝ) *
      ((FractionalIdeal.absNorm (dualUnit K 𝔞).1 : ℝ) * Real.sqrt ((discr K).natAbs : ℝ))
      = ((FractionalIdeal.absNorm 𝔞.1 : ℝ) * (FractionalIdeal.absNorm (dualUnit K 𝔞).1 : ℝ)) *
          (Real.sqrt ((discr K).natAbs : ℝ) * Real.sqrt ((discr K).natAbs : ℝ)) := by ring
    _ = ((discr K).natAbs : ℝ)⁻¹ * ((discr K).natAbs : ℝ) := by rw [hprod_real, hsq]
    _ = 1 := inv_mul_cancel₀ hd0

/-- Linear equivalence `(Fin r → ℝ) ≃ₗ[ℝ] logSpace K` mapping `ℤ^r` to `2 • unitLattice K`. -/
private noncomputable def unitLogEquiv (K : Type*) [Field K] [NumberField K] :
    (Fin (NumberField.Units.rank K) → ℝ) ≃ₗ[ℝ]
      NumberField.Units.dirichletUnitTheorem.logSpace K :=
  let bU : Module.Basis (Fin (NumberField.Units.rank K)) ℝ
      (NumberField.Units.dirichletUnitTheorem.logSpace K) :=
    Module.Basis.ofZLatticeBasis ℝ (NumberField.Units.unitLattice K)
      (NumberField.Units.basisUnitLattice K)
  bU.equivFun.symm.trans
    (LinearEquiv.smulOfNeZero ℝ _ (2 : ℝ) two_ne_zero)

private lemma unitLogEquiv_apply_int (K : Type*) [Field K] [NumberField K]
    (m : Fin (NumberField.Units.rank K) → ℤ)
    (w : {w : InfinitePlace K // w ≠ NumberField.Units.dirichletUnitTheorem.w₀}) :
    unitLogEquiv K (fun i => (m i : ℝ)) w =
      2 * ((InfinitePlace.mult w.1 : ℝ) *
        Real.log (w.1 (((∏ i, (NumberField.Units.fundSystem K i) ^ (m i) : (𝓞 K)ˣ) : 𝓞 K) : K))) := by
  have hbU : ∀ i, Module.Basis.ofZLatticeBasis ℝ (NumberField.Units.unitLattice K)
      (NumberField.Units.basisUnitLattice K) i =
      NumberField.Units.logEmbedding K (Additive.ofMul (NumberField.Units.fundSystem K i)) := by
    intro i
    rw [Module.Basis.ofZLatticeBasis_apply, ← NumberField.Units.logEmbedding_fundSystem K i]
  have h1 : unitLogEquiv K (fun i => (m i : ℝ)) =
      (2 : ℝ) • ∑ i, (m i : ℝ) •
        NumberField.Units.logEmbedding K (Additive.ofMul (NumberField.Units.fundSystem K i)) := by
    simp only [unitLogEquiv, LinearEquiv.trans_apply, LinearEquiv.smulOfNeZero_apply,
      Module.Basis.equivFun_symm_apply]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hbU i]
  rw [h1, Pi.smul_apply, smul_eq_mul, Finset.sum_apply]
  congr 1
  have hlog : NumberField.Units.logEmbedding K
      (Additive.ofMul (∏ i, (NumberField.Units.fundSystem K i) ^ (m i))) =
      ∑ i, (m i) • NumberField.Units.logEmbedding K
        (Additive.ofMul (NumberField.Units.fundSystem K i)) := by
    rw [ofMul_prod, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [ofMul_zpow, map_zsmul]
  have hw := congrFun hlog w
  rw [NumberField.Units.dirichletUnitTheorem.logEmbedding_component, Finset.sum_apply] at hw
  rw [hw]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Pi.smul_apply, zsmul_eq_mul, smul_eq_mul]

/-- The distinguished infinite place of `K`. -/
private noncomputable abbrev w0 (K : Type*) [Field K] [NumberField K] : InfinitePlace K :=
  NumberField.Units.dirichletUnitTheorem.w₀ (K := K)

private lemma sum_mult_eq_finrank (K : Type*) [Field K] [NumberField K] :
    (∑ w : InfinitePlace K, (InfinitePlace.mult w : ℝ)) = (Module.finrank ℚ K : ℝ) := by
  exact_mod_cast NumberField.InfinitePlace.sum_mult_eq (K := K)

/-- Linear equivalence `ℝ × (Fin r → ℝ) ≃ₗ[ℝ] (InfinitePlace K → ℝ)` separating total log-norm
`u = ∑ d_w z_w` from the unit-lattice log coordinates `x ∈ ℝ^r`. -/
private noncomputable def placeLog (K : Type*) [Field K] [NumberField K] :
    (ℝ × (Fin (NumberField.Units.rank K) → ℝ)) ≃ₗ[ℝ] (InfinitePlace K → ℝ) := by
  classical
  let n : ℝ := (Module.finrank ℚ K : ℝ)
  have hn : n ≠ 0 := Nat.cast_ne_zero.mpr Module.finrank_pos.ne'
  have hsum_d : (∑ w : InfinitePlace K, (InfinitePlace.mult w : ℝ)) = n := sum_mult_eq_finrank K
  have hmult_ne : ∀ w : InfinitePlace K, (InfinitePlace.mult w : ℝ) ≠ 0 := fun w =>
    Nat.cast_ne_zero.mpr (by rw [InfinitePlace.mult]; split_ifs <;> decide)
  exact
    { toFun := fun p w =>
        if h : w = w0 K then
          p.1 / n - (∑ v : {v : InfinitePlace K // v ≠ w0 K}, unitLogEquiv K p.2 v) /
            (InfinitePlace.mult (w0 K) : ℝ)
        else
          p.1 / n + unitLogEquiv K p.2 ⟨w, h⟩ / (InfinitePlace.mult w : ℝ)
      invFun := fun z =>
        (∑ w : InfinitePlace K, (InfinitePlace.mult w : ℝ) * z w,
          (unitLogEquiv K).symm (fun w =>
            (InfinitePlace.mult w.1 : ℝ) * z w.1 -
              ((InfinitePlace.mult w.1 : ℝ) / n) *
                ∑ v : InfinitePlace K, (InfinitePlace.mult v : ℝ) * z v))
      map_add' := fun p q => by
        ext w
        simp only [Prod.fst_add, Prod.snd_add, map_add, Pi.add_apply, Finset.sum_add_distrib]
        split_ifs <;> ring
      map_smul' := fun c p => by
        ext w
        simp only [Prod.smul_fst, Prod.smul_snd, map_smul, Pi.smul_apply, smul_eq_mul,
          RingHom.id_apply, ← Finset.mul_sum]
        split_ifs <;> ring
      left_inv := fun ⟨u, x⟩ => by
        have hsum_u : (∑ w : InfinitePlace K, (InfinitePlace.mult w : ℝ) *
            (if h : w = w0 K then
              u / n - (∑ v : {v : InfinitePlace K // v ≠ w0 K}, unitLogEquiv K x v) /
                (InfinitePlace.mult (w0 K) : ℝ)
            else u / n + unitLogEquiv K x ⟨w, h⟩ / (InfinitePlace.mult w : ℝ))) = u := by
          rw [Fintype.sum_eq_add_sum_subtype_ne _ (w0 K)]
          simp only [dite_true]
          have hrest : ∑ v : {v : InfinitePlace K // v ≠ w0 K},
              (InfinitePlace.mult v.1 : ℝ) *
                (if h : v.1 = w0 K then
                  u / n - (∑ w : {w : InfinitePlace K // w ≠ w0 K}, unitLogEquiv K x w) /
                    (InfinitePlace.mult (w0 K) : ℝ)
                else u / n + unitLogEquiv K x ⟨v.1, h⟩ / (InfinitePlace.mult v.1 : ℝ)) =
              (∑ v : {v : InfinitePlace K // v ≠ w0 K}, (InfinitePlace.mult v.1 : ℝ)) * (u / n) +
                ∑ v : {v : InfinitePlace K // v ≠ w0 K}, unitLogEquiv K x v := by
            rw [Finset.sum_mul, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun v _ => ?_
            rw [dif_neg v.2]
            have hdv := hmult_ne v.1
            field_simp [hdv]
          rw [hrest]
          have hsplit_d : (InfinitePlace.mult (w0 K) : ℝ) +
              ∑ v : {v : InfinitePlace K // v ≠ w0 K}, (InfinitePlace.mult v.1 : ℝ) = n := by
            rw [← Fintype.sum_eq_add_sum_subtype_ne
              (fun v : InfinitePlace K => (InfinitePlace.mult v : ℝ)) (w0 K), hsum_d]
          have hd0 := hmult_ne (w0 K)
          field_simp [hn, hd0]
          have hsplit_d' : (∑ v : {v : InfinitePlace K // v ≠ w0 K}, (InfinitePlace.mult v.1 : ℝ)) =
              n - (InfinitePlace.mult (w0 K) : ℝ) := by linarith
          rw [hsplit_d']
          ring
        refine Prod.ext hsum_u ?_
        have harg : (fun w : {w : InfinitePlace K // w ≠ w0 K} =>
            (InfinitePlace.mult w.1 : ℝ) *
              (if h : w.1 = w0 K then
                u / n - (∑ v : {v : InfinitePlace K // v ≠ w0 K}, unitLogEquiv K x v) /
                  (InfinitePlace.mult (w0 K) : ℝ)
              else u / n + unitLogEquiv K x ⟨w.1, h⟩ / (InfinitePlace.mult w.1 : ℝ)) -
              ((InfinitePlace.mult w.1 : ℝ) / n) *
                ∑ v : InfinitePlace K, (InfinitePlace.mult v : ℝ) *
                  (if h : v = w0 K then
                    u / n - (∑ w' : {w' : InfinitePlace K // w' ≠ w0 K}, unitLogEquiv K x w') /
                      (InfinitePlace.mult (w0 K) : ℝ)
                  else u / n + unitLogEquiv K x ⟨v, h⟩ / (InfinitePlace.mult v : ℝ))) =
            unitLogEquiv K x := by
          ext w
          rw [hsum_u, dif_neg w.2]
          have hdw := hmult_ne w.1
          field_simp [hn, hdw]
          ring
        dsimp only
        rw [harg, LinearEquiv.symm_apply_apply]
      right_inv := fun z => by
        ext w
        dsimp only
        set S : ℝ := ∑ v : InfinitePlace K, (InfinitePlace.mult v : ℝ) * z v
        have hy : ∀ v : {v : InfinitePlace K // v ≠ w0 K},
            unitLogEquiv K ((unitLogEquiv K).symm (fun u =>
              (InfinitePlace.mult u.1 : ℝ) * z u.1 - ((InfinitePlace.mult u.1 : ℝ) / n) * S)) v =
              (InfinitePlace.mult v.1 : ℝ) * z v.1 - ((InfinitePlace.mult v.1 : ℝ) / n) * S := by
          intro v; rw [LinearEquiv.apply_symm_apply]
        split_ifs with hw
        · subst hw
          simp_rw [hy]
          have hsplit_S : S = (InfinitePlace.mult (w0 K) : ℝ) * z (w0 K) +
              ∑ v : {v : InfinitePlace K // v ≠ w0 K}, (InfinitePlace.mult v.1 : ℝ) * z v.1 := by
            simpa [S] using Fintype.sum_eq_add_sum_subtype_ne
              (fun v : InfinitePlace K => (InfinitePlace.mult v : ℝ) * z v) (w0 K)
          have hsplit_d : n = (InfinitePlace.mult (w0 K) : ℝ) +
              ∑ v : {v : InfinitePlace K // v ≠ w0 K}, (InfinitePlace.mult v.1 : ℝ) := by
            simpa [hsum_d] using Fintype.sum_eq_add_sum_subtype_ne
              (fun v : InfinitePlace K => (InfinitePlace.mult v : ℝ)) (w0 K)
          have hsum_y : ∑ v : {v : InfinitePlace K // v ≠ w0 K},
              ((InfinitePlace.mult v.1 : ℝ) * z v.1 - ((InfinitePlace.mult v.1 : ℝ) / n) * S) =
              (S - (InfinitePlace.mult (w0 K) : ℝ) * z (w0 K)) -
                ((n - (InfinitePlace.mult (w0 K) : ℝ)) / n) * S := by
            rw [Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.sum_div]
            congr 1
            · linarith
            · congr 2; linarith
          rw [hsum_y]
          have hd0 := hmult_ne (w0 K)
          field_simp [hn, hd0]
          ring
        · rw [hy ⟨w, hw⟩]
          have hdw := hmult_ne w
          field_simp [hn, hdw]
          ring }

private lemma sum_mult_placeLog (K : Type*) [Field K] [NumberField K]
    (u : ℝ) (x : Fin (NumberField.Units.rank K) → ℝ) :
    ∑ w : InfinitePlace K, (InfinitePlace.mult w : ℝ) * placeLog K (u, x) w = u := by
  have h := congrArg Prod.fst ((placeLog K).symm_apply_apply (u, x))
  exact h

private lemma prod_exp_placeLog (K : Type*) [Field K] [NumberField K]
    (u : ℝ) (x : Fin (NumberField.Units.rank K) → ℝ) :
    ∏ w : InfinitePlace K, (Real.exp (placeLog K (u, x) w)) ^ ((InfinitePlace.mult w : ℝ) / 2) =
      Real.exp (u / 2) := by
  have h1 : ∀ w : InfinitePlace K,
      (Real.exp (placeLog K (u, x) w)) ^ ((InfinitePlace.mult w : ℝ) / 2) =
        Real.exp (((InfinitePlace.mult w : ℝ) * placeLog K (u, x) w) / 2) := fun w => by
    rw [← Real.exp_mul]; congr 1; ring
  simp_rw [h1, ← Real.exp_sum, ← Finset.sum_div, sum_mult_placeLog]

private lemma exp_placeLog_neg (K : Type*) [Field K] [NumberField K]
    (u : ℝ) (x : Fin (NumberField.Units.rank K) → ℝ) (w : InfinitePlace K) :
    (Real.exp (placeLog K (u, x) w))⁻¹ = Real.exp (placeLog K (-u, -x) w) := by
  rw [← Real.exp_neg]
  congr 1
  change -(placeLog K (u, x) w) = placeLog K (-(u, x)) w
  rw [map_neg, Pi.neg_apply]

private lemma exp_placeLog_add_int (K : Type*) [Field K] [NumberField K]
    (u : ℝ) (x : Fin (NumberField.Units.rank K) → ℝ)
    (m : Fin (NumberField.Units.rank K) → ℤ) (w : InfinitePlace K) :
    Real.exp (placeLog K (u, x + fun i => (m i : ℝ)) w) =
      Real.exp (placeLog K (u, x) w) *
        (w (((∏ i, (NumberField.Units.fundSystem K i) ^ (m i) : (𝓞 K)ˣ) : 𝓞 K) : K)) ^ 2 := by
  let um : (𝓞 K)ˣ := ∏ i, (NumberField.Units.fundSystem K i) ^ (m i)
  have hw_pos : 0 < w ((um : 𝓞 K) : K) := NumberField.Units.pos_at_place um w
  have hdiff : placeLog K (u, x + fun i => (m i : ℝ)) w =
      placeLog K (u, x) w + 2 * Real.log (w ((um : 𝓞 K) : K)) := by
    have hadd : (u, x + fun i => (m i : ℝ)) = (u, x) + (0, fun i => (m i : ℝ)) := by
      ext <;> simp
    rw [hadd, map_add, Pi.add_apply]
    congr 1
    classical
    change (if h : w = w0 K then
      (0 : ℝ) / (Module.finrank ℚ K : ℝ) -
        (∑ v : {v : InfinitePlace K // v ≠ w0 K}, unitLogEquiv K (fun i => (m i : ℝ)) v) /
          (InfinitePlace.mult (w0 K) : ℝ)
      else (0 : ℝ) / (Module.finrank ℚ K : ℝ) +
        unitLogEquiv K (fun i => (m i : ℝ)) ⟨w, h⟩ / (InfinitePlace.mult w : ℝ)) =
      2 * Real.log (w ((um : 𝓞 K) : K))
    have hmult_ne : (InfinitePlace.mult w : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (by rw [InfinitePlace.mult]; split_ifs <;> decide)
    split_ifs with hw
    · subst hw
      simp only [zero_div, zero_sub]
      have hsum : ∑ v : {v : InfinitePlace K // v ≠ w0 K}, unitLogEquiv K (fun i => (m i : ℝ)) v =
          2 * (-((InfinitePlace.mult (w0 K) : ℝ) * Real.log (w0 K ((um : 𝓞 K) : K)))) := by
        simp_rw [unitLogEquiv_apply_int]
        rw [← Finset.mul_sum]
        congr 1
        have hs := NumberField.Units.dirichletUnitTheorem.sum_logEmbedding_component um
        rw [neg_mul] at hs
        exact hs
      rw [hsum]
      field_simp [hmult_ne]
    · simp only [zero_div, zero_add]
      rw [unitLogEquiv_apply_int]
      field_simp [hmult_ne]
      rfl
  rw [hdiff, Real.exp_add, show 2 * Real.log (w ((um : 𝓞 K) : K)) = Real.log ((w ((um : 𝓞 K) : K)) ^ 2) by
    rw [Real.log_pow]; ring, Real.exp_log (sq_pos_of_pos hw_pos)]

/-- The zero-removed Hecke theta function for a nonzero fractional ideal `𝔞` in log-coordinates. -/
private noncomputable def heckePsi (K : Type*) [Field K] [NumberField K]
    (𝔞 : (FractionalIdeal (𝓞 K)⁰ K)ˣ) (u : ℝ) (x : Fin (NumberField.Units.rank K) → ℝ) : ℝ :=
  ∑' a : {a : K // a ∈ 𝔞.1 ∧ a ≠ 0},
    Real.exp (-Real.pi * ∑ w : InfinitePlace K,
      (InfinitePlace.mult w : ℝ) *
        Real.exp (placeLog K (u - 2 * Real.log (idealScale K 𝔞), x) w) * (w a.1) ^ 2)

private lemma heckePsi_nonneg (K : Type*) [Field K] [NumberField K]
    (𝔞 : (FractionalIdeal (𝓞 K)⁰ K)ˣ) (u : ℝ) (x : Fin (NumberField.Units.rank K) → ℝ) :
    0 ≤ heckePsi K 𝔞 u x :=
  tsum_nonneg fun _ => (Real.exp_pos _).le

private lemma heckePsi_add_int (K : Type*) [Field K] [NumberField K]
    (𝔞 : (FractionalIdeal (𝓞 K)⁰ K)ˣ) (u : ℝ) (x : Fin (NumberField.Units.rank K) → ℝ)
    (m : Fin (NumberField.Units.rank K) → ℤ) :
    heckePsi K 𝔞 u (x + fun i => (m i : ℝ)) = heckePsi K 𝔞 u x := by
  let um : (𝓞 K)ˣ := ∏ i, (NumberField.Units.fundSystem K i) ^ (m i)
  let e : {a : K // a ∈ 𝔞.1 ∧ a ≠ 0} ≃ {a : K // a ∈ 𝔞.1 ∧ a ≠ 0} :=
    { toFun := fun a => ⟨((um : 𝓞 K) : K) * a.1,
        ⟨by
          have h1 : (um : 𝓞 K) • a.1 ∈ 𝔞.1.coeToSubmodule := 𝔞.1.coeToSubmodule.smul_mem (um : 𝓞 K) a.2.1
          simpa [Algebra.smul_def] using h1,
        mul_ne_zero (NumberField.RingOfIntegers.coe_ne_zero_iff.mpr (Units.ne_zero um)) a.2.2⟩⟩
      invFun := fun a => ⟨(((um⁻¹ : (𝓞 K)ˣ) : 𝓞 K) : K) * a.1,
        ⟨by
          have h1 : ((um⁻¹ : (𝓞 K)ˣ) : 𝓞 K) • a.1 ∈ 𝔞.1.coeToSubmodule :=
            𝔞.1.coeToSubmodule.smul_mem ((um⁻¹ : (𝓞 K)ˣ) : 𝓞 K) a.2.1
          simpa [Algebra.smul_def] using h1,
        mul_ne_zero (NumberField.RingOfIntegers.coe_ne_zero_iff.mpr (Units.ne_zero um⁻¹)) a.2.2⟩⟩
      left_inv := fun a => by
        ext
        simp only [← mul_assoc, ← map_mul, Units.inv_mul, map_one, one_mul]
      right_inv := fun a => by
        ext
        simp only [← mul_assoc, ← map_mul, Units.mul_inv, map_one, one_mul] }
  unfold heckePsi
  rw [← e.symm.tsum_eq]
  refine tsum_congr fun a => ?_
  congr 2
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [exp_placeLog_add_int]
  have he_inv : (w ((um : 𝓞 K) : K)) * (w (e.symm a).1) = w a.1 := by
    rw [← map_mul]
    congr 1
    change ((um : 𝓞 K) : K) * ((((um⁻¹ : (𝓞 K)ˣ) : 𝓞 K) : K) * a.1) = a.1
    rw [← mul_assoc, ← map_mul, Units.mul_inv, map_one, one_mul]
  change (InfinitePlace.mult w : ℝ) *
      (Real.exp (placeLog K (u - 2 * Real.log (idealScale K 𝔞), x) w) * (w ((um : 𝓞 K) : K)) ^ 2) *
      (w (e.symm a).1) ^ 2 =
    (InfinitePlace.mult w : ℝ) *
      Real.exp (placeLog K (u - 2 * Real.log (idealScale K 𝔞), x) w) * (w a.1) ^ 2
  rw [← he_inv, mul_pow]
  ring

private lemma summable_hecke_theta (K : Type*) [Field K] [NumberField K]
    (𝔞 : (FractionalIdeal (𝓞 K)⁰ K)ˣ) (t : InfinitePlace K → ℝ) (ht : ∀ w, 0 < t w) :
    Summable (fun a : {a : K // a ∈ 𝔞.1} =>
      Real.exp (-Real.pi * ∑ w : InfinitePlace K,
        (InfinitePlace.mult w : ℝ) * t w * (w a.1) ^ 2)) := by
  let n : ℕ := Module.finrank ℚ K
  have hcard_idx : Fintype.card (PlaceIdx K) = n := by
    rw [Fintype.card_congr (placeIdxEquivEmb K), NumberField.Embeddings.card]
  let eIdx : PlaceIdx K ≃ Fin n := Fintype.equivOfCardEq (by rw [hcard_idx, Fintype.card_fin])
  have hcard_I : Fintype.card (Module.Free.ChooseBasisIndex ℤ 𝔞.1) = n := by
    rw [← Module.finrank_eq_card_chooseBasisIndex, NumberField.fractionalIdeal_rank K 𝔞,
      NumberField.RingOfIntegers.rank]
  let eI : Module.Free.ChooseBasisIndex ℤ 𝔞.1 ≃ Fin n :=
    Fintype.equivOfCardEq (by rw [hcard_I, Fintype.card_fin])
  let b : Module.Basis (Fin n) ℚ K := (NumberField.basisOfFractionalIdeal K 𝔞).reindex eI
  let M : Matrix (Fin n) (Fin n) ℝ :=
    (embRealMatrix eIdx b)ᵀ * weightDiag eIdx t * embRealMatrix eIdx b
  obtain ⟨_, hMs, hMp, _⟩ := hecke_gram_props K 𝔞 t ht eIdx eI
  let eLat := hecke_ideal_equiv K 𝔞 eI
  rw [← eLat.summable_iff]
  have hs := summable_cexp_posDef_nd hMs hMp 0 0
  have hnorm : Summable (fun u : Fin n → ℤ =>
      ‖cexp (-(Real.pi : ℂ) * (((fun i => (u i : ℝ) + (0 : Fin n → ℝ) i) ⬝ᵥ
        M.mulVec (fun i => (u i : ℝ) + (0 : Fin n → ℝ) i) : ℝ) : ℂ) +
        2 * (Real.pi : ℂ) * I * (((0 ⬝ᵥ fun i => (u i : ℝ) + (0 : Fin n → ℝ) i : ℝ) : ℂ)))‖) :=
    hs.norm
  refine hnorm.congr fun u => ?_
  simp only [Pi.zero_apply, add_zero, zero_dotProduct, ofReal_zero, mul_zero, Function.comp_apply]
  rw [embRealMatrix_quad eIdx b t u]
  have hu_eq : (eLat u).1 = ∑ i : Fin n, (u i : ℚ) • b i := rfl
  rw [hu_eq, show -(Real.pi : ℂ) * ((∑ w : InfinitePlace K,
      (InfinitePlace.mult w : ℝ) * t w * (w (∑ i : Fin n, (u i : ℚ) • b i)) ^ 2 : ℝ) : ℂ) =
      ((-Real.pi * ∑ w : InfinitePlace K,
      (InfinitePlace.mult w : ℝ) * t w * (w (∑ i : Fin n, (u i : ℚ) • b i)) ^ 2 : ℝ) : ℂ) by
    push_cast; ring, ← Complex.ofReal_exp, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]

private lemma tsum_hecke_theta_eq_one_add (K : Type*) [Field K] [NumberField K]
    (𝔞 : (FractionalIdeal (𝓞 K)⁰ K)ˣ) (t : InfinitePlace K → ℝ) (ht : ∀ w, 0 < t w) :
    (∑' a : {a : K // a ∈ 𝔞.1}, Real.exp (-Real.pi * ∑ w : InfinitePlace K,
        (InfinitePlace.mult w : ℝ) * t w * (w a.1) ^ 2)) =
      1 + ∑' a : {a : K // a ∈ 𝔞.1 ∧ a ≠ 0}, Real.exp (-Real.pi * ∑ w : InfinitePlace K,
        (InfinitePlace.mult w : ℝ) * t w * (w a.1) ^ 2) := by
  classical
  let f : {a : K // a ∈ 𝔞.1} → ℝ := fun a =>
    Real.exp (-Real.pi * ∑ w : InfinitePlace K, (InfinitePlace.mult w : ℝ) * t w * (w a.1) ^ 2)
  have hf : Summable f := summable_hecke_theta K 𝔞 t ht
  have hsplit := hf.tsum_eq_add_tsum_ite (⟨0, 𝔞.1.zero_mem⟩ : {a : K // a ∈ 𝔞.1})
  have hf0 : f ⟨0, 𝔞.1.zero_mem⟩ = 1 := by simp [f]
  rw [hsplit, hf0]
  congr 1
  let g : {a : K // a ∈ 𝔞.1 ∧ a ≠ 0} → {a : K // a ∈ 𝔞.1} := fun a => ⟨a.1, a.2.1⟩
  have hginj : Function.Injective g := fun a b h => Subtype.ext (congrArg (fun z => z.1) h)
  have htsum := (Function.Injective.tsum_eq hginj
    (f := fun a : {a : K // a ∈ 𝔞.1} => if a = ⟨0, 𝔞.1.zero_mem⟩ then (0 : ℝ) else f a)
    (fun a ha => by
      by_cases h0 : a = ⟨0, 𝔞.1.zero_mem⟩
      · exfalso; exact ha (if_pos h0)
      · exact ⟨⟨a.1, a.2, fun h => h0 (Subtype.ext h)⟩, rfl⟩)).symm
  rw [htsum]
  refine tsum_congr fun a => ?_
  have ha0 : g a ≠ ⟨0, 𝔞.1.zero_mem⟩ := fun h => a.2.2 (congrArg (fun z => z.1) h)
  rw [if_neg ha0]

private lemma one_add_heckePsi_eq (K : Type*) [Field K] [NumberField K]
    (𝔞 : (FractionalIdeal (𝓞 K)⁰ K)ˣ) (u : ℝ) (x : Fin (NumberField.Units.rank K) → ℝ) :
    1 + heckePsi K 𝔞 u x =
      Real.exp (-u / 2) * (1 + heckePsi K (dualUnit K 𝔞) (-u) (-x)) := by
  let t : InfinitePlace K → ℝ := fun w =>
    Real.exp (placeLog K (u - 2 * Real.log (idealScale K 𝔞), x) w)
  have ht : ∀ w, 0 < t w := fun w => Real.exp_pos _
  have htheta := hecke_theta_eq K 𝔞 t ht
  rw [tsum_hecke_theta_eq_one_add K 𝔞 t ht] at htheta
  have htin : ∀ w : InfinitePlace K,
      (t w)⁻¹ = Real.exp (placeLog K (-u - 2 * Real.log (idealScale K (dualUnit K 𝔞)), -x) w) := by
    intro w
    dsimp [t]
    rw [exp_placeLog_neg]
    congr 1
    have hlog : Real.log (idealScale K (dualUnit K 𝔞)) = -Real.log (idealScale K 𝔞) := by
      have hm := idealScale_mul_dual K 𝔞
      have h1 := congrArg Real.log hm
      rw [Real.log_mul (idealScale_pos K 𝔞).ne' (idealScale_pos K (dualUnit K 𝔞)).ne',
        Real.log_one] at h1
      linarith
    have hfst : -(u - 2 * Real.log (idealScale K 𝔞)) =
        -u - 2 * Real.log (idealScale K (dualUnit K 𝔞)) := by linarith
    rw [hfst]
  have hpref : ((FractionalIdeal.absNorm 𝔞.1 : ℝ) * Real.sqrt ((discr K).natAbs : ℝ) *
      ∏ w : InfinitePlace K, (t w) ^ ((InfinitePlace.mult w : ℝ) / 2))⁻¹ =
      Real.exp (-u / 2) := by
    change (idealScale K 𝔞 *
      ∏ w : InfinitePlace K, (Real.exp (placeLog K (u - 2 * Real.log (idealScale K 𝔞), x) w)) ^
        ((InfinitePlace.mult w : ℝ) / 2))⁻¹ = Real.exp (-u / 2)
    rw [prod_exp_placeLog, show (u - 2 * Real.log (idealScale K 𝔞)) / 2 =
        u / 2 - Real.log (idealScale K 𝔞) by ring,
      Real.exp_sub, Real.exp_log (idealScale_pos K 𝔞),
      mul_div_cancel₀ _ (idealScale_pos K 𝔞).ne', ← Real.exp_neg, neg_div]
  rw [hpref] at htheta
  have hrhs_dual : (∑' y : {y : K // y ∈ FractionalIdeal.dual ℤ ℚ 𝔞.1},
      Real.exp (-Real.pi * ∑ w : InfinitePlace K,
        (InfinitePlace.mult w : ℝ) * (t w)⁻¹ * (w y.1) ^ 2)) =
      1 + heckePsi K (dualUnit K 𝔞) (-u) (-x) := by
    have h1 := tsum_hecke_theta_eq_one_add K (dualUnit K 𝔞) (fun w => (t w)⁻¹)
      (fun w => inv_pos.mpr (ht w))
    change (∑' a : {a : K // a ∈ (dualUnit K 𝔞).1},
      Real.exp (-Real.pi * ∑ w : InfinitePlace K,
        (InfinitePlace.mult w : ℝ) * (t w)⁻¹ * (w a.1) ^ 2)) = _
    rw [h1]
    unfold heckePsi
    congr 1
    refine tsum_congr fun y => ?_
    congr 2
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [htin w]
  rw [hrhs_dual] at htheta
  exact htheta

/- ### Section 3B: Continuity, Decay, Cube Averaging, Class Invariance, and Entire `J_plus` -/

/-- The unit half-open cube `[0, 1)^r ⊆ ℝ^r`. -/
private def unitCube (r : ℕ) : Set (Fin r → ℝ) :=
  Set.pi Set.univ (fun _ => Set.Ico (0 : ℝ) 1)

private lemma measurableSet_unitCube (r : ℕ) : MeasurableSet (unitCube r) :=
  MeasurableSet.univ_pi fun _ => measurableSet_Ico

private lemma volume_unitCube (r : ℕ) : volume (unitCube r) = 1 := by
  change Measure.pi (fun _ : Fin r => (volume : Measure ℝ)) (Set.pi Set.univ fun _ => Set.Ico (0 : ℝ) 1) = 1
  rw [Measure.pi_pi]
  simp

private lemma placeLog_add_fst (K : Type*) [Field K] [NumberField K]
    (u c : ℝ) (x : Fin (NumberField.Units.rank K) → ℝ) (w : InfinitePlace K) :
    placeLog K (u + c, x) w = placeLog K (u, x) w + c / (Module.finrank ℚ K : ℝ) := by
  have hsplit : (u + c, x) = (u, x) + (c, 0) := by ext <;> simp
  rw [hsplit, map_add, Pi.add_apply]
  congr 1
  classical
  change (if h : w = w0 K then
    c / (Module.finrank ℚ K : ℝ) -
      (∑ v : {v : InfinitePlace K // v ≠ w0 K}, unitLogEquiv K 0 v) /
        (InfinitePlace.mult (w0 K) : ℝ)
    else c / (Module.finrank ℚ K : ℝ) +
      unitLogEquiv K 0 ⟨w, h⟩ / (InfinitePlace.mult w : ℝ)) = c / (Module.finrank ℚ K : ℝ)
  simp

private lemma continuous_heckePsi (K : Type*) [Field K] [NumberField K]
    (𝔞 : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
    Continuous (fun p : ℝ × (Fin (NumberField.Units.rank K) → ℝ) => heckePsi K 𝔞 p.1 p.2) := by
  rw [continuous_iff_continuousAt]
  intro p₀
  have hcomp : IsCompact (Metric.closedBall p₀ 1) := isCompact_closedBall p₀ 1
  have hcont_pl : ∀ w : InfinitePlace K,
      Continuous (fun p : ℝ × (Fin (NumberField.Units.rank K) → ℝ) =>
        Real.exp (placeLog K (p.1 - 2 * Real.log (idealScale K 𝔞), p.2) w)) := by
    intro w
    have hlin : Continuous (fun p : ℝ × (Fin (NumberField.Units.rank K) → ℝ) =>
        placeLog K (p.1 - 2 * Real.log (idealScale K 𝔞), p.2) w) := by
      have h1 : Continuous (placeLog K).toLinearMap := LinearMap.continuous_of_finiteDimensional _
      exact (continuous_apply w).comp
        (h1.comp (Continuous.prodMk (continuous_fst.sub continuous_const) continuous_snd))
    exact Real.continuous_exp.comp hlin
  have hmin : ∀ w : InfinitePlace K, ∃ δ : ℝ, 0 < δ ∧
      ∀ p ∈ Metric.closedBall p₀ 1,
        δ ≤ Real.exp (placeLog K (p.1 - 2 * Real.log (idealScale K 𝔞), p.2) w) := by
    intro w
    obtain ⟨q, hq, hqmin⟩ := hcomp.exists_isMinOn
      ⟨p₀, Metric.mem_closedBall_self zero_le_one⟩ (hcont_pl w).continuousOn
    exact ⟨Real.exp (placeLog K (q.1 - 2 * Real.log (idealScale K 𝔞), q.2) w),
      Real.exp_pos _, fun p hp => hqmin hp⟩
  choose δ hδ_pos hδ_le using hmin
  let g : {a : K // a ∈ 𝔞.1 ∧ a ≠ 0} → ℝ := fun a =>
    Real.exp (-Real.pi * ∑ w : InfinitePlace K, (InfinitePlace.mult w : ℝ) * δ w * (w a.1) ^ 2)
  have hg_sum : Summable g := by
    have hfull := summable_hecke_theta K 𝔞 δ hδ_pos
    exact Summable.comp_injective hfull
      (i := fun a : {a : K // a ∈ 𝔞.1 ∧ a ≠ 0} => (⟨a.1, a.2.1⟩ : {a : K // a ∈ 𝔞.1}))
      (fun a b h => Subtype.ext (congrArg (fun z => z.1) h))
  have hcont_on : ContinuousOn
      (fun p : ℝ × (Fin (NumberField.Units.rank K) → ℝ) => heckePsi K 𝔞 p.1 p.2)
      (Metric.closedBall p₀ 1) := by
    rw [continuousOn_iff_continuous_domRestrict]
    refine continuous_tsum
      (f := fun (a : {a : K // a ∈ 𝔞.1 ∧ a ≠ 0})
        (p : Metric.closedBall p₀ 1) =>
        Real.exp (-Real.pi * ∑ w : InfinitePlace K,
          (InfinitePlace.mult w : ℝ) *
            Real.exp (placeLog K (p.1.1 - 2 * Real.log (idealScale K 𝔞), p.1.2) w) * (w a.1) ^ 2))
      (fun a => ?_) hg_sum (fun a p => ?_)
    · refine Real.continuous_exp.comp (continuous_const.mul (continuous_finsetSum _ fun w _ => ?_))
      exact ((continuous_const.mul ((hcont_pl w).comp continuous_subtype_val)).mul continuous_const)
    · rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      refine Real.exp_le_exp.mpr ?_
      rw [neg_mul, neg_mul, neg_le_neg_iff]
      refine mul_le_mul_of_nonneg_left ?_ Real.pi_pos.le
      refine Finset.sum_le_sum fun w _ => ?_
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hδ_le w p.1 p.2) (Nat.cast_nonneg _)) (sq_nonneg _)
  exact hcont_on.continuousAt (Metric.closedBall_mem_nhds p₀ zero_lt_one)

private lemma abs_norm_ge_absNorm_of_mem (K : Type*) [Field K] [NumberField K]
    (𝔞 : (FractionalIdeal (𝓞 K)⁰ K)ˣ) {a : K} (ha : a ∈ 𝔞.1) (ha0 : a ≠ 0) :
    (FractionalIdeal.absNorm 𝔞.1 : ℝ) ≤ |Algebra.norm ℚ a| := by
  have hle : FractionalIdeal.spanSingleton (𝓞 K)⁰ a ≤ 𝔞.1 := by
    rw [FractionalIdeal.spanSingleton_le_iff_mem]
    exact ha
  have hle1 : FractionalIdeal.spanSingleton (𝓞 K)⁰ a * (𝔞⁻¹ : (FractionalIdeal (𝓞 K)⁰ K)ˣ).1 ≤ 1 := by
    calc FractionalIdeal.spanSingleton (𝓞 K)⁰ a * (𝔞⁻¹ : (FractionalIdeal (𝓞 K)⁰ K)ˣ).1
        ≤ 𝔞.1 * (𝔞⁻¹ : (FractionalIdeal (𝓞 K)⁰ K)ˣ).1 := by gcongr
      _ = 1 := Units.mul_inv 𝔞
  obtain ⟨I, hI⟩ := FractionalIdeal.le_one_iff_exists_coeIdeal.mp hle1
  have hI_ne : I ≠ ⊥ := by
    intro hbot
    rw [hbot, FractionalIdeal.coeIdeal_bot] at hI
    have hsp0 : FractionalIdeal.spanSingleton (𝓞 K)⁰ a ≠ 0 := by
      simp [FractionalIdeal.spanSingleton_eq_zero_iff, ha0]
    have hmul0 := mul_ne_zero hsp0 (Units.ne_zero 𝔞⁻¹)
    exact hmul0 hI.symm
  have hI_norm_ge : (1 : ℕ) ≤ Ideal.absNorm I :=
    Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp hI_ne)
  have hprod : FractionalIdeal.spanSingleton (𝓞 K)⁰ a = (I : FractionalIdeal (𝓞 K)⁰ K) * 𝔞.1 := by
    calc FractionalIdeal.spanSingleton (𝓞 K)⁰ a
        = FractionalIdeal.spanSingleton (𝓞 K)⁰ a * ((𝔞⁻¹ : (FractionalIdeal (𝓞 K)⁰ K)ˣ).1 * 𝔞.1) := by
          rw [Units.inv_mul, mul_one]
      _ = (FractionalIdeal.spanSingleton (𝓞 K)⁰ a * (𝔞⁻¹ : (FractionalIdeal (𝓞 K)⁰ K)ˣ).1) * 𝔞.1 := by
          rw [mul_assoc]
      _ = (I : FractionalIdeal (𝓞 K)⁰ K) * 𝔞.1 := by rw [← hI]
  have hnorm_q : |Algebra.norm ℚ a| = (Ideal.absNorm I : ℚ) * FractionalIdeal.absNorm 𝔞.1 := by
    have h1 := congrArg FractionalIdeal.absNorm hprod
    rw [FractionalIdeal.absNorm_span_singleton, map_mul, FractionalIdeal.coeIdeal_absNorm] at h1
    exact h1
  have hnorm_r : (|Algebra.norm ℚ a| : ℝ) = (Ideal.absNorm I : ℝ) * (FractionalIdeal.absNorm 𝔞.1 : ℝ) := by
    have h1 := congrArg (Rat.cast (K := ℝ)) hnorm_q
    simpa using h1
  rw [Rat.cast_abs, hnorm_r]
  have hIa : (0 : ℝ) ≤ (FractionalIdeal.absNorm 𝔞.1 : ℝ) := by
    exact_mod_cast FractionalIdeal.absNorm_nonneg 𝔞.1
  have hI1 : (1 : ℝ) ≤ (Ideal.absNorm I : ℝ) := by exact_mod_cast hI_norm_ge
  nlinarith

private lemma heckePsi_le_exp (K : Type*) [Field K] [NumberField K]
    (𝔞 : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
    ∃ M > 0, ∃ c > 0, ∀ u : ℝ, 0 ≤ u → ∀ x ∈ unitCube (NumberField.Units.rank K),
      heckePsi K 𝔞 u x ≤ M * Real.exp (-c * Real.exp (u / (Module.finrank ℚ K : ℝ))) := by
  let r := NumberField.Units.rank K
  let n : ℝ := (Module.finrank ℚ K : ℝ)
  have hn_pos : 0 < n := Nat.cast_pos.mpr Module.finrank_pos
  have hcomp : IsCompact (Set.pi Set.univ (fun _ : Fin r => Set.Icc (0 : ℝ) 1)) :=
    isCompact_univ_pi fun _ => isCompact_Icc
  have hne : (Set.pi Set.univ (fun _ : Fin r => Set.Icc (0 : ℝ) 1)).Nonempty :=
    ⟨0, fun _ _ => ⟨le_rfl, zero_le_one⟩⟩
  have hcont_pl : ∀ w : InfinitePlace K,
      Continuous (fun x : Fin r → ℝ =>
        Real.exp (placeLog K (-2 * Real.log (idealScale K 𝔞), x) w)) := by
    intro w
    have h1 : Continuous (placeLog K).toLinearMap := LinearMap.continuous_of_finiteDimensional _
    exact Real.continuous_exp.comp ((continuous_apply w).comp
      (h1.comp (Continuous.prodMk continuous_const continuous_id)))
  have hmin : ∀ w : InfinitePlace K, ∃ δ : ℝ, 0 < δ ∧
      ∀ x ∈ Set.pi Set.univ (fun _ : Fin r => Set.Icc (0 : ℝ) 1),
        δ ≤ Real.exp (placeLog K (-2 * Real.log (idealScale K 𝔞), x) w) := by
    intro w
    obtain ⟨q, _, hqmin⟩ := hcomp.exists_isMinOn hne (hcont_pl w).continuousOn
    exact ⟨Real.exp (placeLog K (-2 * Real.log (idealScale K 𝔞), q) w),
      Real.exp_pos _, fun x hx => hqmin hx⟩
  choose δv hδv_pos hδv_le using hmin
  let δ : ℝ := (Finset.univ.image δv).min' (by simp)
  have hδ_pos : 0 < δ := by
    rw [Finset.lt_min'_iff]
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨w, _, rfl⟩
    exact hδv_pos w
  have hδ_le : ∀ w : InfinitePlace K, ∀ x ∈ Set.pi Set.univ (fun _ : Fin r => Set.Icc (0 : ℝ) 1),
      δ ≤ Real.exp (placeLog K (-2 * Real.log (idealScale K 𝔞), x) w) := fun w x hx =>
    le_trans (Finset.min'_le _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ w))) (hδv_le w x hx)
  have ha_norm_pos : (0 : ℝ) < (FractionalIdeal.absNorm 𝔞.1 : ℝ) := by
    exact_mod_cast lt_of_le_of_ne (FractionalIdeal.absNorm_nonneg 𝔞.1)
      (Ne.symm (by simp [𝔞.ne_zero]))
  let c₀ : ℝ := (FractionalIdeal.absNorm 𝔞.1 : ℝ) ^ (2 / n)
  have hc₀_pos : 0 < c₀ := Real.rpow_pos_of_pos ha_norm_pos _
  have hsum_lb : ∀ a : {a : K // a ∈ 𝔞.1 ∧ a ≠ 0},
      c₀ ≤ ∑ w : InfinitePlace K, (InfinitePlace.mult w : ℝ) * (w a.1) ^ 2 := by
    intro a
    by_contra hlt
    push Not at hlt
    have hlt_each : ∀ w : InfinitePlace K, (w a.1) ^ 2 < c₀ := by
      intro w
      have hdw : (1 : ℝ) ≤ (InfinitePlace.mult w : ℝ) := by
        rw [InfinitePlace.mult]; split_ifs <;> norm_num
      have h1 : (w a.1) ^ 2 ≤ (InfinitePlace.mult w : ℝ) * (w a.1) ^ 2 :=
        le_mul_of_one_le_left (sq_nonneg _) hdw
      have h2 : (InfinitePlace.mult w : ℝ) * (w a.1) ^ 2 ≤
          ∑ v : InfinitePlace K, (InfinitePlace.mult v : ℝ) * (v a.1) ^ 2 :=
        Finset.single_le_sum (f := fun v : InfinitePlace K => (InfinitePlace.mult v : ℝ) * (v a.1) ^ 2)
          (fun v _ => mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)) (Finset.mem_univ w)
      linarith
    have hprod_lt : (∏ w : InfinitePlace K, ((w a.1) ^ 2) ^ (InfinitePlace.mult w)) <
        ∏ w : InfinitePlace K, c₀ ^ (InfinitePlace.mult w) := by
      refine Finset.prod_lt_prod_of_nonempty
        (fun w _ => pow_pos (sq_pos_of_pos (InfinitePlace.pos_iff.mpr a.2.2)) _)
        (fun w _ => pow_lt_pow_left₀ (hlt_each w) (sq_nonneg _)
          (by rw [InfinitePlace.mult]; split_ifs <;> decide))
        Finset.univ_nonempty
    have hprod_lhs : (∏ w : InfinitePlace K, ((w a.1) ^ 2) ^ (InfinitePlace.mult w)) =
        (|Algebra.norm ℚ a.1| : ℝ) ^ 2 := by
      have h1 := NumberField.InfinitePlace.prod_eq_abs_norm a.1
      have h2 : (∏ w : InfinitePlace K, (w a.1) ^ (InfinitePlace.mult w)) ^ 2 =
          (|Algebra.norm ℚ a.1| : ℝ) ^ 2 := by
        rw [h1, Rat.cast_abs]
      rw [← h2, ← Finset.prod_pow]
      refine Finset.prod_congr rfl fun w _ => by rw [← pow_mul, ← pow_mul, mul_comm]
    have hprod_rhs : (∏ w : InfinitePlace K, c₀ ^ (InfinitePlace.mult w)) =
        (FractionalIdeal.absNorm 𝔞.1 : ℝ) ^ 2 := by
      rw [Finset.prod_pow_eq_pow_sum, NumberField.InfinitePlace.sum_mult_eq]
      dsimp [c₀]
      rw [← Real.rpow_natCast, ← Real.rpow_mul ha_norm_pos.le]
      have hmul : (2 / n) * n = 2 := div_mul_cancel₀ 2 hn_pos.ne'
      change (FractionalIdeal.absNorm 𝔞.1 : ℝ) ^ ((2 / n) * n) = _
      rw [hmul, Real.rpow_two]
    rw [hprod_lhs, hprod_rhs] at hprod_lt
    have hge := abs_norm_ge_absNorm_of_mem K 𝔞 a.2.1 a.2.2
    rw [Rat.cast_abs] at hge
    have hge_sq : (FractionalIdeal.absNorm 𝔞.1 : ℝ) ^ 2 ≤ (|(Algebra.norm ℚ a.1 : ℝ)|) ^ 2 := by
      nlinarith
    linarith
  let M : ℝ := 1 + ∑' a : {a : K // a ∈ 𝔞.1 ∧ a ≠ 0},
    Real.exp (-Real.pi * ∑ w : InfinitePlace K, (InfinitePlace.mult w : ℝ) * (δ / 2) * (w a.1) ^ 2)
  have hM_sum : Summable (fun a : {a : K // a ∈ 𝔞.1 ∧ a ≠ 0} =>
      Real.exp (-Real.pi * ∑ w : InfinitePlace K, (InfinitePlace.mult w : ℝ) * (δ / 2) * (w a.1) ^ 2)) := by
    have hfull := summable_hecke_theta K 𝔞 (fun _ => δ / 2) (fun _ => half_pos hδ_pos)
    exact Summable.comp_injective hfull
      (i := fun a : {a : K // a ∈ 𝔞.1 ∧ a ≠ 0} => (⟨a.1, a.2.1⟩ : {a : K // a ∈ 𝔞.1}))
      (fun a b h => Subtype.ext (congrArg (fun z => z.1) h))
  have hM_pos : 0 < M := add_pos_of_pos_of_nonneg zero_lt_one (tsum_nonneg fun _ => (Real.exp_pos _).le)
  let c : ℝ := Real.pi * (δ / 2) * c₀
  have hc_pos : 0 < c := by positivity
  refine ⟨M, hM_pos, c, hc_pos, fun u hu x hx => ?_⟩
  have hx_icc : x ∈ Set.pi Set.univ (fun _ : Fin r => Set.Icc (0 : ℝ) 1) :=
    fun i _ => ⟨(hx i (Set.mem_univ _)).1, (hx i (Set.mem_univ _)).2.le⟩
  have hexp_ge_one : 1 ≤ Real.exp (u / n) := Real.one_le_exp (div_nonneg hu hn_pos.le)
  have hterm : ∀ a : {a : K // a ∈ 𝔞.1 ∧ a ≠ 0},
      Real.exp (-Real.pi * ∑ w : InfinitePlace K,
        (InfinitePlace.mult w : ℝ) *
          Real.exp (placeLog K (u - 2 * Real.log (idealScale K 𝔞), x) w) * (w a.1) ^ 2) ≤
      Real.exp (-c * Real.exp (u / n)) *
        Real.exp (-Real.pi * ∑ w : InfinitePlace K,
          (InfinitePlace.mult w : ℝ) * (δ / 2) * (w a.1) ^ 2) := by
    intro a
    rw [← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have hpl : ∀ w : InfinitePlace K,
        δ * Real.exp (u / n) ≤ Real.exp (placeLog K (u - 2 * Real.log (idealScale K 𝔞), x) w) := by
      intro w
      rw [show u - 2 * Real.log (idealScale K 𝔞) = -2 * Real.log (idealScale K 𝔞) + u by ring,
        placeLog_add_fst, Real.exp_add]
      exact mul_le_mul_of_nonneg_right (hδ_le w x hx_icc) (Real.exp_pos _).le
    have hsum1 : (δ * Real.exp (u / n)) *
        (∑ w : InfinitePlace K, (InfinitePlace.mult w : ℝ) * (w a.1) ^ 2) ≤
        ∑ w : InfinitePlace K, (InfinitePlace.mult w : ℝ) *
          Real.exp (placeLog K (u - 2 * Real.log (idealScale K 𝔞), x) w) * (w a.1) ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun w _ => ?_
      have h1 := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hpl w) (Nat.cast_nonneg (InfinitePlace.mult w))) (sq_nonneg (w a.1))
      linarith
    have hsum2 : (δ / 2) * Real.exp (u / n) * c₀ +
        (∑ w : InfinitePlace K, (InfinitePlace.mult w : ℝ) * (δ / 2) * (w a.1) ^ 2) ≤
        (δ * Real.exp (u / n)) * (∑ w : InfinitePlace K, (InfinitePlace.mult w : ℝ) * (w a.1) ^ 2) := by
      have hrewrite : (∑ w : InfinitePlace K, (InfinitePlace.mult w : ℝ) * (δ / 2) * (w a.1) ^ 2) =
          (δ / 2) * ∑ w : InfinitePlace K, (InfinitePlace.mult w : ℝ) * (w a.1) ^ 2 := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun w _ => by ring
      rw [hrewrite]
      set S := ∑ w : InfinitePlace K, (InfinitePlace.mult w : ℝ) * (w a.1) ^ 2
      have hS_ge : c₀ ≤ S := hsum_lb a
      have hS_nn : 0 ≤ S := le_trans hc₀_pos.le hS_ge
      have h1 : (δ / 2) * Real.exp (u / n) * c₀ ≤ (δ / 2) * Real.exp (u / n) * S :=
        mul_le_mul_of_nonneg_left hS_ge (by positivity)
      have h2 : (δ / 2) * S ≤ (δ / 2) * Real.exp (u / n) * S := by
        have hstep : δ / 2 ≤ (δ / 2) * Real.exp (u / n) := by
          simpa using mul_le_mul_of_nonneg_left hexp_ge_one (half_pos hδ_pos).le
        exact mul_le_mul_of_nonneg_right hstep hS_nn
      linarith
    have hcomb : c * Real.exp (u / n) +
        Real.pi * ∑ w : InfinitePlace K, (InfinitePlace.mult w : ℝ) * (δ / 2) * (w a.1) ^ 2 ≤
        Real.pi * ∑ w : InfinitePlace K, (InfinitePlace.mult w : ℝ) *
          Real.exp (placeLog K (u - 2 * Real.log (idealScale K 𝔞), x) w) * (w a.1) ^ 2 := by
      have h3 := mul_le_mul_of_nonneg_left (le_trans hsum2 hsum1) Real.pi_pos.le
      dsimp [c]
      linarith
    linarith
  have htsum_le : heckePsi K 𝔞 u x ≤
      ∑' a : {a : K // a ∈ 𝔞.1 ∧ a ≠ 0},
        Real.exp (-c * Real.exp (u / n)) *
          Real.exp (-Real.pi * ∑ w : InfinitePlace K, (InfinitePlace.mult w : ℝ) * (δ / 2) * (w a.1) ^ 2) := by
    refine Summable.tsum_le_tsum hterm ?_ (hM_sum.mul_left _)
    have hfull := summable_hecke_theta K 𝔞
      (fun w => Real.exp (placeLog K (u - 2 * Real.log (idealScale K 𝔞), x) w)) (fun _ => Real.exp_pos _)
    exact Summable.comp_injective hfull
      (i := fun a : {a : K // a ∈ 𝔞.1 ∧ a ≠ 0} => (⟨a.1, a.2.1⟩ : {a : K // a ∈ 𝔞.1}))
      (fun a b h => Subtype.ext (congrArg (fun z => z.1) h))
  rw [tsum_mul_left] at htsum_le
  have hleM : (∑' a : {a : K // a ∈ 𝔞.1 ∧ a ≠ 0},
      Real.exp (-Real.pi * ∑ w : InfinitePlace K, (InfinitePlace.mult w : ℝ) * (δ / 2) * (w a.1) ^ 2)) ≤ M := by
    dsimp [M]; linarith
  calc heckePsi K 𝔞 u x
      ≤ Real.exp (-c * Real.exp (u / n)) *
          ∑' a : {a : K // a ∈ 𝔞.1 ∧ a ≠ 0},
            Real.exp (-Real.pi * ∑ w : InfinitePlace K, (InfinitePlace.mult w : ℝ) * (δ / 2) * (w a.1) ^ 2) := htsum_le
    _ ≤ Real.exp (-c * Real.exp (u / n)) * M :=
          mul_le_mul_of_nonneg_left hleM (Real.exp_pos _).le
    _ = M * Real.exp (-c * Real.exp (u / n)) := mul_comm _ _

/-- The 1D fractional-part shift `t ↦ Int.fract (t + c)` preserves Lebesgue measure on `[0, 1)`. -/
private lemma measurePreserving_fract_add (c : ℝ) :
    MeasurePreserving (fun t : ℝ => Int.fract (t + c))
      (volume.restrict (Set.Ico (0 : ℝ) 1)) (volume.restrict (Set.Ico (0 : ℝ) 1)) := by
  let f : ℝ := Int.fract c
  have hf0 : 0 ≤ f := Int.fract_nonneg c
  have hf1 : f < 1 := Int.fract_lt_one c
  have hmeas : Measurable (fun t : ℝ => Int.fract (t + c)) :=
    measurable_fract.comp (measurable_id.add_const c)
  refine ⟨hmeas, ?_⟩
  ext s hs
  rw [Measure.map_apply hmeas hs, Measure.restrict_apply (hmeas hs), Measure.restrict_apply hs]
  have hsplit_ico : Set.Ico (0 : ℝ) 1 = Set.Ico 0 (1 - f) ∪ Set.Ico (1 - f) 1 :=
    (Set.Ico_union_Ico_eq_Ico (by linarith) (by linarith)).symm
  have hdisj_ico : Disjoint (Set.Ico (0 : ℝ) (1 - f)) (Set.Ico (1 - f) 1) :=
    Set.disjoint_left.mpr fun t h1 h2 => by linarith [h1.2, h2.1]
  have hsplit_s : s ∩ Set.Ico (0 : ℝ) 1 = (s ∩ Set.Ico f 1) ∪ (s ∩ Set.Ico 0 f) := by
    rw [← Set.inter_union_distrib_left, Set.union_comm, Set.Ico_union_Ico_eq_Ico hf0 hf1.le]
  have hdisj_s : Disjoint (s ∩ Set.Ico f 1) (s ∩ Set.Ico 0 f) :=
    Set.disjoint_left.mpr fun t h1 h2 => by linarith [h1.2.1, h2.2.2]
  have hpre1 : (fun t : ℝ => Int.fract (t + c)) ⁻¹' s ∩ Set.Ico 0 (1 - f) =
      (fun t => t + f) ⁻¹' (s ∩ Set.Ico f 1) := by
    ext t
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Ico]
    constructor
    · rintro ⟨ht, ht0, ht1⟩
      have hfr : Int.fract (t + c) = t + f := by
        rw [show t + c = (t + f) + (⌊c⌋ : ℤ) by dsimp [f]; rw [Int.fract]; ring,
          Int.fract_add_intCast, Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩]
      rw [hfr] at ht
      exact ⟨ht, by linarith, by linarith⟩
    · rintro ⟨ht, ht0, ht1⟩
      have hfr : Int.fract (t + c) = t + f := by
        rw [show t + c = (t + f) + (⌊c⌋ : ℤ) by dsimp [f]; rw [Int.fract]; ring,
          Int.fract_add_intCast, Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩]
      rw [hfr]
      exact ⟨ht, by linarith, by linarith⟩
  have hpre2 : (fun t : ℝ => Int.fract (t + c)) ⁻¹' s ∩ Set.Ico (1 - f) 1 =
      (fun t => t + (f - 1)) ⁻¹' (s ∩ Set.Ico 0 f) := by
    ext t
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Ico]
    constructor
    · rintro ⟨ht, ht0, ht1⟩
      have hfr : Int.fract (t + c) = t + (f - 1) := by
        rw [show t + c = (t + (f - 1)) + ((⌊c⌋ + 1 : ℤ) : ℝ) by
            dsimp [f]; rw [Int.fract]; push_cast; ring,
          Int.fract_add_intCast, Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩]
      rw [hfr] at ht
      exact ⟨ht, by linarith, by linarith⟩
    · rintro ⟨ht, ht0, ht1⟩
      have hfr : Int.fract (t + c) = t + (f - 1) := by
        rw [show t + c = (t + (f - 1)) + ((⌊c⌋ + 1 : ℤ) : ℝ) by
            dsimp [f]; rw [Int.fract]; push_cast; ring,
          Int.fract_add_intCast, Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩]
      rw [hfr]
      exact ⟨ht, by linarith, by linarith⟩
  conv_lhs =>
    rw [hsplit_ico, Set.inter_union_distrib_left,
      measure_union (hdisj_ico.mono Set.inter_subset_right Set.inter_subset_right)
        ((hmeas hs).inter measurableSet_Ico),
      hpre1, hpre2]
  rw [hsplit_s, measure_union hdisj_s (hs.inter measurableSet_Ico)]
  congr 1
  · exact (measurePreserving_add_right volume f).measure_preimage
      (hs.inter measurableSet_Ico).nullMeasurableSet
  · exact (measurePreserving_add_right volume (f - 1)).measure_preimage
      (hs.inter measurableSet_Ico).nullMeasurableSet

/-- Shift invariance of integration over `[0, 1)^r` for continuous `ℤ^r`-periodic functions. -/
private lemma integral_unitCube_add {r : ℕ} (f : (Fin r → ℝ) → ℝ)
    (hf : Continuous f)
    (hper : ∀ x (m : Fin r → ℤ), f (x + fun i => (m i : ℝ)) = f x)
    (v : Fin r → ℝ) :
    ∫ x in unitCube r, f (x + v) = ∫ x in unitCube r, f x := by
  have hmp : MeasurePreserving (fun (x : Fin r → ℝ) (i : Fin r) => Int.fract (x i + v i))
      (volume.restrict (unitCube r)) (volume.restrict (unitCube r)) := by
    have h1 := MeasureTheory.measurePreserving_pi
      (μ := fun _ : Fin r => volume.restrict (Set.Ico (0 : ℝ) 1))
      (ν := fun _ : Fin r => volume.restrict (Set.Ico (0 : ℝ) 1))
      (fun i => measurePreserving_fract_add (v i))
    have hvol : Measure.pi (fun _ : Fin r => volume.restrict (Set.Ico (0 : ℝ) 1)) =
        volume.restrict (unitCube r) := by
      rw [← Measure.restrict_pi_pi]
      rfl
    rw [hvol] at h1
    exact h1
  have hfeq : ∀ x : Fin r → ℝ, f (fun i => Int.fract (x i + v i)) = f (x + v) := by
    intro x
    have hvec : (fun i => Int.fract (x i + v i)) = (x + v) + fun i => ((-⌊x i + v i⌋ : ℤ) : ℝ) := by
      ext i; simp [Int.fract, sub_eq_add_neg]
    rw [hvec, hper]
  calc ∫ x in unitCube r, f (x + v)
      = ∫ x in unitCube r, f (fun i => Int.fract (x i + v i)) :=
          integral_congr_ae (Filter.Eventually.of_forall fun x => (hfeq x).symm)
    _ = ∫ x, f x ∂(Measure.map (fun (x : Fin r → ℝ) (i : Fin r) => Int.fract (x i + v i))
          (volume.restrict (unitCube r))) :=
          (integral_map hmp.measurable.aemeasurable hf.aestronglyMeasurable).symm
    _ = ∫ x in unitCube r, f x := by rw [hmp.map_eq]

/-- Reflection invariance of integration over `[0, 1)^r` for continuous `ℤ^r`-periodic functions. -/
private lemma integral_unitCube_neg {r : ℕ} (f : (Fin r → ℝ) → ℝ)
    (hf : Continuous f)
    (hper : ∀ x (m : Fin r → ℤ), f (x + fun i => (m i : ℝ)) = f x) :
    ∫ x in unitCube r, f (-x) = ∫ x in unitCube r, f x := by
  have hmp1 : ∀ _ : Fin r, MeasurePreserving (fun t : ℝ => 1 - t)
      (volume.restrict (Set.Ioo (0 : ℝ) 1)) (volume.restrict (Set.Ioo (0 : ℝ) 1)) := by
    intro _
    have hbase := Measure.measurePreserving_sub_left (volume : Measure ℝ) (1 : ℝ)
    have hpre : (fun t : ℝ => 1 - t) ⁻¹' Set.Ioo 0 1 = Set.Ioo 0 1 := by
      ext t; simp only [Set.mem_preimage, Set.mem_Ioo]; constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith
    have hmeas1 : Measurable (fun t : ℝ => 1 - t) := measurable_const.sub measurable_id
    refine ⟨hmeas1, ?_⟩
    ext s hs
    rw [Measure.map_apply hmeas1 hs, Measure.restrict_apply (hmeas1 hs),
      Measure.restrict_apply hs]
    conv_lhs => rw [← hpre, ← Set.preimage_inter]
    exact hbase.measure_preimage (hs.inter measurableSet_Ioo).nullMeasurableSet
  have hmp_ioo : MeasurePreserving (fun (x : Fin r → ℝ) (i : Fin r) => 1 - x i)
      (volume.restrict (Set.pi Set.univ (fun _ : Fin r => Set.Ioo (0 : ℝ) 1)))
      (volume.restrict (Set.pi Set.univ (fun _ : Fin r => Set.Ioo (0 : ℝ) 1))) := by
    have h1 := MeasureTheory.measurePreserving_pi
      (μ := fun _ : Fin r => volume.restrict (Set.Ioo (0 : ℝ) 1))
      (ν := fun _ : Fin r => volume.restrict (Set.Ioo (0 : ℝ) 1)) hmp1
    rw [← Measure.restrict_pi_pi] at h1
    exact h1
  have hae : (Set.pi Set.univ (fun _ : Fin r => Set.Ioo (0 : ℝ) 1) : Set (Fin r → ℝ)) =ᵐ[volume]
      unitCube r := by
    have hsub : Set.pi Set.univ (fun _ : Fin r => Set.Ioo (0 : ℝ) 1) ⊆ unitCube r :=
      fun x hx i _ => Set.Ioo_subset_Ico_self (hx i (Set.mem_univ _))
    have hvol_ioo : volume (Set.pi Set.univ (fun _ : Fin r => Set.Ioo (0 : ℝ) 1)) = 1 := by
      change Measure.pi (fun _ : Fin r => (volume : Measure ℝ))
        (Set.pi Set.univ fun _ => Set.Ioo (0 : ℝ) 1) = 1
      rw [Measure.pi_pi]; simp
    have hdiff : volume (unitCube r \ Set.pi Set.univ (fun _ : Fin r => Set.Ioo (0 : ℝ) 1)) = 0 := by
      rw [measure_sdiff hsub (MeasurableSet.univ_pi fun _ => measurableSet_Ioo).nullMeasurableSet
        (by rw [hvol_ioo]; exact ENNReal.one_ne_top), volume_unitCube, hvol_ioo, tsub_self]
    rw [MeasureTheory.ae_eq_set]
    exact ⟨by simp [Set.sdiff_eq_empty.mpr hsub], hdiff⟩
  rw [← setIntegral_congr_set hae, ← setIntegral_congr_set hae]
  have hfeq : ∀ x : Fin r → ℝ, f (fun i => 1 - x i) = f (-x) := by
    intro x
    have hvec : (fun i => 1 - x i) = (-x) + fun _ : Fin r => ((1 : ℤ) : ℝ) := by
      ext i; simp; ring
    rw [hvec, hper]
  calc ∫ x in Set.pi Set.univ (fun _ : Fin r => Set.Ioo (0 : ℝ) 1), f (-x)
      = ∫ x in Set.pi Set.univ (fun _ : Fin r => Set.Ioo (0 : ℝ) 1), f (fun i => 1 - x i) :=
          integral_congr_ae (Filter.Eventually.of_forall fun x => (hfeq x).symm)
    _ = ∫ x, f x ∂(Measure.map (fun (x : Fin r → ℝ) (i : Fin r) => 1 - x i)
          (volume.restrict (Set.pi Set.univ (fun _ : Fin r => Set.Ioo (0 : ℝ) 1)))) :=
          (integral_map hmp_ioo.measurable.aemeasurable hf.aestronglyMeasurable).symm
    _ = ∫ x in Set.pi Set.univ (fun _ : Fin r => Set.Ioo (0 : ℝ) 1), f x := by rw [hmp_ioo.map_eq]

/-- The unit-cube average of `heckePsi K 𝔞 u x`. -/
private noncomputable def thetaAvg (K : Type*) [Field K] [NumberField K]
    (𝔞 : (FractionalIdeal (𝓞 K)⁰ K)ˣ) (u : ℝ) : ℝ :=
  ∫ x in unitCube (NumberField.Units.rank K), heckePsi K 𝔞 u x

private lemma thetaAvg_nonneg (K : Type*) [Field K] [NumberField K]
    (𝔞 : (FractionalIdeal (𝓞 K)⁰ K)ˣ) (u : ℝ) :
    0 ≤ thetaAvg K 𝔞 u :=
  setIntegral_nonneg (measurableSet_unitCube _) fun x _ => heckePsi_nonneg K 𝔞 u x

private lemma isFiniteMeasure_unitCube (r : ℕ) :
    IsFiniteMeasure (volume.restrict (unitCube r)) :=
  ⟨by rw [Measure.restrict_apply_univ, volume_unitCube]; exact ENNReal.one_lt_top⟩

private lemma unitCube_subset_closedBall (r : ℕ) :
    unitCube r ⊆ Metric.closedBall (0 : Fin r → ℝ) 1 := by
  intro x hx
  rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
  intro i
  rw [Real.norm_eq_abs, abs_le]
  have hi := hx i (Set.mem_univ i)
  exact ⟨by linarith [hi.1], hi.2.le⟩

private lemma integrableOn_unitCube_of_continuous {r : ℕ} {f : (Fin r → ℝ) → ℝ}
    (hf : Continuous f) : IntegrableOn f (unitCube r) volume := by
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : Fin r → ℝ) 1).exists_bound_of_continuousOn
    hf.continuousOn
  have hconst : IntegrableOn (fun _ : Fin r → ℝ => M) (unitCube r) volume :=
    integrableOn_const (by rw [volume_unitCube]; exact ENNReal.one_ne_top)
  refine hconst.mono' hf.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem (measurableSet_unitCube r)] with x hx
  exact hM x (unitCube_subset_closedBall r hx)

private lemma continuous_snd_of_prod {X : Type*} [TopologicalSpace X] {f : ℝ × X → ℝ}
    (hf : Continuous f) (u : ℝ) : Continuous (fun x : X => f (u, x)) :=
  hf.comp (continuous_const.prodMk continuous_id)

private lemma continuous_heckePsi_snd (K : Type*) [Field K] [NumberField K]
    (𝔞 : (FractionalIdeal (𝓞 K)⁰ K)ˣ) (u : ℝ) :
    Continuous (fun x : Fin (NumberField.Units.rank K) → ℝ => heckePsi K 𝔞 u x) :=
  continuous_snd_of_prod (continuous_heckePsi K 𝔞) u

private lemma integrableOn_heckePsi_unitCube (K : Type*) [Field K] [NumberField K]
    (𝔞 : (FractionalIdeal (𝓞 K)⁰ K)ˣ) (u : ℝ) :
    IntegrableOn (fun x => heckePsi K 𝔞 u x) (unitCube (NumberField.Units.rank K)) volume :=
  integrableOn_unitCube_of_continuous (continuous_heckePsi_snd K 𝔞 u)

private lemma continuous_thetaAvg (K : Type*) [Field K] [NumberField K]
    (𝔞 : (FractionalIdeal (𝓞 K)⁰ K)ˣ) : Continuous (thetaAvg K 𝔞) := by
  have : IsFiniteMeasure (volume.restrict (unitCube (NumberField.Units.rank K))) :=
    isFiniteMeasure_unitCube _
  rw [continuous_iff_continuousAt]
  intro u₀
  let Kset : Set (ℝ × (Fin (NumberField.Units.rank K) → ℝ)) :=
    Metric.closedBall u₀ 1 ×ˢ Metric.closedBall (0 : Fin (NumberField.Units.rank K) → ℝ) 1
  have hcomp : IsCompact Kset := (isCompact_closedBall u₀ 1).prod (isCompact_closedBall 0 1)
  obtain ⟨M, hM⟩ := hcomp.exists_bound_of_continuousOn (continuous_heckePsi K 𝔞).continuousOn
  refine continuousAt_of_dominated
    (μ := volume.restrict (unitCube (NumberField.Units.rank K)))
    (bound := fun _ => M) ?_ ?_ ?_ ?_
  · exact Filter.Eventually.of_forall fun u =>
      ((continuous_heckePsi K 𝔞).comp
        (Continuous.prodMk continuous_const continuous_id)).aestronglyMeasurable
  · filter_upwards [Metric.closedBall_mem_nhds u₀ zero_lt_one] with u hu
    filter_upwards [ae_restrict_mem (measurableSet_unitCube _)] with x hx
    exact hM (u, x) ⟨hu, unitCube_subset_closedBall _ hx⟩
  · exact integrable_const M
  · filter_upwards with x
    exact ((continuous_heckePsi K 𝔞).comp
      (Continuous.prodMk continuous_id continuous_const)).continuousAt

private lemma thetaAvg_le_exp (K : Type*) [Field K] [NumberField K]
    (𝔞 : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
    ∃ M > 0, ∃ c > 0, ∀ u : ℝ, 0 ≤ u →
      thetaAvg K 𝔞 u ≤ M * Real.exp (-c * Real.exp (u / (Module.finrank ℚ K : ℝ))) := by
  obtain ⟨M, hM, c, hc, hle⟩ := heckePsi_le_exp K 𝔞
  refine ⟨M, hM, c, hc, fun u hu => ?_⟩
  calc thetaAvg K 𝔞 u
      ≤ ∫ _ in unitCube (NumberField.Units.rank K),
          M * Real.exp (-c * Real.exp (u / (Module.finrank ℚ K : ℝ))) :=
        setIntegral_mono_on (integrableOn_heckePsi_unitCube K 𝔞 u)
          (integrableOn_const (by rw [volume_unitCube]; exact ENNReal.one_ne_top))
          (measurableSet_unitCube _) (fun x hx => hle u hu x hx)
    _ = M * Real.exp (-c * Real.exp (u / (Module.finrank ℚ K : ℝ))) := by
        rw [setIntegral_const, smul_eq_mul, Measure.real, volume_unitCube, ENNReal.toReal_one, one_mul]

private lemma one_add_thetaAvg_eq (K : Type*) [Field K] [NumberField K]
    (𝔞 : (FractionalIdeal (𝓞 K)⁰ K)ˣ) (u : ℝ) :
    1 + thetaAvg K 𝔞 u =
      Real.exp (-u / 2) * (1 + thetaAvg K (dualUnit K 𝔞) (-u)) := by
  have : IsFiniteMeasure (volume.restrict (unitCube (NumberField.Units.rank K))) :=
    isFiniteMeasure_unitCube _
  have h1 : (1 : ℝ) = ∫ _ in unitCube (NumberField.Units.rank K), (1 : ℝ) := by
    rw [setIntegral_const, smul_eq_mul, Measure.real, volume_unitCube, ENNReal.toReal_one, mul_one]
  have hL : 1 + thetaAvg K 𝔞 u =
      ∫ x in unitCube (NumberField.Units.rank K), (1 + heckePsi K 𝔞 u x) := by
    rw [integral_add (integrable_const (1 : ℝ)) (integrableOn_heckePsi_unitCube K 𝔞 u), ← h1]
    rfl
  have hcont_dual : Continuous (fun x => heckePsi K (dualUnit K 𝔞) (-u) x) :=
    continuous_heckePsi_snd K (dualUnit K 𝔞) (-u)
  have hint_neg : IntegrableOn (fun x => heckePsi K (dualUnit K 𝔞) (-u) (-x))
      (unitCube (NumberField.Units.rank K)) volume :=
    integrableOn_unitCube_of_continuous (hcont_dual.comp continuous_neg)
  have hR : Real.exp (-u / 2) * (1 + thetaAvg K (dualUnit K 𝔞) (-u)) =
      ∫ x in unitCube (NumberField.Units.rank K),
        Real.exp (-u / 2) * (1 + heckePsi K (dualUnit K 𝔞) (-u) (-x)) := by
    rw [integral_const_mul]
    congr 1
    rw [integral_add (integrable_const (1 : ℝ)) hint_neg, ← h1,
      integral_unitCube_neg _ hcont_dual (heckePsi_add_int K (dualUnit K 𝔞) (-u))]
    rfl
  rw [hL, hR]
  exact setIntegral_congr_fun (measurableSet_unitCube _) fun x _ => one_add_heckePsi_eq K 𝔞 u x

private lemma placeLog_mul_shift (K : Type*) [Field K] [NumberField K]
    (𝔞 𝔟 : (FractionalIdeal (𝓞 K)⁰ K)ˣ) (α : Kˣ)
    (h𝔞_eq : 𝔞.1 = FractionalIdeal.spanSingleton (𝓞 K)⁰ (α : K) * 𝔟.1) (u : ℝ) :
    ∃ xα : Fin (NumberField.Units.rank K) → ℝ,
      ∀ (x : Fin (NumberField.Units.rank K) → ℝ) (w : InfinitePlace K),
        Real.exp (placeLog K (u - 2 * Real.log (idealScale K 𝔞), x) w) * (w (α : K)) ^ 2 =
          Real.exp (placeLog K (u - 2 * Real.log (idealScale K 𝔟), x + xα) w) := by
  have hnorm_pos : (0 : ℝ) < |(Algebra.norm ℚ (α : K) : ℝ)| := by
    have hq : Algebra.norm ℚ (α : K) ≠ 0 := (Algebra.norm_ne_zero_iff (R := ℚ)).mpr α.ne_zero
    exact abs_pos.mpr (Rat.cast_ne_zero.mpr hq)
  have hscale : idealScale K 𝔞 = |(Algebra.norm ℚ (α : K) : ℝ)| * idealScale K 𝔟 := by
    unfold idealScale
    rw [h𝔞_eq, map_mul, FractionalIdeal.absNorm_span_singleton]
    push_cast
    ring
  let n : ℝ := (Module.finrank ℚ K : ℝ)
  have hn_pos : 0 < n := Nat.cast_pos.mpr Module.finrank_pos
  let xα : Fin (NumberField.Units.rank K) → ℝ :=
    (unitLogEquiv K).symm (fun w =>
      2 * ((InfinitePlace.mult w.1 : ℝ) *
        (Real.log (w.1 (α : K)) - Real.log |(Algebra.norm ℚ (α : K) : ℝ)| / n)))
  refine ⟨xα, fun x w => ?_⟩
  have hw_pos : 0 < w (α : K) := InfinitePlace.pos_iff.mpr α.ne_zero
  rw [show (w (α : K)) ^ 2 = Real.exp (2 * Real.log (w (α : K))) by
      rw [show 2 * Real.log (w (α : K)) = Real.log ((w (α : K)) ^ 2) by rw [Real.log_pow]; ring,
        Real.exp_log (sq_pos_of_pos hw_pos)],
    ← Real.exp_add]
  congr 1
  have hlog_scale : Real.log (idealScale K 𝔞) =
      Real.log |(Algebra.norm ℚ (α : K) : ℝ)| + Real.log (idealScale K 𝔟) := by
    rw [hscale, Real.log_mul hnorm_pos.ne' (idealScale_pos K 𝔟).ne']
  have hpair : (u - 2 * Real.log (idealScale K 𝔞), x) =
      (u - 2 * Real.log (idealScale K 𝔟), x) + (-2 * Real.log |(Algebra.norm ℚ (α : K) : ℝ)|, 0) := by
    refine Prod.ext ?_ (by simp)
    dsimp only [Prod.fst_add]
    linarith
  have hpair2 : (u - 2 * Real.log (idealScale K 𝔟), x + xα) =
      (u - 2 * Real.log (idealScale K 𝔟), x) + (0, xα) := by
    refine Prod.ext (by simp) rfl
  rw [hpair, hpair2, map_add, map_add, Pi.add_apply, Pi.add_apply, add_assoc]
  congr 1
  classical
  have hmult_ne : (InfinitePlace.mult w : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (by rw [InfinitePlace.mult]; split_ifs <;> decide)
  have hleft : placeLog K (-2 * Real.log |(Algebra.norm ℚ (α : K) : ℝ)|, 0) w =
      -2 * Real.log |(Algebra.norm ℚ (α : K) : ℝ)| / n := by
    change (if h : w = w0 K then _ else _) = _
    simp [n]
  rw [hleft]
  change -2 * Real.log |(Algebra.norm ℚ (α : K) : ℝ)| / n + 2 * Real.log (w (α : K)) =
    if h : w = w0 K then
      0 / n - (∑ v : {v : InfinitePlace K // v ≠ w0 K}, unitLogEquiv K xα v) /
        (InfinitePlace.mult (w0 K) : ℝ)
    else 0 / n + unitLogEquiv K xα ⟨w, h⟩ / (InfinitePlace.mult w : ℝ)
  split_ifs with hw
  · subst hw
    simp only [zero_div, zero_sub]
    have hsum_log : (∑ v : InfinitePlace K, (InfinitePlace.mult v : ℝ) * Real.log (v (α : K))) =
        Real.log |(Algebra.norm ℚ (α : K) : ℝ)| := by
      have h1 := NumberField.InfinitePlace.prod_eq_abs_norm (α : K)
      have h2 := congrArg Real.log h1
      rw [Real.log_prod (fun v _ => pow_ne_zero _ (InfinitePlace.pos_iff.mpr α.ne_zero).ne')] at h2
      simp_rw [Real.log_pow] at h2
      rw [Rat.cast_abs] at h2
      exact h2
    have hsum_xα : (∑ v : {v : InfinitePlace K // v ≠ w0 K}, unitLogEquiv K xα v) =
        2 * (Real.log |(Algebra.norm ℚ (α : K) : ℝ)| -
          (InfinitePlace.mult (w0 K) : ℝ) * Real.log (w0 K (α : K)) -
          (n - (InfinitePlace.mult (w0 K) : ℝ)) * (Real.log |(Algebra.norm ℚ (α : K) : ℝ)| / n)) := by
      have hy : ∀ v : {v : InfinitePlace K // v ≠ w0 K}, unitLogEquiv K xα v =
          2 * ((InfinitePlace.mult v.1 : ℝ) *
            (Real.log (v.1 (α : K)) - Real.log |(Algebra.norm ℚ (α : K) : ℝ)| / n)) := by
        intro v; dsimp [xα]; rw [LinearEquiv.apply_symm_apply]
      simp_rw [hy, ← Finset.mul_sum]
      congr 1
      have hsplit1 := Fintype.sum_eq_add_sum_subtype_ne
        (fun v : InfinitePlace K => (InfinitePlace.mult v : ℝ) * Real.log (v (α : K))) (w0 K)
      have hsplit2 := Fintype.sum_eq_add_sum_subtype_ne
        (fun v : InfinitePlace K => (InfinitePlace.mult v : ℝ)) (w0 K)
      rw [sum_mult_eq_finrank K] at hsplit2
      have hsub : (∑ v : {v : InfinitePlace K // v ≠ w0 K},
          (InfinitePlace.mult v.1 : ℝ) * (Real.log (v.1 (α : K)) - Real.log |(Algebra.norm ℚ (α : K) : ℝ)| / n)) =
          (∑ v : {v : InfinitePlace K // v ≠ w0 K}, (InfinitePlace.mult v.1 : ℝ) * Real.log (v.1 (α : K))) -
          (∑ v : {v : InfinitePlace K // v ≠ w0 K}, (InfinitePlace.mult v.1 : ℝ)) *
            (Real.log |(Algebra.norm ℚ (α : K) : ℝ)| / n) := by
        simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
      rw [hsub]
      have hA : (∑ v : {v : InfinitePlace K // v ≠ w0 K},
          (InfinitePlace.mult v.1 : ℝ) * Real.log (v.1 (α : K))) =
          Real.log |(Algebra.norm ℚ (α : K) : ℝ)| -
            (InfinitePlace.mult (w0 K) : ℝ) * Real.log (w0 K (α : K)) := by linarith
      have hB : (∑ v : {v : InfinitePlace K // v ≠ w0 K}, (InfinitePlace.mult v.1 : ℝ)) =
          n - (InfinitePlace.mult (w0 K) : ℝ) := by linarith
      rw [hA, hB]
    rw [hsum_xα]
    field_simp [hn_pos.ne', hmult_ne]
    ring
  · simp only [zero_div, zero_add]
    have hy : unitLogEquiv K xα ⟨w, hw⟩ =
        2 * ((InfinitePlace.mult w : ℝ) *
          (Real.log (w (α : K)) - Real.log |(Algebra.norm ℚ (α : K) : ℝ)| / n)) := by
      dsimp [xα]; rw [LinearEquiv.apply_symm_apply]
    rw [hy]
    field_simp [hn_pos.ne', hmult_ne]
    ring

private lemma heckePsi_eq_shift_of_mul (K : Type*) [Field K] [NumberField K]
    (𝔞 𝔟 : (FractionalIdeal (𝓞 K)⁰ K)ˣ) (α : Kˣ)
    (h𝔞_eq : 𝔞.1 = FractionalIdeal.spanSingleton (𝓞 K)⁰ (α : K) * 𝔟.1) (u : ℝ) :
    ∃ xα : Fin (NumberField.Units.rank K) → ℝ,
      ∀ x : Fin (NumberField.Units.rank K) → ℝ,
        heckePsi K 𝔞 u x = heckePsi K 𝔟 u (x + xα) := by
  obtain ⟨xα, hpl_shift⟩ := placeLog_mul_shift K 𝔞 𝔟 α h𝔞_eq u
  refine ⟨xα, fun x => ?_⟩
  let e : {b : K // b ∈ 𝔟.1 ∧ b ≠ 0} ≃ {a : K // a ∈ 𝔞.1 ∧ a ≠ 0} :=
    { toFun := fun b => ⟨(α : K) * b.1,
        ⟨by
          rw [h𝔞_eq]
          exact FractionalIdeal.mul_mem_mul (FractionalIdeal.mem_spanSingleton_self _ _) b.2.1,
        mul_ne_zero α.ne_zero b.2.2⟩⟩
      invFun := fun a => ⟨(α⁻¹ : Kˣ) * a.1,
        ⟨by
          have ha' : a.1 ∈ FractionalIdeal.spanSingleton (𝓞 K)⁰ (α : K) * 𝔟.1 :=
            h𝔞_eq ▸ a.2.1
          have hinv : FractionalIdeal.spanSingleton (𝓞 K)⁰ ((α⁻¹ : Kˣ) : K) *
              (FractionalIdeal.spanSingleton (𝓞 K)⁰ (α : K) * 𝔟.1) = 𝔟.1 := by
            rw [← mul_assoc, FractionalIdeal.spanSingleton_mul_spanSingleton,
              Units.inv_mul, FractionalIdeal.spanSingleton_one, one_mul]
          rw [← hinv]
          exact FractionalIdeal.mul_mem_mul (FractionalIdeal.mem_spanSingleton_self _ _) ha',
        mul_ne_zero α⁻¹.ne_zero a.2.2⟩⟩
      left_inv := fun b => by ext; simp
      right_inv := fun a => by ext; simp }
  unfold heckePsi
  rw [← e.tsum_eq]
  refine tsum_congr fun b => ?_
  congr 2
  refine Finset.sum_congr rfl fun w _ => ?_
  change (InfinitePlace.mult w : ℝ) *
      Real.exp (placeLog K (u - 2 * Real.log (idealScale K 𝔞), x) w) *
      (w ((α : K) * b.1)) ^ 2 = _
  rw [map_mul, mul_pow, ← hpl_shift x w]
  ring

private lemma thetaAvg_eq_of_exists_mul (K : Type*) [Field K] [NumberField K]
    (𝔞 𝔟 : (FractionalIdeal (𝓞 K)⁰ K)ˣ)
    (hcls : ∃ α : Kˣ, 𝔞.1 = FractionalIdeal.spanSingleton (𝓞 K)⁰ (α : K) * 𝔟.1) (u : ℝ) :
    thetaAvg K 𝔞 u = thetaAvg K 𝔟 u := by
  rcases hcls with ⟨α, h𝔞_eq⟩
  obtain ⟨xα, hpsi_eq⟩ := heckePsi_eq_shift_of_mul K 𝔞 𝔟 α h𝔞_eq u
  unfold thetaAvg
  simp_rw [hpsi_eq]
  have hcont_b : Continuous (fun x => heckePsi K 𝔟 u x) :=
    continuous_heckePsi_snd K 𝔟 u
  exact integral_unitCube_add (fun x => heckePsi K 𝔟 u x) hcont_b (heckePsi_add_int K 𝔟 u) xα

/-- The positive half-line Mellin integral `J_plus K 𝔞 s = ∫_0^∞ thetaAvg(u) e^{u s / 2} du`. -/
private noncomputable def J_plus (K : Type*) [Field K] [NumberField K]
    (𝔞 : (FractionalIdeal (𝓞 K)⁰ K)ˣ) (s : ℂ) : ℂ :=
  ∫ u in Set.Ioi (0 : ℝ), (thetaAvg K 𝔞 u : ℂ) * cexp ((u : ℂ) * s / 2)

private lemma integrableOn_superexp_Ioi {c n a : ℝ} (hc : 0 < c) (hn : 0 < n) :
    IntegrableOn (fun u : ℝ => (1 + u) * Real.exp (a * u - c * Real.exp (u / n)))
      (Set.Ioi (0 : ℝ)) volume := by
  have hcont : Continuous (fun u : ℝ => (1 + u) * Real.exp (a * u - c * Real.exp (u / n))) := by
    fun_prop
  have htail : ∃ U : ℝ, 0 ≤ U ∧ ∀ u ≥ U,
      (1 + u) * Real.exp (a * u - c * Real.exp (u / n)) ≤ Real.exp (-u) := by
    have htend : Tendsto (fun u : ℝ => c * Real.exp (u / n) - (|a| + 2) * u - u) atTop atTop := by
      have h1 : Tendsto (fun t : ℝ => Real.exp t / t) atTop atTop := by
        simpa using Real.tendsto_exp_div_pow_atTop 1
      have h2 : Tendsto (fun u : ℝ => u / n) atTop atTop :=
        tendsto_id.atTop_div_const hn
      have h3 : Tendsto (fun u : ℝ => c * (Real.exp (u / n) / (u / n)) - (|a| + 3) * n) atTop atTop :=
        (Tendsto.const_mul_atTop hc (h1.comp h2)).atTop_add tendsto_const_nhds
      rw [Filter.tendsto_atTop_atTop] at h3 ⊢
      intro b
      obtain ⟨U, hU⟩ := h3 (max b 1 * n)
      refine ⟨max U 1, fun u hu => ?_⟩
      have hu1 : 1 ≤ u := le_trans (le_max_right _ _) hu
      have huU : U ≤ u := le_trans (le_max_left _ _) hu
      have hval := hU u huU
      have hun_pos : 0 < u / n := div_pos (by linarith) hn
      have hmul : (max b 1 * n) * (u / n) ≤ (c * (Real.exp (u / n) / (u / n)) - (|a| + 3) * n) * (u / n) :=
        mul_le_mul_of_nonneg_right hval hun_pos.le
      have hsimp1 : (c * (Real.exp (u / n) / (u / n)) - (|a| + 3) * n) * (u / n) =
          c * Real.exp (u / n) - (|a| + 2) * u - u := by
        field_simp [hn.ne', (by linarith : u ≠ 0)]
        ring
      have hsimp2 : (max b 1 * n) * (u / n) = max b 1 * u := by field_simp [hn.ne']
      rw [hsimp1, hsimp2] at hmul
      have hb_le : b ≤ max b 1 * u := by
        have hmb : 1 ≤ max b 1 := le_max_right _ _
        nlinarith [le_max_left b 1]
      linarith
    obtain ⟨U0, hU0⟩ := (Filter.tendsto_atTop_atTop.mp htend) 0
    refine ⟨max U0 0, le_max_right _ _, fun u hu => ?_⟩
    have hu0 : 0 ≤ u := le_trans (le_max_right _ _) hu
    have huU : U0 ≤ u := le_trans (le_max_left _ _) hu
    have hdom := hU0 u huU
    have h1u : 1 + u ≤ Real.exp u := by linarith [Real.add_one_le_exp u]
    have hle1 : (1 + u) * Real.exp (a * u - c * Real.exp (u / n)) ≤
        Real.exp (u + (a * u - c * Real.exp (u / n))) := by
      rw [Real.exp_add]
      exact mul_le_mul_of_nonneg_right h1u (Real.exp_pos _).le
    refine le_trans hle1 (Real.exp_le_exp.mpr ?_)
    have ha_le : a * u ≤ |a| * u := mul_le_mul_of_nonneg_right (le_abs_self a) hu0
    linarith
  obtain ⟨U, hU0, hU⟩ := htail
  have hint_mid : IntegrableOn (fun u : ℝ => (1 + u) * Real.exp (a * u - c * Real.exp (u / n)))
      (Set.Ioc 0 U) volume :=
    (hcont.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
  have hint_tail : IntegrableOn (fun u : ℝ => (1 + u) * Real.exp (a * u - c * Real.exp (u / n)))
      (Set.Ioi U) volume := by
    have hexp_int : IntegrableOn (fun u : ℝ => Real.exp (-u)) (Set.Ioi U) volume := by
      simpa [neg_mul, one_mul] using integrableOn_exp_mul_Ioi (a := -1) (by norm_num) U
    refine hexp_int.mono' hcont.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have huU : U < u := hu
    rw [Real.norm_of_nonneg (mul_nonneg (by linarith) (Real.exp_pos _).le)]
    exact hU u huU.le
  have hunion : Set.Ioi (0 : ℝ) = Set.Ioc 0 U ∪ Set.Ioi U := (Set.Ioc_union_Ioi_eq_Ioi hU0).symm
  rw [hunion]
  exact hint_mid.union hint_tail

private lemma differentiable_J_plus (K : Type*) [Field K] [NumberField K]
    (𝔞 : (FractionalIdeal (𝓞 K)⁰ K)ˣ) : Differentiable ℂ (J_plus K 𝔞) := by
  intro s₀
  obtain ⟨M, hM, c, hc, hle⟩ := thetaAvg_le_exp K 𝔞
  let n : ℝ := (Module.finrank ℚ K : ℝ)
  have hn : 0 < n := Nat.cast_pos.mpr Module.finrank_pos
  let R : ℝ := (|s₀.re| + 1) / 2
  let bound : ℝ → ℝ := fun u => M * ((1 + u) * Real.exp (R * u - c * Real.exp (u / n)))
  have hbound_int : IntegrableOn bound (Set.Ioi (0 : ℝ)) volume :=
    (integrableOn_superexp_Ioi hc hn (a := R)).const_mul M
  have hF_int : IntegrableOn (fun u : ℝ => (thetaAvg K 𝔞 u : ℂ) * cexp ((u : ℂ) * s₀ / 2))
      (Set.Ioi (0 : ℝ)) volume := by
    refine hbound_int.mono'
      (((Complex.continuous_ofReal.comp (continuous_thetaAvg K 𝔞)).mul
        (Complex.continuous_exp.comp
          ((Complex.continuous_ofReal.mul continuous_const).div_const _))).aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have hu0 : 0 < u := hu
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (thetaAvg_nonneg K 𝔞 u), Complex.norm_exp]
    have hre : ((u : ℂ) * s₀ / 2).re = u * s₀.re / 2 := by
      simp [div_ofNat_re]
    rw [hre]
    have h1 : thetaAvg K 𝔞 u ≤ M * Real.exp (-c * Real.exp (u / n)) := hle u hu0.le
    have h2 : Real.exp (u * s₀.re / 2) ≤ Real.exp (R * u) := by
      refine Real.exp_le_exp.mpr ?_
      have : s₀.re ≤ |s₀.re| + 1 := by linarith [le_abs_self s₀.re]
      dsimp [R]
      nlinarith [hu0.le]
    have h3 : 1 ≤ 1 + u := by linarith [hu0.le]
    dsimp [bound]
    rw [sub_eq_add_neg, Real.exp_add]
    have h4 : thetaAvg K 𝔞 u * Real.exp (u * s₀.re / 2) ≤
        M * Real.exp (-c * Real.exp (u / n)) * Real.exp (R * u) :=
      mul_le_mul h1 h2 (Real.exp_pos _).le (by positivity)
    have h5 : M * Real.exp (-c * Real.exp (u / n)) * Real.exp (R * u) ≤
        M * ((1 + u) * (Real.exp (R * u) * Real.exp (-(c * Real.exp (u / n))))) := by
      rw [show -(c * Real.exp (u / n)) = -c * Real.exp (u / n) by ring]
      have hpos : 0 ≤ M * Real.exp (-c * Real.exp (u / n)) * Real.exp (R * u) := by positivity
      have := mul_le_mul_of_nonneg_left h3 hpos
      linarith
    exact h4.trans h5
  have hdiff := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume.restrict (Set.Ioi (0 : ℝ)))
    (F := fun (s : ℂ) (u : ℝ) => (thetaAvg K 𝔞 u : ℂ) * cexp ((u : ℂ) * s / 2))
    (F' := fun (s : ℂ) (u : ℝ) => (thetaAvg K 𝔞 u : ℂ) * ((u : ℂ) / 2 * cexp ((u : ℂ) * s / 2)))
    (s := Metric.ball s₀ 1) (x₀ := s₀) (bound := bound)
    (Metric.ball_mem_nhds s₀ zero_lt_one)
    (Filter.Eventually.of_forall fun s =>
      ((Complex.continuous_ofReal.comp (continuous_thetaAvg K 𝔞)).mul
        (Complex.continuous_exp.comp
          ((Complex.continuous_ofReal.mul continuous_const).div_const _))).aestronglyMeasurable)
    hF_int
    (((Complex.continuous_ofReal.comp (continuous_thetaAvg K 𝔞)).mul
      ((Complex.continuous_ofReal.div_const _).mul
        (Complex.continuous_exp.comp
          ((Complex.continuous_ofReal.mul continuous_const).div_const _)))).aestronglyMeasurable)
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu s hs
      have hu0 : 0 < u := hu
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (thetaAvg_nonneg K 𝔞 u),
        norm_div, Complex.norm_real, Real.norm_of_nonneg hu0.le, Complex.norm_ofNat, Complex.norm_exp]
      have hre : ((u : ℂ) * s / 2).re = u * s.re / 2 := by simp [div_ofNat_re]
      rw [hre]
      have hs_re : s.re ≤ |s₀.re| + 1 := by
        have hdist : |s.re - s₀.re| ≤ ‖s - s₀‖ := by
          simpa [Complex.sub_re] using Complex.abs_re_le_norm (s - s₀)
        have hlt : ‖s - s₀‖ < 1 := by simpa [dist_eq_norm] using hs
        linarith [(abs_le.mp (hdist.trans hlt.le)).2, le_abs_self s₀.re]
      have h1 : thetaAvg K 𝔞 u ≤ M * Real.exp (-c * Real.exp (u / n)) := hle u hu0.le
      have h2 : u / 2 ≤ 1 + u := by linarith [hu0.le]
      have h3 : Real.exp (u * s.re / 2) ≤ Real.exp (R * u) := by
        refine Real.exp_le_exp.mpr ?_; dsimp [R]; nlinarith [hu0.le]
      dsimp [bound]
      rw [sub_eq_add_neg, Real.exp_add, show -(c * Real.exp (u / n)) = -c * Real.exp (u / n) by ring]
      have h4 : thetaAvg K 𝔞 u * ((u / 2) * Real.exp (u * s.re / 2)) ≤
          (M * Real.exp (-c * Real.exp (u / n))) * ((1 + u) * Real.exp (R * u)) :=
        mul_le_mul h1 (mul_le_mul h2 h3 (Real.exp_pos _).le (by linarith [hu0.le]))
          (mul_nonneg (by linarith [hu0.le]) (Real.exp_pos _).le) (by positivity)
      linarith)
    hbound_int
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u _ s _
      have hlin : HasDerivAt (fun z : ℂ => (u : ℂ) * z / 2) ((u : ℂ) / 2) s := by
        simpa [mul_div_assoc] using ((hasDerivAt_id s).const_mul (u : ℂ)).div_const (2 : ℂ)
      have hexp := hlin.cexp
      simpa [mul_comm, mul_left_comm, mul_assoc] using hexp.const_mul (thetaAvg K 𝔞 u : ℂ))
  exact hdiff.2.differentiableAt

/- ### Section 3C: Real Mellin Unfolding via `lintegral` and Ideal Orbits -/

private lemma integrable_exp_gamma {c a : ℝ} (hc : 0 < c) (ha : 0 < a) :
    Integrable (fun t : ℝ => Real.exp (-c * Real.exp t) * Real.exp (t * a)) volume := by
  have hcont : Continuous (fun t : ℝ => Real.exp (-c * Real.exp t) * Real.exp (t * a)) := by
    fun_prop
  have hle_iic : IntegrableOn (fun t : ℝ => Real.exp (-c * Real.exp t) * Real.exp (t * a))
      (Set.Iic (0 : ℝ)) volume := by
    have hdom : IntegrableOn (fun t : ℝ => Real.exp (a * t)) (Set.Iic (0 : ℝ)) volume :=
      integrableOn_exp_mul_Iic ha 0
    refine hdom.mono' hcont.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Iic] with t _
    rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)]
    have h1 : Real.exp (-c * Real.exp t) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [Real.exp_pos t])
    have h2 : Real.exp (t * a) = Real.exp (a * t) := by rw [mul_comm]
    rw [h2]
    exact mul_le_of_le_one_left (Real.exp_pos _).le h1
  have hle_ioi : IntegrableOn (fun t : ℝ => Real.exp (-c * Real.exp t) * Real.exp (t * a))
      (Set.Ioi (0 : ℝ)) volume := by
    have hdom := integrableOn_superexp_Ioi hc zero_lt_one (a := a)
    refine hdom.mono' hcont.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht0 : 0 < t := ht
    rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)]
    rw [div_one, sub_eq_add_neg, Real.exp_add, show -(c * Real.exp t) = -c * Real.exp t by ring,
      show t * a = a * t by ring, mul_comm (Real.exp (-c * Real.exp t)) (Real.exp (a * t))]
    have h1 : 1 ≤ 1 + t := by linarith
    have hpos : 0 ≤ Real.exp (a * t) * Real.exp (-c * Real.exp t) := by positivity
    simpa [one_mul] using mul_le_mul_of_nonneg_right h1 hpos
  rw [← integrableOn_univ, ← Set.Iic_union_Ioi (a := (0 : ℝ))]
  exact hle_iic.union hle_ioi

private lemma integral_exp_gamma {c a : ℝ} (hc : 0 < c) (ha : 0 < a) :
    ∫ t : ℝ, Real.exp (-c * Real.exp t) * Real.exp (t * a) = c ^ (-a) * Real.Gamma a := by
  have himg : Real.exp '' Set.univ = Set.Ioi (0 : ℝ) := by
    rw [Set.image_univ, Real.range_exp]
  have hchg := MeasureTheory.integral_image_eq_integral_abs_deriv_smul
    (s := Set.univ) (f := Real.exp) (f' := Real.exp)
    (g := fun y : ℝ => y ^ (a - 1) * Real.exp (-(c * y)))
    MeasurableSet.univ (fun t _ => (Real.hasDerivAt_exp t).hasDerivWithinAt)
    Real.exp_injective.injOn
  rw [himg, MeasureTheory.setIntegral_univ] at hchg
  have hgam := Real.integral_rpow_mul_exp_neg_mul_Ioi ha hc
  rw [hgam] at hchg
  have h1 : (1 / c) ^ a = c ^ (-a) := by
    rw [one_div, Real.inv_rpow hc.le, Real.rpow_neg hc.le]
  rw [h1] at hchg
  rw [hchg]
  refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
  dsimp only
  rw [abs_of_pos (Real.exp_pos t), smul_eq_mul, ← Real.exp_mul,
    ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
  congr 1; ring

private noncomputable def realGammaℝ (σ : ℝ) : ℝ :=
  Real.pi ^ (-σ / 2) * Real.Gamma (σ / 2)

private noncomputable def realGammaℂ (σ : ℝ) : ℝ :=
  2 * (2 * Real.pi) ^ (-σ) * Real.Gamma σ

private lemma realGammaℝ_pos {σ : ℝ} (hσ : 0 < σ) : 0 < realGammaℝ σ :=
  mul_pos (Real.rpow_pos_of_pos Real.pi_pos _) (Real.Gamma_pos_of_pos (half_pos hσ))

private lemma realGammaℂ_pos {σ : ℝ} (hσ : 0 < σ) : 0 < realGammaℂ σ :=
  mul_pos (mul_pos two_pos (Real.rpow_pos_of_pos (by positivity) _)) (Real.Gamma_pos_of_pos hσ)

private lemma ofReal_realGammaℝ (σ : ℝ) : (realGammaℝ σ : ℂ) = Gammaℝ (σ : ℂ) := by
  unfold realGammaℝ Gammaℝ
  push_cast
  rw [Complex.ofReal_cpow Real.pi_pos.le, ← Complex.Gamma_ofReal]
  push_cast; rfl

private lemma ofReal_realGammaℂ (σ : ℝ) : (realGammaℂ σ : ℂ) = Gammaℂ (σ : ℂ) := by
  unfold realGammaℂ Gammaℂ
  push_cast
  rw [Complex.ofReal_cpow (by positivity : (0 : ℝ) ≤ 2 * Real.pi), ← Complex.Gamma_ofReal]
  push_cast; rfl

private lemma lintegral_place_prod (K : Type*) [Field K] [NumberField K]
    {a : K} (ha : a ≠ 0) {σ : ℝ} (hσ : 0 < σ) :
    (∫⁻ z : InfinitePlace K → ℝ,
      ENNReal.ofReal (Real.exp (-Real.pi * ∑ w : InfinitePlace K,
          (InfinitePlace.mult w : ℝ) * Real.exp (z w) * (w a) ^ 2) *
        Real.exp ((∑ w : InfinitePlace K, (InfinitePlace.mult w : ℝ) * z w) * σ / 2))) =
    ENNReal.ofReal ((2 : ℝ) ^ (-(nrComplexPlaces K : ℤ)) *
      (|(Algebra.norm ℚ a : ℝ)|) ^ (-σ) *
      realGammaℝ σ ^ nrRealPlaces K * realGammaℂ σ ^ nrComplexPlaces K) := by
  classical
  let f : InfinitePlace K → ℝ → ℝ := fun w t =>
    Real.exp (-(Real.pi * (InfinitePlace.mult w : ℝ) * (w a) ^ 2) * Real.exp t) *
      Real.exp (t * ((InfinitePlace.mult w : ℝ) * σ / 2))
  have hc_pos : ∀ w : InfinitePlace K, 0 < Real.pi * (InfinitePlace.mult w : ℝ) * (w a) ^ 2 := fun w => by
    have hd : (0 : ℝ) < (InfinitePlace.mult w : ℝ) := by rw [InfinitePlace.mult]; split_ifs <;> norm_num
    have hw : 0 < w a := InfinitePlace.pos_iff.mpr ha
    positivity
  have ha_pos : ∀ w : InfinitePlace K, 0 < (InfinitePlace.mult w : ℝ) * σ / 2 := fun w => by
    have hd : (0 : ℝ) < (InfinitePlace.mult w : ℝ) := by rw [InfinitePlace.mult]; split_ifs <;> norm_num
    positivity
  have hfac : ∀ z : InfinitePlace K → ℝ,
      Real.exp (-Real.pi * ∑ w : InfinitePlace K,
          (InfinitePlace.mult w : ℝ) * Real.exp (z w) * (w a) ^ 2) *
        Real.exp ((∑ w : InfinitePlace K, (InfinitePlace.mult w : ℝ) * z w) * σ / 2) =
      ∏ w : InfinitePlace K, f w (z w) := by
    intro z
    rw [Finset.prod_mul_distrib, ← Real.exp_sum, ← Real.exp_sum]
    congr 2
    · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun w _ => by ring
    · rw [Finset.sum_mul, Finset.sum_div]; refine Finset.sum_congr rfl fun w _ => by ring
  simp_rw [hfac]
  have hint : Integrable (fun z : InfinitePlace K → ℝ => ∏ w : InfinitePlace K, f w (z w)) volume :=
    Integrable.fintype_prod (fun w => integrable_exp_gamma (hc_pos w) (ha_pos w))
  have hnn : ∀ z : InfinitePlace K → ℝ, 0 ≤ ∏ w : InfinitePlace K, f w (z w) := fun z =>
    Finset.prod_nonneg fun w _ => mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le
  rw [← ofReal_integral_eq_lintegral_ofReal hint (Filter.Eventually.of_forall hnn)]
  congr 1
  rw [MeasureTheory.integral_fintype_prod_volume_eq_prod]
  have h1d : ∀ w : InfinitePlace K, ∫ t : ℝ, f w t =
      (Real.pi * (InfinitePlace.mult w : ℝ) * (w a) ^ 2) ^ (-((InfinitePlace.mult w : ℝ) * σ / 2)) *
        Real.Gamma ((InfinitePlace.mult w : ℝ) * σ / 2) := fun w =>
    integral_exp_gamma (hc_pos w) (ha_pos w)
  simp_rw [h1d]
  have hsplit := (Fintype.prod_subtype_mul_prod_subtype (p := fun w : InfinitePlace K => InfinitePlace.IsReal w)
    (f := fun w : InfinitePlace K =>
      (Real.pi * (InfinitePlace.mult w : ℝ) * (w a) ^ 2) ^ (-((InfinitePlace.mult w : ℝ) * σ / 2)) *
        Real.Gamma ((InfinitePlace.mult w : ℝ) * σ / 2))).symm
  rw [hsplit]
  have hreal_term : ∀ w : {w : InfinitePlace K // InfinitePlace.IsReal w},
      (Real.pi * (InfinitePlace.mult w.1 : ℝ) * (w.1 a) ^ 2) ^ (-((InfinitePlace.mult w.1 : ℝ) * σ / 2)) *
        Real.Gamma ((InfinitePlace.mult w.1 : ℝ) * σ / 2) =
      (w.1 a ^ InfinitePlace.mult w.1) ^ (-σ) * realGammaℝ σ := by
    intro w
    have hmw : InfinitePlace.mult w.1 = 1 := InfinitePlace.mult_isReal w
    have hw : 0 < w.1 a := InfinitePlace.pos_iff.mpr ha
    rw [hmw]
    simp only [Nat.cast_one, mul_one, one_mul, pow_one, realGammaℝ]
    rw [Real.mul_rpow Real.pi_pos.le (sq_nonneg _), ← Real.rpow_natCast (w.1 a) 2,
      ← Real.rpow_mul hw.le]
    have hexp : ((2 : ℕ) : ℝ) * (-σ / 2) = -σ := by push_cast; ring
    rw [show (-(σ / 2)) = -σ / 2 by ring, hexp]
    ring
  have hcompl_term : ∀ w : {w : InfinitePlace K // ¬ InfinitePlace.IsReal w},
      (Real.pi * (InfinitePlace.mult w.1 : ℝ) * (w.1 a) ^ 2) ^ (-((InfinitePlace.mult w.1 : ℝ) * σ / 2)) *
        Real.Gamma ((InfinitePlace.mult w.1 : ℝ) * σ / 2) =
      (2 : ℝ)⁻¹ * ((w.1 a ^ InfinitePlace.mult w.1) ^ (-σ) * realGammaℂ σ) := by
    intro w
    have hmw : InfinitePlace.mult w.1 = 2 :=
      InfinitePlace.mult_isComplex ⟨w.1, InfinitePlace.not_isReal_iff_isComplex.mp w.2⟩
    have hw : 0 < w.1 a := InfinitePlace.pos_iff.mpr ha
    rw [hmw]
    simp only [Nat.cast_ofNat, realGammaℂ]
    rw [show (2 : ℝ) * σ / 2 = σ by ring, show Real.pi * 2 * (w.1 a) ^ 2 = (2 * Real.pi) * (w.1 a) ^ 2 by ring,
      Real.mul_rpow (by positivity) (sq_nonneg _)]
    ring
  simp_rw [hreal_term, hcompl_term, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]
  have hcard_r : Fintype.card {w : InfinitePlace K // InfinitePlace.IsReal w} = nrRealPlaces K := rfl
  have hcard_c : Fintype.card {w : InfinitePlace K // ¬ InfinitePlace.IsReal w} = nrComplexPlaces K := by
    rw [nrComplexPlaces]
    exact Fintype.card_congr (Equiv.subtypeEquivRight fun w => InfinitePlace.not_isReal_iff_isComplex)
  rw [hcard_r, hcard_c]
  have hnorm_prod : (∏ w : {w : InfinitePlace K // InfinitePlace.IsReal w}, (w.1 a ^ InfinitePlace.mult w.1) ^ (-σ)) *
      (∏ w : {w : InfinitePlace K // ¬ InfinitePlace.IsReal w}, (w.1 a ^ InfinitePlace.mult w.1) ^ (-σ)) =
      |(Algebra.norm ℚ a : ℝ)| ^ (-σ) := by
    rw [Fintype.prod_subtype_mul_prod_subtype (p := fun w : InfinitePlace K => InfinitePlace.IsReal w)
      (f := fun w : InfinitePlace K => (w a ^ InfinitePlace.mult w) ^ (-σ))]
    rw [Real.finsetProd_rpow Finset.univ (fun w : InfinitePlace K => w a ^ InfinitePlace.mult w)
        (fun w _ => pow_nonneg (AbsoluteValue.nonneg _ _) _),
      NumberField.InfinitePlace.prod_eq_abs_norm, Rat.cast_abs]
  have hinv2 : ((2 : ℝ)⁻¹) ^ nrComplexPlaces K = (2 : ℝ) ^ (-(nrComplexPlaces K : ℤ)) := by
    rw [zpow_neg, zpow_natCast, inv_pow]
  calc (∏ x : {w : InfinitePlace K // InfinitePlace.IsReal w}, (x.1 a ^ InfinitePlace.mult x.1) ^ (-σ)) *
        realGammaℝ σ ^ nrRealPlaces K *
        ((2 : ℝ)⁻¹ ^ nrComplexPlaces K *
          ((∏ x : {w : InfinitePlace K // ¬ InfinitePlace.IsReal w}, (x.1 a ^ InfinitePlace.mult x.1) ^ (-σ)) *
            realGammaℂ σ ^ nrComplexPlaces K))
      = (2 : ℝ)⁻¹ ^ nrComplexPlaces K *
          ((∏ x : {w : InfinitePlace K // InfinitePlace.IsReal w}, (x.1 a ^ InfinitePlace.mult x.1) ^ (-σ)) *
            (∏ x : {w : InfinitePlace K // ¬ InfinitePlace.IsReal w}, (x.1 a ^ InfinitePlace.mult x.1) ^ (-σ))) *
          realGammaℝ σ ^ nrRealPlaces K * realGammaℂ σ ^ nrComplexPlaces K := by ring
    _ = (2 : ℝ) ^ (-(nrComplexPlaces K : ℤ)) * |(Algebra.norm ℚ a : ℝ)| ^ (-σ) *
          realGammaℝ σ ^ nrRealPlaces K * realGammaℂ σ ^ nrComplexPlaces K := by
        rw [hinv2, hnorm_prod]

private lemma isAddHaarMeasure_map_placeLog (K : Type*) [Field K] [NumberField K] :
    Measure.IsAddHaarMeasure
      (Measure.map (placeLog K) (volume : Measure (ℝ × (Fin (NumberField.Units.rank K) → ℝ)))) := by
  have : Measure.IsAddHaarMeasure (volume : Measure (ℝ × (Fin (NumberField.Units.rank K) → ℝ))) :=
    Measure.prod.instIsAddHaarMeasure volume volume
  exact (placeLog K).toContinuousLinearEquiv.isAddHaarMeasure_map volume

/-- The Haar Jacobian scalar factor of `placeLog K`. -/
private noncomputable def heckeHaarFactor (K : Type*) [Field K] [NumberField K] : ℝ :=
  have : Measure.IsAddHaarMeasure
      (Measure.map (placeLog K) (volume : Measure (ℝ × (Fin (NumberField.Units.rank K) → ℝ)))) :=
    isAddHaarMeasure_map_placeLog K
  (Measure.addHaarScalarFactor
    (Measure.map (placeLog K) (volume : Measure (ℝ × (Fin (NumberField.Units.rank K) → ℝ))))
    (volume : Measure (InfinitePlace K → ℝ)) : ℝ)

private lemma heckeHaarFactor_pos (K : Type*) [Field K] [NumberField K] :
    0 < heckeHaarFactor K := by
  have : Measure.IsAddHaarMeasure
      (Measure.map (placeLog K) (volume : Measure (ℝ × (Fin (NumberField.Units.rank K) → ℝ)))) :=
    isAddHaarMeasure_map_placeLog K
  exact NNReal.coe_pos.mpr (Measure.addHaarScalarFactor_pos_of_isAddHaarMeasure _ _)

private lemma lintegral_comp_placeLog (K : Type*) [Field K] [NumberField K]
    (g : (InfinitePlace K → ℝ) → ℝ≥0∞) (hg : Measurable g) :
    (∫⁻ p : ℝ × (Fin (NumberField.Units.rank K) → ℝ), g (placeLog K p)) =
      ENNReal.ofReal (heckeHaarFactor K) * ∫⁻ z : InfinitePlace K → ℝ, g z := by
  let μL : Measure (InfinitePlace K → ℝ) :=
    Measure.map (placeLog K) (volume : Measure (ℝ × (Fin (NumberField.Units.rank K) → ℝ)))
  have : Measure.IsAddHaarMeasure μL := isAddHaarMeasure_map_placeLog K
  have hsmul : μL = (Measure.addHaarScalarFactor μL volume : ℝ≥0∞) • (volume : Measure (InfinitePlace K → ℝ)) :=
    Measure.isAddLeftInvariant_eq_smul μL volume
  have hmeas_L : Measurable (placeLog K) :=
    (placeLog K).toContinuousLinearEquiv.continuous.measurable
  rw [← lintegral_map hg hmeas_L]
  change ∫⁻ z, g z ∂μL = _
  rw [hsmul, lintegral_smul_measure]
  congr 1
  exact (ENNReal.ofReal_coe_nnreal).symm

/-- The single `s`-independent, ideal-independent positive constant in Hecke's Mellin formula. -/
private noncomputable def heckeConst (K : Type*) [Field K] [NumberField K] : ℝ :=
  (NumberField.Units.torsionOrder K : ℝ) * (2 : ℝ) ^ (-(nrComplexPlaces K : ℤ)) * heckeHaarFactor K

private lemma heckeConst_pos (K : Type*) [Field K] [NumberField K] : 0 < heckeConst K := by
  unfold heckeConst
  have h1 : (0 : ℝ) < (NumberField.Units.torsionOrder K : ℝ) :=
    Nat.cast_pos.mpr (NumberField.Units.torsionOrder_pos K)
  have h2 : (0 : ℝ) < (2 : ℝ) ^ (-(nrComplexPlaces K : ℤ)) := zpow_pos two_pos _
  have h3 : 0 < heckeHaarFactor K := heckeHaarFactor_pos K
  positivity

/-- Exact `ℤ^r`-tiling of `ℝ^r` by unit cubes `[0, 1)^r` for `lintegral`. -/
private lemma lintegral_unitCube_tiling {r : ℕ} (f : (Fin r → ℝ) → ℝ≥0∞) :
    (∑' m : Fin r → ℤ, ∫⁻ x in unitCube r, f (x + fun i => (m i : ℝ))) =
      ∫⁻ y : Fin r → ℝ, f y := by
  let S : (Fin r → ℤ) → Set (Fin r → ℝ) := fun m =>
    (fun x : Fin r → ℝ => x + fun i => (m i : ℝ)) '' unitCube r
  have hS_meas : ∀ m, MeasurableSet (S m) := fun m =>
    (Homeomorph.addRight (fun i : Fin r => (m i : ℝ))).measurableEmbedding.measurableSet_image.mpr
      (measurableSet_unitCube r)
  have hS_disj : Pairwise (Function.onFun Disjoint S) := by
    intro m₁ m₂ hne
    rw [Function.onFun, Set.disjoint_left]
    rintro y ⟨x₁, hx₁, rfl⟩ ⟨x₂, hx₂, hEq⟩
    apply hne
    ext i
    have hi := congrFun hEq i
    have h1 := hx₁ i (Set.mem_univ i)
    have h2 := hx₂ i (Set.mem_univ i)
    have hf1 : ⌊x₁ i + (m₁ i : ℝ)⌋ = m₁ i := by
      rw [Int.floor_add_intCast, Int.floor_eq_zero_iff.mpr h1, zero_add]
    have hf2 : ⌊x₂ i + (m₂ i : ℝ)⌋ = m₂ i := by
      rw [Int.floor_add_intCast, Int.floor_eq_zero_iff.mpr h2, zero_add]
    dsimp only [Pi.add_apply] at hi
    rw [← hf1, ← hf2, hi]
  have hS_union : (⋃ m : Fin r → ℤ, S m) = Set.univ := by
    ext y
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    refine ⟨fun i => ⌊y i⌋, fun i => Int.fract (y i), ?_, ?_⟩
    · intro i _; exact ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
    · ext i; exact Int.fract_add_floor (y i)
  have hterm : ∀ m : Fin r → ℤ,
      ∫⁻ x in unitCube r, f (x + fun i => (m i : ℝ)) = ∫⁻ y in S m, f y := by
    intro m
    have hmp : MeasurePreserving (fun x : Fin r → ℝ => x + fun i => (m i : ℝ)) volume volume :=
      measurePreserving_add_right volume (fun i => (m i : ℝ))
    have hemb : MeasurableEmbedding (fun x : Fin r → ℝ => x + fun i => (m i : ℝ)) :=
      (Homeomorph.addRight (fun i : Fin r => (m i : ℝ))).measurableEmbedding
    have hpre : (fun x : Fin r → ℝ => x + fun i => (m i : ℝ)) ⁻¹' S m = unitCube r :=
      Set.preimage_image_eq _ (Homeomorph.addRight _).injective
    have h1 := hmp.setLIntegral_comp_preimage_emb hemb f (S m)
    rw [hpre] at h1
    exact h1
  simp_rw [hterm]
  rw [← lintegral_iUnion hS_meas hS_disj, hS_union, Measure.restrict_univ]

private lemma exists_idealClassGen (K : Type*) [Field K] [NumberField K]
    (𝔞 : (FractionalIdeal (𝓞 K)⁰ K)ˣ)
    (I : {I : (Ideal (𝓞 K))⁰ // ClassGroup.mk0 I = (ClassGroup.mk K 𝔞)⁻¹}) :
    ∃ α : Kˣ, FractionalIdeal.spanSingleton (𝓞 K)⁰ (α : K) =
      (I.1.1 : FractionalIdeal (𝓞 K)⁰ K) * 𝔞.1 := by
  have h1 : ClassGroup.mk K (FractionalIdeal.mk0 K I.1 * 𝔞) = 1 := by
    rw [map_mul, ClassGroup.mk_mk0, I.2, inv_mul_cancel]
  have hprin := ClassGroup.mk_eq_one_iff.mp h1
  rcases hprin with ⟨x, hx⟩
  have hsp : FractionalIdeal.spanSingleton (𝓞 K)⁰ x =
      (I.1.1 : FractionalIdeal (𝓞 K)⁰ K) * 𝔞.1 := by
    apply FractionalIdeal.coeToSubmodule_injective
    dsimp only
    rw [FractionalIdeal.coe_spanSingleton, ← hx]
    rfl
  have hx0 : x ≠ 0 := by
    intro h0
    rw [h0, FractionalIdeal.spanSingleton_zero] at hsp
    have hne : (FractionalIdeal.mk0 K I.1 * 𝔞).1 ≠ 0 := Units.ne_zero _
    exact hne hsp.symm
  exact ⟨Units.mk0 x hx0, hsp⟩

/-- Choice of a nonzero generator `α ∈ Kˣ` with `(α) = I * 𝔞` for an integral ideal `I` in `[𝔞]⁻¹`. -/
private noncomputable def idealClassGen (K : Type*) [Field K] [NumberField K]
    (𝔞 : (FractionalIdeal (𝓞 K)⁰ K)ˣ)
    (I : {I : (Ideal (𝓞 K))⁰ // ClassGroup.mk0 I = (ClassGroup.mk K 𝔞)⁻¹}) : Kˣ :=
  (exists_idealClassGen K 𝔞 I).choose

private lemma idealClassGen_spec (K : Type*) [Field K] [NumberField K]
    (𝔞 : (FractionalIdeal (𝓞 K)⁰ K)ˣ)
    (I : {I : (Ideal (𝓞 K))⁰ // ClassGroup.mk0 I = (ClassGroup.mk K 𝔞)⁻¹}) :
    FractionalIdeal.spanSingleton (𝓞 K)⁰ (idealClassGen K 𝔞 I : K) =
      (I.1.1 : FractionalIdeal (𝓞 K)⁰ K) * 𝔞.1 :=
  (exists_idealClassGen K 𝔞 I).choose_spec

/-- Bijection decomposing `𝔞 \ {0}` into ideal orbits `I ∈ [𝔞]⁻¹` times units `(𝓞 K)ˣ ≃ torsion × ℤ^r`. -/
private noncomputable def idealOrbitEquiv (K : Type*) [Field K] [NumberField K]
    (𝔞 : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
    ({I : (Ideal (𝓞 K))⁰ // ClassGroup.mk0 I = (ClassGroup.mk K 𝔞)⁻¹} ×
      NumberField.Units.torsion K × (Fin (NumberField.Units.rank K) → ℤ)) ≃
    {a : K // a ∈ 𝔞.1 ∧ a ≠ 0} := by
  let f : ({I : (Ideal (𝓞 K))⁰ // ClassGroup.mk0 I = (ClassGroup.mk K 𝔞)⁻¹} ×
      NumberField.Units.torsion K × (Fin (NumberField.Units.rank K) → ℤ)) →
      {a : K // a ∈ 𝔞.1 ∧ a ≠ 0} := fun p =>
    let u : (𝓞 K)ˣ := (p.2.1 : (𝓞 K)ˣ) * ∏ i, (NumberField.Units.fundSystem K i) ^ (p.2.2 i)
    ⟨((u : 𝓞 K) : K) * (idealClassGen K 𝔞 p.1 : K),
      ⟨by
        have hgen : (idealClassGen K 𝔞 p.1 : K) ∈ 𝔞.1 := by
          have hmem : (idealClassGen K 𝔞 p.1 : K) ∈
              (p.1.1.1 : FractionalIdeal (𝓞 K)⁰ K) * 𝔞.1 := by
            rw [← idealClassGen_spec K 𝔞 p.1]
            exact FractionalIdeal.mem_spanSingleton_self _ _
          have hle : (p.1.1.1 : FractionalIdeal (𝓞 K)⁰ K) * 𝔞.1 ≤ 𝔞.1 := by
            calc (p.1.1.1 : FractionalIdeal (𝓞 K)⁰ K) * 𝔞.1
                ≤ 1 * 𝔞.1 := by gcongr; exact FractionalIdeal.coeIdeal_le_one
              _ = 𝔞.1 := one_mul _
          exact hle hmem
        have hsmul : (u : 𝓞 K) • (idealClassGen K 𝔞 p.1 : K) ∈ 𝔞.1.coeToSubmodule :=
          𝔞.1.coeToSubmodule.smul_mem (u : 𝓞 K) hgen
        simpa [Algebra.smul_def] using hsmul,
      mul_ne_zero (NumberField.RingOfIntegers.coe_ne_zero_iff.mpr (Units.ne_zero u))
        (idealClassGen K 𝔞 p.1).ne_zero⟩⟩
  refine Equiv.ofBijective f ⟨?_, ?_⟩
  · rintro ⟨I₁, ζ₁, m₁⟩ ⟨I₂, ζ₂, m₂⟩ hEq
    have hval : (((((ζ₁ : (𝓞 K)ˣ) * ∏ i, (NumberField.Units.fundSystem K i) ^ (m₁ i) : (𝓞 K)ˣ) : 𝓞 K) : K) *
        (idealClassGen K 𝔞 I₁ : K)) =
        (((((ζ₂ : (𝓞 K)ˣ) * ∏ i, (NumberField.Units.fundSystem K i) ^ (m₂ i) : (𝓞 K)ˣ) : 𝓞 K) : K) *
        (idealClassGen K 𝔞 I₂ : K)) := congrArg Subtype.val hEq
    let u₁ : (𝓞 K)ˣ := (ζ₁ : (𝓞 K)ˣ) * ∏ i, (NumberField.Units.fundSystem K i) ^ (m₁ i)
    let u₂ : (𝓞 K)ˣ := (ζ₂ : (𝓞 K)ˣ) * ∏ i, (NumberField.Units.fundSystem K i) ^ (m₂ i)
    have hsp_unit : ∀ u : (𝓞 K)ˣ, FractionalIdeal.spanSingleton (𝓞 K)⁰ ((u : 𝓞 K) : K) = 1 := by
      intro u
      have h1 : FractionalIdeal.spanSingleton (𝓞 K)⁰ ((u : 𝓞 K) : K) =
          (Ideal.span {(u : 𝓞 K)} : FractionalIdeal (𝓞 K)⁰ K) := by
        rw [FractionalIdeal.coeIdeal_span_singleton]
      rw [h1, Ideal.span_singleton_eq_top.mpr u.isUnit, FractionalIdeal.coeIdeal_top]
    have hsp_eq : (I₁.1.1 : FractionalIdeal (𝓞 K)⁰ K) * 𝔞.1 =
        (I₂.1.1 : FractionalIdeal (𝓞 K)⁰ K) * 𝔞.1 := by
      calc (I₁.1.1 : FractionalIdeal (𝓞 K)⁰ K) * 𝔞.1
          = FractionalIdeal.spanSingleton (𝓞 K)⁰ (idealClassGen K 𝔞 I₁ : K) :=
            (idealClassGen_spec K 𝔞 I₁).symm
        _ = FractionalIdeal.spanSingleton (𝓞 K)⁰ ((u₁ : 𝓞 K) : K) *
              FractionalIdeal.spanSingleton (𝓞 K)⁰ (idealClassGen K 𝔞 I₁ : K) := by
            rw [hsp_unit u₁, one_mul]
        _ = FractionalIdeal.spanSingleton (𝓞 K)⁰ (((u₁ : 𝓞 K) : K) * (idealClassGen K 𝔞 I₁ : K)) :=
            FractionalIdeal.spanSingleton_mul_spanSingleton _ _
        _ = FractionalIdeal.spanSingleton (𝓞 K)⁰ (((u₂ : 𝓞 K) : K) * (idealClassGen K 𝔞 I₂ : K)) := by
            rw [hval]
        _ = FractionalIdeal.spanSingleton (𝓞 K)⁰ ((u₂ : 𝓞 K) : K) *
              FractionalIdeal.spanSingleton (𝓞 K)⁰ (idealClassGen K 𝔞 I₂ : K) :=
            (FractionalIdeal.spanSingleton_mul_spanSingleton _ _).symm
        _ = FractionalIdeal.spanSingleton (𝓞 K)⁰ (idealClassGen K 𝔞 I₂ : K) := by
            rw [hsp_unit u₂, one_mul]
        _ = (I₂.1.1 : FractionalIdeal (𝓞 K)⁰ K) * 𝔞.1 := idealClassGen_spec K 𝔞 I₂
    have hI_eq : I₁ = I₂ := by
      have h1 := congrArg (· * (𝔞⁻¹ : (FractionalIdeal (𝓞 K)⁰ K)ˣ).1) hsp_eq
      simp only [mul_assoc, Units.mul_inv, mul_one] at h1
      have h2 : I₁.1.1 = I₂.1.1 := FractionalIdeal.coeIdeal_injective h1
      exact Subtype.ext (Subtype.ext h2)
    subst hI_eq
    have hu_K : ((u₁ : 𝓞 K) : K) = ((u₂ : 𝓞 K) : K) :=
      mul_right_cancel₀ (idealClassGen K 𝔞 I₁).ne_zero hval
    have hu_eq : u₁ = u₂ := Units.ext (FaithfulSMul.algebraMap_injective (𝓞 K) K hu_K)
    have hpair : (ζ₁, m₁) = (ζ₂, m₂) :=
      (NumberField.Units.exist_unique_eq_mul_prod K u₁).unique rfl hu_eq
    rcases Prod.mk.inj hpair with ⟨hζ, hm⟩
    exact Prod.ext rfl (Prod.ext hζ hm)
  · rintro ⟨a, ha, ha0⟩
    have hle : FractionalIdeal.spanSingleton (𝓞 K)⁰ a ≤ 𝔞.1 :=
      FractionalIdeal.spanSingleton_le_iff_mem.mpr ha
    have hle1 : FractionalIdeal.spanSingleton (𝓞 K)⁰ a * (𝔞⁻¹ : (FractionalIdeal (𝓞 K)⁰ K)ˣ).1 ≤ 1 := by
      calc FractionalIdeal.spanSingleton (𝓞 K)⁰ a * (𝔞⁻¹ : (FractionalIdeal (𝓞 K)⁰ K)ˣ).1
          ≤ 𝔞.1 * (𝔞⁻¹ : (FractionalIdeal (𝓞 K)⁰ K)ˣ).1 := by gcongr
        _ = 1 := Units.mul_inv 𝔞
    obtain ⟨I0, hI0⟩ := FractionalIdeal.le_one_iff_exists_coeIdeal.mp hle1
    have hI0_ne : I0 ≠ ⊥ := by
      intro hbot
      rw [hbot, FractionalIdeal.coeIdeal_bot] at hI0
      have hsp0 : FractionalIdeal.spanSingleton (𝓞 K)⁰ a ≠ 0 := by
        simp [FractionalIdeal.spanSingleton_eq_zero_iff, ha0]
      exact mul_ne_zero hsp0 (Units.ne_zero 𝔞⁻¹) hI0.symm
    let I_nzd : (Ideal (𝓞 K))⁰ := ⟨I0, mem_nonZeroDivisors_of_ne_zero hI0_ne⟩
    have hprod : FractionalIdeal.spanSingleton (𝓞 K)⁰ a = (I0 : FractionalIdeal (𝓞 K)⁰ K) * 𝔞.1 := by
      calc FractionalIdeal.spanSingleton (𝓞 K)⁰ a
          = FractionalIdeal.spanSingleton (𝓞 K)⁰ a * ((𝔞⁻¹ : (FractionalIdeal (𝓞 K)⁰ K)ˣ).1 * 𝔞.1) := by
            rw [Units.inv_mul, mul_one]
        _ = (FractionalIdeal.spanSingleton (𝓞 K)⁰ a * (𝔞⁻¹ : (FractionalIdeal (𝓞 K)⁰ K)ˣ).1) * 𝔞.1 := by
            rw [mul_assoc]
        _ = (I0 : FractionalIdeal (𝓞 K)⁰ K) * 𝔞.1 := by rw [← hI0]
    have hcls : ClassGroup.mk0 I_nzd = (ClassGroup.mk K 𝔞)⁻¹ := by
      apply eq_inv_of_mul_eq_one_left
      rw [← ClassGroup.mk_mk0 K I_nzd, ← map_mul, ClassGroup.mk_eq_one_iff]
      refine ⟨a, ?_⟩
      have h1 := congrArg FractionalIdeal.coeToSubmodule hprod.symm
      rw [FractionalIdeal.coe_spanSingleton] at h1
      exact h1
    let I : {I : (Ideal (𝓞 K))⁰ // ClassGroup.mk0 I = (ClassGroup.mk K 𝔞)⁻¹} := ⟨I_nzd, hcls⟩
    let α := idealClassGen K 𝔞 I
    have hsp_eq : FractionalIdeal.spanSingleton (𝓞 K)⁰ a =
        FractionalIdeal.spanSingleton (𝓞 K)⁰ (α : K) := by
      rw [hprod, ← idealClassGen_spec K 𝔞 I]
    have hmem1 : a * (α⁻¹ : Kˣ) ∈ (1 : FractionalIdeal (𝓞 K)⁰ K) := by
      have h1 : FractionalIdeal.spanSingleton (𝓞 K)⁰ (a * (α⁻¹ : Kˣ)) = 1 := by
        rw [← FractionalIdeal.spanSingleton_mul_spanSingleton, hsp_eq,
          FractionalIdeal.spanSingleton_mul_spanSingleton, Units.mul_inv,
          FractionalIdeal.spanSingleton_one]
      rw [← h1]
      exact FractionalIdeal.mem_spanSingleton_self _ _
    have hmem2 : (α : K) * a⁻¹ ∈ (1 : FractionalIdeal (𝓞 K)⁰ K) := by
      have h1 : FractionalIdeal.spanSingleton (𝓞 K)⁰ ((α : K) * a⁻¹) = 1 := by
        rw [← FractionalIdeal.spanSingleton_mul_spanSingleton, ← hsp_eq,
          FractionalIdeal.spanSingleton_mul_spanSingleton, mul_inv_cancel₀ ha0,
          FractionalIdeal.spanSingleton_one]
      rw [← h1]
      exact FractionalIdeal.mem_spanSingleton_self _ _
    obtain ⟨u1, hu1⟩ := (FractionalIdeal.mem_one_iff (𝓞 K)⁰).mp hmem1
    obtain ⟨u2, hu2⟩ := (FractionalIdeal.mem_one_iff (𝓞 K)⁰).mp hmem2
    have hu12 : u1 * u2 = 1 := by
      apply FaithfulSMul.algebraMap_injective (𝓞 K) K
      rw [map_mul, map_one, hu1, hu2]
      have hα0 : (α : K) ≠ 0 := α.ne_zero
      rw [Units.val_inv_eq_inv_val]
      field_simp [ha0, hα0]
    let u : (𝓞 K)ˣ := ⟨u1, u2, hu12, by rw [mul_comm]; exact hu12⟩
    obtain ⟨⟨ζ, m⟩, hdeq, _⟩ := NumberField.Units.exist_unique_eq_mul_prod K u
    refine ⟨(I, ζ, m), Subtype.ext ?_⟩
    change (((((ζ : (𝓞 K)ˣ) * ∏ i, (NumberField.Units.fundSystem K i) ^ (m i) : (𝓞 K)ˣ) : 𝓞 K) : K) *
        (α : K)) = a
    rw [← hdeq]
    change (algebraMap (𝓞 K) K u1) * (α : K) = a
    rw [hu1]
    simp

/-- The full-line `lintegral` Mellin unfolding for a single nonzero fractional ideal `𝔞` at real `σ > 1`. -/
private lemma lintegral_thetaAvg_full (K : Type*) [Field K] [NumberField K]
    (𝔞 : (FractionalIdeal (𝓞 K)⁰ K)ˣ) {σ : ℝ} (hσ : 0 < σ) :
    (∫⁻ u : ℝ, ENNReal.ofReal (thetaAvg K 𝔞 u * Real.exp (u * σ / 2))) =
      ENNReal.ofReal (heckeConst K * Real.exp (σ * (Real.log (discr K).natAbs / 2)) *
          realGammaℝ σ ^ nrRealPlaces K * realGammaℂ σ ^ nrComplexPlaces K) *
        ∑' I : {I : (Ideal (𝓞 K))⁰ // ClassGroup.mk0 I = (ClassGroup.mk K 𝔞)⁻¹},
          ENNReal.ofReal ((Ideal.absNorm I.1.1 : ℝ) ^ (-σ)) := by
  let r := NumberField.Units.rank K
  have havg_lint : ∀ u : ℝ,
      ENNReal.ofReal (thetaAvg K 𝔞 u * Real.exp (u * σ / 2)) =
      ∫⁻ x in unitCube r, ENNReal.ofReal (heckePsi K 𝔞 u x * Real.exp (u * σ / 2)) := by
    intro u
    rw [thetaAvg, ← integral_mul_const,
      ofReal_integral_eq_lintegral_ofReal ((integrableOn_heckePsi_unitCube K 𝔞 u).mul_const _)
        (Filter.Eventually.of_forall fun x => mul_nonneg (heckePsi_nonneg K 𝔞 u x) (Real.exp_pos _).le)]
  simp_rw [havg_lint]
  let term : {a : K // a ∈ 𝔞.1 ∧ a ≠ 0} → ℝ → (Fin r → ℝ) → ℝ≥0∞ := fun a u x =>
    ENNReal.ofReal (Real.exp (-Real.pi * ∑ w : InfinitePlace K,
        (InfinitePlace.mult w : ℝ) *
          Real.exp (placeLog K (u - 2 * Real.log (idealScale K 𝔞), x) w) * (w a.1) ^ 2) *
      Real.exp (u * σ / 2))
  have hterm_meas : ∀ a, Measurable (fun p : ℝ × (Fin r → ℝ) => term a p.1 p.2) := by
    intro a
    refine ENNReal.measurable_ofReal.comp (Measurable.mul ?_ ?_)
    · refine Real.continuous_exp.measurable.comp (measurable_const.mul ?_)
      refine Finset.measurable_sum _ fun w _ => ?_
      have hpl : Continuous (placeLog K).toLinearMap := LinearMap.continuous_of_finiteDimensional _
      have hw_cont : Continuous (fun p : ℝ × (Fin r → ℝ) =>
          Real.exp (placeLog K (p.1 - 2 * Real.log (idealScale K 𝔞), p.2) w)) :=
        Real.continuous_exp.comp ((continuous_apply w).comp
          (hpl.comp (Continuous.prodMk (continuous_fst.sub continuous_const) continuous_snd)))
      exact ((measurable_const.mul hw_cont.measurable).mul measurable_const)
    · exact Real.continuous_exp.measurable.comp ((measurable_fst.mul measurable_const).div_const _)
  have hpsi_tsum : ∀ u x, ENNReal.ofReal (heckePsi K 𝔞 u x * Real.exp (u * σ / 2)) =
      ∑' a : {a : K // a ∈ 𝔞.1 ∧ a ≠ 0}, term a u x := by
    intro u x
    unfold heckePsi
    rw [← tsum_mul_right, ENNReal.ofReal_tsum_of_nonneg (fun a => mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)]
    have hfull := summable_hecke_theta K 𝔞
      (fun w => Real.exp (placeLog K (u - 2 * Real.log (idealScale K 𝔞), x) w)) (fun _ => Real.exp_pos _)
    exact (Summable.comp_injective hfull
      (i := fun a : {a : K // a ∈ 𝔞.1 ∧ a ≠ 0} => (⟨a.1, a.2.1⟩ : {a : K // a ∈ 𝔞.1}))
      (fun a b h => Subtype.ext (congrArg (fun z => z.1) h))).mul_right _
  simp_rw [hpsi_tsum]
  have hcount : Countable {a : K // a ∈ 𝔞.1 ∧ a ≠ 0} := by
    let n : ℕ := Module.finrank ℚ K
    have hcard_I : Fintype.card (Module.Free.ChooseBasisIndex ℤ 𝔞.1) = n := by
      rw [← Module.finrank_eq_card_chooseBasisIndex, NumberField.fractionalIdeal_rank K 𝔞,
        NumberField.RingOfIntegers.rank]
    let eI : Module.Free.ChooseBasisIndex ℤ 𝔞.1 ≃ Fin n :=
      Fintype.equivOfCardEq (by rw [hcard_I, Fintype.card_fin])
    have hc1 : Countable {a : K // a ∈ 𝔞.1} := (hecke_ideal_equiv K 𝔞 eI).symm.injective.countable
    exact Function.Injective.countable (f := fun a : {a : K // a ∈ 𝔞.1 ∧ a ≠ 0} =>
      (⟨a.1, a.2.1⟩ : {a : K // a ∈ 𝔞.1})) (fun a b h => Subtype.ext (congrArg (fun z => z.1) h))
  have hswap1 : ∀ u : ℝ,
      (∫⁻ x in unitCube r, ∑' a : {a : K // a ∈ 𝔞.1 ∧ a ≠ 0}, term a u x) =
      ∑' a : {a : K // a ∈ 𝔞.1 ∧ a ≠ 0}, ∫⁻ x in unitCube r, term a u x := fun u =>
    lintegral_tsum fun a => ((hterm_meas a).comp (measurable_const.prodMk measurable_id)).aemeasurable
  simp_rw [hswap1]
  rw [lintegral_tsum (fun a => (Measurable.lintegral_prod_right' (hterm_meas a)).aemeasurable)]
  let eOrb := idealOrbitEquiv K 𝔞
  rw [← eOrb.tsum_eq, ENNReal.tsum_prod']
  simp_rw [ENNReal.tsum_prod']
  have horbit_val : ∀ I : {I : (Ideal (𝓞 K))⁰ // ClassGroup.mk0 I = (ClassGroup.mk K 𝔞)⁻¹},
      (∑' ζ : NumberField.Units.torsion K, ∑' m : Fin r → ℤ,
        ∫⁻ u : ℝ, ∫⁻ x in unitCube r, term (eOrb (I, ζ, m)) u x) =
      ENNReal.ofReal (heckeConst K * Real.exp (σ * (Real.log (discr K).natAbs / 2)) *
          realGammaℝ σ ^ nrRealPlaces K * realGammaℂ σ ^ nrComplexPlaces K) *
        ENNReal.ofReal ((Ideal.absNorm I.1.1 : ℝ) ^ (-σ)) := by
    intro I
    let α := idealClassGen K 𝔞 I
    have hshift_m : ∀ (ζ : NumberField.Units.torsion K) (m : Fin r → ℤ) (u : ℝ) (x : Fin r → ℝ),
        term (eOrb (I, ζ, m)) u x =
        ENNReal.ofReal (Real.exp (-Real.pi * ∑ w : InfinitePlace K,
            (InfinitePlace.mult w : ℝ) *
              Real.exp (placeLog K (u - 2 * Real.log (idealScale K 𝔞), x + fun i => (m i : ℝ)) w) *
              (w (α : K)) ^ 2) *
          Real.exp (u * σ / 2)) := by
      intro ζ m u x
      dsimp only [term]
      have hexp_eq : (∑ w : InfinitePlace K,
          (InfinitePlace.mult w : ℝ) *
            Real.exp (placeLog K (u - 2 * Real.log (idealScale K 𝔞), x) w) * (w (eOrb (I, ζ, m)).1) ^ 2) =
          (∑ w : InfinitePlace K,
          (InfinitePlace.mult w : ℝ) *
            Real.exp (placeLog K (u - 2 * Real.log (idealScale K 𝔞), x + fun i => (m i : ℝ)) w) *
            (w (α : K)) ^ 2) := by
        refine Finset.sum_congr rfl fun w _ => ?_
        rw [exp_placeLog_add_int]
        have hζw : w ((ζ.1 : 𝓞 K) : K) = 1 := (NumberField.Units.mem_torsion K).mp ζ.2 w
        have hw_orb : w (eOrb (I, ζ, m)).1 =
            w (((∏ i, (NumberField.Units.fundSystem K i) ^ (m i) : (𝓞 K)ˣ) : 𝓞 K) : K) * w (α : K) := by
          change w (((((ζ.1 : (𝓞 K)ˣ) * ∏ i, (NumberField.Units.fundSystem K i) ^ (m i) : (𝓞 K)ˣ) : 𝓞 K) : K) *
              (α : K)) = _
          rw [map_mul, Units.val_mul]
          push_cast
          rw [map_mul, hζw, one_mul]
        rw [hw_orb, mul_pow]
        ring
      rw [hexp_eq]
    simp_rw [hshift_m]
    let _ : Fintype (NumberField.Units.torsion K) := Fintype.ofFinite _
    rw [tsum_fintype, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hcard_tors : (Fintype.card (NumberField.Units.torsion K) : ℝ≥0∞) =
        ENNReal.ofReal (NumberField.Units.torsionOrder K : ℝ) := by
      rw [NumberField.Units.torsionOrder, Nat.card_eq_fintype_card, ENNReal.ofReal_natCast]
    rw [hcard_tors]
    let gI : ℝ × (Fin r → ℝ) → ℝ≥0∞ := fun p =>
      ENNReal.ofReal (Real.exp (-Real.pi * ∑ w : InfinitePlace K,
          (InfinitePlace.mult w : ℝ) *
            Real.exp (placeLog K (p.1 - 2 * Real.log (idealScale K 𝔞), p.2) w) * (w (α : K)) ^ 2) *
        Real.exp (p.1 * σ / 2))
    have hgI_meas : Measurable gI := by
      refine ENNReal.measurable_ofReal.comp (Measurable.mul ?_ ?_)
      · refine Real.continuous_exp.measurable.comp (measurable_const.mul ?_)
        refine Finset.measurable_sum _ fun w _ => ?_
        have hpl : Continuous (placeLog K).toLinearMap := LinearMap.continuous_of_finiteDimensional _
        have hw_cont : Continuous (fun p : ℝ × (Fin r → ℝ) =>
            Real.exp (placeLog K (p.1 - 2 * Real.log (idealScale K 𝔞), p.2) w)) :=
          Real.continuous_exp.comp ((continuous_apply w).comp
            (hpl.comp (Continuous.prodMk (continuous_fst.sub continuous_const) continuous_snd)))
        exact ((measurable_const.mul hw_cont.measurable).mul measurable_const)
      · exact Real.continuous_exp.measurable.comp ((measurable_fst.mul measurable_const).div_const _)
    have htiling : (∑' m : Fin r → ℤ, ∫⁻ u : ℝ, ∫⁻ x in unitCube r, gI (u, x + fun i => (m i : ℝ))) =
        ∫⁻ p : ℝ × (Fin r → ℝ), gI p := by
      have hswap_m : (∫⁻ u : ℝ, ∑' m : Fin r → ℤ, ∫⁻ x in unitCube r, gI (u, x + fun i => (m i : ℝ))) =
          ∑' m : Fin r → ℤ, ∫⁻ u : ℝ, ∫⁻ x in unitCube r, gI (u, x + fun i => (m i : ℝ)) :=
        lintegral_tsum (fun m =>
          (Measurable.lintegral_prod_right'
            (hgI_meas.comp (measurable_fst.prodMk (measurable_snd.add measurable_const)))).aemeasurable)
      rw [← hswap_m]
      have hinner : ∀ u : ℝ, (∑' m : Fin r → ℤ, ∫⁻ x in unitCube r, gI (u, x + fun i => (m i : ℝ))) =
          ∫⁻ x : Fin r → ℝ, gI (u, x) := fun u =>
        lintegral_unitCube_tiling (fun x => gI (u, x))
      simp_rw [hinner]
      exact (lintegral_prod gI hgI_meas.aemeasurable).symm
    change ENNReal.ofReal (NumberField.Units.torsionOrder K : ℝ) *
        (∑' m : Fin r → ℤ, ∫⁻ u : ℝ, ∫⁻ x in unitCube r, gI (u, x + fun i => (m i : ℝ))) = _
    rw [htiling]
    -- Shift `u ↦ u + 2 * Real.log (idealScale K 𝔞)` on `ℝ × ℝ^r`
    let shift : ℝ × (Fin r → ℝ) → ℝ × (Fin r → ℝ) :=
      fun p => (p.1 + 2 * Real.log (idealScale K 𝔞), p.2)
    have hshift_mp : MeasurePreserving shift volume volume :=
      (measurePreserving_add_right volume (2 * Real.log (idealScale K 𝔞))).prod
        (MeasurePreserving.id volume)
    have hshift_eq : ∫⁻ p : ℝ × (Fin r → ℝ), gI p = ∫⁻ p : ℝ × (Fin r → ℝ), gI (shift p) :=
      (hshift_mp.lintegral_comp_emb
        ((Homeomorph.addRight (2 * Real.log (idealScale K 𝔞))).prodCongr (Homeomorph.refl _)).measurableEmbedding
        gI).symm
    rw [hshift_eq]
    have hgI_shift : ∀ p : ℝ × (Fin r → ℝ), gI (shift p) =
        ENNReal.ofReal ((idealScale K 𝔞) ^ σ) *
          ENNReal.ofReal (Real.exp (-Real.pi * ∑ w : InfinitePlace K,
              (InfinitePlace.mult w : ℝ) * Real.exp (placeLog K p w) * (w (α : K)) ^ 2) *
            Real.exp ((∑ w : InfinitePlace K, (InfinitePlace.mult w : ℝ) * placeLog K p w) * σ / 2)) := by
      intro ⟨u, x⟩
      dsimp only [gI, shift]
      rw [add_sub_cancel_right, sum_mult_placeLog, ← ENNReal.ofReal_mul (Real.rpow_pos_of_pos (idealScale_pos K 𝔞) _).le]
      congr 1
      have hexp_s : (idealScale K 𝔞) ^ σ = Real.exp (2 * Real.log (idealScale K 𝔞) * σ / 2) := by
        rw [Real.rpow_def_of_pos (idealScale_pos K 𝔞)]; congr 1; ring
      rw [hexp_s, show (u + 2 * Real.log (idealScale K 𝔞)) * σ / 2 =
          2 * Real.log (idealScale K 𝔞) * σ / 2 + u * σ / 2 by ring, Real.exp_add]
      ring
    simp_rw [hgI_shift]
    rw [lintegral_const_mul _ (by
      refine ENNReal.measurable_ofReal.comp (Measurable.mul ?_ ?_)
      · refine Real.continuous_exp.measurable.comp (measurable_const.mul ?_)
        refine Finset.measurable_sum _ fun w _ => ?_
        have hpl : Continuous (placeLog K).toLinearMap := LinearMap.continuous_of_finiteDimensional _
        exact ((measurable_const.mul (Real.continuous_exp.measurable.comp
          ((continuous_apply w).comp hpl).measurable)).mul measurable_const)
      · refine Real.continuous_exp.measurable.comp (((Finset.measurable_sum _ fun w _ => ?_).mul measurable_const).div_const _)
        have hpl : Continuous (placeLog K).toLinearMap := LinearMap.continuous_of_finiteDimensional _
        exact measurable_const.mul ((continuous_apply w).comp hpl).measurable)]
    rw [lintegral_comp_placeLog K (fun z : InfinitePlace K → ℝ =>
      ENNReal.ofReal (Real.exp (-Real.pi * ∑ w : InfinitePlace K,
          (InfinitePlace.mult w : ℝ) * Real.exp (z w) * (w (α : K)) ^ 2) *
        Real.exp ((∑ w : InfinitePlace K, (InfinitePlace.mult w : ℝ) * z w) * σ / 2))) (by
      refine ENNReal.measurable_ofReal.comp (Measurable.mul ?_ ?_)
      · refine Real.continuous_exp.measurable.comp (measurable_const.mul ?_)
        exact Finset.measurable_sum _ fun w _ =>
          (measurable_const.mul (Real.continuous_exp.measurable.comp (measurable_pi_apply w))).mul measurable_const
      · exact Real.continuous_exp.measurable.comp
          (((Finset.measurable_sum _ fun w _ => measurable_const.mul (measurable_pi_apply w)).mul
            measurable_const).div_const _))]
    rw [lintegral_place_prod K α.ne_zero hσ]
    -- Combine all positive real factors!
    have hnorm_α : |(Algebra.norm ℚ (α : K) : ℝ)| =
        (Ideal.absNorm I.1.1 : ℝ) * (FractionalIdeal.absNorm 𝔞.1 : ℝ) := by
      have h1 := congrArg FractionalIdeal.absNorm (idealClassGen_spec K 𝔞 I)
      rw [FractionalIdeal.absNorm_span_singleton, map_mul, FractionalIdeal.coeIdeal_absNorm] at h1
      have h2 := congrArg (Rat.cast (K := ℝ)) h1
      simpa using h2
    have hI_pos : (0 : ℝ) < (Ideal.absNorm I.1.1 : ℝ) :=
      Nat.cast_pos.mpr (Ideal.absNorm_pos_of_nonZeroDivisors I.1)
    have h𝔞_pos : (0 : ℝ) < (FractionalIdeal.absNorm 𝔞.1 : ℝ) := by
      exact_mod_cast lt_of_le_of_ne (FractionalIdeal.absNorm_nonneg 𝔞.1)
        (Ne.symm (by simp [𝔞.ne_zero]))
    have hd_pos : (0 : ℝ) < ((discr K).natAbs : ℝ) :=
      Nat.cast_pos.mpr (Int.natAbs_pos.mpr (NumberField.discr_ne_zero K))
    have hscale_pow : (idealScale K 𝔞) ^ σ * |(Algebra.norm ℚ (α : K) : ℝ)| ^ (-σ) =
        Real.exp (σ * (Real.log ((discr K).natAbs : ℝ) / 2)) * (Ideal.absNorm I.1.1 : ℝ) ^ (-σ) := by
      unfold idealScale
      rw [hnorm_α, Real.mul_rpow h𝔞_pos.le (Real.sqrt_nonneg _),
        Real.mul_rpow hI_pos.le h𝔞_pos.le]
      have hcancel : (FractionalIdeal.absNorm 𝔞.1 : ℝ) ^ σ * (FractionalIdeal.absNorm 𝔞.1 : ℝ) ^ (-σ) = 1 := by
        rw [← Real.rpow_add h𝔞_pos, add_neg_cancel, Real.rpow_zero]
      have hsqrt_pow : (Real.sqrt ((discr K).natAbs : ℝ)) ^ σ =
          Real.exp (σ * (Real.log ((discr K).natAbs : ℝ) / 2)) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hd_pos.le, Real.rpow_def_of_pos hd_pos]
        congr 1; ring
      rw [hsqrt_pow]
      calc (FractionalIdeal.absNorm 𝔞.1 : ℝ) ^ σ * Real.exp (σ * (Real.log ((discr K).natAbs : ℝ) / 2)) *
            ((Ideal.absNorm I.1.1 : ℝ) ^ (-σ) * (FractionalIdeal.absNorm 𝔞.1 : ℝ) ^ (-σ))
          = ((FractionalIdeal.absNorm 𝔞.1 : ℝ) ^ σ * (FractionalIdeal.absNorm 𝔞.1 : ℝ) ^ (-σ)) *
              (Real.exp (σ * (Real.log ((discr K).natAbs : ℝ) / 2)) * (Ideal.absNorm I.1.1 : ℝ) ^ (-σ)) := by ring
        _ = Real.exp (σ * (Real.log ((discr K).natAbs : ℝ) / 2)) * (Ideal.absNorm I.1.1 : ℝ) ^ (-σ) := by
            rw [hcancel, one_mul]
    rw [← ENNReal.ofReal_mul (heckeHaarFactor_pos K).le,
      ← ENNReal.ofReal_mul (Real.rpow_pos_of_pos (idealScale_pos K 𝔞) _).le,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
      ← ENNReal.ofReal_mul (by
        have := heckeConst_pos K
        have := realGammaℝ_pos hσ
        have := realGammaℂ_pos hσ
        positivity)]
    congr 1
    unfold heckeConst
    calc (NumberField.Units.torsionOrder K : ℝ) *
          ((idealScale K 𝔞) ^ σ *
            (heckeHaarFactor K *
              ((2 : ℝ) ^ (-(nrComplexPlaces K : ℤ)) * |(Algebra.norm ℚ (α : K) : ℝ)| ^ (-σ) *
                realGammaℝ σ ^ nrRealPlaces K * realGammaℂ σ ^ nrComplexPlaces K)))
        = ((NumberField.Units.torsionOrder K : ℝ) * (2 : ℝ) ^ (-(nrComplexPlaces K : ℤ)) * heckeHaarFactor K) *
            ((idealScale K 𝔞) ^ σ * |(Algebra.norm ℚ (α : K) : ℝ)| ^ (-σ)) *
            realGammaℝ σ ^ nrRealPlaces K * realGammaℂ σ ^ nrComplexPlaces K := by ring
      _ = ((NumberField.Units.torsionOrder K : ℝ) * (2 : ℝ) ^ (-(nrComplexPlaces K : ℤ)) * heckeHaarFactor K) *
            (Real.exp (σ * (Real.log ((discr K).natAbs : ℝ) / 2)) * (Ideal.absNorm I.1.1 : ℝ) ^ (-σ)) *
            realGammaℝ σ ^ nrRealPlaces K * realGammaℂ σ ^ nrComplexPlaces K := by rw [hscale_pow]
      _ = ((NumberField.Units.torsionOrder K : ℝ) * (2 : ℝ) ^ (-(nrComplexPlaces K : ℤ)) * heckeHaarFactor K *
            Real.exp (σ * (Real.log ((discr K).natAbs : ℝ) / 2)) *
            realGammaℝ σ ^ nrRealPlaces K * realGammaℂ σ ^ nrComplexPlaces K) *
            (Ideal.absNorm I.1.1 : ℝ) ^ (-σ) := by ring
  exact (tsum_congr fun I => horbit_val I).trans ENNReal.tsum_mul_left

/- ### Section 4: Analytic Continuation, Functional Equation, and Proof of Target B -/

private noncomputable def J_plus_real (K : Type*) [Field K] [NumberField K]
    (𝔞 : (FractionalIdeal (𝓞 K)⁰ K)ˣ) (a : ℝ) : ℝ :=
  ∫ u in Set.Ioi (0 : ℝ), thetaAvg K 𝔞 u * Real.exp (u * a / 2)

private lemma ofReal_J_plus_real (K : Type*) [Field K] [NumberField K]
    (𝔞 : (FractionalIdeal (𝓞 K)⁰ K)ˣ) (a : ℝ) :
    (J_plus_real K 𝔞 a : ℂ) = J_plus K 𝔞 (a : ℂ) := by
  unfold J_plus_real J_plus
  have h1 : ((∫ u in Set.Ioi (0 : ℝ), thetaAvg K 𝔞 u * Real.exp (u * a / 2) : ℝ) : ℂ) =
      ∫ u in Set.Ioi (0 : ℝ), ((thetaAvg K 𝔞 u * Real.exp (u * a / 2) : ℝ) : ℂ) :=
    (integral_ofReal (f := fun u : ℝ => thetaAvg K 𝔞 u * Real.exp (u * a / 2))).symm
  rw [h1]
  refine setIntegral_congr_fun measurableSet_Ioi fun u _ => ?_
  push_cast
  rfl

private lemma integrableOn_thetaAvg_exp (K : Type*) [Field K] [NumberField K]
    (𝔞 : (FractionalIdeal (𝓞 K)⁰ K)ˣ) (a : ℝ) :
    IntegrableOn (fun u : ℝ => thetaAvg K 𝔞 u * Real.exp (u * a / 2)) (Set.Ioi (0 : ℝ)) volume := by
  obtain ⟨M, hM, c, hc, hle⟩ := thetaAvg_le_exp K 𝔞
  let n : ℝ := (Module.finrank ℚ K : ℝ)
  have hn : 0 < n := Nat.cast_pos.mpr Module.finrank_pos
  have hdom := (integrableOn_superexp_Ioi hc hn (a := a / 2)).const_mul M
  have hcont : Continuous (fun u : ℝ => thetaAvg K 𝔞 u * Real.exp (u * a / 2)) :=
    (continuous_thetaAvg K 𝔞).mul (Real.continuous_exp.comp ((continuous_id.mul continuous_const).div_const _))
  refine hdom.mono' hcont.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
  have hu0 : 0 < u := hu
  rw [Real.norm_of_nonneg (mul_nonneg (thetaAvg_nonneg K 𝔞 u) (Real.exp_pos _).le)]
  have h1 := hle u hu0.le
  have h2 : 1 ≤ 1 + u := by linarith
  have h3 : thetaAvg K 𝔞 u * Real.exp (u * a / 2) ≤
      M * Real.exp (-c * Real.exp (u / n)) * Real.exp (a / 2 * u) := by
    rw [show a / 2 * u = u * a / 2 by ring]
    exact mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
  rw [sub_eq_add_neg, Real.exp_add, show -(c * Real.exp (u / n)) = -c * Real.exp (u / n) by ring]
  have hpos : 0 ≤ M * Real.exp (-c * Real.exp (u / n)) * Real.exp (a / 2 * u) := by positivity
  have h4 := mul_le_mul_of_nonneg_left h2 hpos
  linarith

private lemma integral_exp_neg_mul_Ioi {a : ℝ} (ha : 0 < a) :
    ∫ v in Set.Ioi (0 : ℝ), Real.exp (-a * v) = a⁻¹ := by
  have h := integral_exp_mul_Ioi (a := -a) (by linarith) (0 : ℝ)
  simpa using h

private lemma hecke_mellin_real_ideal (K : Type*) [Field K] [NumberField K]
    (𝔞 : (FractionalIdeal (𝓞 K)⁰ K)ˣ) {σ : ℝ} (hσ : 1 < σ) :
    Summable (fun I : {I : (Ideal (𝓞 K))⁰ // ClassGroup.mk0 I = (ClassGroup.mk K 𝔞)⁻¹} =>
      (Ideal.absNorm I.1.1 : ℝ) ^ (-σ)) ∧
    J_plus_real K 𝔞 σ + J_plus_real K (dualUnit K 𝔞) (1 - σ) + (2 / (σ - 1) - 2 / σ) =
      heckeConst K * Real.exp (σ * (Real.log ((discr K).natAbs : ℝ) / 2)) *
        realGammaℝ σ ^ nrRealPlaces K * realGammaℂ σ ^ nrComplexPlaces K *
        ∑' I : {I : (Ideal (𝓞 K))⁰ // ClassGroup.mk0 I = (ClassGroup.mk K 𝔞)⁻¹},
          (Ideal.absNorm I.1.1 : ℝ) ^ (-σ) := by
  have hσ0 : 0 < σ := by linarith
  have hfull := lintegral_thetaAvg_full K 𝔞 hσ0
  have hsplit_lhs : (∫⁻ u : ℝ, ENNReal.ofReal (thetaAvg K 𝔞 u * Real.exp (u * σ / 2))) =
      ENNReal.ofReal (J_plus_real K 𝔞 σ + J_plus_real K (dualUnit K 𝔞) (1 - σ) +
        (2 / (σ - 1) - 2 / σ)) := by
    have hunion : (∫⁻ u : ℝ, ENNReal.ofReal (thetaAvg K 𝔞 u * Real.exp (u * σ / 2))) =
        (∫⁻ u in Set.Iio (0 : ℝ), ENNReal.ofReal (thetaAvg K 𝔞 u * Real.exp (u * σ / 2))) +
        (∫⁻ u in Set.Ioi (0 : ℝ), ENNReal.ofReal (thetaAvg K 𝔞 u * Real.exp (u * σ / 2))) := by
      have h1 : (Set.univ : Set ℝ) = Set.Iio 0 ∪ Set.Ici 0 := (Set.Iio_union_Ici).symm
      have hdisj : Disjoint (Set.Iio (0 : ℝ)) (Set.Ici 0) :=
        Set.disjoint_left.mpr fun x (h1 : x < 0) (h2 : 0 ≤ x) => not_lt_of_ge h2 h1
      rw [← setLIntegral_univ, h1, lintegral_union measurableSet_Ici hdisj]
      congr 1
      exact setLIntegral_congr (Ioi_ae_eq_Ici.symm)
    rw [hunion]
    have hpos_part : (∫⁻ u in Set.Ioi (0 : ℝ), ENNReal.ofReal (thetaAvg K 𝔞 u * Real.exp (u * σ / 2))) =
        ENNReal.ofReal (J_plus_real K 𝔞 σ) :=
      (ofReal_integral_eq_lintegral_ofReal (integrableOn_thetaAvg_exp K 𝔞 σ)
        (Filter.Eventually.of_forall fun u => mul_nonneg (thetaAvg_nonneg K 𝔞 u) (Real.exp_pos _).le)).symm
    have hneg_part : (∫⁻ u in Set.Iio (0 : ℝ), ENNReal.ofReal (thetaAvg K 𝔞 u * Real.exp (u * σ / 2))) =
        ENNReal.ofReal (J_plus_real K (dualUnit K 𝔞) (1 - σ) + (2 / (σ - 1) - 2 / σ)) := by
      have hmp : MeasurePreserving (fun v : ℝ => -v) volume volume := Measure.measurePreserving_neg volume
      have hpre : (fun v : ℝ => -v) ⁻¹' Set.Iio (0 : ℝ) = Set.Ioi (0 : ℝ) := by
        ext v; simp
      have hchg := hmp.setLIntegral_comp_preimage_emb (Homeomorph.neg ℝ).measurableEmbedding
        (fun u : ℝ => ENNReal.ofReal (thetaAvg K 𝔞 u * Real.exp (u * σ / 2))) (Set.Iio (0 : ℝ))
      rw [hpre] at hchg
      rw [← hchg]
      have hrew : ∀ v : ℝ, thetaAvg K 𝔞 (-v) * Real.exp (-v * σ / 2) =
          thetaAvg K (dualUnit K 𝔞) v * Real.exp (v * (1 - σ) / 2) +
            (Real.exp (-((σ - 1) / 2) * v) - Real.exp (-(σ / 2) * v)) := by
        intro v
        have hfe := one_add_thetaAvg_eq K 𝔞 (-v)
        rw [neg_neg] at hfe
        have h1 : thetaAvg K 𝔞 (-v) =
            Real.exp (v / 2) * thetaAvg K (dualUnit K 𝔞) v + Real.exp (v / 2) - 1 := by
          linarith
        rw [h1]
        have he1 : Real.exp (v / 2) * Real.exp (-v * σ / 2) = Real.exp (v * (1 - σ) / 2) := by
          rw [← Real.exp_add]; congr 1; ring
        have he2 : v * (1 - σ) / 2 = -((σ - 1) / 2) * v := by ring
        have he3 : Real.exp (-v * σ / 2) = Real.exp (-(σ / 2) * v) := by congr 1; ring
        calc (Real.exp (v / 2) * thetaAvg K (dualUnit K 𝔞) v + Real.exp (v / 2) - 1) * Real.exp (-v * σ / 2)
            = thetaAvg K (dualUnit K 𝔞) v * (Real.exp (v / 2) * Real.exp (-v * σ / 2)) +
                (Real.exp (v / 2) * Real.exp (-v * σ / 2) - Real.exp (-v * σ / 2)) := by ring
          _ = thetaAvg K (dualUnit K 𝔞) v * Real.exp (v * (1 - σ) / 2) +
                (Real.exp (-((σ - 1) / 2) * v) - Real.exp (-(σ / 2) * v)) := by
              rw [he1, he3]
              congr 2; rw [he2]
      have hint1 : IntegrableOn (fun v : ℝ => thetaAvg K (dualUnit K 𝔞) v * Real.exp (v * (1 - σ) / 2))
          (Set.Ioi (0 : ℝ)) volume := integrableOn_thetaAvg_exp K (dualUnit K 𝔞) (1 - σ)
      have hint2 : IntegrableOn (fun v : ℝ => Real.exp (-((σ - 1) / 2) * v)) (Set.Ioi (0 : ℝ)) volume :=
        integrableOn_exp_mul_Ioi (a := -((σ - 1) / 2)) (by linarith) 0
      have hint3 : IntegrableOn (fun v : ℝ => Real.exp (-(σ / 2) * v)) (Set.Ioi (0 : ℝ)) volume :=
        integrableOn_exp_mul_Ioi (a := -(σ / 2)) (by linarith) 0
      have hint23 : IntegrableOn (fun v : ℝ => Real.exp (-((σ - 1) / 2) * v) - Real.exp (-(σ / 2) * v))
          (Set.Ioi (0 : ℝ)) volume := hint2.sub hint3
      have hint_all : IntegrableOn (fun v : ℝ => thetaAvg K 𝔞 (-v) * Real.exp (-v * σ / 2))
          (Set.Ioi (0 : ℝ)) volume :=
        (hint1.add hint23).congr_fun (fun v _ => (hrew v).symm) measurableSet_Ioi
      rw [← ofReal_integral_eq_lintegral_ofReal hint_all
        (Filter.Eventually.of_forall fun v => mul_nonneg (thetaAvg_nonneg K 𝔞 (-v)) (Real.exp_pos _).le)]
      congr 1
      simp_rw [hrew]
      rw [integral_add hint1 hint23, integral_sub hint2 hint3,
        integral_exp_neg_mul_Ioi (by linarith : 0 < (σ - 1) / 2),
        integral_exp_neg_mul_Ioi (by linarith : 0 < σ / 2)]
      change J_plus_real K (dualUnit K 𝔞) (1 - σ) + (((σ - 1) / 2)⁻¹ - (σ / 2)⁻¹) = _
      congr 1
      field_simp [(by linarith : σ - 1 ≠ 0), hσ0.ne']
    rw [hpos_part, hneg_part, ← ENNReal.ofReal_add]
    · congr 1; ring
    · exact add_nonneg (setIntegral_nonneg measurableSet_Ioi fun u _ =>
        mul_nonneg (thetaAvg_nonneg K (dualUnit K 𝔞) u) (Real.exp_pos _).le)
        (by
          have h1 : 2 / σ ≤ 2 / (σ - 1) := div_le_div_of_nonneg_left zero_le_two (by linarith) (by linarith)
          linarith)
    · exact setIntegral_nonneg measurableSet_Ioi fun u _ =>
        mul_nonneg (thetaAvg_nonneg K 𝔞 u) (Real.exp_pos _).le
  rw [hsplit_lhs] at hfull
  let Cval : ℝ := heckeConst K * Real.exp (σ * (Real.log ((discr K).natAbs : ℝ) / 2)) *
    realGammaℝ σ ^ nrRealPlaces K * realGammaℂ σ ^ nrComplexPlaces K
  have hCval_pos : 0 < Cval := by
    have := heckeConst_pos K
    have := realGammaℝ_pos hσ0
    have := realGammaℂ_pos hσ0
    positivity
  have htsum_ne_top : (∑' I : {I : (Ideal (𝓞 K))⁰ // ClassGroup.mk0 I = (ClassGroup.mk K 𝔞)⁻¹},
      ENNReal.ofReal ((Ideal.absNorm I.1.1 : ℝ) ^ (-σ))) ≠ ⊤ := by
    intro htop
    have hmul_top : ENNReal.ofReal Cval *
        (∑' I : {I : (Ideal (𝓞 K))⁰ // ClassGroup.mk0 I = (ClassGroup.mk K 𝔞)⁻¹},
          ENNReal.ofReal ((Ideal.absNorm I.1.1 : ℝ) ^ (-σ))) = ⊤ := by
      rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hCval_pos).ne']
    exact ENNReal.ofReal_ne_top (hfull.trans hmul_top)
  have hsumm : Summable (fun I : {I : (Ideal (𝓞 K))⁰ // ClassGroup.mk0 I = (ClassGroup.mk K 𝔞)⁻¹} =>
      (Ideal.absNorm I.1.1 : ℝ) ^ (-σ)) := by
    let B : ℝ := (J_plus_real K 𝔞 σ + J_plus_real K (dualUnit K 𝔞) (1 - σ) +
      (2 / (σ - 1) - 2 / σ)) / Cval
    refine summable_of_sum_le (c := B) (fun _ => Real.rpow_nonneg (Nat.cast_nonneg _) _) fun s => ?_
    have hsum_le_enn : ENNReal.ofReal (Cval * ∑ I ∈ s, (Ideal.absNorm I.1.1 : ℝ) ^ (-σ)) ≤
        ENNReal.ofReal (J_plus_real K 𝔞 σ + J_plus_real K (dualUnit K 𝔞) (1 - σ) +
          (2 / (σ - 1) - 2 / σ)) := by
      rw [hfull, ENNReal.ofReal_mul hCval_pos.le,
        ENNReal.ofReal_sum_of_nonneg (fun _ _ => Real.rpow_nonneg (Nat.cast_nonneg _) _)]
      gcongr
      exact ENNReal.sum_le_tsum s
    have hle_real : Cval * ∑ I ∈ s, (Ideal.absNorm I.1.1 : ℝ) ^ (-σ) ≤
        J_plus_real K 𝔞 σ + J_plus_real K (dualUnit K 𝔞) (1 - σ) + (2 / (σ - 1) - 2 / σ) :=
      (ENNReal.ofReal_le_ofReal_iff (add_nonneg (add_nonneg
        (setIntegral_nonneg measurableSet_Ioi fun u _ =>
          mul_nonneg (thetaAvg_nonneg K 𝔞 u) (Real.exp_pos _).le)
        (setIntegral_nonneg measurableSet_Ioi fun u _ =>
          mul_nonneg (thetaAvg_nonneg K (dualUnit K 𝔞) u) (Real.exp_pos _).le))
        (by
          have h1 : 2 / σ ≤ 2 / (σ - 1) := div_le_div_of_nonneg_left zero_le_two (by linarith) (by linarith)
          linarith))).mp hsum_le_enn
    exact (le_div_iff₀' hCval_pos).mpr hle_real
  refine ⟨hsumm, ?_⟩
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => Real.rpow_nonneg (Nat.cast_nonneg _) _) hsumm,
    ← ENNReal.ofReal_mul hCval_pos.le] at hfull
  exact (ENNReal.ofReal_eq_ofReal_iff
    (add_nonneg (add_nonneg
      (setIntegral_nonneg measurableSet_Ioi fun u _ =>
        mul_nonneg (thetaAvg_nonneg K 𝔞 u) (Real.exp_pos _).le)
      (setIntegral_nonneg measurableSet_Ioi fun u _ =>
        mul_nonneg (thetaAvg_nonneg K (dualUnit K 𝔞) u) (Real.exp_pos _).le))
      (by
        have h1 : 2 / σ ≤ 2 / (σ - 1) := div_le_div_of_nonneg_left zero_le_two (by linarith) (by linarith)
        linarith))
    (mul_nonneg hCval_pos.le (tsum_nonneg fun _ => Real.rpow_nonneg (Nat.cast_nonneg _) _))).mp hfull

/-- Representative fractional ideal unit for each ideal class `C ∈ ClassGroup (𝓞 K)`. -/
private noncomputable def repIdeal (K : Type*) [Field K] [NumberField K]
    (C : ClassGroup (𝓞 K)) : (FractionalIdeal (𝓞 K)⁰ K)ˣ :=
  FractionalIdeal.mk0 K (ClassGroup.mk0_surjective C).choose

private lemma classGroup_mk_repIdeal (K : Type*) [Field K] [NumberField K]
    (C : ClassGroup (𝓞 K)) : ClassGroup.mk K (repIdeal K C) = C := by
  unfold repIdeal
  rw [ClassGroup.mk_mk0, (ClassGroup.mk0_surjective C).choose_spec]

private lemma exists_mul_of_classGroup_mk_eq (K : Type*) [Field K] [NumberField K]
    {𝔞 𝔟 : (FractionalIdeal (𝓞 K)⁰ K)ˣ} (h : ClassGroup.mk K 𝔞 = ClassGroup.mk K 𝔟) :
    ∃ α : Kˣ, 𝔞.1 = FractionalIdeal.spanSingleton (𝓞 K)⁰ (α : K) * 𝔟.1 := by
  have h1 : ClassGroup.mk K (𝔞 * 𝔟⁻¹) = 1 := by rw [map_mul, map_inv, h, mul_inv_cancel]
  rcases ClassGroup.mk_eq_one_iff.mp h1 with ⟨x, hx⟩
  have hsp : FractionalIdeal.spanSingleton (𝓞 K)⁰ x = 𝔞.1 * (𝔟⁻¹ : (FractionalIdeal (𝓞 K)⁰ K)ˣ).1 := by
    apply FractionalIdeal.coeToSubmodule_injective
    dsimp only
    rw [FractionalIdeal.coe_spanSingleton, ← hx]
    rfl
  have hx0 : x ≠ 0 := by
    intro h0
    rw [h0, FractionalIdeal.spanSingleton_zero] at hsp
    exact Units.ne_zero (𝔞 * 𝔟⁻¹) hsp.symm
  refine ⟨Units.mk0 x hx0, ?_⟩
  calc 𝔞.1 = (𝔞.1 * (𝔟⁻¹ : (FractionalIdeal (𝓞 K)⁰ K)ˣ).1) * 𝔟.1 := by
        rw [mul_assoc, Units.inv_mul, mul_one]
    _ = FractionalIdeal.spanSingleton (𝓞 K)⁰ (Units.mk0 x hx0 : K) * 𝔟.1 := by rw [← hsp]; rfl

/-- The entire completed Dedekind zeta function `Ξ_K(s) = s(s - 1) Λ_K(s)` (up to `heckeConst K`). -/
private noncomputable def heckeXi (K : Type*) [Field K] [NumberField K] (s : ℂ) : ℂ :=
  ∑ C : ClassGroup (𝓞 K),
    (s * (s - 1) * (J_plus K (repIdeal K C) s + J_plus K (dualUnit K (repIdeal K C)) (1 - s)) + 2)

private lemma differentiable_heckeXi (K : Type*) [Field K] [NumberField K] :
    Differentiable ℂ (heckeXi K) := by
  unfold heckeXi
  refine Differentiable.fun_sum fun C _ => ?_
  exact ((differentiable_id.mul (differentiable_id.sub (differentiable_const 1))).mul
    ((differentiable_J_plus K (repIdeal K C)).add
      ((differentiable_J_plus K (dualUnit K (repIdeal K C))).comp
        ((differentiable_const 1).sub differentiable_id)))).add (differentiable_const 2)

private lemma heckeXi_one_sub (K : Type*) [Field K] [NumberField K] (s : ℂ) :
    heckeXi K (1 - s) = heckeXi K s := by
  let D₀ : ClassGroup (𝓞 K) := ClassGroup.mk K (dualUnit K 1)
  have hdual_cls : ∀ 𝔞 : (FractionalIdeal (𝓞 K)⁰ K)ˣ,
      ClassGroup.mk K (dualUnit K 𝔞) = D₀ * (ClassGroup.mk K 𝔞)⁻¹ := by
    intro 𝔞
    have hmul : dualUnit K 𝔞 * 𝔞 = dualUnit K 1 := by
      apply Units.ext
      exact FractionalIdeal.dual_mul_self (A := ℤ) (K := ℚ) 𝔞.ne_zero
    have h1 := congrArg (ClassGroup.mk K) hmul
    rw [map_mul] at h1
    exact eq_mul_inv_of_mul_eq h1
  let eDual : ClassGroup (𝓞 K) ≃ ClassGroup (𝓞 K) :=
    { toFun := fun C => D₀ * C⁻¹
      invFun := fun C => D₀ * C⁻¹
      left_inv := fun C => by simp [mul_comm]
      right_inv := fun C => by simp [mul_comm] }
  have hJ_dual : ∀ (C : ClassGroup (𝓞 K)) (z : ℂ),
      J_plus K (dualUnit K (repIdeal K C)) z = J_plus K (repIdeal K (eDual C)) z := by
    intro C z
    have hmk : ClassGroup.mk K (dualUnit K (repIdeal K C)) = ClassGroup.mk K (repIdeal K (eDual C)) := by
      rw [hdual_cls, classGroup_mk_repIdeal, classGroup_mk_repIdeal]
      rfl
    have havg : ∀ u, thetaAvg K (dualUnit K (repIdeal K C)) u = thetaAvg K (repIdeal K (eDual C)) u :=
      thetaAvg_eq_of_exists_mul K _ _ (exists_mul_of_classGroup_mk_eq K hmk)
    unfold J_plus
    simp_rw [havg]
  unfold heckeXi
  have hpoly : (1 - s) * ((1 - s) - 1) = s * (s - 1) := by ring
  simp_rw [hpoly, sub_sub_cancel, hJ_dual]
  have hsum_eq : (∑ C : ClassGroup (𝓞 K),
      (s * (s - 1) * (J_plus K (repIdeal K C) (1 - s) + J_plus K (repIdeal K (eDual C)) s) + 2)) =
      (∑ C : ClassGroup (𝓞 K),
      (s * (s - 1) * (J_plus K (repIdeal K C) s + J_plus K (repIdeal K (eDual C)) (1 - s)) + 2)) := by
    have hre1 : ∑ C : ClassGroup (𝓞 K), J_plus K (repIdeal K (eDual C)) s =
        ∑ C : ClassGroup (𝓞 K), J_plus K (repIdeal K C) s :=
      Fintype.sum_equiv eDual _ _ fun _ => rfl
    have hre2 : ∑ C : ClassGroup (𝓞 K), J_plus K (repIdeal K (eDual C)) (1 - s) =
        ∑ C : ClassGroup (𝓞 K), J_plus K (repIdeal K C) (1 - s) :=
      Fintype.sum_equiv eDual _ _ fun _ => rfl
    simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [hre1, hre2]
    ring
  exact hsum_eq

/-- The archimedean Gamma + discriminant factor `G_K(s)` from the ERH functional equation statement. -/
noncomputable def heckeG (K : Type*) [Field K] [NumberField K] (s : ℂ) : ℂ :=
  s * cexp (s * (Real.log (discr K).natAbs / 2 : ℝ)) *
    Gammaℝ s ^ nrRealPlaces K * Gammaℂ s ^ nrComplexPlaces K

/-- Explicit entire inverse `G_inv(s)` of `heckeG K s` (cancelling the simple pole of `Gammaℝ`/`Gammaℂ` at `0`). -/
private noncomputable def heckeG_inv (K : Type*) [Field K] [NumberField K] (s : ℂ) : ℂ :=
  if 0 < nrRealPlaces K then
    cexp (-s * (Real.log (discr K).natAbs / 2 : ℝ)) *
      ((1 / 2 : ℂ) * (Real.pi : ℂ) ^ (s / 2) * (Gamma (s / 2 + 1))⁻¹) *
      (Gammaℝ s)⁻¹ ^ (nrRealPlaces K - 1) * (Gammaℂ s)⁻¹ ^ nrComplexPlaces K
  else
    cexp (-s * (Real.log (discr K).natAbs / 2 : ℝ)) *
      ((1 / 2 : ℂ) * (2 * Real.pi : ℂ) ^ s * (Gamma (s + 1))⁻¹) *
      (Gammaℝ s)⁻¹ ^ nrRealPlaces K * (Gammaℂ s)⁻¹ ^ (nrComplexPlaces K - 1)

private lemma differentiable_heckeG_inv (K : Type*) [Field K] [NumberField K] :
    Differentiable ℂ (heckeG_inv K) := by
  unfold heckeG_inv
  split_ifs
  · refine (((Complex.differentiable_exp.comp
        (differentiable_id.neg.mul (differentiable_const _))).mul
      (((differentiable_const _).mul
        ((differentiable_id.div_const (2 : ℂ)).const_cpow (Or.inl (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)))).mul
        (Complex.differentiable_one_div_Gamma.comp ((differentiable_id.div_const (2 : ℂ)).add (differentiable_const 1))))).mul
      (Complex.differentiable_Gammaℝ_inv.pow _)).mul
      (Complex.differentiable_Gammaℂ_inv.pow _)
  · refine (((Complex.differentiable_exp.comp
        (differentiable_id.neg.mul (differentiable_const _))).mul
      (((differentiable_const _).mul
        (differentiable_id.const_cpow (Or.inl (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))))).mul
        (Complex.differentiable_one_div_Gamma.comp (differentiable_id.add (differentiable_const 1))))).mul
      (Complex.differentiable_Gammaℝ_inv.pow _)).mul
      (Complex.differentiable_Gammaℂ_inv.pow _)

private lemma heckeG_mul_inv (K : Type*) [Field K] [NumberField K] {s : ℂ} (hs : 0 < s.re) :
    heckeG K s * heckeG_inv K s = 1 := by
  have hs0 : s ≠ 0 := fun h => by rw [h, zero_re] at hs; exact lt_irrefl 0 hs
  have hgr_ne : Gammaℝ s ≠ 0 := Gammaℝ_ne_zero_of_re_pos hs
  have hgc_ne : Gammaℂ s ≠ 0 := by
    rw [Gammaℂ_def]
    refine mul_ne_zero (mul_ne_zero two_ne_zero ?_) (Complex.Gamma_ne_zero_of_re_pos hs)
    exact cpow_ne_zero_iff.mpr (Or.inl (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)))
  have hexp_cancel : cexp (s * (Real.log (discr K).natAbs / 2 : ℝ)) *
      cexp (-s * (Real.log (discr K).natAbs / 2 : ℝ)) = 1 := by
    rw [← Complex.exp_add]; convert Complex.exp_zero; ring
  unfold heckeG heckeG_inv
  split_ifs with hr
  · have hr1 : nrRealPlaces K = (nrRealPlaces K - 1) + 1 := by omega
    have hlead : s * Gammaℝ s * ((1 / 2 : ℂ) * (Real.pi : ℂ) ^ (s / 2) * (Gamma (s / 2 + 1))⁻¹) = 1 := by
      rw [Gammaℝ_def, Complex.Gamma_add_one (s / 2) (div_ne_zero hs0 two_ne_zero)]
      have hpi : (Real.pi : ℂ) ^ (-s / 2) * (Real.pi : ℂ) ^ (s / 2) = 1 := by
        rw [← Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero),
          show -s / 2 + s / 2 = 0 by ring, Complex.cpow_zero]
      have hgam_ne : Gamma (s / 2) ≠ 0 :=
        Complex.Gamma_ne_zero_of_re_pos (by rw [div_ofNat_re]; exact half_pos hs)
      rw [mul_inv, inv_div]
      calc s * ((Real.pi : ℂ) ^ (-s / 2) * Gamma (s / 2)) *
            ((1 / 2 : ℂ) * (Real.pi : ℂ) ^ (s / 2) * ((2 / s) * (Gamma (s / 2))⁻¹))
          = ((Real.pi : ℂ) ^ (-s / 2) * (Real.pi : ℂ) ^ (s / 2)) *
              (Gamma (s / 2) * (Gamma (s / 2))⁻¹) * (s * (1 / 2 : ℂ) * (2 / s)) := by ring
        _ = 1 * 1 * 1 := by
              rw [hpi, mul_inv_cancel₀ hgam_ne]
              congr 1; field_simp [hs0]
        _ = 1 := by ring
    conv_lhs => rw [hr1, pow_succ]
    calc s * cexp (s * ↑(Real.log ↑(discr K).natAbs / 2)) *
          (Gammaℝ s ^ (nrRealPlaces K - 1) * Gammaℝ s) * Gammaℂ s ^ nrComplexPlaces K *
          (cexp (-s * ↑(Real.log ↑(discr K).natAbs / 2)) *
            ((1 / 2 : ℂ) * ↑Real.pi ^ (s / 2) * (Gamma (s / 2 + 1))⁻¹) *
            (Gammaℝ s)⁻¹ ^ (nrRealPlaces K - 1) * (Gammaℂ s)⁻¹ ^ nrComplexPlaces K)
        = (cexp (s * ↑(Real.log ↑(discr K).natAbs / 2)) * cexp (-s * ↑(Real.log ↑(discr K).natAbs / 2))) *
          (s * Gammaℝ s * ((1 / 2 : ℂ) * ↑Real.pi ^ (s / 2) * (Gamma (s / 2 + 1))⁻¹)) *
          ((Gammaℝ s * (Gammaℝ s)⁻¹) ^ (nrRealPlaces K - 1)) *
          ((Gammaℂ s * (Gammaℂ s)⁻¹) ^ nrComplexPlaces K) := by
            simp only [mul_pow]; ring
      _ = 1 := by
            rw [hexp_cancel, hlead, mul_inv_cancel₀ hgr_ne, mul_inv_cancel₀ hgc_ne, one_pow, one_pow]
            ring
  · have hc_pos : 0 < nrComplexPlaces K := by
      have htot := NumberField.InfinitePlace.card_add_two_mul_card_eq_rank K
      have hfin : 0 < Module.finrank ℚ K := Module.finrank_pos
      have hr0 : nrRealPlaces K = 0 := by omega
      omega
    have hc1 : nrComplexPlaces K = (nrComplexPlaces K - 1) + 1 := by omega
    have hlead : s * Gammaℂ s * ((1 / 2 : ℂ) * (2 * Real.pi : ℂ) ^ s * (Gamma (s + 1))⁻¹) = 1 := by
      rw [Gammaℂ_def, Complex.Gamma_add_one s hs0]
      have h2pi_ne : (2 * Real.pi : ℂ) ≠ 0 :=
        mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
      have hpi : (2 * Real.pi : ℂ) ^ (-s) * (2 * Real.pi : ℂ) ^ s = 1 := by
        rw [← Complex.cpow_add _ _ h2pi_ne, neg_add_cancel, Complex.cpow_zero]
      have hgam_ne : Gamma s ≠ 0 := Complex.Gamma_ne_zero_of_re_pos hs
      rw [mul_inv]
      calc s * (2 * (2 * Real.pi : ℂ) ^ (-s) * Gamma s) *
            ((1 / 2 : ℂ) * (2 * Real.pi : ℂ) ^ s * (s⁻¹ * (Gamma s)⁻¹))
          = ((2 * Real.pi : ℂ) ^ (-s) * (2 * Real.pi : ℂ) ^ s) *
              (Gamma s * (Gamma s)⁻¹) * (s * s⁻¹) * (2 * (1 / 2 : ℂ)) := by ring
        _ = 1 := by
              rw [hpi, mul_inv_cancel₀ hgam_ne, mul_inv_cancel₀ hs0]
              norm_num
    conv_lhs => rw [hc1, pow_succ]
    calc s * cexp (s * ↑(Real.log ↑(discr K).natAbs / 2)) *
          Gammaℝ s ^ nrRealPlaces K * (Gammaℂ s ^ (nrComplexPlaces K - 1) * Gammaℂ s) *
          (cexp (-s * ↑(Real.log ↑(discr K).natAbs / 2)) *
            ((1 / 2 : ℂ) * (2 * ↑Real.pi) ^ s * (Gamma (s + 1))⁻¹) *
            (Gammaℝ s)⁻¹ ^ nrRealPlaces K * (Gammaℂ s)⁻¹ ^ (nrComplexPlaces K - 1))
        = (cexp (s * ↑(Real.log ↑(discr K).natAbs / 2)) * cexp (-s * ↑(Real.log ↑(discr K).natAbs / 2))) *
          (s * Gammaℂ s * ((1 / 2 : ℂ) * (2 * ↑Real.pi) ^ s * (Gamma (s + 1))⁻¹)) *
          ((Gammaℝ s * (Gammaℝ s)⁻¹) ^ nrRealPlaces K) *
          ((Gammaℂ s * (Gammaℂ s)⁻¹) ^ (nrComplexPlaces K - 1)) := by
            simp only [mul_pow]; ring
      _ = 1 := by
            rw [hexp_cancel, hlead, mul_inv_cancel₀ hgr_ne, mul_inv_cancel₀ hgc_ne, one_pow, one_pow]
            ring

/-- The entire analytic continuation `Φ_K(s)` of `(s - 1) * dedekindZeta K s`. -/
noncomputable def heckePhi (K : Type*) [Field K] [NumberField K] (s : ℂ) : ℂ :=
  (heckeConst K : ℂ)⁻¹ * heckeG_inv K s * heckeXi K s

lemma differentiable_heckePhi (K : Type*) [Field K] [NumberField K] :
    Differentiable ℂ (heckePhi K) :=
  ((differentiable_const _).mul (differentiable_heckeG_inv K)).mul (differentiable_heckeXi K)

lemma heckePhi_functional_eq (K : Type*) [Field K] [NumberField K]
    {s : ℂ} (h0 : 0 < s.re) (h1 : s.re < 1) :
    heckeG K s * heckePhi K s = heckeG K (1 - s) * heckePhi K (1 - s) := by
  have h1s : 0 < (1 - s).re := by simp [sub_re]; linarith
  unfold heckePhi
  have hL : heckeG K s * ((heckeConst K : ℂ)⁻¹ * heckeG_inv K s * heckeXi K s) =
      (heckeConst K : ℂ)⁻¹ * heckeXi K s := by
    calc heckeG K s * ((heckeConst K : ℂ)⁻¹ * heckeG_inv K s * heckeXi K s)
        = (heckeConst K : ℂ)⁻¹ * (heckeG K s * heckeG_inv K s) * heckeXi K s := by ring
      _ = (heckeConst K : ℂ)⁻¹ * heckeXi K s := by rw [heckeG_mul_inv K h0, mul_one]
  have hR : heckeG K (1 - s) * ((heckeConst K : ℂ)⁻¹ * heckeG_inv K (1 - s) * heckeXi K (1 - s)) =
      (heckeConst K : ℂ)⁻¹ * heckeXi K (1 - s) := by
    calc heckeG K (1 - s) * ((heckeConst K : ℂ)⁻¹ * heckeG_inv K (1 - s) * heckeXi K (1 - s))
        = (heckeConst K : ℂ)⁻¹ * (heckeG K (1 - s) * heckeG_inv K (1 - s)) * heckeXi K (1 - s) := by ring
      _ = (heckeConst K : ℂ)⁻¹ * heckeXi K (1 - s) := by rw [heckeG_mul_inv K h1s, mul_one]
  rw [hL, hR, heckeXi_one_sub]

private lemma tsum_nzd_eq_sum_classGroup (K : Type*) [Field K] [NumberField K]
    {σ : ℝ} (heach : ∀ C : ClassGroup (𝓞 K),
      Summable (fun I : {I : (Ideal (𝓞 K))⁰ // ClassGroup.mk0 I = (ClassGroup.mk K (repIdeal K C))⁻¹} =>
        (Ideal.absNorm I.1.1 : ℝ) ^ (-σ))) :
    Summable (fun I : (Ideal (𝓞 K))⁰ => (Ideal.absNorm I.1 : ℝ) ^ (-σ)) ∧
    (∑ C : ClassGroup (𝓞 K),
      ∑' I : {I : (Ideal (𝓞 K))⁰ // ClassGroup.mk0 I = (ClassGroup.mk K (repIdeal K C))⁻¹},
        (Ideal.absNorm I.1.1 : ℝ) ^ (-σ)) =
      ∑' I : (Ideal (𝓞 K))⁰, (Ideal.absNorm I.1 : ℝ) ^ (-σ) := by
  let eCls : (Σ C : ClassGroup (𝓞 K),
      {I : (Ideal (𝓞 K))⁰ // ClassGroup.mk0 I = (ClassGroup.mk K (repIdeal K C))⁻¹}) ≃
      (Ideal (𝓞 K))⁰ :=
    { toFun := fun p => p.2.1
      invFun := fun I => ⟨(ClassGroup.mk0 I)⁻¹, ⟨I, by rw [classGroup_mk_repIdeal, inv_inv]⟩⟩
      left_inv := fun ⟨C, I, hI⟩ => by
        have hC : (ClassGroup.mk0 I)⁻¹ = C := by rw [hI, classGroup_mk_repIdeal, inv_inv]
        subst hC
        rfl
      right_inv := fun _ => rfl }
  have hsumm_sigma : Summable (fun p : Σ C : ClassGroup (𝓞 K),
      {I : (Ideal (𝓞 K))⁰ // ClassGroup.mk0 I = (ClassGroup.mk K (repIdeal K C))⁻¹} =>
      (Ideal.absNorm p.2.1.1 : ℝ) ^ (-σ)) :=
    (summable_sigma_of_nonneg (fun _ => Real.rpow_nonneg (Nat.cast_nonneg _) _)).mpr
      ⟨heach, summable_of_hasFiniteSupport (Set.toFinite _)⟩
  have hsumm_nzd : Summable (fun I : (Ideal (𝓞 K))⁰ => (Ideal.absNorm I.1 : ℝ) ^ (-σ)) :=
    (eCls.summable_iff).mp hsumm_sigma
  refine ⟨hsumm_nzd, ?_⟩
  rw [← eCls.tsum_eq]
  change (∑ C : ClassGroup (𝓞 K),
      ∑' I : {I : (Ideal (𝓞 K))⁰ // ClassGroup.mk0 I = (ClassGroup.mk K (repIdeal K C))⁻¹},
        (Ideal.absNorm I.1.1 : ℝ) ^ (-σ)) =
      ∑' p : Σ C : ClassGroup (𝓞 K),
        {I : (Ideal (𝓞 K))⁰ // ClassGroup.mk0 I = (ClassGroup.mk K (repIdeal K C))⁻¹},
        (Ideal.absNorm p.2.1.1 : ℝ) ^ (-σ)
  rw [hsumm_sigma.tsum_sigma' heach, tsum_fintype]

/-- Group the ideal-class zeta sums into `dedekindZeta K (σ : ℂ)` for real `σ > 1`. -/
private lemma dedekindZeta_eq_sum_classGroup (K : Type*) [Field K] [NumberField K]
    {σ : ℝ} (heach : ∀ C : ClassGroup (𝓞 K),
      Summable (fun I : {I : (Ideal (𝓞 K))⁰ // ClassGroup.mk0 I = (ClassGroup.mk K (repIdeal K C))⁻¹} =>
        (Ideal.absNorm I.1.1 : ℝ) ^ (-σ))) :
    LSeriesSummable (fun n : ℕ => (Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = n} : ℂ)) (σ : ℂ) ∧
    dedekindZeta K (σ : ℂ) =
      ((∑ C : ClassGroup (𝓞 K),
        ∑' I : {I : (Ideal (𝓞 K))⁰ // ClassGroup.mk0 I = (ClassGroup.mk K (repIdeal K C))⁻¹},
          (Ideal.absNorm I.1.1 : ℝ) ^ (-σ) : ℝ) : ℂ) := by
  obtain ⟨hsumm_nzd, htsum_cls⟩ := tsum_nzd_eq_sum_classGroup K heach
  let eNorm : (Σ n : {n : ℕ // n ≠ 0}, {I : Ideal (𝓞 K) // Ideal.absNorm I = n.1}) ≃
      (Ideal (𝓞 K))⁰ :=
    { toFun := fun p => ⟨p.2.1, mem_nonZeroDivisors_of_ne_zero (by
        intro hbot
        apply p.1.2
        rw [← p.2.2, hbot]
        exact Ideal.absNorm_bot)⟩
      invFun := fun I => ⟨⟨Ideal.absNorm I.1, Ideal.absNorm_ne_zero_of_nonZeroDivisors I⟩, ⟨I.1, rfl⟩⟩
      left_inv := fun ⟨⟨n, hn⟩, ⟨I, hI⟩⟩ => by dsimp only; cases hI; rfl
      right_inv := fun _ => rfl }
  have hsumm_norm_sig : Summable (fun p : Σ n : {n : ℕ // n ≠ 0}, {I : Ideal (𝓞 K) // Ideal.absNorm I = n.1} =>
      (Ideal.absNorm p.2.1 : ℝ) ^ (-σ)) :=
    (eNorm.summable_iff).mpr hsumm_nzd
  have hfin_fiber : ∀ n : {n : ℕ // n ≠ 0}, Finite {I : Ideal (𝓞 K) // Ideal.absNorm I = n.1} := fun n =>
    (Ideal.finite_setOfPred_absNorm_eq (S := 𝓞 K) n.1).to_subtype
  have hfiber_sum : ∀ n : {n : ℕ // n ≠ 0},
      (∑' I : {I : Ideal (𝓞 K) // Ideal.absNorm I = n.1}, (Ideal.absNorm I.1 : ℝ) ^ (-σ)) =
      (Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = n.1} : ℝ) * (n.1 : ℝ) ^ (-σ) := by
    intro n
    let _ : Fintype {I : Ideal (𝓞 K) // Ideal.absNorm I = n.1} := Fintype.ofFinite _
    rw [tsum_fintype]
    have hcon : ∀ I : {I : Ideal (𝓞 K) // Ideal.absNorm I = n.1},
        (Ideal.absNorm I.1 : ℝ) ^ (-σ) = (n.1 : ℝ) ^ (-σ) := fun I => by rw [I.2]
    simp_rw [hcon, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.card_eq_fintype_card]
  have hsumm_pos_nat : Summable (fun n : {n : ℕ // n ≠ 0} =>
      (Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = n.1} : ℝ) * (n.1 : ℝ) ^ (-σ)) := by
    have h1 := (summable_sigma_of_nonneg (fun _ => Real.rpow_nonneg (Nat.cast_nonneg _) _)).mp hsumm_norm_sig
    exact h1.2.congr hfiber_sum
  have htsum_norm : (∑' I : (Ideal (𝓞 K))⁰, (Ideal.absNorm I.1 : ℝ) ^ (-σ)) =
      ∑' n : ℕ, if n = 0 then (0 : ℝ) else
        (Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = n} : ℝ) * (n : ℝ) ^ (-σ) := by
    have hnn_nzd : ∀ I : (Ideal (𝓞 K))⁰, 0 ≤ (Ideal.absNorm I.1 : ℝ) ^ (-σ) := fun _ =>
      Real.rpow_nonneg (Nat.cast_nonneg _) _
    have hnn_nat : ∀ n : ℕ, 0 ≤ if n = 0 then (0 : ℝ) else
        (Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = n} : ℝ) * (n : ℝ) ^ (-σ) := fun n => by
      split_ifs
      · exact le_rfl
      · exact mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    have hsumm_nat_real : Summable (fun n : ℕ => if n = 0 then (0 : ℝ) else
        (Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = n} : ℝ) * (n : ℝ) ^ (-σ)) := by
      have hinj : Function.Injective (Subtype.val : {n : ℕ // n ≠ 0} → ℕ) := Subtype.val_injective
      refine (hinj.summable_iff (f := fun n : ℕ => if n = 0 then (0 : ℝ) else
        (Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = n} : ℝ) * (n : ℝ) ^ (-σ)) ?_).mp ?_
      · intro n hn
        by_cases h0 : n = 0
        · exact if_pos h0
        · exfalso; exact hn ⟨⟨n, h0⟩, rfl⟩
      · exact hsumm_pos_nat.congr fun n => (if_neg n.2).symm
    refine (ENNReal.ofReal_eq_ofReal_iff (tsum_nonneg hnn_nzd) (tsum_nonneg hnn_nat)).mp ?_
    rw [ENNReal.ofReal_tsum_of_nonneg hnn_nzd hsumm_nzd,
      ENNReal.ofReal_tsum_of_nonneg hnn_nat hsumm_nat_real, ← eNorm.tsum_eq]
    have hsig_enn : (∑' p : Σ n : {n : ℕ // n ≠ 0}, {I : Ideal (𝓞 K) // Ideal.absNorm I = n.1},
        ENNReal.ofReal ((Ideal.absNorm p.2.1 : ℝ) ^ (-σ))) =
        ∑' n : {n : ℕ // n ≠ 0}, ENNReal.ofReal
          ((Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = n.1} : ℝ) * (n.1 : ℝ) ^ (-σ)) := by
      rw [ENNReal.tsum_sigma']
      refine tsum_congr fun n => ?_
      have := hfin_fiber n
      let _ : Fintype {I : Ideal (𝓞 K) // Ideal.absNorm I = n.1} := Fintype.ofFinite _
      rw [tsum_fintype, ← ENNReal.ofReal_sum_of_nonneg (fun _ _ => Real.rpow_nonneg (Nat.cast_nonneg _) _)]
      congr 1
      have hcon : ∀ I : {I : Ideal (𝓞 K) // Ideal.absNorm I = n.1},
          (Ideal.absNorm I.1 : ℝ) ^ (-σ) = (n.1 : ℝ) ^ (-σ) := fun I => by rw [I.2]
      simp_rw [hcon, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.card_eq_fintype_card]
    change (∑' p : Σ n : {n : ℕ // n ≠ 0}, {I : Ideal (𝓞 K) // Ideal.absNorm I = n.1},
        ENNReal.ofReal ((Ideal.absNorm p.2.1 : ℝ) ^ (-σ))) = _
    rw [hsig_enn]
    have hinj : Function.Injective (Subtype.val : {n : ℕ // n ≠ 0} → ℕ) := Subtype.val_injective
    have hts := (Function.Injective.tsum_eq hinj
      (f := fun n : ℕ => ENNReal.ofReal (if n = 0 then (0 : ℝ) else
        (Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = n} : ℝ) * (n : ℝ) ^ (-σ)))
      (fun n hn => by
        by_cases h0 : n = 0
        · exfalso; exact hn (by simp [h0])
        · exact ⟨⟨n, h0⟩, rfl⟩))
    rw [← hts]
    exact tsum_congr fun n => by simp [if_neg n.2]
  have hterm_eq : ∀ n : ℕ,
      LSeries.term (fun k : ℕ => (Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = k} : ℂ)) (σ : ℂ) n =
      ((if n = 0 then (0 : ℝ) else
        (Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = n} : ℝ) * (n : ℝ) ^ (-σ) : ℝ) : ℂ) := by
    intro n
    by_cases h0 : n = 0
    · simp [LSeries.term, h0]
    · simp only [LSeries.term, if_neg h0, Complex.ofReal_mul]
      rw [div_eq_mul_inv, ← Complex.cpow_neg, Complex.ofReal_cpow (Nat.cast_nonneg n)]
      push_cast; rfl
  have hsumm_nat_real : Summable (fun n : ℕ => if n = 0 then (0 : ℝ) else
      (Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = n} : ℝ) * (n : ℝ) ^ (-σ)) := by
    have hinj : Function.Injective (Subtype.val : {n : ℕ // n ≠ 0} → ℕ) := Subtype.val_injective
    refine (hinj.summable_iff (f := fun n : ℕ => if n = 0 then (0 : ℝ) else
      (Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = n} : ℝ) * (n : ℝ) ^ (-σ)) ?_).mp ?_
    · intro n hn
      by_cases h0 : n = 0
      · exact if_pos h0
      · exfalso; exact hn ⟨⟨n, h0⟩, rfl⟩
    · exact hsumm_pos_nat.congr fun n => (if_neg n.2).symm
  have hLsumm : LSeriesSummable
      (fun n : ℕ => (Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = n} : ℂ)) (σ : ℂ) := by
    change Summable (fun n : ℕ => LSeries.term
      (fun k : ℕ => (Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = k} : ℂ)) (σ : ℂ) n)
    simp_rw [hterm_eq]
    exact Complex.summable_ofReal.mpr hsumm_nat_real
  refine ⟨hLsumm, ?_⟩
  change (∑' n : ℕ, LSeries.term
      (fun k : ℕ => (Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = k} : ℂ)) (σ : ℂ) n) = _
  simp_rw [hterm_eq]
  rw [← Complex.ofReal_tsum, ← htsum_norm, ← htsum_cls]

/-- Summing `hecke_mellin_real_ideal` over `ClassGroup (𝓞 K)` matches `dedekindZeta K σ` for real `σ > 1`. -/
private lemma hecke_real_identity (K : Type*) [Field K] [NumberField K] {σ : ℝ} (hσ : 1 < σ) :
    LSeriesSummable (fun n : ℕ => (Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = n} : ℂ)) (σ : ℂ) ∧
    heckePhi K (σ : ℂ) = ((σ : ℂ) - 1) * dedekindZeta K (σ : ℂ) := by
  have hσ0 : 0 < σ := by linarith
  have heach := fun C : ClassGroup (𝓞 K) => hecke_mellin_real_ideal K (repIdeal K C) hσ
  obtain ⟨hLsumm, hzeta_eq⟩ := dedekindZeta_eq_sum_classGroup K (fun C => (heach C).1)
  refine ⟨hLsumm, ?_⟩
  have hsum_real : ∑ C : ClassGroup (𝓞 K),
      (J_plus_real K (repIdeal K C) σ + J_plus_real K (dualUnit K (repIdeal K C)) (1 - σ) +
        (2 / (σ - 1) - 2 / σ)) =
      heckeConst K * Real.exp (σ * (Real.log ((discr K).natAbs : ℝ) / 2)) *
        realGammaℝ σ ^ nrRealPlaces K * realGammaℂ σ ^ nrComplexPlaces K *
        ∑ C : ClassGroup (𝓞 K),
          ∑' I : {I : (Ideal (𝓞 K))⁰ // ClassGroup.mk0 I = (ClassGroup.mk K (repIdeal K C))⁻¹},
            (Ideal.absNorm I.1.1 : ℝ) ^ (-σ) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun C _ => (heach C).2
  have hxi_eq : heckeXi K (σ : ℂ) =
      (heckeConst K : ℂ) * heckeG K (σ : ℂ) * (((σ : ℂ) - 1) * dedekindZeta K (σ : ℂ)) := by
    have hxi_lhs : heckeXi K (σ : ℂ) =
        ((σ * (σ - 1) * ∑ C : ClassGroup (𝓞 K),
          (J_plus_real K (repIdeal K C) σ + J_plus_real K (dualUnit K (repIdeal K C)) (1 - σ) +
            (2 / (σ - 1) - 2 / σ)) : ℝ) : ℂ) := by
      unfold heckeXi
      rw [Complex.ofReal_mul, Complex.ofReal_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun C _ => ?_
      have h1s : (1 - (σ : ℂ)) = ((1 - σ : ℝ) : ℂ) := by push_cast; rfl
      rw [h1s, ← ofReal_J_plus_real, ← ofReal_J_plus_real]
      have h2_real : σ * (σ - 1) * (2 / (σ - 1) - 2 / σ) = 2 := by
        field_simp [(by linarith : σ - 1 ≠ 0), hσ0.ne']; ring
      have h2c : (σ : ℂ) * ((σ : ℂ) - 1) * (2 / ((σ : ℂ) - 1) - 2 / (σ : ℂ)) = 2 := by
        exact_mod_cast h2_real
      push_cast
      linear_combination -h2c
    rw [hxi_lhs, hsum_real, hzeta_eq]
    unfold heckeG
    rw [← ofReal_realGammaℝ, ← ofReal_realGammaℂ]
    have hexp_c : cexp ((σ : ℂ) * (Real.log ((discr K).natAbs : ℝ) / 2 : ℝ)) =
        ((Real.exp (σ * (Real.log ((discr K).natAbs : ℝ) / 2)) : ℝ) : ℂ) := by
      rw [Complex.ofReal_exp]; push_cast; rfl
    rw [hexp_c]
    push_cast
    ring
  unfold heckePhi
  rw [hxi_eq]
  have hC0 : (heckeConst K : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (heckeConst_pos K).ne'
  calc (heckeConst K : ℂ)⁻¹ * heckeG_inv K (σ : ℂ) *
        ((heckeConst K : ℂ) * heckeG K (σ : ℂ) * (((σ : ℂ) - 1) * dedekindZeta K (σ : ℂ)))
      = ((heckeConst K : ℂ)⁻¹ * (heckeConst K : ℂ)) *
          (heckeG K (σ : ℂ) * heckeG_inv K (σ : ℂ)) * (((σ : ℂ) - 1) * dedekindZeta K (σ : ℂ)) := by ring
    _ = ((σ : ℂ) - 1) * dedekindZeta K (σ : ℂ) := by
          rw [inv_mul_cancel₀ hC0, heckeG_mul_inv K (by simp [hσ0]), one_mul, one_mul]

/-- Identity theorem upgrade: `heckePhi K s = (s - 1) * dedekindZeta K s` on the entire half-plane `1 < s.re`. -/
theorem heckePhi_eq_on_re_gt_one (K : Type*) [Field K] [NumberField K]
    {s : ℂ} (hs : 1 < s.re) :
    heckePhi K s = (s - 1) * dedekindZeta K s := by
  let f : ℕ → ℂ := fun n => (Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = n} : ℂ)
  have habs : LSeries.abscissaOfAbsConv f ≤ 1 :=
    LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable fun σ hσ =>
      (hecke_real_identity K hσ).1
  let U : Set ℂ := {z : ℂ | 1 < z.re}
  have hU_open : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hU_preconn : IsPreconnected U := by
    refine Convex.isPreconnected ?_
    intro x hx y hy a b ha hb hab
    simp only [U, Set.mem_ofPred_eq, add_re, smul_re, smul_eq_mul] at hx hy ⊢
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · have hb1 : b = 1 := by linarith
      rw [hb1]; linarith
    · nlinarith
  have hPhi_an : AnalyticOnNhd ℂ (heckePhi K) U :=
    (differentiable_heckePhi K).differentiableOn.analyticOnNhd hU_open
  have hZeta_an : AnalyticOnNhd ℂ (fun z : ℂ => (z - 1) * dedekindZeta K z) U := by
    have hL : AnalyticOnNhd ℂ (dedekindZeta K) U := by
      refine (LSeries_analyticOnNhd f).mono fun z hz => ?_
      have hz1 : (1 : EReal) < (z.re : EReal) := by exact_mod_cast hz
      exact lt_of_le_of_lt habs hz1
    exact ((differentiable_id.sub (differentiable_const 1)).differentiableOn.analyticOnNhd hU_open).mul hL
  have h2_mem : (2 : ℂ) ∈ U := by simp [U]
  have hfreq : ∃ᶠ z in 𝓝[≠] (2 : ℂ), heckePhi K z = (z - 1) * dedekindZeta K z := by
    rw [Filter.frequently_iff]
    intro S hS
    rw [mem_nhdsWithin] at hS
    rcases hS with ⟨V, hV_open, h2V, hsub⟩
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hV_open (2 : ℂ) h2V
    let δ : ℝ := min (ε / 2) (1 / 2)
    have hδ_pos : 0 < δ := lt_min (half_pos hε) (by norm_num)
    refine ⟨((2 + δ : ℝ) : ℂ), hsub ⟨hball ?_, ?_⟩, (hecke_real_identity K (by linarith)).2⟩
    · rw [Metric.mem_ball, dist_eq_norm]
      have hsub2 : (((2 + δ : ℝ) : ℂ) - 2) = (δ : ℂ) := by push_cast; ring
      rw [hsub2, Complex.norm_real, Real.norm_of_nonneg hδ_pos.le]
      exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε)
    · simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
      intro heq
      have hre := congrArg Complex.re heq
      simp at hre
      linarith
  exact hPhi_an.eqOn_of_preconnected_of_frequently_eq hZeta_an hU_preconn h2_mem hfreq hs


/-- For any number field `k` with `2 < [k : ℚ]`, `r₁ + r₂ ≥ 2`, so `heckeG_inv k 0 = 0` and hence
`heckePhi k 0 = 0`. -/
private lemma heckePhi_zero_of_two_lt_finrank (k : Type*) [Field k] [NumberField k]
    (hdim : 2 < Module.finrank ℚ k) : heckePhi k 0 = 0 := by
  have hrank := NumberField.InfinitePlace.card_add_two_mul_card_eq_rank k
  have hsum : 2 ≤ nrRealPlaces k + nrComplexPlaces k := by omega
  have hG0 : heckeG_inv k 0 = 0 := by
    have hgr0 : Gammaℝ (0 : ℂ) = 0 := by simp [Gammaℝ_def, Complex.Gamma_zero]
    have hgc0 : Gammaℂ (0 : ℂ) = 0 := by simp [Gammaℂ_def, Complex.Gamma_zero]
    unfold heckeG_inv
    split_ifs with hr
    · by_cases hr2 : 1 ≤ nrRealPlaces k - 1
      · have h0 : (Gammaℝ (0 : ℂ))⁻¹ ^ (nrRealPlaces k - 1) = 0 := by
          rw [hgr0, inv_zero, zero_pow (by omega)]
        rw [h0, mul_zero, zero_mul]
      · have hc1 : 1 ≤ nrComplexPlaces k := by omega
        have h0 : (Gammaℂ (0 : ℂ))⁻¹ ^ nrComplexPlaces k = 0 := by
          rw [hgc0, inv_zero, zero_pow (by omega)]
        rw [h0, mul_zero]
    · have hc2 : 1 ≤ nrComplexPlaces k - 1 := by omega
      have h0 : (Gammaℂ (0 : ℂ))⁻¹ ^ (nrComplexPlaces k - 1) = 0 := by
        rw [hgc0, inv_zero, zero_pow (by omega)]
      rw [h0, mul_zero]
  unfold heckePhi
  rw [hG0, mul_zero, zero_mul]

/-- For real `σ > 1`, `dedekindZeta k (σ : ℂ)` equals the `tsum` over nonzero integral ideals. -/
private lemma dedekindZeta_eq_tsum_nzd_real (k : Type*) [Field k] [NumberField k]
    {σ : ℝ} (hσ : 1 < σ) :
    dedekindZeta k (σ : ℂ) =
      ((∑' I : (Ideal (𝓞 k))⁰, (Ideal.absNorm I.1 : ℝ) ^ (-σ) : ℝ) : ℂ) := by
  have heach : ∀ C : ClassGroup (𝓞 k),
      Summable (fun I : {I : (Ideal (𝓞 k))⁰ // ClassGroup.mk0 I = (ClassGroup.mk k (repIdeal k C))⁻¹} =>
        (Ideal.absNorm I.1.1 : ℝ) ^ (-σ)) := fun C =>
    (hecke_mellin_real_ideal k (repIdeal k C) hσ).1
  obtain ⟨_, hcls⟩ := tsum_nzd_eq_sum_classGroup k heach
  obtain ⟨_, hzeta⟩ := dedekindZeta_eq_sum_classGroup k heach
  rw [hzeta, ← hcls]

end HeckeDedekindZeta

section EulerBridge

open NumberField IsDedekindDomain Classical
open scoped nonZeroDivisors


-- ### Part 1: Prime-Norm Summability & Twisted Ideal Euler Product

private noncomputable def heightOneToRatPrime (E : Type) [Field E] [NumberField E]
    (𝔮 : HeightOneSpectrum (𝓞 E)) : Nat.Primes :=
  let pZ : Ideal ℤ := 𝔮.asIdeal.comap (algebraMap ℤ (𝓞 E))
  have hpZ_prime : pZ.IsPrime := Ideal.IsPrime.comap (algebraMap ℤ (𝓞 E))
  have hpZ_ne : pZ ≠ ⊥ := by
    intro h0
    have hmem : (Ideal.absNorm 𝔮.asIdeal : ℤ) ∈ pZ := by
      rw [Ideal.mem_comap]
      simpa using Ideal.absNorm_mem 𝔮.asIdeal
    rw [h0, Ideal.mem_bot] at hmem
    have hne : Ideal.absNorm 𝔮.asIdeal ≠ 0 :=
      (Ideal.absNorm_eq_zero_iff (I := 𝔮.asIdeal)).not.mpr 𝔮.ne_bot
    exact hne (Int.natCast_eq_zero.mp hmem)
  let g : ℤ := Submodule.IsPrincipal.generator pZ
  have hg_prime : Prime g := by
    have hspan : Ideal.span {g} = pZ := Ideal.span_singleton_generator pZ
    rw [← Ideal.span_singleton_prime (by
      intro hg0
      apply hpZ_ne
      rw [← hspan, hg0, Ideal.span_singleton_zero])]
    rwa [hspan]
  let p : ℕ := Int.natAbs g
  have hp_prime : Nat.Prime p := Int.prime_iff_natAbs_prime.mp hg_prime
  ⟨p, hp_prime⟩

private lemma heightOneToRatPrime_comap (E : Type) [Field E] [NumberField E]
    (𝔮 : HeightOneSpectrum (𝓞 E)) :
    𝔮.asIdeal.comap (algebraMap ℤ (𝓞 E)) = Ideal.span {((heightOneToRatPrime E 𝔮).val : ℤ)} := by
  let pZ : Ideal ℤ := 𝔮.asIdeal.comap (algebraMap ℤ (𝓞 E))
  change pZ = Ideal.span {(Int.natAbs (Submodule.IsPrincipal.generator pZ) : ℤ)}
  conv_lhs => rw [← Ideal.span_singleton_generator pZ]
  exact Ideal.span_singleton_eq_span_singleton.mpr (Int.associated_natAbs _)

private lemma absNorm_prime_ge_two (E : Type) [Field E] [NumberField E]
    (𝔮 : HeightOneSpectrum (𝓞 E)) : 2 ≤ Ideal.absNorm 𝔮.asIdeal := by
  have : 𝔮.asIdeal.IsMaximal := 𝔮.isMaximal
  have : Finite (𝓞 E ⧸ 𝔮.asIdeal) := Ring.HasFiniteQuotients.finiteQuotient 𝔮.ne_bot
  have : Nontrivial (𝓞 E ⧸ 𝔮.asIdeal) := Ideal.Quotient.nontrivial_iff.mpr 𝔮.isPrime.ne_top
  rw [Ideal.absNorm_apply, Submodule.cardQuot_apply]
  exact Finite.one_lt_card (α := 𝓞 E ⧸ 𝔮.asIdeal)

private lemma summable_absNorm_rpow (E : Type) [Field E] [NumberField E] (r : ℝ) (hr : 1 < r) :
    Summable (fun 𝔮 : HeightOneSpectrum (𝓞 E) => (Ideal.absNorm 𝔮.asIdeal : ℝ) ^ (-r)) := by
  have hZ : Summable (fun n : ℕ => ((n : ℝ) ^ r)⁻¹) := Real.summable_nat_rpow_inv.mpr hr
  have hZ' : Summable (fun p : Nat.Primes => (p.val : ℝ) ^ (-r)) := by
    have h1 : Summable (fun p : Nat.Primes => ((p.val : ℝ) ^ r)⁻¹) :=
      hZ.comp_injective Subtype.val_injective
    exact h1.congr fun p => (Real.rpow_neg (Nat.cast_nonneg p.val) r).symm
  let toPrime : HeightOneSpectrum (𝓞 E) → Nat.Primes := heightOneToRatPrime E
  have hcomap_span : ∀ 𝔮 : HeightOneSpectrum (𝓞 E),
      𝔮.asIdeal.comap (algebraMap ℤ (𝓞 E)) = Ideal.span {((toPrime 𝔮).val : ℤ)} :=
    heightOneToRatPrime_comap E
  have habs_ge_p : ∀ 𝔮 : HeightOneSpectrum (𝓞 E),
      (Ideal.absNorm 𝔮.asIdeal : ℝ) ^ (-r) ≤ ((toPrime 𝔮).val : ℝ) ^ (-r) := by
    intro 𝔮
    have : 𝔮.asIdeal.LiesOver (Ideal.span {((toPrime 𝔮).val : ℤ)}) := ⟨(hcomap_span 𝔮).symm⟩
    have : (Ideal.span {((toPrime 𝔮).val : ℤ)} : Ideal ℤ).IsMaximal :=
      PrincipalIdealRing.isMaximal_of_irreducible (Nat.prime_iff_prime_int.mp (toPrime 𝔮).prop).irreducible
    have hpow : Ideal.absNorm 𝔮.asIdeal = (toPrime 𝔮).val ^ (𝔮.asIdeal.inertiaDeg ℤ) := by
      rw [Ideal.absNorm_eq_pow_inertiaDeg' 𝔮.asIdeal (toPrime 𝔮).prop,
        Ideal.inertiaDeg'_eq_inertiaDeg]
    have hpos : 0 < 𝔮.asIdeal.inertiaDeg ℤ := 𝔮.asIdeal.inertiaDeg_pos ℤ
    have hle : (toPrime 𝔮).val ≤ Ideal.absNorm 𝔮.asIdeal := by
      rw [hpow]
      exact Nat.le_self_pow hpos.ne' (toPrime 𝔮).val
    have hp_pos : (0 : ℝ) < ((toPrime 𝔮).val : ℝ) := by exact_mod_cast (toPrime 𝔮).prop.pos
    have hN_pos : (0 : ℝ) < (Ideal.absNorm 𝔮.asIdeal : ℝ) := by
      exact_mod_cast lt_of_lt_of_le (toPrime 𝔮).prop.pos hle
    rw [Real.rpow_neg hp_pos.le, Real.rpow_neg hN_pos.le]
    exact inv_anti₀ (Real.rpow_pos_of_pos hp_pos _)
      (Real.rpow_le_rpow hp_pos.le (by exact_mod_cast hle) (by linarith))
  refine summable_of_sum_le (fun 𝔮 => Real.rpow_nonneg (Nat.cast_nonneg _) _)
    (c := (Module.finrank ℚ E : ℝ) * ∑' p : Nat.Primes, (p.val : ℝ) ^ (-r)) fun t => ?_
  let ps : Finset Nat.Primes := t.image toPrime
  calc ∑ 𝔮 ∈ t, (Ideal.absNorm 𝔮.asIdeal : ℝ) ^ (-r)
      = ∑ p ∈ ps, ∑ 𝔮 ∈ t.filter (fun 𝔮 => toPrime 𝔮 = p), (Ideal.absNorm 𝔮.asIdeal : ℝ) ^ (-r) :=
        (Finset.sum_fiberwise_of_maps_to (fun _ h => Finset.mem_image_of_mem _ h) _).symm
    _ ≤ ∑ p ∈ ps, ((Module.finrank ℚ E : ℝ) * (p.val : ℝ) ^ (-r)) := by
        refine Finset.sum_le_sum fun p _ => ?_
        have hcard : (t.filter (fun 𝔮 => toPrime 𝔮 = p)).card ≤ Module.finrank ℚ E := by
          let pZ : Ideal ℤ := Ideal.span {(p.val : ℤ)}
          have : pZ.IsMaximal := PrincipalIdealRing.isMaximal_of_irreducible
            (Nat.prime_iff_prime_int.mp p.prop).irreducible
          have hpZ_ne : pZ ≠ ⊥ := by
            intro h0
            have : (p.val : ℤ) ∈ (⊥ : Ideal ℤ) := h0 ▸ Ideal.subset_span (Set.mem_singleton _)
            exact p.prop.ne_zero (Int.natCast_eq_zero.mp (Ideal.mem_bot.mp this))
          have hle_fin : (IsDedekindDomain.primesOverFinset pZ (𝓞 E)).card ≤ Module.finrank ℚ E := by
            have : Fintype (pZ.primesOver (𝓞 E)) := Set.Finite.fintype (by
              have hset : pZ.primesOver (𝓞 E) = (IsDedekindDomain.primesOverFinset pZ (𝓞 E) : Set (Ideal (𝓞 E))) := by
                ext P; exact (IsDedekindDomain.mem_primesOverFinset_iff hpZ_ne (𝓞 E)).symm
              rw [hset]; exact Finset.finite_toSet _)
            have hsum := Ideal.sum_ramification_inertia_eq_finrank (R := ℤ) (S := 𝓞 E) (p := pZ)
            have hrank : Module.finrank ℤ (𝓞 E) = Module.finrank ℚ E := NumberField.RingOfIntegers.rank E
            rw [hrank] at hsum
            have hcard_eq : (IsDedekindDomain.primesOverFinset pZ (𝓞 E)).card =
                Fintype.card (pZ.primesOver (𝓞 E)) := by
              rw [← Fintype.card_coe]
              refine Fintype.card_congr (Equiv.subtypeEquivRight fun P => ?_)
              exact IsDedekindDomain.mem_primesOverFinset_iff hpZ_ne (𝓞 E)
            rw [hcard_eq, ← hsum, ← Finset.card_univ, Finset.card_eq_sum_ones]
            refine Finset.sum_le_sum fun P _ => ?_
            have : P.1.IsPrime := P.2.1
            have : P.1.LiesOver pZ := P.2.2
            exact Nat.mul_pos (P.1.ramificationIdx_pos ℤ) (P.1.inertiaDeg_pos ℤ)
          refine le_trans ?_ hle_fin
          refine Finset.card_le_card_of_injOn HeightOneSpectrum.asIdeal (fun 𝔮 h𝔮 => ?_)
            (fun _ _ _ _ h => HeightOneSpectrum.ext h)
          rw [Finset.mem_coe, IsDedekindDomain.mem_primesOverFinset_iff hpZ_ne (𝓞 E)]
          refine ⟨𝔮.isPrime, ⟨?_⟩⟩
          have htp : toPrime 𝔮 = p := (Finset.mem_filter.mp h𝔮).2
          change Ideal.span {(p.val : ℤ)} = 𝔮.asIdeal.comap (algebraMap ℤ (𝓞 E))
          rw [← htp]
          exact (hcomap_span 𝔮).symm
        calc ∑ 𝔮 ∈ t.filter (fun 𝔮 => toPrime 𝔮 = p), (Ideal.absNorm 𝔮.asIdeal : ℝ) ^ (-r)
            ≤ ∑ _𝔮 ∈ t.filter (fun 𝔮 => toPrime 𝔮 = p), (p.val : ℝ) ^ (-r) :=
              Finset.sum_le_sum fun 𝔮 h𝔮 => by
                have htp : toPrime 𝔮 = p := (Finset.mem_filter.mp h𝔮).2
                simpa [htp] using habs_ge_p 𝔮
          _ = ((t.filter (fun 𝔮 => toPrime 𝔮 = p)).card : ℝ) * (p.val : ℝ) ^ (-r) := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (Module.finrank ℚ E : ℝ) * (p.val : ℝ) ^ (-r) :=
              mul_le_mul_of_nonneg_right (by exact_mod_cast hcard)
                (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    _ = (Module.finrank ℚ E : ℝ) * ∑ p ∈ ps, (p.val : ℝ) ^ (-r) := by rw [Finset.mul_sum]
    _ ≤ (Module.finrank ℚ E : ℝ) * ∑' p : Nat.Primes, (p.val : ℝ) ^ (-r) :=
        mul_le_mul_of_nonneg_left (hZ'.sum_le_tsum ps fun _ _ => Real.rpow_nonneg (Nat.cast_nonneg _) _)
          (Nat.cast_nonneg _)

private noncomputable def finsuppAbsNorm (E : Type) [Field E] [NumberField E]
    (f : HeightOneSpectrum (𝓞 E) →₀ ℕ) : ℕ :=
  ∏ p ∈ f.support, (Ideal.absNorm p.asIdeal) ^ (f p)

private noncomputable def finsuppCoeff (E : Type) [Field E] [NumberField E]
    (a : HeightOneSpectrum (𝓞 E) → ℂ) (f : HeightOneSpectrum (𝓞 E) →₀ ℕ) : ℂ :=
  ∏ p ∈ f.support, (a p) ^ (f p)

private lemma finsuppAbsNorm_pos (E : Type) [Field E] [NumberField E]
    (f : HeightOneSpectrum (𝓞 E) →₀ ℕ) : 0 < finsuppAbsNorm E f := by
  unfold finsuppAbsNorm
  refine Finset.prod_pos fun p _ => pow_pos ?_ _
  exact lt_of_lt_of_le (by norm_num : 0 < 2) (absNorm_prime_ge_two E p)

private lemma finsuppAbsNorm_zero (E : Type) [Field E] [NumberField E] :
    finsuppAbsNorm E 0 = 1 := by
  simp [finsuppAbsNorm]

private lemma finsuppCoeff_zero (E : Type) [Field E] [NumberField E]
    (a : HeightOneSpectrum (𝓞 E) → ℂ) : finsuppCoeff E a 0 = 1 := by
  simp [finsuppCoeff]

private lemma norm_finsuppCoeff_le_one (E : Type) [Field E] [NumberField E]
    (a : HeightOneSpectrum (𝓞 E) → ℂ) (ha : ∀ p, ‖a p‖ ≤ 1)
    (f : HeightOneSpectrum (𝓞 E) →₀ ℕ) : ‖finsuppCoeff E a f‖ ≤ 1 := by
  unfold finsuppCoeff
  rw [norm_prod]
  refine Finset.prod_le_one (fun p _ => norm_nonneg _) fun p _ => ?_
  rw [norm_pow]
  exact pow_le_one₀ (norm_nonneg _) (ha p)

private lemma finsuppAbsNorm_single_add (E : Type) [Field E] [NumberField E]
    (p : HeightOneSpectrum (𝓞 E)) (S : Finset (HeightOneSpectrum (𝓞 E))) (hpS : p ∉ S)
    (k : ℕ) (f : HeightOneSpectrum (𝓞 E) →₀ ℕ) (hf : f.support ⊆ S) :
    finsuppAbsNorm E (Finsupp.single p k + f) =
      (Ideal.absNorm p.asIdeal) ^ k * finsuppAbsNorm E f := by
  have hfp : f p = 0 := Finsupp.notMem_support_iff.mp (fun h => hpS (hf h))
  unfold finsuppAbsNorm
  have hdisj : Disjoint (Finsupp.single p k).support f.support := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    have := Finset.mem_singleton.mp (Finsupp.support_single_subset hx1)
    subst this; exact hpS (hf hx2)
  rw [Finsupp.support_add_eq hdisj, Finset.prod_union hdisj]
  congr 1
  · by_cases hk : k = 0
    · subst hk; simp
    · simp [Finsupp.support_single, hk, hfp]
  · refine Finset.prod_congr rfl fun x hx => ?_
    have hxp : x ≠ p := fun h => hpS (h ▸ hf hx)
    rw [Finsupp.add_apply, Finsupp.single_eq_of_ne hxp, zero_add]

private lemma finsuppCoeff_single_add (E : Type) [Field E] [NumberField E]
    (a : HeightOneSpectrum (𝓞 E) → ℂ)
    (p : HeightOneSpectrum (𝓞 E)) (S : Finset (HeightOneSpectrum (𝓞 E))) (hpS : p ∉ S)
    (k : ℕ) (f : HeightOneSpectrum (𝓞 E) →₀ ℕ) (hf : f.support ⊆ S) :
    finsuppCoeff E a (Finsupp.single p k + f) = (a p) ^ k * finsuppCoeff E a f := by
  have hfp : f p = 0 := Finsupp.notMem_support_iff.mp (fun h => hpS (hf h))
  unfold finsuppCoeff
  have hdisj : Disjoint (Finsupp.single p k).support f.support := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    have := Finset.mem_singleton.mp (Finsupp.support_single_subset hx1)
    subst this; exact hpS (hf hx2)
  rw [Finsupp.support_add_eq hdisj, Finset.prod_union hdisj]
  congr 1
  · by_cases hk : k = 0
    · subst hk; simp
    · simp [Finsupp.support_single, hk, hfp]
  · refine Finset.prod_congr rfl fun x hx => ?_
    have hxp : x ≠ p := fun h => hpS (h ▸ hf hx)
    rw [Finsupp.add_apply, Finsupp.single_eq_of_ne hxp, zero_add]

private lemma coeIdeal_prod (E : Type) [Field E] [NumberField E] {ι : Type*}
    (s : Finset ι) (g : ι → Ideal (𝓞 E)) :
    ((∏ i ∈ s, g i : Ideal (𝓞 E)) : FractionalIdeal (𝓞 E)⁰ E) =
      ∏ i ∈ s, (g i : FractionalIdeal (𝓞 E)⁰ E) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, FractionalIdeal.coeIdeal_mul, ih]

private noncomputable def idealFactorEquiv (E : Type) [Field E] [NumberField E] :
    (HeightOneSpectrum (𝓞 E) →₀ ℕ) ≃ {I : Ideal (𝓞 E) // I ≠ ⊥} where
  toFun f :=
    ⟨f.prod (fun p k => p.asIdeal ^ k), by
      rw [Finsupp.prod]
      intro h0
      rw [← Ideal.zero_eq_bot (R := 𝓞 E), Finset.prod_eq_zero_iff] at h0
      obtain ⟨p, _, hp0⟩ := h0
      exact pow_ne_zero (f p) (Ideal.zero_eq_bot (R := 𝓞 E) ▸ p.ne_bot) hp0⟩
  invFun I :=
    Finsupp.onFinset
      (Filter.eventually_cofinite.mp (FractionalIdeal.finite_factors (I.1 : FractionalIdeal (𝓞 E)⁰ E))).toFinset
      (fun p => (FractionalIdeal.count E p (I.1 : FractionalIdeal (𝓞 E)⁰ E)).toNat)
      (fun p hp => by
        rw [Set.Finite.mem_toFinset]
        intro h0
        apply hp
        change (FractionalIdeal.count E p (I.1 : FractionalIdeal (𝓞 E)⁰ E)).toNat = 0
        rw [h0]; rfl)
  left_inv f := by
    ext p
    simp only [Finsupp.onFinset_apply, Finsupp.prod]
    have hcoe : ((∏ q ∈ f.support, q.asIdeal ^ f q : Ideal (𝓞 E)) : FractionalIdeal (𝓞 E)⁰ E) =
        ∏ q ∈ f.support, (q.asIdeal : FractionalIdeal (𝓞 E)⁰ E) ^ f q := by
      rw [coeIdeal_prod]
      refine Finset.prod_congr rfl fun q _ => by rw [FractionalIdeal.coeIdeal_pow]
    rw [hcoe, FractionalIdeal.count_prod]
    · have hterm : ∀ q ∈ f.support,
          FractionalIdeal.count E p ((q.asIdeal : FractionalIdeal (𝓞 E)⁰ E) ^ f q) =
            if q = p then (f q : ℤ) else 0 := by
        intro q _
        rw [FractionalIdeal.count_pow, FractionalIdeal.count_maximal]
        split_ifs <;> simp
      rw [Finset.sum_congr rfl hterm]
      by_cases hp : p ∈ f.support
      · rw [Finset.sum_ite_eq' f.support p (fun q => (f q : ℤ)), if_pos hp, Int.toNat_natCast]
      · rw [Finset.sum_ite_eq' f.support p (fun q => (f q : ℤ)), if_neg hp]
        exact (Finsupp.notMem_support_iff.mp hp).symm
    · intro q _
      exact pow_ne_zero _ ((FractionalIdeal.coeIdeal_ne_zero (R := 𝓞 E) (K := E)).mpr q.ne_bot)
  right_inv I := by
    apply Subtype.ext
    dsimp only
    rw [Finsupp.prod]
    have hI0 : (I.1 : FractionalIdeal (𝓞 E)⁰ E) ≠ 0 :=
      (FractionalIdeal.coeIdeal_ne_zero (R := 𝓞 E) (K := E)).mpr I.2
    have hfac := FractionalIdeal.finprod_heightOneSpectrum_factorization' E hI0
    apply FractionalIdeal.coeIdeal_injective (R := 𝓞 E) (K := E)
    dsimp only
    rw [coeIdeal_prod]
    simp only [Finsupp.onFinset_apply]
    set Sfin : Set (HeightOneSpectrum (𝓞 E)) :=
      {v : HeightOneSpectrum (𝓞 E) | FractionalIdeal.count E v (I.1 : FractionalIdeal (𝓞 E)⁰ E) ≠ 0}
    have hSfin : Sfin.Finite :=
      Filter.eventually_cofinite.mp (FractionalIdeal.finite_factors (I.1 : FractionalIdeal (𝓞 E)⁰ E))
    have hmem_Sfin : ∀ p : HeightOneSpectrum (𝓞 E),
        (FractionalIdeal.count E p (I.1 : FractionalIdeal (𝓞 E)⁰ E)).toNat ≠ 0 → p ∈ hSfin.toFinset := by
      intro p hp
      rw [Set.Finite.mem_toFinset]
      intro h0
      apply hp
      rw [h0]; rfl
    have hcoe_eq : ∏ x ∈ (Finsupp.onFinset hSfin.toFinset
          (fun p => (FractionalIdeal.count E p (I.1 : FractionalIdeal (𝓞 E)⁰ E)).toNat) hmem_Sfin).support,
        ((x.asIdeal ^ (FractionalIdeal.count E x (I.1 : FractionalIdeal (𝓞 E)⁰ E)).toNat : Ideal (𝓞 E)) :
          FractionalIdeal (𝓞 E)⁰ E) =
        ∏ᶠ v : HeightOneSpectrum (𝓞 E),
          (v.asIdeal : FractionalIdeal (𝓞 E)⁰ E) ^ FractionalIdeal.count E v (I.1 : FractionalIdeal (𝓞 E)⁰ E) := by
      rw [finprod_eq_prod_of_mulSupport_subset _ (s := hSfin.toFinset)
        (fun v hv => by
          rw [Finset.mem_coe, Set.Finite.mem_toFinset]
          rw [Function.mem_mulSupport] at hv
          intro h0; apply hv; rw [h0, zpow_zero])]
      have hsupp_sub : (Finsupp.onFinset hSfin.toFinset
          (fun p => (FractionalIdeal.count E p (I.1 : FractionalIdeal (𝓞 E)⁰ E)).toNat) hmem_Sfin).support ⊆
          hSfin.toFinset := by
        intro v hv
        rw [Finsupp.mem_support_iff, Finsupp.onFinset_apply] at hv
        exact hmem_Sfin v hv
      rw [Finset.prod_subset hsupp_sub]
      · refine Finset.prod_congr rfl fun v _ => ?_
        rw [FractionalIdeal.coeIdeal_pow, ← zpow_natCast,
          Int.toNat_of_nonneg (FractionalIdeal.count_coe_nonneg E v I.1)]
      · intro v _ hv
        rw [Finsupp.mem_support_iff, Finsupp.onFinset_apply, not_not] at hv
        rw [hv, pow_zero]
        simp
    rw [hcoe_eq]
    exact hfac

private lemma absNorm_idealFactorEquiv (E : Type) [Field E] [NumberField E]
    (f : HeightOneSpectrum (𝓞 E) →₀ ℕ) :
    Ideal.absNorm (idealFactorEquiv E f).1 = finsuppAbsNorm E f := by
  change Ideal.absNorm (f.prod fun p k => p.asIdeal ^ k) = _
  rw [Finsupp.prod, map_prod]
  unfold finsuppAbsNorm
  refine Finset.prod_congr rfl fun p _ => map_pow _ _ _

private noncomputable def finsuppInsertEquiv {α : Type*} [DecidableEq α]
    (p : α) (S : Finset α) (hpS : p ∉ S) :
    ℕ × {f : α →₀ ℕ // f.support ⊆ S} ≃ {f : α →₀ ℕ // f.support ⊆ insert p S} where
  toFun := fun ⟨k, ⟨f, hf⟩⟩ => ⟨Finsupp.single p k + f, by
    intro x hx
    rcases Finset.mem_union.mp (Finsupp.support_add hx) with hx1 | hx2
    · have := Finset.mem_singleton.mp (Finsupp.support_single_subset hx1)
      subst this; exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem (hf hx2)⟩
  invFun := fun ⟨f, hf⟩ => ⟨f p, ⟨f - Finsupp.single p (f p), by
    intro x hx
    have hxp : x ≠ p := by
      intro heq; subst heq
      rw [Finsupp.mem_support_iff, Finsupp.tsub_apply, Finsupp.single_eq_same, tsub_self] at hx
      exact hx rfl
    have hxf : x ∈ f.support := by
      rw [Finsupp.mem_support_iff] at hx ⊢
      rwa [Finsupp.tsub_apply, Finsupp.single_eq_of_ne hxp, tsub_zero] at hx
    exact (Finset.mem_insert.mp (hf hxf)).resolve_left hxp⟩⟩
  left_inv := fun ⟨k, ⟨f, hf⟩⟩ => by
    have hfp : f p = 0 := Finsupp.notMem_support_iff.mp (fun h => hpS (hf h))
    apply Prod.ext
    · simp [hfp]
    · apply Subtype.ext; ext x
      by_cases hxp : x = p
      · subst hxp; simp [hfp]
      · simp [Finsupp.single_eq_of_ne hxp]
  right_inv := fun ⟨f, _⟩ => by
    apply Subtype.ext; ext x
    by_cases hxp : x = p
    · subst hxp; simp
    · simp

private lemma hasSum_finset_euler_real (E : Type) [Field E] [NumberField E]
    (r : ℝ) (hr : 1 < r) (S : Finset (HeightOneSpectrum (𝓞 E))) :
    HasSum (fun f : {f : HeightOneSpectrum (𝓞 E) →₀ ℕ // f.support ⊆ S} =>
        (finsuppAbsNorm E f.1 : ℝ) ^ (-r))
      (∏ q ∈ S, (1 - (Ideal.absNorm q.asIdeal : ℝ) ^ (-r))⁻¹) := by
  induction S using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty]
    let : Unique {f : HeightOneSpectrum (𝓞 E) →₀ ℕ // f.support ⊆ ∅} :=
      { default := ⟨0, by simp⟩
        uniq := fun ⟨f, hf⟩ => Subtype.ext (by
          ext q; by_contra hne; exact Finset.notMem_empty q (hf (Finsupp.mem_support_iff.mpr hne))) }
    have hu := hasSum_unique (f := fun f : {f : HeightOneSpectrum (𝓞 E) →₀ ℕ // f.support ⊆ ∅} =>
      (finsuppAbsNorm E f.1 : ℝ) ^ (-r))
    convert hu using 1
    change (1 : ℝ) = (finsuppAbsNorm E 0 : ℝ) ^ (-r)
    rw [finsuppAbsNorm_zero, Nat.cast_one, Real.one_rpow]
  | @insert q U hqU ihU =>
    rw [Finset.prod_insert hqU]
    have hq2 : (2 : ℝ) ≤ (Ideal.absNorm q.asIdeal : ℝ) := by exact_mod_cast absNorm_prime_ge_two E q
    have hqpos : (0 : ℝ) < (Ideal.absNorm q.asIdeal : ℝ) := by linarith
    have hqlt : (Ideal.absNorm q.asIdeal : ℝ) ^ (-r) < 1 := by
      calc (Ideal.absNorm q.asIdeal : ℝ) ^ (-r)
          ≤ (2 : ℝ) ^ (-r) := by
            rw [Real.rpow_neg (by linarith), Real.rpow_neg (by norm_num)]
            exact inv_anti₀ (Real.rpow_pos_of_pos (by norm_num) _)
              (Real.rpow_le_rpow (by norm_num) hq2 (by linarith))
        _ < (2 : ℝ) ^ (0 : ℝ) := Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by linarith)
        _ = 1 := by norm_num
    set α : ℕ → ℝ := fun k => ((Ideal.absNorm q.asIdeal : ℝ) ^ (-r)) ^ k
    set β : {f : HeightOneSpectrum (𝓞 E) →₀ ℕ // f.support ⊆ U} → ℝ :=
      fun f => (finsuppAbsNorm E f.1 : ℝ) ^ (-r)
    have hqg : HasSum α (1 - (Ideal.absNorm q.asIdeal : ℝ) ^ (-r))⁻¹ :=
      hasSum_geometric_of_lt_one (Real.rpow_nonneg hqpos.le _) hqlt
    have hmul_sum : Summable (fun x : ℕ × {f : HeightOneSpectrum (𝓞 E) →₀ ℕ // f.support ⊆ U} =>
        α x.1 * β x.2) :=
      summable_mul_of_summable_norm (f := α) (g := β) hqg.summable.norm ihU.summable.norm
    have hprod := HasSum.mul hqg ihU hmul_sum
    refine (finsuppInsertEquiv q U hqU).hasSum_iff.mp (hprod.congr_fun fun ⟨k, ⟨f, hf⟩⟩ => ?_)
    have hN_eq := finsuppAbsNorm_single_add E q U hqU k f hf
    change (finsuppAbsNorm E (Finsupp.single q k + f) : ℝ) ^ (-r) =
        ((Ideal.absNorm q.asIdeal : ℝ) ^ (-r)) ^ k * (finsuppAbsNorm E f : ℝ) ^ (-r)
    rw [hN_eq, Nat.cast_mul, Nat.cast_pow, Real.mul_rpow (by positivity) (Nat.cast_nonneg _),
      ← Real.rpow_natCast, ← Real.rpow_mul hqpos.le, mul_comm (k : ℝ), Real.rpow_mul hqpos.le,
      Real.rpow_natCast]

private lemma hasSum_finset_euler_twisted (E : Type) [Field E] [NumberField E]
    (a : HeightOneSpectrum (𝓞 E) → ℂ) (ha : ∀ p, ‖a p‖ ≤ 1)
    (s : ℂ) (hs : 1 < s.re) (S : Finset (HeightOneSpectrum (𝓞 E))) :
    HasSum (fun f : {f : HeightOneSpectrum (𝓞 E) →₀ ℕ // f.support ⊆ S} =>
        finsuppCoeff E a f.1 * (finsuppAbsNorm E f.1 : ℂ) ^ (-s))
      (∏ p ∈ S, (1 - a p * (Ideal.absNorm p.asIdeal : ℂ) ^ (-s))⁻¹) := by
  induction S using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty]
    let : Unique {f : HeightOneSpectrum (𝓞 E) →₀ ℕ // f.support ⊆ ∅} :=
      { default := ⟨0, by simp⟩
        uniq := fun ⟨f, hf⟩ => Subtype.ext (by
          ext p; by_contra hne; exact Finset.notMem_empty p (hf (Finsupp.mem_support_iff.mpr hne))) }
    have hu := hasSum_unique (f := fun f : {f : HeightOneSpectrum (𝓞 E) →₀ ℕ // f.support ⊆ ∅} =>
      finsuppCoeff E a f.1 * (finsuppAbsNorm E f.1 : ℂ) ^ (-s))
    convert hu using 1
    change (1 : ℂ) = finsuppCoeff E a 0 * (finsuppAbsNorm E 0 : ℂ) ^ (-s)
    rw [finsuppCoeff_zero, finsuppAbsNorm_zero, Nat.cast_one, Complex.one_cpow, one_mul]
  | @insert p S hpS ih =>
    rw [Finset.prod_insert hpS]
    have hN2 : (2 : ℝ) ≤ (Ideal.absNorm p.asIdeal : ℝ) := by exact_mod_cast absNorm_prime_ge_two E p
    have hNpos : (0 : ℝ) < (Ideal.absNorm p.asIdeal : ℝ) := by linarith
    have hlt1 : ‖a p * (Ideal.absNorm p.asIdeal : ℂ) ^ (-s)‖ < 1 := by
      rw [norm_mul, show (Ideal.absNorm p.asIdeal : ℂ) = ((Ideal.absNorm p.asIdeal : ℝ) : ℂ) by simp,
        Complex.norm_cpow_eq_rpow_re_of_pos hNpos, Complex.neg_re]
      calc ‖a p‖ * (Ideal.absNorm p.asIdeal : ℝ) ^ (-s.re)
          ≤ 1 * (Ideal.absNorm p.asIdeal : ℝ) ^ (-s.re) :=
            mul_le_mul_of_nonneg_right (ha p) (Real.rpow_nonneg hNpos.le _)
        _ = (Ideal.absNorm p.asIdeal : ℝ) ^ (-s.re) := one_mul _
        _ ≤ (2 : ℝ) ^ (-s.re) := by
            rw [Real.rpow_neg (by linarith), Real.rpow_neg (by norm_num)]
            exact inv_anti₀ (Real.rpow_pos_of_pos (by norm_num) _)
              (Real.rpow_le_rpow (by norm_num) hN2 (by linarith))
        _ < (2 : ℝ) ^ (0 : ℝ) := Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by linarith)
        _ = 1 := by norm_num
    set α : ℕ → ℂ := fun k => (a p * (Ideal.absNorm p.asIdeal : ℂ) ^ (-s)) ^ k
    set β : {f : HeightOneSpectrum (𝓞 E) →₀ ℕ // f.support ⊆ S} → ℂ :=
      fun f => finsuppCoeff E a f.1 * (finsuppAbsNorm E f.1 : ℂ) ^ (-s)
    have hgeom : HasSum α (1 - a p * (Ideal.absNorm p.asIdeal : ℂ) ^ (-s))⁻¹ :=
      hasSum_geometric_of_norm_lt_one hlt1
    have hnorm_sum_geom : Summable (fun k : ℕ => ‖α k‖) := by
      simp_rw [α, norm_pow]
      exact summable_geometric_of_lt_one (norm_nonneg _) hlt1
    have hnorm_sum_ih : Summable (fun f : {f : HeightOneSpectrum (𝓞 E) →₀ ℕ // f.support ⊆ S} =>
        ‖β f‖) := by
      refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun f => ?_)
        (hasSum_finset_euler_real E s.re hs S).summable
      have hp : (0 : ℝ) < (finsuppAbsNorm E f.1 : ℝ) := by exact_mod_cast finsuppAbsNorm_pos E f.1
      change ‖finsuppCoeff E a f.1 * (finsuppAbsNorm E f.1 : ℂ) ^ (-s)‖ ≤ (finsuppAbsNorm E f.1 : ℝ) ^ (-s.re)
      rw [norm_mul, show (finsuppAbsNorm E f.1 : ℂ) = ((finsuppAbsNorm E f.1 : ℝ) : ℂ) by simp,
        Complex.norm_cpow_eq_rpow_re_of_pos hp, Complex.neg_re]
      exact mul_le_of_le_one_left (Real.rpow_nonneg hp.le _) (norm_finsuppCoeff_le_one E a ha f.1)
    have hmul_sum : Summable (fun x : ℕ × {f : HeightOneSpectrum (𝓞 E) →₀ ℕ // f.support ⊆ S} =>
        α x.1 * β x.2) :=
      summable_mul_of_summable_norm (f := α) (g := β) hnorm_sum_geom hnorm_sum_ih
    have hprod := HasSum.mul hgeom ih hmul_sum
    refine (finsuppInsertEquiv p S hpS).hasSum_iff.mp (hprod.congr_fun fun ⟨k, ⟨f, hf⟩⟩ => ?_)
    have hN_eq := finsuppAbsNorm_single_add E p S hpS k f hf
    have hC_eq := finsuppCoeff_single_add E a p S hpS k f hf
    change finsuppCoeff E a (Finsupp.single p k + f) *
          (finsuppAbsNorm E (Finsupp.single p k + f) : ℂ) ^ (-s) =
        (a p * (Ideal.absNorm p.asIdeal : ℂ) ^ (-s)) ^ k *
          (finsuppCoeff E a f * (finsuppAbsNorm E f : ℂ) ^ (-s))
    rw [hC_eq, hN_eq, Nat.cast_mul, Nat.cast_pow, mul_pow]
    have hmul : (((Ideal.absNorm p.asIdeal : ℝ) ^ k : ℝ) : ℂ) * ((finsuppAbsNorm E f : ℝ) : ℂ) =
        ((Ideal.absNorm p.asIdeal : ℂ) ^ k) * (finsuppAbsNorm E f : ℂ) := by
      push_cast; rfl
    rw [← hmul, Complex.mul_cpow_ofReal_nonneg (by positivity) (Nat.cast_nonneg _)]
    have hcp : (((Ideal.absNorm p.asIdeal : ℝ) ^ k : ℝ) : ℂ) ^ (-s) =
        ((Ideal.absNorm p.asIdeal : ℂ) ^ (-s)) ^ k := by
      rw [← Complex.cpow_nat_mul]
      have h1 : (((Ideal.absNorm p.asIdeal : ℝ) ^ k : ℝ) : ℂ) =
          (((Ideal.absNorm p.asIdeal : ℝ) ^ (k : ℝ) : ℝ) : ℂ) := by rw [Real.rpow_natCast]
      rw [h1, ← Complex.cpow_mul_ofReal_nonneg hNpos.le]
      push_cast; rfl
    rw [hcp]
    push_cast
    ring

private lemma summable_finsuppAbsNorm (E : Type) [Field E] [NumberField E]
    (r : ℝ) (hr : 1 < r) :
    Summable (fun f : HeightOneSpectrum (𝓞 E) →₀ ℕ => (finsuppAbsNorm E f : ℝ) ^ (-r)) := by
  have hsum_p := summable_absNorm_rpow E r hr
  refine summable_of_sum_le (fun f => Real.rpow_nonneg (Nat.cast_nonneg _) _)
    (c := Real.exp (∑' p : HeightOneSpectrum (𝓞 E), (3 / 2 : ℝ) * (Ideal.absNorm p.asIdeal : ℝ) ^ (-r))) fun T => ?_
  let S : Finset (HeightOneSpectrum (𝓞 E)) := T.biUnion Finsupp.support
  have hsub : ∀ f ∈ T, f.support ⊆ S := fun f hf => Finset.subset_biUnion_of_mem Finsupp.support hf
  have hre := hasSum_finset_euler_real E r hr S
  have hT_le : ∑ f ∈ T, (finsuppAbsNorm E f : ℝ) ^ (-r) ≤
      ∏ p ∈ S, (1 - (Ideal.absNorm p.asIdeal : ℝ) ^ (-r))⁻¹ := by
    let T' : Finset {f : HeightOneSpectrum (𝓞 E) →₀ ℕ // f.support ⊆ S} :=
      T.attach.map ⟨fun f => ⟨f.1, hsub f.1 f.2⟩,
        fun a b h => by dsimp only at h; exact Subtype.ext (Subtype.mk.inj h)⟩
    have hsum_eq : ∑ f ∈ T, (finsuppAbsNorm E f : ℝ) ^ (-r) =
        ∑ f ∈ T', (finsuppAbsNorm E f.1 : ℝ) ^ (-r) := by
      rw [Finset.sum_map, ← Finset.sum_attach T]
      rfl
    rw [hsum_eq, ← hre.tsum_eq]
    exact hre.summable.sum_le_tsum T' (fun _ _ => Real.rpow_nonneg (Nat.cast_nonneg _) _)
  refine le_trans hT_le ?_
  have hprod_le : ∏ p ∈ S, (1 - (Ideal.absNorm p.asIdeal : ℝ) ^ (-r))⁻¹ ≤
      Real.exp (∑ p ∈ S, (3 / 2 : ℝ) * (Ideal.absNorm p.asIdeal : ℝ) ^ (-r)) := by
    rw [Real.exp_sum]
    refine Finset.prod_le_prod (fun p _ => ?_) (fun p _ => ?_)
    · have hN2 : (2 : ℝ) ≤ (Ideal.absNorm p.asIdeal : ℝ) := by exact_mod_cast absNorm_prime_ge_two E p
      have hlt : (Ideal.absNorm p.asIdeal : ℝ) ^ (-r) ≤ 1 / 2 := by
        calc (Ideal.absNorm p.asIdeal : ℝ) ^ (-r)
            ≤ (2 : ℝ) ^ (-r) := by
              rw [Real.rpow_neg (by linarith), Real.rpow_neg (by norm_num)]
              exact inv_anti₀ (Real.rpow_pos_of_pos (by norm_num) _)
                (Real.rpow_le_rpow (by norm_num) hN2 (by linarith))
          _ ≤ (2 : ℝ) ^ (-(1 : ℝ)) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
          _ = 1 / 2 := by norm_num
      exact inv_nonneg.mpr (by linarith)
    · have hN2 : (2 : ℝ) ≤ (Ideal.absNorm p.asIdeal : ℝ) := by exact_mod_cast absNorm_prime_ge_two E p
      set x : ℝ := (Ideal.absNorm p.asIdeal : ℝ) ^ (-r)
      have hx0 : 0 ≤ x := Real.rpow_nonneg (by linarith) _
      have hx2 : x ≤ 1 / 2 := by
        calc x = (Ideal.absNorm p.asIdeal : ℝ) ^ (-r) := rfl
          _ ≤ (2 : ℝ) ^ (-r) := by
              rw [Real.rpow_neg (by linarith), Real.rpow_neg (by norm_num)]
              exact inv_anti₀ (Real.rpow_pos_of_pos (by norm_num) _)
                (Real.rpow_le_rpow (by norm_num) hN2 (by linarith))
          _ ≤ (2 : ℝ) ^ (-(1 : ℝ)) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
          _ = 1 / 2 := by norm_num
      have h1 : 1 ≤ Real.exp ((3 / 2 : ℝ) * x) * (1 - x) := by
        have hexp : 1 + (3 / 2 : ℝ) * x + ((3 / 2 : ℝ) * x) ^ 2 / 2 ≤ Real.exp ((3 / 2 : ℝ) * x) := by
          have := Real.sum_le_exp_of_nonneg (by linarith : (0 : ℝ) ≤ (3 / 2 : ℝ) * x) 3
          simp [Finset.sum_range_succ, Nat.factorial] at this
          linarith
        have hpoly : 1 ≤ (1 + (3 / 2 : ℝ) * x + ((3 / 2 : ℝ) * x) ^ 2 / 2) * (1 - x) := by
          nlinarith
        exact le_trans hpoly (mul_le_mul_of_nonneg_right hexp (by linarith))
      exact (inv_le_iff_one_le_mul₀ (by linarith)).mpr h1
  refine le_trans hprod_le (Real.exp_le_exp.mpr ?_)
  exact (hsum_p.mul_left (3 / 2)).sum_le_tsum S (fun _ _ => by positivity)

private lemma hasProd_euler_twisted (E : Type) [Field E] [NumberField E]
    (a : HeightOneSpectrum (𝓞 E) → ℂ) (ha : ∀ p, ‖a p‖ ≤ 1)
    (s : ℂ) (hs : 1 < s.re) :
    HasProd (fun 𝔮 : HeightOneSpectrum (𝓞 E) =>
        (1 - a 𝔮 * (Ideal.absNorm 𝔮.asIdeal : ℂ) ^ (-s))⁻¹)
      (∑' f : HeightOneSpectrum (𝓞 E) →₀ ℕ, finsuppCoeff E a f * (finsuppAbsNorm E f : ℂ) ^ (-s)) := by
  have hnorm_le_f : ∀ f : HeightOneSpectrum (𝓞 E) →₀ ℕ,
      ‖finsuppCoeff E a f * (finsuppAbsNorm E f : ℂ) ^ (-s)‖ ≤ (finsuppAbsNorm E f : ℝ) ^ (-s.re) := by
    intro f
    have hp : (0 : ℝ) < (finsuppAbsNorm E f : ℝ) := by exact_mod_cast finsuppAbsNorm_pos E f
    rw [norm_mul, show (finsuppAbsNorm E f : ℂ) = ((finsuppAbsNorm E f : ℝ) : ℂ) by simp,
      Complex.norm_cpow_eq_rpow_re_of_pos hp, Complex.neg_re]
    exact mul_le_of_le_one_left (Real.rpow_nonneg hp.le _) (norm_finsuppCoeff_le_one E a ha f)
  have hsum_norm : Summable (fun f : HeightOneSpectrum (𝓞 E) →₀ ℕ =>
      (finsuppAbsNorm E f : ℝ) ^ (-s.re)) := summable_finsuppAbsNorm E s.re hs
  have hsum_f : Summable (fun f : HeightOneSpectrum (𝓞 E) →₀ ℕ =>
      finsuppCoeff E a f * (finsuppAbsNorm E f : ℂ) ^ (-s)) :=
    Summable.of_norm_bounded hsum_norm hnorm_le_f
  rw [HasProd, SummationFilter.unconditional_filter, Metric.tendsto_atTop]
  intro ε hε
  have htail := hsum_norm.hasSum
  rw [HasSum, SummationFilter.unconditional_filter, Metric.tendsto_atTop] at htail
  obtain ⟨T, hT⟩ := htail ε hε
  refine ⟨T.biUnion Finsupp.support, fun S hS => ?_⟩
  rw [dist_eq_norm, ← (hasSum_finset_euler_twisted E a ha s hs S).tsum_eq]
  have hsplit : ∑' f : HeightOneSpectrum (𝓞 E) →₀ ℕ,
        finsuppCoeff E a f * (finsuppAbsNorm E f : ℂ) ^ (-s) =
      (∑' f : {f : HeightOneSpectrum (𝓞 E) →₀ ℕ // f.support ⊆ S},
        finsuppCoeff E a f.1 * (finsuppAbsNorm E f.1 : ℂ) ^ (-s)) +
      (∑' f : {f : HeightOneSpectrum (𝓞 E) →₀ ℕ // ¬ f.support ⊆ S},
        finsuppCoeff E a f.1 * (finsuppAbsNorm E f.1 : ℂ) ^ (-s)) :=
    (hsum_f.tsum_subtype_add_tsum_subtype_compl {f | f.support ⊆ S}).symm
  have hdiff : (∑' f : {f : HeightOneSpectrum (𝓞 E) →₀ ℕ // f.support ⊆ S},
        finsuppCoeff E a f.1 * (finsuppAbsNorm E f.1 : ℂ) ^ (-s)) -
      (∑' f : HeightOneSpectrum (𝓞 E) →₀ ℕ,
        finsuppCoeff E a f * (finsuppAbsNorm E f : ℂ) ^ (-s)) =
      -(∑' f : {f : HeightOneSpectrum (𝓞 E) →₀ ℕ // ¬ f.support ⊆ S},
        finsuppCoeff E a f.1 * (finsuppAbsNorm E f.1 : ℂ) ^ (-s)) := by
    rw [hsplit]; ring
  rw [hdiff, norm_neg]
  have hnorm_le : ‖∑' f : {f : HeightOneSpectrum (𝓞 E) →₀ ℕ // ¬ f.support ⊆ S},
        finsuppCoeff E a f.1 * (finsuppAbsNorm E f.1 : ℂ) ^ (-s)‖ ≤
      ∑' f : {f : HeightOneSpectrum (𝓞 E) →₀ ℕ // ¬ f.support ⊆ S},
        (finsuppAbsNorm E f.1 : ℝ) ^ (-s.re) := by
    have hsub_norm : Summable (fun f : {f : HeightOneSpectrum (𝓞 E) →₀ ℕ // ¬ f.support ⊆ S} =>
        ‖finsuppCoeff E a f.1 * (finsuppAbsNorm E f.1 : ℂ) ^ (-s)‖) :=
      hsum_f.norm.subtype {f | ¬ f.support ⊆ S}
    have h1 := norm_tsum_le_tsum_norm hsub_norm
    exact le_trans h1 (Summable.tsum_le_tsum (fun f => hnorm_le_f f.1) hsub_norm
      (hsum_norm.subtype {f | ¬ f.support ⊆ S}))
  have hsplitR :
      (∑' f : {f : HeightOneSpectrum (𝓞 E) →₀ ℕ // f.support ⊆ S}, (finsuppAbsNorm E f.1 : ℝ) ^ (-s.re)) +
      (∑' f : {f : HeightOneSpectrum (𝓞 E) →₀ ℕ // ¬ f.support ⊆ S}, (finsuppAbsNorm E f.1 : ℝ) ^ (-s.re)) =
      ∑' f : HeightOneSpectrum (𝓞 E) →₀ ℕ, (finsuppAbsNorm E f : ℝ) ^ (-s.re) :=
    hsum_norm.tsum_subtype_add_tsum_subtype_compl {f | f.support ⊆ S}
  have hT_sub : ∀ f ∈ T, f.support ⊆ S := fun f hf =>
    Finset.Subset.trans (Finset.subset_biUnion_of_mem Finsupp.support hf) hS
  have hT_le_S : ∑ f ∈ T, (finsuppAbsNorm E f : ℝ) ^ (-s.re) ≤
      ∑' f : {f : HeightOneSpectrum (𝓞 E) →₀ ℕ // f.support ⊆ S}, (finsuppAbsNorm E f.1 : ℝ) ^ (-s.re) := by
    let T' : Finset {f : HeightOneSpectrum (𝓞 E) →₀ ℕ // f.support ⊆ S} :=
      T.attach.map ⟨fun f => ⟨f.1, hT_sub f.1 f.2⟩,
        fun a b h => by dsimp only at h; exact Subtype.ext (Subtype.mk.inj h)⟩
    have heq : ∑ f ∈ T, (finsuppAbsNorm E f : ℝ) ^ (-s.re) =
        ∑ f ∈ T', (finsuppAbsNorm E f.1 : ℝ) ^ (-s.re) := by
      rw [Finset.sum_map, ← Finset.sum_attach T]; rfl
    rw [heq]
    exact (hsum_norm.subtype _).sum_le_tsum T' (fun _ _ => Real.rpow_nonneg (Nat.cast_nonneg _) _)
  have hT_dist := hT T le_rfl
  rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr
    (hsum_norm.sum_le_tsum T fun _ _ => Real.rpow_nonneg (Nat.cast_nonneg _) _)), neg_sub] at hT_dist
  linarith


/-- For real `σ > 1`, the full Euler product over `HeightOneSpectrum (𝓞 k)` equals `dedekindZeta k σ`. -/
private lemma hasProd_euler_dedekindZeta_real (k : Type) [Field k] [NumberField k]
    {σ : ℝ} (hσ : 1 < σ) :
    HasProd (fun p : HeightOneSpectrum (𝓞 k) =>
        (1 - (Ideal.absNorm p.asIdeal : ℂ) ^ (-(σ : ℂ)))⁻¹)
      (NumberField.dedekindZeta k (σ : ℂ)) := by
  have h1 := hasProd_euler_twisted k (fun _ => (1 : ℂ)) (fun _ => by simp) (σ : ℂ) (by simpa using hσ)
  have hcoeff1 : ∀ f : HeightOneSpectrum (𝓞 k) →₀ ℕ, finsuppCoeff k (fun _ => (1 : ℂ)) f = 1 := by
    intro f
    simp [finsuppCoeff]
  have hterm_eq : (fun p : HeightOneSpectrum (𝓞 k) =>
      (1 - (1 : ℂ) * (Ideal.absNorm p.asIdeal : ℂ) ^ (-(σ : ℂ)))⁻¹) =
      (fun p : HeightOneSpectrum (𝓞 k) =>
      (1 - (Ideal.absNorm p.asIdeal : ℂ) ^ (-(σ : ℂ)))⁻¹) := by
    ext p; simp
  rw [hterm_eq] at h1
  convert h1 using 1
  rw [dedekindZeta_eq_tsum_nzd_real k hσ]
  have hsum_f : ∀ f : HeightOneSpectrum (𝓞 k) →₀ ℕ,
      finsuppCoeff k (fun _ => (1 : ℂ)) f * (finsuppAbsNorm k f : ℂ) ^ (-(σ : ℂ)) =
      (((finsuppAbsNorm k f : ℝ) ^ (-σ) : ℝ) : ℂ) := by
    intro f
    rw [hcoeff1 f, one_mul]
    have hpos : (0 : ℝ) < (finsuppAbsNorm k f : ℝ) := by exact_mod_cast finsuppAbsNorm_pos k f
    rw [show (finsuppAbsNorm k f : ℂ) = ((finsuppAbsNorm k f : ℝ) : ℂ) by simp,
      show (-(σ : ℂ)) = ((-σ : ℝ) : ℂ) by simp,
      Complex.ofReal_cpow hpos.le]
  simp_rw [hsum_f]
  rw [← Complex.ofReal_tsum]
  congr 1
  symm
  let eBot : {I : Ideal (𝓞 k) // I ≠ ⊥} ≃ (Ideal (𝓞 k))⁰ :=
    Equiv.subtypeEquivRight fun I => by
      simp only [mem_nonZeroDivisors_iff_ne_zero, Ideal.zero_eq_bot]
  rw [← ((idealFactorEquiv k).trans eBot).tsum_eq]
  congr 1
  ext f
  change (finsuppAbsNorm k f : ℝ) ^ (-σ) = (Ideal.absNorm ((idealFactorEquiv k f).1) : ℝ) ^ (-σ)
  rw [absNorm_idealFactorEquiv k f]

/-- Relation between the `S`-imprimitive Euler product and `dedekindZeta k` at real `σ > 1`. -/
private lemma euler_S_eq_dedekindZeta_mul (k : Type) [Field k] [NumberField k]
    (S : Finset (Ideal (𝓞 k))) (hS_prime : ∀ p ∈ S, p.IsPrime ∧ p ≠ ⊥)
    {σ : ℝ} (hσ : 1 < σ) :
    let S' : Finset (HeightOneSpectrum (𝓞 k)) :=
      S.attach.map ⟨fun p => ⟨p.1, (hS_prime p.1 p.2).1, (hS_prime p.1 p.2).2⟩,
        fun a b h => by
          dsimp only at h
          exact Subtype.ext (congrArg HeightOneSpectrum.asIdeal h)⟩
    (∏' p : HeightOneSpectrum (𝓞 k),
      (1 - (if p.asIdeal ∈ S then (0 : ℂ) else 1) * (Ideal.absNorm p.asIdeal : ℂ) ^ (-(σ : ℂ)))⁻¹) =
    NumberField.dedekindZeta k (σ : ℂ) *
      ∏ p ∈ S', (1 - (Ideal.absNorm p.asIdeal : ℂ) ^ (-(σ : ℂ))) := by
  intro S'
  have hmemS' : ∀ p : HeightOneSpectrum (𝓞 k), p ∈ S' ↔ p.asIdeal ∈ S := by
    intro p
    simp only [S', Finset.mem_map, Finset.mem_attach, true_and]
    constructor
    · rintro ⟨⟨q, hq⟩, hqp⟩
      have : q = p.asIdeal := congrArg HeightOneSpectrum.asIdeal hqp
      rwa [← this]
    · intro hp
      exact ⟨⟨p.asIdeal, hp⟩, HeightOneSpectrum.ext rfl⟩
  let g : HeightOneSpectrum (𝓞 k) → ℂ := fun p =>
    (1 - (Ideal.absNorm p.asIdeal : ℂ) ^ (-(σ : ℂ)))⁻¹
  let gS : HeightOneSpectrum (𝓞 k) → ℂ := fun p =>
    (1 - (if p.asIdeal ∈ S then (0 : ℂ) else 1) * (Ideal.absNorm p.asIdeal : ℂ) ^ (-(σ : ℂ)))⁻¹
  let h : HeightOneSpectrum (𝓞 k) → ℂ := fun p => if p ∈ S' then g p else 1
  have hfull : HasProd g (NumberField.dedekindZeta k (σ : ℂ)) :=
    hasProd_euler_dedekindZeta_real k hσ
  have haS : ∀ p : HeightOneSpectrum (𝓞 k),
      ‖(if p.asIdeal ∈ S then (0 : ℂ) else 1)‖ ≤ 1 := fun p => by
    split_ifs <;> simp
  have hS_mp : Multipliable gS := (hasProd_euler_twisted k _ haS (σ : ℂ) (by simpa using hσ)).multipliable
  have hh_prod : HasProd h (∏ p ∈ S', g p) := by
    have h1 : HasProd h (∏ p ∈ S', h p) :=
      hasProd_prod_of_ne_finset_one (fun p hp => if_neg hp)
    have h2 : (∏ p ∈ S', h p) = ∏ p ∈ S', g p :=
      Finset.prod_congr rfl fun p hp => if_pos hp
    rwa [h2] at h1
  have hmul_fun : (fun p => gS p * h p) = g := by
    ext p
    by_cases hp : p ∈ S'
    · have hpS : p.asIdeal ∈ S := (hmemS' p).mp hp
      simp [gS, h, hp, hpS]
    · have hpS : p.asIdeal ∉ S := fun h' => hp ((hmemS' p).mpr h')
      simp [gS, h, hp, hpS, g]
  have hprod_mul : HasProd g ((∏' p, gS p) * (∏ p ∈ S', g p)) := by
    have hpm : HasProd (fun p => gS p * h p) ((∏' p, gS p) * (∏ p ∈ S', g p)) :=
      hS_mp.hasProd.mul hh_prod
    rwa [hmul_fun] at hpm
  have heq_prod : (∏' p, gS p) * (∏ p ∈ S', g p) = NumberField.dedekindZeta k (σ : ℂ) :=
    hprod_mul.unique hfull
  have hfac_ne : ∀ p ∈ S', (1 - (Ideal.absNorm p.asIdeal : ℂ) ^ (-(σ : ℂ))) ≠ 0 := by
    intro p _
    have hnorm_lt : ‖(Ideal.absNorm p.asIdeal : ℂ) ^ (-(σ : ℂ))‖ < 1 := by
      have hp2 : (2 : ℝ) ≤ (Ideal.absNorm p.asIdeal : ℝ) := by exact_mod_cast absNorm_prime_ge_two k p
      have hpos : (0 : ℝ) < (Ideal.absNorm p.asIdeal : ℝ) := by linarith
      rw [show (Ideal.absNorm p.asIdeal : ℂ) = ((Ideal.absNorm p.asIdeal : ℝ) : ℂ) by simp,
        Complex.norm_cpow_eq_rpow_re_of_pos hpos, Complex.neg_re, Complex.ofReal_re,
        Real.rpow_neg hpos.le]
      exact inv_lt_one_of_one_lt₀ (Real.one_lt_rpow (by linarith) (by linarith))
    intro h0
    have h1 : (Ideal.absNorm p.asIdeal : ℂ) ^ (-(σ : ℂ)) = 1 := (sub_eq_zero.mp h0).symm
    rw [h1, norm_one] at hnorm_lt
    exact lt_irrefl 1 hnorm_lt
  have hinv_cancel : (∏ p ∈ S', g p) * (∏ p ∈ S', (1 - (Ideal.absNorm p.asIdeal : ℂ) ^ (-(σ : ℂ)))) = 1 := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_eq_one fun p hp => ?_
    exact inv_mul_cancel₀ (hfac_ne p hp)
  calc ∏' p, gS p
      = (∏' p, gS p) * ((∏ p ∈ S', g p) * (∏ p ∈ S', (1 - (Ideal.absNorm p.asIdeal : ℂ) ^ (-(σ : ℂ))))) := by
        rw [hinv_cancel, mul_one]
    _ = ((∏' p, gS p) * (∏ p ∈ S', g p)) * (∏ p ∈ S', (1 - (Ideal.absNorm p.asIdeal : ℂ) ^ (-(σ : ℂ)))) := by
        ring
    _ = NumberField.dedekindZeta k (σ : ℂ) * (∏ p ∈ S', (1 - (Ideal.absNorm p.asIdeal : ℂ) ^ (-(σ : ℂ)))) := by
        rw [heq_prod]

end EulerBridge

end BrumerStarkTrivialChar

theorem OMA.solution :
    OMA.R_wp_brumer_stark_conjecture_R1_H1_R1_H2_R1.H1 := by
  open scoped Topology in
  intro k _ _ hdim S hS_prime _ F hF_diff hF_euler
  let S' : Finset (IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers k)) :=
    S.attach.map ⟨fun p => ⟨p.1, (hS_prime p.1 p.2).1, (hS_prime p.1 p.2).2⟩,
      fun a b h => by
        dsimp only at h
        exact Subtype.ext (congrArg IsDedekindDomain.HeightOneSpectrum.asIdeal h)⟩
  let E_S : ℂ → ℂ := fun s =>
    ∏ p ∈ S', (1 - (Ideal.absNorm p.asIdeal : ℂ) ^ (-s))
  let LHS : ℂ → ℂ := fun s => (s - 1) * F s
  let RHS : ℂ → ℂ := fun s => BrumerStarkTrivialChar.heckePhi k s * E_S s
  have hES_diff : Differentiable ℂ E_S := by
    classical
    change Differentiable ℂ (fun s : ℂ => ∏ p ∈ S', (1 - (Ideal.absNorm p.asIdeal : ℂ) ^ (-s)))
    induction S' using Finset.induction_on with
    | empty =>
      simp only [Finset.prod_empty]
      exact differentiable_const (1 : ℂ)
    | insert a s ha ih =>
      simp_rw [Finset.prod_insert ha]
      have hpos : (Ideal.absNorm a.asIdeal : ℂ) ≠ 0 := by
        have hp2 := BrumerStarkTrivialChar.absNorm_prime_ge_two k a
        exact Nat.cast_ne_zero.mpr (by omega)
      exact ((differentiable_const (1 : ℂ)).sub (differentiable_id.neg.const_cpow (Or.inl hpos))).mul ih
  have hU_open : IsOpen ({s : ℂ | s ≠ 1} : Set ℂ) := isOpen_compl_singleton
  have hU_preconn : IsPreconnected ({s : ℂ | s ≠ 1} : Set ℂ) := by
    have hrank : (1 : Cardinal) < Module.rank ℝ ℂ := by
      rw [Complex.rank_real_complex]; norm_num
    exact (isConnected_compl_singleton_of_one_lt_rank hrank (1 : ℂ)).isPreconnected
  have hLHS_an : AnalyticOnNhd ℂ LHS {s : ℂ | s ≠ 1} :=
    (((differentiable_id.sub (differentiable_const 1)).differentiableOn).mul hF_diff).analyticOnNhd hU_open
  have hRHS_an : AnalyticOnNhd ℂ RHS {s : ℂ | s ≠ 1} :=
    (((BrumerStarkTrivialChar.differentiable_heckePhi k).mul hES_diff).differentiableOn).analyticOnNhd hU_open
  have h2_mem : (2 : ℂ) ∈ ({s : ℂ | s ≠ 1} : Set ℂ) := by norm_num
  have h0_mem : (0 : ℂ) ∈ ({s : ℂ | s ≠ 1} : Set ℂ) := by norm_num
  have hfreq : ∃ᶠ z in 𝓝[≠] (2 : ℂ), LHS z = RHS z := by
    rw [Filter.frequently_iff]
    intro U hU
    rw [mem_nhdsWithin] at hU
    rcases hU with ⟨V, hV_open, h2V, hsub⟩
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hV_open (2 : ℂ) h2V
    let δ : ℝ := min (ε / 2) (1 / 2)
    have hδ_pos : 0 < δ := lt_min (half_pos hε) (by norm_num)
    refine ⟨((2 + δ : ℝ) : ℂ), hsub ⟨hball ?_, ?_⟩, ?_⟩
    · rw [Metric.mem_ball, dist_eq_norm]
      have hsub2 : (((2 + δ : ℝ) : ℂ) - 2) = (δ : ℂ) := by push_cast; ring
      rw [hsub2, Complex.norm_real, Real.norm_of_nonneg hδ_pos.le]
      exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε)
    · simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
      intro heq
      have hre := congrArg Complex.re heq
      simp at hre
      linarith
    · have hgt1 : (1 : ℝ) < 2 + δ := by linarith
      have hre_gt1 : (1 : ℝ) < (((2 + δ : ℝ) : ℂ)).re := by simpa using hgt1
      dsimp only [LHS, RHS, E_S]
      rw [hF_euler _ hre_gt1,
        BrumerStarkTrivialChar.euler_S_eq_dedekindZeta_mul k S hS_prime hgt1,
        BrumerStarkTrivialChar.heckePhi_eq_on_re_gt_one k hre_gt1]
      ring
  have h0_eq : LHS 0 = RHS 0 :=
    hLHS_an.eqOn_of_preconnected_of_frequently_eq hRHS_an hU_preconn h2_mem hfreq h0_mem
  dsimp only [LHS, RHS] at h0_eq
  rw [BrumerStarkTrivialChar.heckePhi_zero_of_two_lt_finrank k hdim, zero_mul] at h0_eq
  linear_combination -h0_eq
