/-
Proof of `WeierstrassCurve.Affine.NumberField.weakBSD.R4.H2.R1.H1.R1.H3.R1.H2`
(Hilbert Quadratic Reciprocity over arbitrary number fields) via Hecke-Siegel
complex Gaussian Poisson summation and Chinese Remainder Theorem factorization
of quadratic Gauss averages.

Author: Xavier Butler (with AI research assistance).
-/
import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R4_H2_R1_H1_R1_H3_R1
import Mathlib.Analysis.Fourier.PoissonSummation
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.NumberTheory.NumberField.Norm
import Mathlib.NumberTheory.NumberField.FractionalIdeal
import Mathlib.RingTheory.DedekindDomain.Factorization
import Mathlib.NumberTheory.NumberField.Discriminant.Basic
import Mathlib.NumberTheory.NumberField.CanonicalEmbedding.Basic

section HilbertReciprocity

open scoped Real Topology BigOperators Matrix FourierTransform ENNReal nonZeroDivisors
open Complex MeasureTheory Filter Metric Set IsDedekindDomain NumberField

namespace HilbertReciprocityAux

/- ### Section 1A: Multivariate Complex Gaussian Integral & Poisson Summation -/

/-- Complex quadratic form `x ↦ xᵀ Z x` for real vector `x` and complex matrix `Z`. -/
private def cquad {n : ℕ} (Z : Matrix (Fin n) (Fin n) ℂ) (x : Fin n → ℝ) : ℂ :=
  (fun i => (x i : ℂ)) ⬝ᵥ Z.mulVec (fun i => (x i : ℂ))

/-- Real part of `cquad Z x` equals the real quadratic form of `Z.map Complex.re`. -/
private lemma cquad_re {n : ℕ} (Z : Matrix (Fin n) (Fin n) ℂ) (x : Fin n → ℝ) :
    (cquad Z x).re = x ⬝ᵥ (Z.map Complex.re).mulVec x := by
  simp only [cquad, dotProduct, Matrix.mulVec, Matrix.map_apply, Complex.re_sum,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
  ring

/-- Lower bound for a positive definite real quadratic form `xᵀ M x ≥ c ∑ x_i^2`. -/
private lemma posDef_quad_lower_bound {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hMp : ∀ x : Fin n → ℝ, x ≠ 0 → 0 < x ⬝ᵥ M.mulVec x) :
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

/-- Symmetric complex matrix with positive definite real part has `Re(w* Z w) > 0` for `w ≠ 0`. -/
private lemma complex_symm_posDef_herm_re {n : ℕ} {Z : Matrix (Fin n) (Fin n) ℂ}
    (hZs : Z.IsSymm) (hZp : ∀ x : Fin n → ℝ, x ≠ 0 → 0 < x ⬝ᵥ (Z.map Complex.re).mulVec x)
    (w : Fin n → ℂ) (hw : w ≠ 0) :
    0 < ((fun i => star (w i)) ⬝ᵥ Z.mulVec w).re := by
  let u : Fin n → ℝ := fun i => (w i).re
  let v : Fin n → ℝ := fun i => (w i).im
  have hcalc : ((fun i => star (w i)) ⬝ᵥ Z.mulVec w).re =
      u ⬝ᵥ (Z.map Complex.re).mulVec u + v ⬝ᵥ (Z.map Complex.re).mulVec v := by
    have hsym_re : ∀ i j, (Z i j).re = (Z j i).re := fun i j => by
      have := congrArg Complex.re (congrFun (congrFun hZs j) i)
      simpa using this
    have hsym_im : ∀ i j, (Z i j).im = (Z j i).im := fun i j => by
      have := congrArg Complex.im (congrFun (congrFun hZs j) i)
      simpa using this
    have hlhs : ((fun i => star (w i)) ⬝ᵥ Z.mulVec w).re =
        ∑ i, ∑ j, ((Z i j).re * (u i * u j + v i * v j) +
          (Z i j).im * (v i * u j - u i * v j)) := by
      simp only [dotProduct, Matrix.mulVec, Complex.re_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [RCLike.star_def, Complex.conj_re, Complex.conj_im, Complex.mul_re, Complex.mul_im, u, v]
      ring
    rw [hlhs]
    have hanti : ∑ i : Fin n, ∑ j : Fin n, (Z i j).im * (v i * u j - u i * v j) = 0 := by
      have hswap : (∑ i : Fin n, ∑ j : Fin n, (Z i j).im * (v i * u j - u i * v j)) =
          -(∑ i : Fin n, ∑ j : Fin n, (Z i j).im * (v i * u j - u i * v j)) := by
        calc (∑ i : Fin n, ∑ j : Fin n, (Z i j).im * (v i * u j - u i * v j))
            = ∑ j : Fin n, ∑ i : Fin n, (Z i j).im * (v i * u j - u i * v j) := Finset.sum_comm
          _ = ∑ j : Fin n, ∑ i : Fin n, -((Z j i).im * (v j * u i - u j * v i)) := by
              refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
              rw [hsym_im i j]; ring
          _ = -(∑ j : Fin n, ∑ i : Fin n, (Z j i).im * (v j * u i - u j * v i)) := by
              simp only [Finset.sum_neg_distrib]
      linarith
    simp_rw [Finset.sum_add_distrib]
    rw [hanti, add_zero]
    simp only [dotProduct, Matrix.mulVec, Matrix.map_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [hcalc]
  have huv : u ≠ 0 ∨ v ≠ 0 := by
    by_contra h
    push Not at h
    apply hw
    funext i
    apply Complex.ext
    · exact congrFun h.1 i
    · exact congrFun h.2 i
  have hu_nn : 0 ≤ u ⬝ᵥ (Z.map Complex.re).mulVec u := by
    by_cases h0 : u = 0
    · rw [h0]; simp
    · exact (hZp u h0).le
  have hv_nn : 0 ≤ v ⬝ᵥ (Z.map Complex.re).mulVec v := by
    by_cases h0 : v = 0
    · rw [h0]; simp
    · exact (hZp v h0).le
  rcases huv with hu | hv
  · exact add_pos_of_pos_of_nonneg (hZp u hu) hv_nn
  · exact add_pos_of_nonneg_of_pos hu_nn (hZp v hv)

/-- A symmetric complex matrix with positive definite real part is invertible, and its inverse
is symmetric with positive definite real part. -/
private lemma complex_symm_posDef_inv {n : ℕ} {Z : Matrix (Fin n) (Fin n) ℂ}
    (hZs : Z.IsSymm) (hZp : ∀ x : Fin n → ℝ, x ≠ 0 → 0 < x ⬝ᵥ (Z.map Complex.re).mulVec x) :
    Z.det ≠ 0 ∧ Z⁻¹.IsSymm ∧
      (∀ x : Fin n → ℝ, x ≠ 0 → 0 < x ⬝ᵥ (Z⁻¹.map Complex.re).mulVec x) := by
  have hdet : Z.det ≠ 0 := by
    intro h0
    obtain ⟨w, hw, hZw⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
    have hpos := complex_symm_posDef_herm_re hZs hZp w hw
    rw [hZw, dotProduct_zero, Complex.zero_re] at hpos
    exact lt_irrefl _ hpos
  have hunit : IsUnit Z.det := isUnit_iff_ne_zero.mpr hdet
  have hinv_sym : Z⁻¹.IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_nonsing_inv, hZs]
  have hinv_pos : ∀ x : Fin n → ℝ, x ≠ 0 → 0 < x ⬝ᵥ (Z⁻¹.map Complex.re).mulVec x := by
    intro x hx
    let xc : Fin n → ℂ := fun i => (x i : ℂ)
    let w : Fin n → ℂ := Z⁻¹.mulVec xc
    have hw_ne : w ≠ 0 := by
      intro h0
      have h1 := congrArg Z.mulVec h0
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv Z hunit, Matrix.one_mulVec,
        Matrix.mulVec_zero] at h1
      apply hx
      funext i
      exact Complex.ofReal_eq_zero.mp (congrFun h1 i)
    have hZw : Z.mulVec w = xc := by
      simp only [w, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv Z hunit, Matrix.one_mulVec]
    have hdot : (x ⬝ᵥ (Z⁻¹.map Complex.re).mulVec x) =
        ((fun i => star (w i)) ⬝ᵥ Z.mulVec w).re := by
      rw [← cquad_re Z⁻¹ x, hZw]
      change (xc ⬝ᵥ w).re = ((fun i => star (w i)) ⬝ᵥ xc).re
      rw [← Complex.conj_re (xc ⬝ᵥ w)]
      congr 1
      simp only [dotProduct, map_sum, map_mul, xc, Complex.conj_ofReal, RCLike.star_def]
      refine Finset.sum_congr rfl fun i _ => mul_comm _ _
    rw [hdot]
    exact complex_symm_posDef_herm_re hZs hZp w hw_ne
  exact ⟨hdet, hinv_sym, hinv_pos⟩

/-- Key algebraic identity: `p^2/a - Re((p + i q)^2 / (a + i c)) = (c p - a q)^2 / (a (a^2 + c^2))`. -/
private lemma real_schur_complex_sq_gap {a : ℝ} (ha : 0 < a) (c p q : ℝ) :
    p ^ 2 / a - (((p : ℂ) + I * (q : ℂ)) ^ 2 / ((a : ℂ) + I * (c : ℂ))).re =
      (c * p - a * q) ^ 2 / (a * (a ^ 2 + c ^ 2)) := by
  have hden : 0 < a ^ 2 + c ^ 2 := by positivity
  have hre : (((p : ℂ) + I * (q : ℂ)) ^ 2 / ((a : ℂ) + I * (c : ℂ))).re =
      (a * (p ^ 2 - q ^ 2) + 2 * c * p * q) / (a ^ 2 + c ^ 2) := by
    rw [Complex.div_re, Complex.normSq_apply]
    simp only [sq, Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
    field_simp [hden.ne']
    ring
  rw [hre]
  field_simp [ha.ne', hden.ne']
  ring

/-- 1D complex Gaussian decay `|cexp (-π b x^2 + c x)| ≤ exp (-(π b.re / 2) x^2 + C)`. -/
private lemma norm_cexp_quad_1d_le {b : ℂ} (hb : 0 < b.re) (ξ : ℂ) (x : ℝ) :
    ‖cexp (-(Real.pi : ℂ) * b * (x : ℂ) ^ 2 - 2 * (Real.pi : ℂ) * I * ξ * (x : ℂ))‖ ≤
      Real.exp (2 * Real.pi * ξ.im ^ 2 / b.re) * Real.exp (-(Real.pi * b.re / 2) * x ^ 2) := by
  rw [Complex.norm_exp, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have hre : (-(Real.pi : ℂ) * b * (x : ℂ) ^ 2 - 2 * (Real.pi : ℂ) * I * ξ * (x : ℂ)).re =
      -(Real.pi * b.re * x ^ 2) + 2 * Real.pi * ξ.im * x := by
    simp only [sq, Complex.sub_re, Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      Complex.re_ofNat, Complex.im_ofNat]
    ring
  rw [hre]
  have hsq : 0 ≤ (Real.sqrt (Real.pi * b.re / 2) * x -
      Real.sqrt (2 * Real.pi / b.re) * ξ.im) ^ 2 := sq_nonneg _
  have h1 : Real.sqrt (Real.pi * b.re / 2) ^ 2 = Real.pi * b.re / 2 :=
    Real.sq_sqrt (by positivity)
  have h2 : Real.sqrt (2 * Real.pi / b.re) ^ 2 = 2 * Real.pi / b.re :=
    Real.sq_sqrt (by positivity)
  have h3 : Real.sqrt (Real.pi * b.re / 2) * Real.sqrt (2 * Real.pi / b.re) = Real.pi := by
    rw [← Real.sqrt_mul (by positivity)]
    have : Real.pi * b.re / 2 * (2 * Real.pi / b.re) = Real.pi ^ 2 := by
      field_simp [hb.ne']
    rw [this, Real.sqrt_sq Real.pi_pos.le]
  have hexp : (Real.sqrt (Real.pi * b.re / 2) * x -
      Real.sqrt (2 * Real.pi / b.re) * ξ.im) ^ 2 =
      (Real.pi * b.re / 2) * x ^ 2 - 2 * Real.pi * ξ.im * x + 2 * Real.pi * ξ.im ^ 2 / b.re := by
    rw [sub_sq, mul_pow, mul_pow, h1, h2]
    have h3' : 2 * (Real.sqrt (Real.pi * b.re / 2) * x) * (Real.sqrt (2 * Real.pi / b.re) * ξ.im) =
        2 * Real.pi * ξ.im * x := by
      calc 2 * (Real.sqrt (Real.pi * b.re / 2) * x) * (Real.sqrt (2 * Real.pi / b.re) * ξ.im)
          = 2 * (Real.sqrt (Real.pi * b.re / 2) * Real.sqrt (2 * Real.pi / b.re)) * (ξ.im * x) := by ring
        _ = 2 * Real.pi * ξ.im * x := by rw [h3]; ring
    rw [h3']; ring
  linarith

/-- Decay of `cexp (-π b x^2 - 2π i ξ x)` at `cocompact ℝ`. -/
private lemma isBigO_complex_gauss_1d {b : ℂ} (hb : 0 < b.re) (ξ : ℂ) :
    (fun x : ℝ => cexp (-(Real.pi : ℂ) * b * (x : ℂ) ^ 2 -
      2 * (Real.pi : ℂ) * I * ξ * (x : ℂ)))
      =O[cocompact ℝ] (fun x : ℝ => |x| ^ (-(2 : ℝ))) := by
  let C : ℝ := Real.exp (2 * Real.pi * ξ.im ^ 2 / b.re) * (Real.pi * b.re / 2)⁻¹
  rw [Asymptotics.isBigO_iff]
  refine ⟨C, ?_⟩
  rw [Filter.Eventually, mem_cocompact]
  refine ⟨Set.Icc (-1) 1, isCompact_Icc, fun x hx => ?_⟩
  have h1 : 1 < |x| := by
    by_contra hle; push Not at hle; exact hx (abs_le.mp hle)
  have hx0 : 0 < |x| := lt_trans zero_lt_one h1
  have hx2 : 0 < x ^ 2 := sq_pos_of_ne_zero (abs_pos.mp hx0)
  show ‖cexp (-(Real.pi : ℂ) * b * (x : ℂ) ^ 2 - 2 * (Real.pi : ℂ) * I * ξ * (x : ℂ))‖ ≤
      C * ‖|x| ^ (-(2 : ℝ))‖
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg x) _)]
  have hrpow : |x| ^ (-(2 : ℝ)) = (x ^ 2)⁻¹ := by
    rw [Real.rpow_neg (abs_nonneg x), Real.rpow_two, sq_abs]
  rw [hrpow]
  have hexp : Real.exp (-(Real.pi * b.re / 2 * x ^ 2)) ≤ (Real.pi * b.re / 2 * x ^ 2)⁻¹ := by
    have hpos : 0 < Real.pi * b.re / 2 * x ^ 2 := by positivity
    rw [Real.exp_neg]
    exact inv_anti₀ hpos (by linarith [Real.add_one_le_exp (Real.pi * b.re / 2 * x ^ 2)])
  calc ‖cexp (-(Real.pi : ℂ) * b * (x : ℂ) ^ 2 - 2 * (Real.pi : ℂ) * I * ξ * (x : ℂ))‖
      ≤ Real.exp (2 * Real.pi * ξ.im ^ 2 / b.re) * Real.exp (-(Real.pi * b.re / 2) * x ^ 2) :=
        norm_cexp_quad_1d_le hb ξ x
    _ = Real.exp (2 * Real.pi * ξ.im ^ 2 / b.re) * Real.exp (-(Real.pi * b.re / 2 * x ^ 2)) := by
        congr 2; ring
    _ ≤ Real.exp (2 * Real.pi * ξ.im ^ 2 / b.re) * (Real.pi * b.re / 2 * x ^ 2)⁻¹ :=
        mul_le_mul_of_nonneg_left hexp (Real.exp_pos _).le
    _ = C * (x ^ 2)⁻¹ := by simp only [C, mul_inv, mul_assoc]

/-- 1D complex Gaussian Poisson summation for arbitrary `b : ℂ` (`0 < b.re`) and `ξ : ℂ`. -/
private lemma complex_gaussian_poisson_1d {b : ℂ} (hb : 0 < b.re) (ξ : ℂ) :
    (∑' k : ℤ, cexp (-(Real.pi : ℂ) * b * (k : ℂ) ^ 2 - 2 * (Real.pi : ℂ) * I * ξ * (k : ℂ))) =
      (1 / b ^ (1 / 2 : ℂ)) *
        ∑' m : ℤ, cexp (-(Real.pi : ℂ) / b * ((m : ℂ) + ξ) ^ 2) := by
  let f : ℝ → ℂ := fun x =>
    cexp (-(Real.pi : ℂ) * b * (x : ℂ) ^ 2 + 2 * (Real.pi : ℂ) * (-I * ξ) * (x : ℂ))
  have hf_eq : ∀ x : ℝ, f x = cexp (-(Real.pi : ℂ) * b * (x : ℂ) ^ 2 -
      2 * (Real.pi : ℂ) * I * ξ * (x : ℂ)) := fun x => by
    simp only [f]; congr 1; ring
  have hFf : (𝓕 f) = fun t : ℝ =>
      1 / b ^ (1 / 2 : ℂ) * cexp (-(Real.pi : ℂ) / b * ((t : ℂ) + ξ) ^ 2) := by
    have h1 := fourier_gaussian_pi' hb (-I * ξ)
    have h2 : ∀ t : ℝ, (t : ℂ) + I * (-I * ξ) = (t : ℂ) + ξ := fun t => by
      rw [← mul_assoc, mul_neg, I_mul_I, neg_neg, one_mul]
    ext t
    have ht := congrFun h1 t
    change 𝓕 f t = _
    rw [ht, h2]
  have hcont : Continuous f := by unfold f; fun_prop
  have hdec1 : f =O[cocompact ℝ] (fun x : ℝ => |x| ^ (-(2 : ℝ))) := by
    have : f = fun x : ℝ => cexp (-(Real.pi : ℂ) * b * (x : ℂ) ^ 2 -
        2 * (Real.pi : ℂ) * I * ξ * (x : ℂ)) := funext hf_eq
    rw [this]; exact isBigO_complex_gauss_1d hb ξ
  have hbinv_re : 0 < b⁻¹.re := by
    rw [Complex.inv_re]
    exact div_pos hb (Complex.normSq_pos.mpr (by intro h0; rw [h0, Complex.zero_re] at hb; exact lt_irrefl _ hb))
  have hdec2 : (𝓕 f) =O[cocompact ℝ] (fun t : ℝ => |t| ^ (-(2 : ℝ))) := by
    rw [hFf]
    have hrew : (fun t : ℝ => 1 / b ^ (1 / 2 : ℂ) * cexp (-(Real.pi : ℂ) / b * ((t : ℂ) + ξ) ^ 2)) =
        fun t : ℝ => (1 / b ^ (1 / 2 : ℂ) * cexp (-(Real.pi : ℂ) * b⁻¹ * ξ ^ 2)) *
          cexp (-(Real.pi : ℂ) * b⁻¹ * (t : ℂ) ^ 2 - 2 * (Real.pi : ℂ) * I * (-I * b⁻¹ * ξ) * (t : ℂ)) := by
      ext t
      rw [mul_assoc, ← Complex.exp_add]
      congr 2
      have : -2 * (Real.pi : ℂ) * I * (-I * b⁻¹ * ξ) * (t : ℂ) =
          -2 * (Real.pi : ℂ) * b⁻¹ * ξ * (t : ℂ) := by
        calc -2 * (Real.pi : ℂ) * I * (-I * b⁻¹ * ξ) * (t : ℂ)
            = 2 * (Real.pi : ℂ) * (I * I) * b⁻¹ * ξ * (t : ℂ) := by ring
          _ = -2 * (Real.pi : ℂ) * b⁻¹ * ξ * (t : ℂ) := by rw [I_mul_I]; ring
      rw [div_eq_mul_inv]
      linear_combination -this
    rw [hrew]
    exact (isBigO_complex_gauss_1d hbinv_re (-I * b⁻¹ * ξ)).const_mul_left _
  have hpois := Real.tsum_eq_tsum_fourier_of_rpow_decay hcont one_lt_two hdec1 hdec2 0
  have hlhs : (∑' k : ℤ, cexp (-(Real.pi : ℂ) * b * (k : ℂ) ^ 2 -
      2 * (Real.pi : ℂ) * I * ξ * (k : ℂ))) = ∑' k : ℤ, f (0 + k) := by
    refine tsum_congr fun k => by rw [zero_add, hf_eq]; simp
  rw [hlhs, hpois, hFf, ← tsum_mul_left]
  refine tsum_congr fun m => by
    simp

/-- Summability of 1D real Gaussian `k ↦ exp (-a k^2)` for `a > 0`. -/
private lemma summable_exp_neg_sq_int {a : ℝ} (ha : 0 < a) :
    Summable fun k : ℤ => Real.exp (-(a * (k : ℝ) ^ 2)) := by
  have hnat : Summable fun n : ℕ => ((n : ℝ) ^ 2)⁻¹ := by
    simpa only [Real.rpow_two] using Real.summable_nat_rpow_inv.mpr one_lt_two
  have hinv : Summable fun k : ℤ => ((k : ℝ) ^ 2)⁻¹ := by
    rw [summable_int_iff_summable_nat_and_neg]
    exact ⟨hnat.congr fun n => by simp, hnat.congr fun n => by simp⟩
  refine Summable.of_nonneg_of_le (fun _ => (Real.exp_pos _).le) (fun k => ?_)
    ((hinv.mul_left a⁻¹).add (summable_of_ne_finset_zero (s := {0}) (f := fun k : ℤ => if k = 0 then (1 : ℝ) else 0)
      (fun k hk => by simp [Finset.mem_singleton.not.mp hk])))
  by_cases hk : k = 0
  · subst hk
    simp only [Int.cast_zero, zero_pow two_ne_zero, mul_zero, neg_zero, Real.exp_zero, inv_zero,
      ite_true, zero_add]
    exact le_rfl
  · simp only [hk, ite_false, add_zero]
    have hpos : 0 < a * (k : ℝ) ^ 2 := mul_pos ha (sq_pos_of_ne_zero (Int.cast_ne_zero.mpr hk))
    rw [Real.exp_neg, ← mul_inv]
    exact inv_anti₀ hpos (by linarith [Real.add_one_le_exp (a * (k : ℝ) ^ 2)])

/-- Product of nonneg summable functions over `Fin n → ℤ` is summable. -/
private lemma summable_fin_prod_int : ∀ {n : ℕ} (f : Fin n → ℤ → ℝ),
    (∀ i k, 0 ≤ f i k) → (∀ i, Summable (f i)) →
    Summable fun u : Fin n → ℤ => ∏ i : Fin n, f i (u i) := by
  intro n
  induction n with
  | zero =>
    intro f _ _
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
    refine hprod.congr fun ⟨u', k⟩ => by simp [e, Fin.prod_univ_castSucc]

/-- Norm bound for `n`-dimensional complex Gaussian `cexp (-π xᵀ Z x - 2π i ξ · x)`. -/
private lemma norm_cexp_complex_gauss_nd_le {n : ℕ} {Z : Matrix (Fin n) (Fin n) ℂ}
    (hZp : ∀ x : Fin n → ℝ, x ≠ 0 → 0 < x ⬝ᵥ (Z.map Complex.re).mulVec x) (ξ : Fin n → ℂ) :
    ∃ (C c : ℝ), 0 < C ∧ 0 < c ∧ ∀ x : Fin n → ℝ,
      ‖cexp (-(Real.pi : ℂ) * cquad Z x -
        2 * (Real.pi : ℂ) * I * ((fun i => (x i : ℂ)) ⬝ᵥ ξ))‖ ≤
        C * ∏ i : Fin n, Real.exp (-(c * x i ^ 2)) := by
  obtain ⟨c0, hc0, hlb⟩ := posDef_quad_lower_bound hZp
  let c : ℝ := Real.pi * c0 / 2
  have hc : 0 < c := by positivity
  let C : ℝ := Real.exp (∑ i : Fin n, 2 * Real.pi * (ξ i).im ^ 2 / c0)
  refine ⟨C, c, Real.exp_pos _, hc, fun x => ?_⟩
  rw [Complex.norm_exp, ← Real.exp_sum, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have hre : (-(Real.pi : ℂ) * cquad Z x -
      2 * (Real.pi : ℂ) * I * ((fun i => (x i : ℂ)) ⬝ᵥ ξ)).re =
      -(Real.pi * (x ⬝ᵥ (Z.map Complex.re).mulVec x)) +
        ∑ i : Fin n, 2 * Real.pi * (ξ i).im * x i := by
    rw [Complex.sub_re, ← cquad_re]
    have h1 : (-(Real.pi : ℂ) * cquad Z x).re = -(Real.pi * (cquad Z x).re) := by
      simp [Complex.mul_re]
    have h2 : (2 * (Real.pi : ℂ) * I * ((fun i => (x i : ℂ)) ⬝ᵥ ξ)).re =
        -(∑ i : Fin n, 2 * Real.pi * (ξ i).im * x i) := by
      simp only [dotProduct, Finset.mul_sum, Complex.re_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [Complex.mul_re, Complex.mul_im]
      ring
    rw [h1, h2]; ring
  rw [hre]
  have hquad : Real.pi * (c0 * ∑ i : Fin n, x i ^ 2) ≤
      Real.pi * (x ⬝ᵥ (Z.map Complex.re).mulVec x) :=
    mul_le_mul_of_nonneg_left (hlb x) Real.pi_pos.le
  have hsum_term : ∑ i : Fin n, (2 * Real.pi * (ξ i).im * x i - c * x i ^ 2) ≤
      ∑ i : Fin n, 2 * Real.pi * (ξ i).im ^ 2 / c0 := by
    refine Finset.sum_le_sum fun i _ => ?_
    have hsq : 0 ≤ (Real.sqrt c * x i - Real.sqrt (2 * Real.pi / c0) * (ξ i).im) ^ 2 := sq_nonneg _
    have hsq1 : Real.sqrt c ^ 2 = c := Real.sq_sqrt hc.le
    have hsq2 : Real.sqrt (2 * Real.pi / c0) ^ 2 = 2 * Real.pi / c0 :=
      Real.sq_sqrt (by positivity)
    have hmul : Real.sqrt c * Real.sqrt (2 * Real.pi / c0) = Real.pi := by
      rw [← Real.sqrt_mul hc.le]
      have : c * (2 * Real.pi / c0) = Real.pi ^ 2 := by simp only [c]; field_simp [hc0.ne']
      rw [this, Real.sqrt_sq Real.pi_pos.le]
    have hexp : (Real.sqrt c * x i - Real.sqrt (2 * Real.pi / c0) * (ξ i).im) ^ 2 =
        c * x i ^ 2 - 2 * Real.pi * (ξ i).im * x i + 2 * Real.pi * (ξ i).im ^ 2 / c0 := by
      rw [sub_sq, mul_pow, mul_pow, hsq1, hsq2]
      have h3' : 2 * (Real.sqrt c * x i) * (Real.sqrt (2 * Real.pi / c0) * (ξ i).im) =
          2 * Real.pi * (ξ i).im * x i := by
        calc 2 * (Real.sqrt c * x i) * (Real.sqrt (2 * Real.pi / c0) * (ξ i).im)
            = 2 * (Real.sqrt c * Real.sqrt (2 * Real.pi / c0)) * ((ξ i).im * x i) := by ring
          _ = 2 * Real.pi * (ξ i).im * x i := by rw [hmul]; ring
      rw [h3']; ring
    linarith
  have htot : ∑ i : Fin n, -(c * x i ^ 2) = -(c * ∑ i : Fin n, x i ^ 2) := by
    rw [Finset.sum_neg_distrib, ← Finset.mul_sum]
  have h2c : Real.pi * (c0 * ∑ i : Fin n, x i ^ 2) = 2 * c * ∑ i : Fin n, x i ^ 2 := by
    simp only [c]; ring
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum] at hsum_term
  rw [htot]
  linarith

/-- Integrability of `n`-dimensional complex Gaussian on `Fin n → ℝ`. -/
private lemma integrable_complex_gauss_nd {n : ℕ} {Z : Matrix (Fin n) (Fin n) ℂ}
    (hZp : ∀ x : Fin n → ℝ, x ≠ 0 → 0 < x ⬝ᵥ (Z.map Complex.re).mulVec x) (ξ : Fin n → ℂ) :
    Integrable fun x : Fin n → ℝ =>
      cexp (-(Real.pi : ℂ) * cquad Z x -
        2 * (Real.pi : ℂ) * I * ((fun i => (x i : ℂ)) ⬝ᵥ ξ)) := by
  obtain ⟨C, c, hC, hc, hle⟩ := norm_cexp_complex_gauss_nd_le hZp ξ
  have hdom : Integrable fun x : Fin n → ℝ => C * ∏ i : Fin n, Real.exp (-(c * x i ^ 2)) := by
    refine Integrable.const_mul ?_ C
    have h1d : ∀ _ : Fin n, Integrable fun y : ℝ => Real.exp (-(c * y ^ 2)) := fun _ => by
      simpa [neg_mul] using integrable_exp_neg_mul_sq hc
    exact Integrable.fintype_prod h1d
  refine hdom.mono' ?_ (Filter.Eventually.of_forall hle)
  have hcont : Continuous fun x : Fin n → ℝ =>
      cexp (-(Real.pi : ℂ) * cquad Z x -
        2 * (Real.pi : ℂ) * I * ((fun i => (x i : ℂ)) ⬝ᵥ ξ)) := by
    simp only [cquad, dotProduct, Matrix.mulVec]
    fun_prop
  exact hcont.aestronglyMeasurable

/-- Summability of `n`-dimensional complex Gaussian over `Fin n → ℤ`. -/
private lemma summable_complex_gauss_nd {n : ℕ} {Z : Matrix (Fin n) (Fin n) ℂ}
    (hZp : ∀ x : Fin n → ℝ, x ≠ 0 → 0 < x ⬝ᵥ (Z.map Complex.re).mulVec x) (ξ : Fin n → ℂ) :
    Summable fun u : Fin n → ℤ =>
      cexp (-(Real.pi : ℂ) * cquad Z (fun i => (u i : ℝ)) -
        2 * (Real.pi : ℂ) * I * ((fun i => ((u i : ℝ) : ℂ)) ⬝ᵥ ξ)) := by
  obtain ⟨C, c, _, hc, hle⟩ := norm_cexp_complex_gauss_nd_le hZp ξ
  refine Summable.of_norm_bounded (g := fun u : Fin n → ℤ =>
      C * ∏ i : Fin n, Real.exp (-(c * (u i : ℝ) ^ 2))) ?_ (fun u => hle (fun i => (u i : ℝ)))
  exact (summable_fin_prod_int (fun _ k => Real.exp (-(c * (k : ℝ) ^ 2)))
    (fun _ _ => (Real.exp_pos _).le) (fun _ => summable_exp_neg_sq_int hc)).mul_left C

/-- Basic Schur-complement properties: `0 < z₀.re`, `S` symmetric with `Re(S) > 0`,
quadratic split, and exact real-part gap formula. -/
private lemma complex_schur_basic {n : ℕ} (Z : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)
    (hZs : Z.IsSymm) (hZp : ∀ x : Fin (n + 1) → ℝ, x ≠ 0 → 0 < x ⬝ᵥ (Z.map Complex.re).mulVec x) :
    let last : Fin (n + 1) := Fin.last n
    let z₀ : ℂ := Z last last
    let v : Fin n → ℂ := fun i => Z (Fin.castSucc i) last
    let Z₁₁ : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun i j => Z (Fin.castSucc i) (Fin.castSucc j)
    let S : Matrix (Fin n) (Fin n) ℂ := Z₁₁ - Matrix.of fun i j => v i * v j / z₀
    let A_schur : Matrix (Fin n) (Fin n) ℝ :=
      Z₁₁.map Complex.re - Matrix.of fun i j => (v i).re * (v j).re / z₀.re
    0 < z₀.re ∧ S.IsSymm ∧
      (∀ x' : Fin n → ℝ, x' ≠ 0 → 0 < x' ⬝ᵥ A_schur.mulVec x') ∧
      (∀ x' : Fin n → ℝ, x' ≠ 0 → 0 < x' ⬝ᵥ (S.map Complex.re).mulVec x') ∧
      (∀ (x' : Fin n → ℂ) (y : ℂ),
        Fin.snoc x' y ⬝ᵥ Z.mulVec (Fin.snoc x' y) =
          x' ⬝ᵥ Z₁₁.mulVec x' + 2 * (v ⬝ᵥ x') * y + z₀ * y ^ 2) ∧
      (∀ (x' : Fin n → ℝ) (m₀ : ℝ),
        (cquad S x' - 2 * I * (m₀ : ℂ) * (((fun i => (x' i : ℂ)) ⬝ᵥ v) / z₀) +
          ((m₀ : ℂ) ^ 2) / z₀).re =
          x' ⬝ᵥ A_schur.mulVec x' +
            (z₀.im * (x' ⬝ᵥ fun i => (v i).re) - z₀.re * ((x' ⬝ᵥ fun i => (v i).im) + m₀)) ^ 2 /
              (z₀.re * (z₀.re ^ 2 + z₀.im ^ 2))) := by
  intro last z₀ v Z₁₁ S A_schur
  have hsym : ∀ i j, Z i j = Z j i := fun i j => congrFun (congrFun hZs j) i
  have hz₀_re : 0 < z₀.re := by
    have h1 := hZp (Pi.single last 1) (by
      intro h0; have := congrFun h0 last; simp at this)
    simpa [z₀, dotProduct, Matrix.mulVec, Pi.single_apply] using h1
  have hz₀_ne : z₀ ≠ 0 := by intro h0; rw [h0, Complex.zero_re] at hz₀_re; exact lt_irrefl _ hz₀_re
  have hA_schur_pos : ∀ x' : Fin n → ℝ, x' ≠ 0 →
      0 < x' ⬝ᵥ (Z₁₁.map Complex.re).mulVec x' -
        ((x' ⬝ᵥ fun i => (v i).re) ^ 2 / z₀.re) := by
    intro x' hx'
    let a : ℝ := z₀.re
    let y : ℝ := -(x' ⬝ᵥ fun i => (v i).re) / a
    let x : Fin (n + 1) → ℝ := Fin.snoc x' y
    have hx_ne : x ≠ 0 := by
      intro h0; apply hx'; ext i
      have := congrFun h0 (Fin.castSucc i)
      simpa [x] using this
    have hpos := hZp x hx_ne
    have hcalc : x ⬝ᵥ (Z.map Complex.re).mulVec x =
        x' ⬝ᵥ (Z₁₁.map Complex.re).mulVec x' - (x' ⬝ᵥ fun i => (v i).re) ^ 2 / a := by
      have hre_sym : ∀ i, (Z last (Fin.castSucc i)).re = (v i).re := fun i =>
        congrArg Complex.re (hsym last (Fin.castSucc i))
      conv_lhs =>
        simp only [x, dotProduct, Matrix.mulVec, Matrix.map_apply, Fin.sum_univ_castSucc,
          Fin.snoc_castSucc, Fin.snoc_last, Finset.mul_sum, Finset.sum_add_distrib, mul_add]
      have hcross : (∑ i : Fin n, x' i * ((Z (Fin.castSucc i) last).re * y)) +
          y * ∑ j : Fin n, (Z last (Fin.castSucc j)).re * x' j =
          2 * y * (x' ⬝ᵥ fun i => (v i).re) := by
        simp_rw [hre_sym]
        have h1 : ∑ i : Fin n, x' i * ((v i).re * y) = y * ∑ i : Fin n, x' i * (v i).re := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
        have h2 : ∑ j : Fin n, (v j).re * x' j = ∑ i : Fin n, x' i * (v i).re :=
          Finset.sum_congr rfl fun i _ => mul_comm _ _
        change (∑ i : Fin n, x' i * ((v i).re * y)) + y * ∑ j : Fin n, (v j).re * x' j = _
        rw [h1, h2]; simp only [dotProduct]; ring
      have htop : ∑ i : Fin n, ∑ j : Fin n, x' i * ((Z (Fin.castSucc i) (Fin.castSucc j)).re * x' j) =
          x' ⬝ᵥ (Z₁₁.map Complex.re).mulVec x' := by
        simp only [Z₁₁, dotProduct, Matrix.mulVec, Matrix.map_apply, Matrix.of_apply, Finset.mul_sum]
      have hlast : y * ((Z last last).re * y) = a * y ^ 2 := by simp only [a, z₀]; ring
      have hsum_eq : (∑ i : Fin n, ∑ j : Fin n, x' i * ((Z (Fin.castSucc i) (Fin.castSucc j)).re * x' j)) +
          (∑ j : Fin n, y * ((Z last (Fin.castSucc j)).re * x' j)) +
          ((∑ i : Fin n, x' i * ((Z (Fin.castSucc i) last).re * y)) + y * ((Z last last).re * y)) =
          x' ⬝ᵥ (Z₁₁.map Complex.re).mulVec x' + 2 * y * (x' ⬝ᵥ fun i => (v i).re) + a * y ^ 2 := by
        rw [← Finset.mul_sum, htop, hlast]; linarith [hcross]
      rw [hsum_eq]
      simp only [y]
      field_simp [hz₀_re.ne']
      ring
    rwa [hcalc] at hpos
  have hA_schur_quad : ∀ x' : Fin n → ℝ,
      x' ⬝ᵥ A_schur.mulVec x' =
        x' ⬝ᵥ (Z₁₁.map Complex.re).mulVec x' - (x' ⬝ᵥ fun i => (v i).re) ^ 2 / z₀.re := by
    intro x'
    simp only [A_schur, Matrix.sub_mulVec, dotProduct_sub]
    congr 1
    simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, Finset.mul_sum]
    have : (∑ i : Fin n, x' i * (v i).re) ^ 2 / z₀.re =
        ∑ i : Fin n, ∑ j : Fin n, x' i * ((v i).re * (v j).re / z₀.re * x' j) := by
      rw [sq, Finset.sum_mul_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun j _ => by ring
    exact this.symm
  have hA_schur_pos' : ∀ x' : Fin n → ℝ, x' ≠ 0 → 0 < x' ⬝ᵥ A_schur.mulVec x' := by
    intro x' hx'; rw [hA_schur_quad]; exact hA_schur_pos x' hx'
  have hgap_formula : ∀ (x' : Fin n → ℝ) (m₀ : ℝ),
      (cquad S x' - 2 * I * (m₀ : ℂ) * (((fun i => (x' i : ℂ)) ⬝ᵥ v) / z₀) +
        ((m₀ : ℂ) ^ 2) / z₀).re =
        x' ⬝ᵥ A_schur.mulVec x' +
          (z₀.im * (x' ⬝ᵥ fun i => (v i).re) - z₀.re * ((x' ⬝ᵥ fun i => (v i).im) + m₀)) ^ 2 /
            (z₀.re * (z₀.re ^ 2 + z₀.im ^ 2)) := by
    intro x' m₀
    let p : ℝ := x' ⬝ᵥ fun i => (v i).re
    let q : ℝ := x' ⬝ᵥ fun i => (v i).im
    have hdot_v : (fun i => (x' i : ℂ)) ⬝ᵥ v = (p : ℂ) + I * (q : ℂ) := by
      apply Complex.ext
      · simp [p, dotProduct, Complex.re_sum, Complex.mul_re]
      · simp [q, dotProduct, Complex.im_sum, Complex.mul_im]
    have hS_quad : cquad S x' = cquad Z₁₁ x' - ((fun i => (x' i : ℂ)) ⬝ᵥ v) ^ 2 / z₀ := by
      simp only [cquad, S, Matrix.sub_mulVec, dotProduct_sub]
      congr 1
      simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, Finset.mul_sum]
      rw [sq, Finset.sum_mul_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun j _ => by ring
    have hcomb : cquad S x' - 2 * I * (m₀ : ℂ) * (((fun i => (x' i : ℂ)) ⬝ᵥ v) / z₀) +
        ((m₀ : ℂ) ^ 2) / z₀ =
        cquad Z₁₁ x' - ((p : ℂ) + I * ((q + m₀ : ℝ) : ℂ)) ^ 2 / ((z₀.re : ℂ) + I * (z₀.im : ℂ)) := by
      rw [hS_quad, hdot_v]
      have hz0_eq : (z₀.re : ℂ) + I * (z₀.im : ℂ) = z₀ := by
        rw [mul_comm]; exact Complex.re_add_im z₀
      rw [hz0_eq]
      push_cast
      have hsqI : ((p : ℂ) + I * ((q : ℂ) + (m₀ : ℂ))) ^ 2 =
          ((p : ℂ) + I * (q : ℂ)) ^ 2 + 2 * I * (m₀ : ℂ) * ((p : ℂ) + I * (q : ℂ)) - (m₀ : ℂ) ^ 2 := by
        ring_nf; rw [I_sq]; ring
      rw [hsqI]
      field_simp [hz₀_ne]
      ring
    rw [hcomb, Complex.sub_re, cquad_re, hA_schur_quad]
    have hgap := real_schur_complex_sq_gap hz₀_re z₀.im p (q + m₀)
    linarith
  have hS_sym : S.IsSymm := by
    ext i j
    simp only [S, Z₁₁, Matrix.transpose_apply, Matrix.sub_apply, Matrix.of_apply]
    rw [hsym (Fin.castSucc j) (Fin.castSucc i), mul_comm (v j) (v i)]
  have hS_pos : ∀ x' : Fin n → ℝ, x' ≠ 0 → 0 < x' ⬝ᵥ (S.map Complex.re).mulVec x' := by
    intro x' hx'
    rw [← cquad_re]
    have h0 := hgap_formula x' 0
    simp only [Complex.ofReal_zero, mul_zero, zero_mul, sub_zero, zero_pow two_ne_zero, zero_div,
      add_zero] at h0
    rw [h0]
    exact add_pos_of_pos_of_nonneg (hA_schur_pos' x' hx') (by positivity)
  have hquad_split : ∀ (x' : Fin n → ℂ) (y : ℂ),
      Fin.snoc x' y ⬝ᵥ Z.mulVec (Fin.snoc x' y) =
        x' ⬝ᵥ Z₁₁.mulVec x' + 2 * (v ⬝ᵥ x') * y + z₀ * y ^ 2 := by
    intro x' y
    conv_lhs =>
      simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_castSucc, Fin.snoc_castSucc,
        Fin.snoc_last, Finset.mul_sum, Finset.sum_add_distrib, mul_add]
    have htop : ∑ i : Fin n, ∑ j : Fin n, x' i * (Z (Fin.castSucc i) (Fin.castSucc j) * x' j) =
        x' ⬝ᵥ Z₁₁.mulVec x' := by
      simp only [Z₁₁, dotProduct, Matrix.mulVec, Matrix.of_apply, Finset.mul_sum]
    have hc1 : ∑ i : Fin n, x' i * (Z (Fin.castSucc i) last * y) = (v ⬝ᵥ x') * y := by
      simp only [dotProduct, v, Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ => by ring
    have hc2 : y * ∑ j : Fin n, Z last (Fin.castSucc j) * x' j = (v ⬝ᵥ x') * y := by
      simp only [dotProduct, v, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => by rw [hsym last (Fin.castSucc j)]; ring
    have hlast : y * (Z last last * y) = z₀ * y ^ 2 := by simp only [z₀]; ring
    rw [← Finset.mul_sum, htop, hc1, hc2, hlast]; ring
  exact ⟨hz₀_re, hS_sym, hA_schur_pos', hS_pos, hquad_split, hgap_formula⟩

/-- Dual quadratic form identity for the complex Schur complement. -/
private lemma complex_schur_dual_quad {n : ℕ} (Z : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)
    (hZs : Z.IsSymm) (hZp : ∀ x : Fin (n + 1) → ℝ, x ≠ 0 → 0 < x ⬝ᵥ (Z.map Complex.re).mulVec x)
    (w' : Fin n → ℂ) (wn : ℂ) :
    let last : Fin (n + 1) := Fin.last n
    let z₀ : ℂ := Z last last
    let v : Fin n → ℂ := fun i => Z (Fin.castSucc i) last
    let Z₁₁ : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun i j => Z (Fin.castSucc i) (Fin.castSucc j)
    let S : Matrix (Fin n) (Fin n) ℂ := Z₁₁ - Matrix.of fun i j => v i * v j / z₀
    Fin.snoc w' wn ⬝ᵥ Z⁻¹.mulVec (Fin.snoc w' wn) =
      (w' - (wn / z₀) • v) ⬝ᵥ S⁻¹.mulVec (w' - (wn / z₀) • v) + wn ^ 2 / z₀ := by
  intro last z₀ v Z₁₁ S
  have hsym : ∀ i j, Z i j = Z j i := fun i j => congrFun (congrFun hZs j) i
  obtain ⟨hz₀_re, hS_sym, _, hS_pos, _, _⟩ := complex_schur_basic Z hZs hZp
  have hz₀_re' : 0 < z₀.re := hz₀_re
  have hz₀_ne : z₀ ≠ 0 := by intro h0; rw [h0, Complex.zero_re] at hz₀_re'; exact lt_irrefl _ hz₀_re'
  obtain ⟨hZdet, _, _⟩ := complex_symm_posDef_inv hZs hZp
  obtain ⟨hSdet, _, _⟩ := complex_symm_posDef_inv hS_sym hS_pos
  have hZunit : IsUnit Z.det := isUnit_iff_ne_zero.mpr hZdet
  have hSunit : IsUnit S.det := isUnit_iff_ne_zero.mpr hSdet
  let u' : Fin n → ℂ := S⁻¹.mulVec (w' - (wn / z₀) • v)
  let un : ℂ := (wn - v ⬝ᵥ u') / z₀
  have hZu : Z.mulVec (Fin.snoc u' un) = Fin.snoc w' wn := by
    ext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc, Fin.snoc_castSucc,
        Fin.snoc_last]
      have h1 : ∑ k : Fin n, Z last (Fin.castSucc k) * u' k = v ⬝ᵥ u' := by
        simp only [dotProduct, v]; refine Finset.sum_congr rfl fun k _ => by rw [hsym last _]
      change (∑ k : Fin n, Z last (Fin.castSucc k) * u' k) + z₀ * un = wn
      rw [h1]
      simp only [un]
      field_simp [hz₀_ne]
      ring
    · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc, Fin.snoc_castSucc,
        Fin.snoc_last]
      have hSu : S.mulVec u' = w' - (wn / z₀) • v := by
        simp only [u', Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv S hSunit, Matrix.one_mulVec]
      have hSu_j := congrFun hSu j
      simp only [S, Z₁₁, Matrix.mulVec, dotProduct, Matrix.sub_apply, Matrix.of_apply,
        Pi.sub_apply, Pi.smul_apply, smul_eq_mul, sub_mul, Finset.sum_sub_distrib] at hSu_j
      have hv_sum : ∑ k : Fin n, v j * v k / z₀ * u' k = (v j / z₀) * (v ⬝ᵥ u') := by
        simp only [dotProduct, Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
      rw [hv_sum] at hSu_j
      change (∑ k : Fin n, Z (Fin.castSucc j) (Fin.castSucc k) * u' k) + v j * un = w' j
      simp only [un]
      have : v j * ((wn - v ⬝ᵥ u') / z₀) = wn / z₀ * v j - v j / z₀ * (v ⬝ᵥ u') := by
        field_simp [hz₀_ne]
      rw [this]
      linear_combination hSu_j
  have hZinv : Z⁻¹.mulVec (Fin.snoc w' wn) = Fin.snoc u' un := by
    rw [← hZu, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul Z hZunit, Matrix.one_mulVec]
  rw [hZinv]
  simp only [dotProduct, Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last,
    Pi.sub_apply, Pi.smul_apply, smul_eq_mul, sub_mul, Finset.sum_sub_distrib]
  change (∑ i : Fin n, w' i * u' i) + wn * un =
      (∑ i : Fin n, w' i * u' i) - (∑ i : Fin n, wn / z₀ * v i * u' i) + wn ^ 2 / z₀
  have hlin : ∑ i : Fin n, wn / z₀ * v i * u' i = wn / z₀ * (v ⬝ᵥ u') := by
    simp only [dotProduct, Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
  rw [hlin]
  simp only [un]
  field_simp [hz₀_ne]
  ring

/-- Joint positive-definite lower bound in `(x', m₀)` for the Schur-complement exponent. -/
private lemma complex_schur_joint_lb {n : ℕ} (Z : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)
    (hZs : Z.IsSymm) (hZp : ∀ x : Fin (n + 1) → ℝ, x ≠ 0 → 0 < x ⬝ᵥ (Z.map Complex.re).mulVec x) :
    let last : Fin (n + 1) := Fin.last n
    let z₀ : ℂ := Z last last
    let v : Fin n → ℂ := fun i => Z (Fin.castSucc i) last
    let Z₁₁ : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun i j => Z (Fin.castSucc i) (Fin.castSucc j)
    let S : Matrix (Fin n) (Fin n) ℂ := Z₁₁ - Matrix.of fun i j => v i * v j / z₀
    ∃ δ : ℝ, 0 < δ ∧ ∀ (x' : Fin n → ℝ) (m₀ : ℝ),
      δ * ((∑ i : Fin n, x' i ^ 2) + m₀ ^ 2) ≤
        (cquad S x' - 2 * I * (m₀ : ℂ) * (((fun i => (x' i : ℂ)) ⬝ᵥ v) / z₀) +
          ((m₀ : ℂ) ^ 2) / z₀).re := by
  intro last z₀ v Z₁₁ S
  obtain ⟨hz₀_re, _, hA_schur_pos', _, _, hgap_formula⟩ := complex_schur_basic Z hZs hZp
  have hz₀_re' : 0 < z₀.re := hz₀_re
  let A_schur : Matrix (Fin n) (Fin n) ℝ :=
    Z₁₁.map Complex.re - Matrix.of fun i j => (v i).re * (v j).re / z₀.re
  obtain ⟨lam, hlam, hAlb⟩ := posDef_quad_lower_bound hA_schur_pos'
  let D : ℝ := z₀.re * (z₀.re ^ 2 + z₀.im ^ 2)
  have hD : 0 < D := by positivity
  let L : ℝ := ∑ i : Fin n, (z₀.im * (v i).re - z₀.re * (v i).im) ^ 2
  have hL_nn : 0 ≤ L := Finset.sum_nonneg fun _ _ => sq_nonneg _
  let δ : ℝ := min (lam / 2) (min (z₀.re ^ 2 / (4 * D)) (lam * z₀.re ^ 2 / (8 * (L + 1))))
  have hδ : 0 < δ := by positivity
  refine ⟨δ, hδ, fun x' m₀ => ?_⟩
  rw [hgap_formula]
  let p : ℝ := x' ⬝ᵥ fun i => (v i).re
  let q : ℝ := x' ⬝ᵥ fun i => (v i).im
  let lin : ℝ := z₀.im * p - z₀.re * q
  have hlin_sq : lin ^ 2 ≤ L * ∑ i : Fin n, x' i ^ 2 := by
    have hlin_eq : lin = ∑ i : Fin n, (z₀.im * (v i).re - z₀.re * (v i).im) * x' i := by
      simp only [lin, p, q, dotProduct, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => by ring
    rw [hlin_eq]
    exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ _ _
  have h1 : lam * ∑ i : Fin n, x' i ^ 2 ≤ x' ⬝ᵥ A_schur.mulVec x' := hAlb x'
  have hsub_eq : z₀.im * p - z₀.re * (q + m₀) = lin - z₀.re * m₀ := by simp only [lin]; ring
  rw [hsub_eq]
  change δ * ((∑ i : Fin n, x' i ^ 2) + m₀ ^ 2) ≤
    x' ⬝ᵥ A_schur.mulVec x' + (lin - z₀.re * m₀) ^ 2 / D
  have hδ1 : δ ≤ lam / 2 := min_le_left _ _
  have hδ2 : δ ≤ z₀.re ^ 2 / (4 * D) := (min_le_right _ _).trans (min_le_left _ _)
  have hδ3 : δ ≤ lam * z₀.re ^ 2 / (8 * (L + 1)) := (min_le_right _ _).trans (min_le_right _ _)
  have hSnn : 0 ≤ ∑ i : Fin n, x' i ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  by_cases hcase : |z₀.re * m₀| ≤ 2 * |lin|
  · have hm_sq : (z₀.re * m₀) ^ 2 ≤ 4 * (L + 1) * ∑ i : Fin n, x' i ^ 2 := by
      have hsq1 : (z₀.re * m₀) ^ 2 ≤ (2 * |lin|) ^ 2 := by
        rw [← sq_abs (z₀.re * m₀)]
        exact pow_le_pow_left₀ (abs_nonneg _) hcase 2
      have hsq2 : (2 * |lin|) ^ 2 = 4 * lin ^ 2 := by rw [mul_pow, sq_abs]; norm_num
      nlinarith only [hsq1, hsq2, hlin_sq, hSnn]
    have hδm : δ * m₀ ^ 2 ≤ (lam / 2) * ∑ i : Fin n, x' i ^ 2 := by
      have h4 : δ * (8 * (L + 1)) ≤ lam * z₀.re ^ 2 := (le_div_iff₀ (by positivity)).mp hδ3
      have h5 : δ * (8 * (L + 1)) * m₀ ^ 2 ≤ lam * z₀.re ^ 2 * m₀ ^ 2 :=
        mul_le_mul_of_nonneg_right h4 (sq_nonneg _)
      have h6 : lam * (z₀.re * m₀) ^ 2 ≤ lam * (4 * (L + 1) * ∑ i : Fin n, x' i ^ 2) :=
        mul_le_mul_of_nonneg_left hm_sq hlam.le
      have h7 : 8 * (L + 1) * (δ * m₀ ^ 2) ≤ 8 * (L + 1) * ((lam / 2) * ∑ i : Fin n, x' i ^ 2) := by
        nlinarith only [h5, h6]
      exact le_of_mul_le_mul_left h7 (by positivity)
    have hnn : 0 ≤ (lin - z₀.re * m₀) ^ 2 / D := by positivity
    nlinarith only [h1, hδ1, hδm, hnn, hSnn]
  · push Not at hcase
    have hdiff : |z₀.re * m₀| / 2 ≤ |lin - z₀.re * m₀| := by
      have htri : |z₀.re * m₀| - |lin| ≤ |lin - z₀.re * m₀| := by
        rw [abs_sub_comm lin (z₀.re * m₀)]
        exact abs_sub_abs_le_abs_sub (z₀.re * m₀) lin
      linarith only [hcase, htri]
    have hdiff_sq : z₀.re ^ 2 * m₀ ^ 2 / 4 ≤ (lin - z₀.re * m₀) ^ 2 := by
      have hsq1 : (|z₀.re * m₀| / 2) ^ 2 ≤ |lin - z₀.re * m₀| ^ 2 :=
        pow_le_pow_left₀ (by positivity) hdiff 2
      rw [div_pow, sq_abs, sq_abs, mul_pow] at hsq1
      linarith only [hsq1]
    have hdiv : z₀.re ^ 2 / (4 * D) * m₀ ^ 2 ≤ (lin - z₀.re * m₀) ^ 2 / D := by
      rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) hD]
      nlinarith only [hdiff_sq, hD]
    nlinarith only [h1, hlam, hδ1, hδ2, hdiv, hSnn, sq_nonneg m₀]

/-- Measure-preserving equivalence `(Fin n → ℝ) × ℝ ≃ᵐ (Fin (n + 1) → ℝ)` via `Fin.snoc`. -/
private noncomputable def finSnocMeasEquiv (n : ℕ) : (Fin n → ℝ) × ℝ ≃ᵐ (Fin (n + 1) → ℝ) :=
  ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) (Fin.last n)).trans
    MeasurableEquiv.prodComm).symm

private lemma finSnocMeasEquiv_apply (n : ℕ) (p : (Fin n → ℝ) × ℝ) :
    finSnocMeasEquiv n p = Fin.snoc p.1 p.2 := by
  ext i
  refine Fin.lastCases ?_ (fun j => ?_) i <;> simp [finSnocMeasEquiv, MeasurableEquiv.prodComm]

private lemma volume_preserving_finSnoc (n : ℕ) :
    MeasurePreserving (finSnocMeasEquiv n) (volume.prod volume) volume := by
  let e0 := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) (Fin.last n)
  have h0 : MeasurePreserving e0 volume ((volume : Measure ℝ).prod (volume : Measure (Fin n → ℝ))) :=
    MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) (Fin.last n)
  have h1 : MeasurePreserving (MeasurableEquiv.prodComm : ℝ × (Fin n → ℝ) ≃ᵐ (Fin n → ℝ) × ℝ)
      ((volume : Measure ℝ).prod (volume : Measure (Fin n → ℝ)))
      ((volume : Measure (Fin n → ℝ)).prod (volume : Measure ℝ)) :=
    MeasureTheory.Measure.measurePreserving_swap
  exact (h1.comp h0).symm

/-- One Schur-complement reduction step for multivariate complex Gaussian integrals. -/
private lemma complex_gaussian_integral_step {n : ℕ} (Z : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)
    (hZs : Z.IsSymm) (hZp : ∀ x : Fin (n + 1) → ℝ, x ≠ 0 → 0 < x ⬝ᵥ (Z.map Complex.re).mulVec x)
    (η : Fin (n + 1) → ℂ) :
    let last : Fin (n + 1) := Fin.last n
    let z₀ : ℂ := Z last last
    let v : Fin n → ℂ := fun i => Z (Fin.castSucc i) last
    let Z₁₁ : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun i j => Z (Fin.castSucc i) (Fin.castSucc j)
    let S : Matrix (Fin n) (Fin n) ℂ := Z₁₁ - Matrix.of fun i j => v i * v j / z₀
    let η' : Fin n → ℂ := fun i => η (Fin.castSucc i)
    let η₀ : ℂ := η last
    (∫ x : Fin (n + 1) → ℝ, cexp (-(Real.pi : ℂ) * cquad Z x -
        2 * (Real.pi : ℂ) * I * ((fun i => (x i : ℂ)) ⬝ᵥ η))) =
      (1 / z₀ ^ (1 / 2 : ℂ)) * cexp (-(Real.pi : ℂ) * (η₀ ^ 2 / z₀)) *
        ∫ x' : Fin n → ℝ, cexp (-(Real.pi : ℂ) * cquad S x' -
          2 * (Real.pi : ℂ) * I * ((fun i => (x' i : ℂ)) ⬝ᵥ (η' - (η₀ / z₀) • v))) := by
  intro last z₀ v Z₁₁ S η' η₀
  obtain ⟨hz₀_re, _, _, _, hquad_split, _⟩ := complex_schur_basic Z hZs hZp
  have hz₀_re' : 0 < z₀.re := hz₀_re
  have hz₀_ne : z₀ ≠ 0 := by intro h0; rw [h0, Complex.zero_re] at hz₀_re'; exact lt_irrefl _ hz₀_re'
  let e := finSnocMeasEquiv n
  have hmp := volume_preserving_finSnoc n
  have hint := integrable_complex_gauss_nd hZp η
  have hrew := (hmp.integral_comp' (g := fun x : Fin (n + 1) → ℝ =>
      cexp (-(Real.pi : ℂ) * cquad Z x -
        2 * (Real.pi : ℂ) * I * ((fun i => (x i : ℂ)) ⬝ᵥ η)))).symm
  rw [hrew]
  have hint_e : Integrable (fun p : (Fin n → ℝ) × ℝ =>
      cexp (-(Real.pi : ℂ) * cquad Z (e p) -
        2 * (Real.pi : ℂ) * I * ((fun i => (e p i : ℂ)) ⬝ᵥ η))) (volume.prod volume) :=
    (hmp.integrable_comp_emb e.measurableEmbedding).mpr hint
  rw [MeasureTheory.integral_prod _ hint_e, ← MeasureTheory.integral_const_mul]
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x' => ?_)
  let xc : Fin n → ℂ := fun i => (x' i : ℂ)
  have harg : ∀ y : ℝ,
      -(Real.pi : ℂ) * cquad Z (e (x', y)) -
        2 * (Real.pi : ℂ) * I * ((fun i => (e (x', y) i : ℂ)) ⬝ᵥ η) =
      (-(Real.pi : ℂ) * z₀) * (y : ℂ) ^ 2 +
        (-(2 * (Real.pi : ℂ) * (v ⬝ᵥ xc + I * η₀))) * (y : ℂ) +
        (-(Real.pi : ℂ) * cquad Z₁₁ x' - 2 * (Real.pi : ℂ) * I * (xc ⬝ᵥ η')) := by
    intro y
    have hsnoc : (fun i => (e (x', y) i : ℂ)) = Fin.snoc xc (y : ℂ) := by
      ext i
      rw [finSnocMeasEquiv_apply]
      refine Fin.lastCases ?_ (fun i' => ?_) i <;> simp [xc]
    have hq : cquad Z (e (x', y)) =
        cquad Z₁₁ x' + 2 * (v ⬝ᵥ xc) * (y : ℂ) + z₀ * (y : ℂ) ^ 2 := by
      change (fun i => (e (x', y) i : ℂ)) ⬝ᵥ Z.mulVec (fun i => (e (x', y) i : ℂ)) = _
      rw [hsnoc, hquad_split xc (y : ℂ)]
      rfl
    have hlin : (fun i => (e (x', y) i : ℂ)) ⬝ᵥ η = xc ⬝ᵥ η' + (y : ℂ) * η₀ := by
      rw [hsnoc]
      simp [dotProduct, Fin.sum_univ_castSucc, η', η₀, last]
    rw [hq, hlin]; ring
  simp_rw [harg]
  have hb_neg : (-(Real.pi : ℂ) * z₀).re < 0 := by
    simp only [neg_mul, Complex.neg_re, Complex.re_ofReal_mul, neg_lt_zero]
    exact mul_pos Real.pi_pos hz₀_re'
  rw [integral_cexp_quadratic hb_neg]
  have hsqrt : ((Real.pi : ℂ) / -(-(Real.pi : ℂ) * z₀)) ^ (1 / 2 : ℂ) =
      1 / z₀ ^ (1 / 2 : ℂ) := by
    have hneg : -(-(Real.pi : ℂ) * z₀) = (Real.pi : ℂ) * z₀ := by ring
    rw [hneg, ← div_div, div_self (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero),
      one_div, Complex.inv_cpow, ← one_div]
    rw [Ne, Complex.arg_eq_pi_iff, not_and_or, not_lt]
    exact Or.inl hz₀_re'.le
  rw [hsqrt, mul_assoc (1 / z₀ ^ (1 / 2 : ℂ))]
  congr 1
  rw [← Complex.exp_add]
  congr 1
  have hS_q : cquad S x' = cquad Z₁₁ x' - (v ⬝ᵥ xc) ^ 2 / z₀ := by
    simp only [cquad, S, Matrix.sub_mulVec, dotProduct_sub]
    congr 1
    simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, Finset.mul_sum, xc]
    rw [sq, Finset.sum_mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => by ring
  have hdot_sub : xc ⬝ᵥ (η' - (η₀ / z₀) • v) = xc ⬝ᵥ η' - (η₀ / z₀) * (v ⬝ᵥ xc) := by
    simp only [dotProduct, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mul_sub,
      Finset.sum_sub_distrib, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ => by ring
  rw [hS_q, hdot_sub]
  have hI2 : I ^ 2 = -1 := I_sq
  have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  field_simp [hz₀_ne, hpi_ne]
  ring_nf
  rw [hI2]
  ring

/-- Multivariate complex Gaussian Fourier integral (with zero branch-cut tracking):
`∫ x, cexp (-π xᵀ Z x - 2π i ξ · x) = (∫ x, cexp (-π xᵀ Z x)) * cexp (-π ξᵀ Z⁻¹ ξ)`. -/
private theorem complex_gaussian_integral_shift : ∀ (n : ℕ) (Z : Matrix (Fin n) (Fin n) ℂ),
    Z.IsSymm → (∀ x : Fin n → ℝ, x ≠ 0 → 0 < x ⬝ᵥ (Z.map Complex.re).mulVec x) →
    ∀ ξ : Fin n → ℂ,
    (∫ x : Fin n → ℝ, cexp (-(Real.pi : ℂ) * cquad Z x -
        2 * (Real.pi : ℂ) * I * ((fun i => (x i : ℂ)) ⬝ᵥ ξ))) =
      (∫ x : Fin n → ℝ, cexp (-(Real.pi : ℂ) * cquad Z x)) *
        cexp (-(Real.pi : ℂ) * (ξ ⬝ᵥ Z⁻¹.mulVec ξ)) := by
  intro n
  induction n with
  | zero =>
    intro Z _ _ ξ
    simp [cquad]
  | succ n ih =>
    intro Z hZs hZp ξ
    obtain ⟨_, hS_sym, _, hS_pos, _, _⟩ := complex_schur_basic Z hZs hZp
    let last : Fin (n + 1) := Fin.last n
    let z₀ : ℂ := Z last last
    let v : Fin n → ℂ := fun i => Z (Fin.castSucc i) last
    let Z₁₁ : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun i j => Z (Fin.castSucc i) (Fin.castSucc j)
    let S : Matrix (Fin n) (Fin n) ℂ := Z₁₁ - Matrix.of fun i j => v i * v j / z₀
    have hstep0 := complex_gaussian_integral_step Z hZs hZp 0
    have hstep0' : (∫ x : Fin (n + 1) → ℝ, cexp (-(Real.pi : ℂ) * cquad Z x)) =
        (1 / z₀ ^ (1 / 2 : ℂ)) * ∫ x' : Fin n → ℝ, cexp (-(Real.pi : ℂ) * cquad S x') := by
      simpa only [Pi.zero_apply, dotProduct, mul_zero, Finset.sum_const_zero, sub_zero,
        zero_pow two_ne_zero, zero_div, Complex.exp_zero, mul_one, zero_smul, Pi.sub_apply] using hstep0
    have hstepξ := complex_gaussian_integral_step Z hZs hZp ξ
    rw [hstepξ, ih S hS_sym hS_pos]
    have hrearr : (1 / z₀ ^ (1 / 2 : ℂ)) * cexp (-(Real.pi : ℂ) * (ξ last ^ 2 / z₀)) *
        ((∫ x' : Fin n → ℝ, cexp (-(Real.pi : ℂ) * cquad S x')) *
          cexp (-(Real.pi : ℂ) * (((fun i => ξ (Fin.castSucc i)) - (ξ last / z₀) • v) ⬝ᵥ
            S⁻¹.mulVec ((fun i => ξ (Fin.castSucc i)) - (ξ last / z₀) • v)))) =
        ((1 / z₀ ^ (1 / 2 : ℂ)) * (∫ x' : Fin n → ℝ, cexp (-(Real.pi : ℂ) * cquad S x'))) *
          (cexp (-(Real.pi : ℂ) * (((fun i => ξ (Fin.castSucc i)) - (ξ last / z₀) • v) ⬝ᵥ
            S⁻¹.mulVec ((fun i => ξ (Fin.castSucc i)) - (ξ last / z₀) • v))) *
            cexp (-(Real.pi : ℂ) * (ξ last ^ 2 / z₀))) := by ring
    rw [hrearr, ← hstep0', ← Complex.exp_add]
    congr 2
    have hξ_snoc : ξ = Fin.snoc (fun i => ξ (Fin.castSucc i)) (ξ last) := by
      ext i; refine Fin.lastCases ?_ (fun i' => ?_) i <;> simp [last]
    conv_rhs => rw [hξ_snoc, complex_schur_dual_quad Z hZs hZp]
    ring

/-- Completing-the-square inequality `a x - (π δ / 2) x^2 ≤ a^2 / (2 π δ)`. -/
private lemma comp_quad_bound {δ : ℝ} (hδ : 0 < δ) (a x : ℝ) :
    a * x - Real.pi * δ / 2 * x ^ 2 ≤ a ^ 2 / (2 * Real.pi * δ) := by
  have hsq : 0 ≤ (Real.sqrt (Real.pi * δ / 2) * x - a / Real.sqrt (2 * Real.pi * δ)) ^ 2 := sq_nonneg _
  have h1 : Real.sqrt (Real.pi * δ / 2) ^ 2 = Real.pi * δ / 2 := Real.sq_sqrt (by positivity)
  have h2 : Real.sqrt (2 * Real.pi * δ) ^ 2 = 2 * Real.pi * δ := Real.sq_sqrt (by positivity)
  have h3 : Real.sqrt (Real.pi * δ / 2) / Real.sqrt (2 * Real.pi * δ) = 1 / 2 := by
    rw [← Real.sqrt_div (by positivity)]
    have : Real.pi * δ / 2 / (2 * Real.pi * δ) = (1 / 2 : ℝ) ^ 2 := by
      field_simp [Real.pi_ne_zero, hδ.ne']
    rw [this, Real.sqrt_sq (by norm_num)]
  rw [sub_sq, mul_pow, div_pow, h1, h2] at hsq
  have hcross : 2 * (Real.sqrt (Real.pi * δ / 2) * x) * (a / Real.sqrt (2 * Real.pi * δ)) = a * x := by
    calc 2 * (Real.sqrt (Real.pi * δ / 2) * x) * (a / Real.sqrt (2 * Real.pi * δ))
        = 2 * (Real.sqrt (Real.pi * δ / 2) / Real.sqrt (2 * Real.pi * δ)) * (a * x) := by ring
      _ = a * x := by rw [h3]; ring
  linarith only [hsq, hcross]

/-- Joint summability of the intermediate double series in the Schur induction step. -/
private lemma complex_gaussian_poisson_mid_summable {n : ℕ}
    (S : Matrix (Fin n) (Fin n) ℂ) (v : Fin n → ℂ) (z₀ : ℂ)
    (η' : Fin n → ℂ) (η₀ : ℂ) {δ : ℝ} (hδ : 0 < δ)
    (hjoint : ∀ (x' : Fin n → ℝ) (m₀ : ℝ),
      δ * ((∑ i : Fin n, x' i ^ 2) + m₀ ^ 2) ≤
        (cquad S x' - 2 * I * (m₀ : ℂ) * (((fun i => (x' i : ℂ)) ⬝ᵥ v) / z₀) +
          ((m₀ : ℂ) ^ 2) / z₀).re) :
    Summable fun p : (Fin n → ℤ) × ℤ =>
      (1 / z₀ ^ (1 / 2 : ℂ)) * cexp (-(Real.pi : ℂ) * (((p.2 : ℂ) + η₀) ^ 2 / z₀)) *
        cexp (-(Real.pi : ℂ) * cquad S (fun i => (p.1 i : ℝ)) -
          2 * (Real.pi : ℂ) * I * ((fun i => ((p.1 i : ℝ) : ℂ)) ⬝ᵥ
            (η' - (((p.2 : ℂ) + η₀) / z₀) • v))) := by
  let c_lin : Fin n → ℝ := fun i => 2 * Real.pi * (η' i - (η₀ / z₀) * v i).im
  let d_lin : ℝ := (-(Real.pi : ℂ) * (2 * η₀ / z₀)).re
  let e_const : ℝ := (-(Real.pi : ℂ) * (η₀ ^ 2 / z₀)).re
  let C_tot : ℝ := ‖1 / z₀ ^ (1 / 2 : ℂ)‖ *
    Real.exp (e_const + (∑ i : Fin n, c_lin i ^ 2 / (2 * Real.pi * δ)) +
      d_lin ^ 2 / (2 * Real.pi * δ))
  let g1 : (Fin n → ℤ) → ℝ := fun u' =>
    ∏ i : Fin n, Real.exp (-(Real.pi * δ / 2 * (u' i : ℝ) ^ 2))
  let g2 : ℤ → ℝ := fun m₀ => Real.exp (-(Real.pi * δ / 2 * (m₀ : ℝ) ^ 2))
  have hδ2 : 0 < Real.pi * δ / 2 := by positivity
  have hg1 : Summable g1 :=
    summable_fin_prod_int (fun _ k => Real.exp (-(Real.pi * δ / 2 * (k : ℝ) ^ 2)))
      (fun _ _ => (Real.exp_pos _).le) (fun _ => summable_exp_neg_sq_int hδ2)
  have hg2 : Summable g2 := summable_exp_neg_sq_int hδ2
  refine Summable.of_norm_bounded (g := fun p : (Fin n → ℤ) × ℤ => C_tot * (g1 p.1 * g2 p.2))
    ((hg1.mul_of_nonneg hg2 (fun _ => Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le)
      (fun _ => (Real.exp_pos _).le)).mul_left C_tot) fun ⟨u', m₀⟩ => ?_
  dsimp only [C_tot, g1, g2]
  rw [mul_assoc, norm_mul, ← Complex.exp_add, Complex.norm_exp,
    mul_assoc ‖1 / z₀ ^ (1 / 2 : ℂ)‖]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg (1 / z₀ ^ (1 / 2 : ℂ)))
  rw [← Real.exp_sum, ← Real.exp_add, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  let x' : Fin n → ℝ := fun i => (u' i : ℝ)
  let qs : ℂ := cquad S x'
  let dp : ℂ := (fun i => (x' i : ℂ)) ⬝ᵥ v
  let dlin : ℂ := (fun i => (x' i : ℂ)) ⬝ᵥ (η' - (η₀ / z₀) • v)
  let Q : ℂ := qs - 2 * I * (m₀ : ℂ) * (dp / z₀) + ((m₀ : ℂ) ^ 2) / z₀
  have hdot1 : (fun i => (x' i : ℂ)) ⬝ᵥ (η' - (((m₀ : ℂ) + η₀) / z₀) • v) =
      dlin - ((m₀ : ℂ) / z₀) * dp := by
    simp only [dlin, dp, dotProduct, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => by rw [add_div]; ring
  have h1 : -(Real.pi : ℂ) * (((m₀ : ℂ) + η₀) ^ 2 / z₀) +
      (-(Real.pi : ℂ) * qs -
        2 * (Real.pi : ℂ) * I * ((fun i => (x' i : ℂ)) ⬝ᵥ
          (η' - (((m₀ : ℂ) + η₀) / z₀) • v))) =
      -(Real.pi : ℂ) * Q - 2 * (Real.pi : ℂ) * I * dlin +
        (-(Real.pi : ℂ) * (2 * η₀ / z₀)) * (m₀ : ℂ) +
        (-(Real.pi : ℂ) * (η₀ ^ 2 / z₀)) := by
    rw [hdot1]
    have hsq : ((m₀ : ℂ) + η₀) ^ 2 / z₀ =
        (m₀ : ℂ) ^ 2 / z₀ + (2 * η₀ / z₀) * (m₀ : ℂ) + η₀ ^ 2 / z₀ := by
      rw [add_sq, add_div, add_div]; ring
    rw [hsq]
    dsimp only [Q]
    ring
  have hlin_re : (2 * (Real.pi : ℂ) * I * dlin).re = -(∑ i : Fin n, c_lin i * x' i) := by
    simp only [dlin, dotProduct, Finset.mul_sum, Complex.re_sum, ← Finset.sum_neg_distrib, c_lin]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      Complex.re_ofNat, Complex.im_ofNat]
    ring
  have hm_re : ((-(Real.pi : ℂ) * (2 * η₀ / z₀)) * (m₀ : ℂ)).re = d_lin * (m₀ : ℝ) := by
    have : (m₀ : ℂ) = ((m₀ : ℝ) : ℂ) := by simp
    rw [this, mul_comm, Complex.re_ofReal_mul, mul_comm]
  have hpiQ : (-(Real.pi : ℂ) * Q).re = -(Real.pi * Q.re) := by
    rw [neg_mul, Complex.neg_re, Complex.re_ofReal_mul]
  have hre : (-(Real.pi : ℂ) * (((m₀ : ℂ) + η₀) ^ 2 / z₀) +
      (-(Real.pi : ℂ) * qs -
        2 * (Real.pi : ℂ) * I * ((fun i => (x' i : ℂ)) ⬝ᵥ
          (η' - (((m₀ : ℂ) + η₀) / z₀) • v)))).re =
      -(Real.pi * Q.re) + (∑ i : Fin n, c_lin i * x' i) + d_lin * (m₀ : ℝ) + e_const := by
    rw [h1, Complex.add_re, Complex.add_re, Complex.sub_re, hpiQ, hlin_re, hm_re]
    change -(Real.pi * Q.re) - -(∑ i : Fin n, c_lin i * x' i) + d_lin * (m₀ : ℝ) + e_const = _
    ring
  change (-(Real.pi : ℂ) * (((m₀ : ℂ) + η₀) ^ 2 / z₀) +
      (-(Real.pi : ℂ) * qs -
        2 * (Real.pi : ℂ) * I * ((fun i => (x' i : ℂ)) ⬝ᵥ
          (η' - (((m₀ : ℂ) + η₀) / z₀) • v)))).re ≤ _
  rw [hre]
  have hQ : Real.pi * (δ * ((∑ i : Fin n, x' i ^ 2) + (m₀ : ℝ) ^ 2)) ≤ Real.pi * Q.re := by
    simpa only [Q, qs, dp, Complex.ofReal_intCast] using
      mul_le_mul_of_nonneg_left (hjoint x' (m₀ : ℝ)) Real.pi_pos.le
  have hsum_i := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => comp_quad_bound hδ (c_lin i) (x' i)
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum] at hsum_i
  have hcomp_m := comp_quad_bound hδ d_lin (m₀ : ℝ)
  rw [Finset.sum_neg_distrib, ← Finset.mul_sum]
  change -(Real.pi * Q.re) + (∑ i : Fin n, c_lin i * x' i) + d_lin * (m₀ : ℝ) + e_const ≤
    e_const + (∑ i : Fin n, c_lin i ^ 2 / (2 * Real.pi * δ)) + d_lin ^ 2 / (2 * Real.pi * δ) +
      (-(Real.pi * δ / 2 * ∑ i : Fin n, x' i ^ 2) + -(Real.pi * δ / 2 * (m₀ : ℝ) ^ 2))
  linarith only [hQ, hsum_i, hcomp_m]

/-- Multivariate complex Gaussian Poisson summation on `ℤ^n`. -/
private theorem complex_gaussian_poisson_nd : ∀ (n : ℕ) (Z : Matrix (Fin n) (Fin n) ℂ),
    Z.IsSymm → (∀ x : Fin n → ℝ, x ≠ 0 → 0 < x ⬝ᵥ (Z.map Complex.re).mulVec x) →
    ∀ η : Fin n → ℂ,
    (∑' u : Fin n → ℤ, cexp (-(Real.pi : ℂ) * cquad Z (fun i => (u i : ℝ)) -
        2 * (Real.pi : ℂ) * I * ((fun i => ((u i : ℝ) : ℂ)) ⬝ᵥ η))) =
      (∫ x : Fin n → ℝ, cexp (-(Real.pi : ℂ) * cquad Z x)) *
        ∑' m : Fin n → ℤ, cexp (-(Real.pi : ℂ) *
          ((fun i => (m i : ℂ) + η i) ⬝ᵥ Z⁻¹.mulVec (fun i => (m i : ℂ) + η i))) := by
  intro n
  induction n with
  | zero =>
    intro Z _ _ η
    have hv : (volume : Measure (Fin 0 → ℝ)) Set.univ = 1 := by
      change Measure.pi (fun _ : Fin 0 => (volume : Measure ℝ)) Set.univ = 1
      rw [Measure.pi_univ]; simp
    simp [cquad, Measure.real_def, hv]
  | succ n ih =>
    intro Z hZs hZp η
    obtain ⟨hz₀_re, hS_sym, _, hS_pos, hquad_split, _⟩ :=
      complex_schur_basic Z hZs hZp
    let last : Fin (n + 1) := Fin.last n
    let z₀ : ℂ := Z last last
    let v : Fin n → ℂ := fun i => Z (Fin.castSucc i) last
    let Z₁₁ : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun i j => Z (Fin.castSucc i) (Fin.castSucc j)
    let S : Matrix (Fin n) (Fin n) ℂ := Z₁₁ - Matrix.of fun i j => v i * v j / z₀
    have hz₀_re' : 0 < z₀.re := hz₀_re
    have hz₀_ne : z₀ ≠ 0 := by intro h0; rw [h0, Complex.zero_re] at hz₀_re'; exact lt_irrefl _ hz₀_re'
    let η' : Fin n → ℂ := fun i => η (Fin.castSucc i)
    let η₀ : ℂ := η last
    let e : (Fin n → ℤ) × ℤ ≃ (Fin (n + 1) → ℤ) :=
      { toFun := fun p => Fin.snoc p.1 p.2
        invFun := fun u => (fun i => u (Fin.castSucc i), u last)
        left_inv := fun ⟨u', k⟩ => by ext i <;> simp [last]
        right_inv := fun u => by
          ext i; refine Fin.lastCases ?_ (fun i' => ?_) i <;> simp [last] }
    have hsum_lhs : Summable fun p : (Fin n → ℤ) × ℤ =>
        cexp (-(Real.pi : ℂ) * cquad Z (fun i => (e p i : ℝ)) -
          2 * (Real.pi : ℂ) * I * ((fun i => ((e p i : ℝ) : ℂ)) ⬝ᵥ η)) :=
      (summable_complex_gauss_nd hZp η).comp_injective e.injective
    rw [← e.tsum_eq, hsum_lhs.tsum_prod]
    let F_mid : (Fin n → ℤ) → ℤ → ℂ := fun u' m₀ =>
      (1 / z₀ ^ (1 / 2 : ℂ)) * cexp (-(Real.pi : ℂ) * (((m₀ : ℂ) + η₀) ^ 2 / z₀)) *
        cexp (-(Real.pi : ℂ) * cquad S (fun i => (u' i : ℝ)) -
          2 * (Real.pi : ℂ) * I * ((fun i => ((u' i : ℝ) : ℂ)) ⬝ᵥ
            (η' - (((m₀ : ℂ) + η₀) / z₀) • v)))
    have hstep1 : ∀ u' : Fin n → ℤ,
        (∑' k : ℤ, cexp (-(Real.pi : ℂ) * cquad Z (fun i => (e (u', k) i : ℝ)) -
            2 * (Real.pi : ℂ) * I * ((fun i => ((e (u', k) i : ℝ) : ℂ)) ⬝ᵥ η))) =
          ∑' m₀ : ℤ, F_mid u' m₀ := by
      intro u'
      let uc : Fin n → ℂ := fun i => (u' i : ℂ)
      have hfac : ∀ k : ℤ,
          cexp (-(Real.pi : ℂ) * cquad Z (fun i => (e (u', k) i : ℝ)) -
            2 * (Real.pi : ℂ) * I * ((fun i => ((e (u', k) i : ℝ) : ℂ)) ⬝ᵥ η)) =
          cexp (-(Real.pi : ℂ) * cquad Z₁₁ (fun i => (u' i : ℝ)) -
            2 * (Real.pi : ℂ) * I * (uc ⬝ᵥ η')) *
          cexp (-(Real.pi : ℂ) * z₀ * (k : ℂ) ^ 2 -
            2 * (Real.pi : ℂ) * I * (η₀ - I * (v ⬝ᵥ uc)) * (k : ℂ)) := by
        intro k
        rw [← Complex.exp_add]
        congr 1
        have hsnoc : (fun i => ((e (u', k) i : ℝ) : ℂ)) = Fin.snoc uc (k : ℂ) := by
          ext i; refine Fin.lastCases ?_ (fun i' => ?_) i <;> simp [e, uc, last]
        have hq : cquad Z (fun i => (e (u', k) i : ℝ)) =
            cquad Z₁₁ (fun i => (u' i : ℝ)) + 2 * (v ⬝ᵥ uc) * (k : ℂ) + z₀ * (k : ℂ) ^ 2 := by
          change (fun i => ((e (u', k) i : ℝ) : ℂ)) ⬝ᵥ
            Z.mulVec (fun i => ((e (u', k) i : ℝ) : ℂ)) = _
          rw [hsnoc, hquad_split uc (k : ℂ)]
          rfl
        have hlin : (fun i => ((e (u', k) i : ℝ) : ℂ)) ⬝ᵥ η = uc ⬝ᵥ η' + (k : ℂ) * η₀ := by
          rw [hsnoc]; simp [dotProduct, Fin.sum_univ_castSucc, η', η₀, last]
        rw [hq, hlin]
        have hI2 : I ^ 2 = -1 := I_sq
        ring_nf; rw [hI2]; ring
      simp_rw [hfac]
      rw [tsum_mul_left, complex_gaussian_poisson_1d hz₀_re' (η₀ - I * (v ⬝ᵥ uc)),
        ← mul_assoc, mul_comm (cexp _) (1 / z₀ ^ (1 / 2 : ℂ)), mul_assoc, ← tsum_mul_left,
        ← tsum_mul_left]
      refine tsum_congr fun m₀ => ?_
      simp only [F_mid, mul_assoc, ← Complex.exp_add]
      congr 2
      have hS_q : cquad S (fun i => (u' i : ℝ)) =
          cquad Z₁₁ (fun i => (u' i : ℝ)) - (v ⬝ᵥ uc) ^ 2 / z₀ := by
        simp only [cquad, S, Matrix.sub_mulVec, dotProduct_sub]
        congr 1
        simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, Finset.mul_sum, uc]
        rw [sq, Finset.sum_mul_sum, Finset.sum_div]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun j _ => by simp only [Complex.ofReal_intCast]; ring
      have hdot_sub : uc ⬝ᵥ (η' - (((m₀ : ℂ) + η₀) / z₀) • v) =
          uc ⬝ᵥ η' - (((m₀ : ℂ) + η₀) / z₀) * (v ⬝ᵥ uc) := by
        simp only [dotProduct, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mul_sub,
          Finset.sum_sub_distrib, Finset.mul_sum]
        congr 1; refine Finset.sum_congr rfl fun i _ => by ring
      have hcast_eq : (fun i => ((u' i : ℝ) : ℂ)) = uc := by ext i; simp [uc]
      rw [hS_q, hcast_eq, hdot_sub]
      have hI2 : I ^ 2 = -1 := I_sq
      field_simp [hz₀_ne]
      ring_nf; rw [hI2]; ring
    simp_rw [hstep1]
    have hsum_mid : Summable (Function.uncurry F_mid) := by
      obtain ⟨δ, hδ, hjoint⟩ := complex_schur_joint_lb Z hZs hZp
      exact complex_gaussian_poisson_mid_summable S v z₀ η' η₀ hδ hjoint
    rw [← Summable.tsum_comm hsum_mid]
    have hstep2 : ∀ m₀ : ℤ,
        (∑' u' : Fin n → ℤ, F_mid u' m₀) =
          (1 / z₀ ^ (1 / 2 : ℂ)) * (∫ x' : Fin n → ℝ, cexp (-(Real.pi : ℂ) * cquad S x')) *
            ∑' m' : Fin n → ℤ, cexp (-(Real.pi : ℂ) *
              ((fun i => (e (m', m₀) i : ℂ) + η i) ⬝ᵥ
                Z⁻¹.mulVec (fun i => (e (m', m₀) i : ℂ) + η i))) := by
      intro m₀
      dsimp only [F_mid]
      rw [tsum_mul_left, ih S hS_sym hS_pos (η' - (((m₀ : ℂ) + η₀) / z₀) • v)]
      have hrearr : 1 / z₀ ^ (1 / 2 : ℂ) * cexp (-(Real.pi : ℂ) * (((m₀ : ℂ) + η₀) ^ 2 / z₀)) *
          ((∫ x' : Fin n → ℝ, cexp (-(Real.pi : ℂ) * cquad S x')) *
            ∑' m' : Fin n → ℤ, cexp (-(Real.pi : ℂ) *
              ((fun i => (m' i : ℂ) + (η' - (((m₀ : ℂ) + η₀) / z₀) • v) i) ⬝ᵥ
                S⁻¹.mulVec (fun i => (m' i : ℂ) + (η' - (((m₀ : ℂ) + η₀) / z₀) • v) i)))) =
          (1 / z₀ ^ (1 / 2 : ℂ) * ∫ x' : Fin n → ℝ, cexp (-(Real.pi : ℂ) * cquad S x')) *
            ((∑' m' : Fin n → ℤ, cexp (-(Real.pi : ℂ) *
              ((fun i => (m' i : ℂ) + (η' - (((m₀ : ℂ) + η₀) / z₀) • v) i) ⬝ᵥ
                S⁻¹.mulVec (fun i => (m' i : ℂ) + (η' - (((m₀ : ℂ) + η₀) / z₀) • v) i)))) *
              cexp (-(Real.pi : ℂ) * (((m₀ : ℂ) + η₀) ^ 2 / z₀))) := by ring
      rw [hrearr, ← tsum_mul_right]
      congr 1
      refine tsum_congr fun m' => ?_
      rw [← Complex.exp_add]
      congr 1
      have hsnoc : (fun i => (e (m', m₀) i : ℂ) + η i) =
          Fin.snoc (fun i => (m' i : ℂ) + η' i) ((m₀ : ℂ) + η₀) := by
        ext i; refine Fin.lastCases ?_ (fun i' => ?_) i <;> simp [e, η', η₀, last]
      rw [hsnoc, complex_schur_dual_quad Z hZs hZp]
      have hsub : (fun i => (m' i : ℂ) + (η' - (((m₀ : ℂ) + η₀) / z₀) • v) i) =
          (fun i => (m' i : ℂ) + η' i) - (((m₀ : ℂ) + η₀) / z₀) • v := by
        ext i; simp [sub_eq_add_neg, add_assoc]
      rw [hsub]; ring
    simp_rw [hstep2]
    rw [tsum_mul_left]
    have hconst := (complex_gaussian_integral_step Z hZs hZp 0).symm
    have hconst' : (1 / z₀ ^ (1 / 2 : ℂ)) *
        (∫ x' : Fin n → ℝ, cexp (-(Real.pi : ℂ) * cquad S x')) =
        ∫ x : Fin (n + 1) → ℝ, cexp (-(Real.pi : ℂ) * cquad Z x) := by
      simpa only [Pi.zero_apply, dotProduct, mul_zero, Finset.sum_const_zero, sub_zero,
        zero_pow two_ne_zero, zero_div, Complex.exp_zero, mul_one, zero_smul, Pi.sub_apply] using hconst
    rw [hconst']
    congr 1
    obtain ⟨_, hZinv_sym, hZinv_pos⟩ := complex_symm_posDef_inv hZs hZp
    have hsum_rhs : Summable fun m : Fin (n + 1) → ℤ =>
        cexp (-(Real.pi : ℂ) *
          ((fun i => (m i : ℂ) + η i) ⬝ᵥ Z⁻¹.mulVec (fun i => (m i : ℂ) + η i))) := by
      have hquad_exp : ∀ m : Fin (n + 1) → ℤ,
          cexp (-(Real.pi : ℂ) *
            ((fun i => (m i : ℂ) + η i) ⬝ᵥ Z⁻¹.mulVec (fun i => (m i : ℂ) + η i))) =
          cexp (-(Real.pi : ℂ) * (η ⬝ᵥ Z⁻¹.mulVec η)) *
            cexp (-(Real.pi : ℂ) * cquad Z⁻¹ (fun i => (m i : ℝ)) -
              2 * (Real.pi : ℂ) * I * ((fun i => ((m i : ℝ) : ℂ)) ⬝ᵥ ((-I) • Z⁻¹.mulVec η))) := by
        intro m
        rw [← Complex.exp_add]
        congr 1
        let mc : Fin (n + 1) → ℂ := fun i => (m i : ℂ)
        have hmc : (fun i => ((m i : ℝ) : ℂ)) = mc := by ext i; simp [mc]
        have hsym_dot : η ⬝ᵥ Z⁻¹.mulVec mc = mc ⬝ᵥ Z⁻¹.mulVec η := by
          simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
          have hji : Z⁻¹ j i = Z⁻¹ i j := congrFun (congrFun hZinv_sym i) j
          rw [hji]; ring
        have hexp1 : (mc + η) ⬝ᵥ Z⁻¹.mulVec (mc + η) =
            mc ⬝ᵥ Z⁻¹.mulVec mc + 2 * (mc ⬝ᵥ Z⁻¹.mulVec η) + η ⬝ᵥ Z⁻¹.mulVec η := by
          rw [Matrix.mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add, hsym_dot]
          ring
        have hdot_I : mc ⬝ᵥ ((-I) • Z⁻¹.mulVec η) = -I * (mc ⬝ᵥ Z⁻¹.mulVec η) := by
          simp only [dotProduct, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => by ring
        have hadd_eq : (fun i => (m i : ℂ) + η i) = mc + η := rfl
        rw [hadd_eq, hexp1, hmc, hdot_I]
        change -(Real.pi : ℂ) * (mc ⬝ᵥ Z⁻¹.mulVec mc + 2 * (mc ⬝ᵥ Z⁻¹.mulVec η) + η ⬝ᵥ Z⁻¹.mulVec η) =
          -(Real.pi : ℂ) * (η ⬝ᵥ Z⁻¹.mulVec η) +
            (-(Real.pi : ℂ) * (mc ⬝ᵥ Z⁻¹.mulVec mc) -
              2 * (Real.pi : ℂ) * I * (-I * (mc ⬝ᵥ Z⁻¹.mulVec η)))
        have hI2 : I ^ 2 = -1 := I_sq
        ring_nf; rw [hI2]; ring
      simp_rw [hquad_exp]
      exact (summable_complex_gauss_nd hZinv_pos ((-I) • Z⁻¹.mulVec η)).mul_left _
    let F_rhs : (Fin n → ℤ) → ℤ → ℂ := fun m' m₀ =>
      cexp (-(Real.pi : ℂ) *
        ((fun i => (e (m', m₀) i : ℂ) + η i) ⬝ᵥ Z⁻¹.mulVec (fun i => (e (m', m₀) i : ℂ) + η i)))
    have hsum_rhs_e : Summable (Function.uncurry F_rhs) := hsum_rhs.comp_injective e.injective
    rw [← e.tsum_eq]
    change ∑' m₀, ∑' m', F_rhs m' m₀ = ∑' p : (Fin n → ℤ) × ℤ, Function.uncurry F_rhs p
    rw [hsum_rhs_e.tsum_prod]
    exact Summable.tsum_comm hsum_rhs_e

/- ### Section 1B: Hecke-Siegel Complex Theta Identity & `t → 0⁺` Gauss Average Limit -/

open scoped Classical

private abbrev PlaceIdx (K : Type*) [Field K] :=
  {w : InfinitePlace K // InfinitePlace.IsReal w} ⊕
    ({w : InfinitePlace K // InfinitePlace.IsComplex w} × Bool)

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
        exact absurd (hmk ▸ w1.2) (InfinitePlace.not_isReal_iff_isComplex.mpr w2.2)
      · dsimp only at hab
        have hmk : w1.1 = w2.1 := by
          rw [← InfinitePlace.mk_embedding w1.1, ← InfinitePlace.mk_embedding w2.1,
            ← InfinitePlace.mk_conjugate_eq w2.1.embedding, hab]
        exact absurd (hmk ▸ w1.2) (InfinitePlace.not_isReal_iff_isComplex.mpr w2.2)
    · cases b1
      · dsimp only at hab
        have hmk : w1.1 = w2.1 := by
          rw [← InfinitePlace.mk_embedding w1.1, ← InfinitePlace.mk_embedding w2.1, hab]
        exact absurd (hmk ▸ w2.2) (InfinitePlace.not_isReal_iff_isComplex.mpr w1.2)
      · dsimp only at hab
        have hmk : w1.1 = w2.1 := by
          rw [← InfinitePlace.mk_embedding w1.1, ← InfinitePlace.mk_embedding w2.1,
            ← InfinitePlace.mk_conjugate_eq w1.1.embedding, hab]
        exact absurd (hmk ▸ w2.2) (InfinitePlace.not_isReal_iff_isComplex.mpr w1.2)
    · have hmk : w1.1 = w2.1 := by
        cases b1 <;> cases b2 <;> dsimp only at hab
        · rw [← InfinitePlace.mk_embedding w1.1, ← InfinitePlace.mk_embedding w2.1, hab]
        · rw [← InfinitePlace.mk_embedding w1.1, ← InfinitePlace.mk_embedding w2.1,
            ← InfinitePlace.mk_conjugate_eq w2.1.embedding, hab]
        · rw [← InfinitePlace.mk_embedding w1.1, ← InfinitePlace.mk_embedding w2.1,
            ← InfinitePlace.mk_conjugate_eq w1.1.embedding, hab]
        · rw [← InfinitePlace.mk_embedding w1.1, ← InfinitePlace.mk_embedding w2.1,
            ← InfinitePlace.mk_conjugate_eq w1.1.embedding,
            ← InfinitePlace.mk_conjugate_eq w2.1.embedding, hab]
      have hw : w1 = w2 := Subtype.ext hmk
      subst hw
      cases b1 <;> cases b2 <;> dsimp only at hab
      · rfl
      · exfalso
        have hr : ComplexEmbedding.IsReal w1.1.embedding :=
          ComplexEmbedding.isReal_iff.mpr hab.symm
        exact (InfinitePlace.not_isReal_iff_isComplex.mpr w1.2) (InfinitePlace.isReal_iff.mpr hr)
      · exfalso
        have hr : ComplexEmbedding.IsReal w1.1.embedding :=
          ComplexEmbedding.isReal_iff.mpr hab
        exact (InfinitePlace.not_isReal_iff_isComplex.mpr w1.2) (InfinitePlace.isReal_iff.mpr hr)
      · rfl
  · intro φ
    let w : InfinitePlace K := InfinitePlace.mk φ
    by_cases hr : InfinitePlace.IsReal w
    · refine ⟨Sum.inl ⟨w, hr⟩, ?_⟩
      have hφr : ComplexEmbedding.IsReal φ := by
        have := InfinitePlace.isReal_iff.mp hr
        rcases InfinitePlace.embedding_mk_eq φ with h | h
        · rwa [← h]
        · rw [← ComplexEmbedding.isReal_conjugate_iff, ← h]; exact this
      exact InfinitePlace.embedding_mk_eq_of_isReal hφr
    · have hc : InfinitePlace.IsComplex w := InfinitePlace.not_isReal_iff_isComplex.mp hr
      rcases InfinitePlace.embedding_mk_eq φ with h | h
      · exact ⟨Sum.inr (⟨w, hc⟩, false), h⟩
      · refine ⟨Sum.inr (⟨w, hc⟩, true), ?_⟩
        dsimp only
        rw [h, ComplexEmbedding.involutive_conjugate]

private lemma trace_rat_eq_sum_places (K : Type*) [Field K] [NumberField K] (x : K) :
    ((Algebra.trace ℚ K x : ℚ) : ℝ) =
      (∑ w : {w : InfinitePlace K // InfinitePlace.IsReal w}, (w.1.embedding x).re) +
        ∑ w : {w : InfinitePlace K // InfinitePlace.IsComplex w}, 2 * (w.1.embedding x).re := by
  have htr : ((Algebra.trace ℚ K x : ℚ) : ℂ) = ∑ φ : K →+* ℂ, φ x := by
    have h1 := trace_eq_sum_embeddings (K := ℚ) (L := K) ℂ (x := x)
    have h2 : (algebraMap ℚ ℂ) (Algebra.trace ℚ K x) = ((Algebra.trace ℚ K x : ℚ) : ℂ) := rfl
    rw [← h2, h1]
    exact Fintype.sum_equiv (RingHom.equivRatAlgHom K ℂ).symm _ _ (fun _ => rfl)
  have hre := congrArg Complex.re htr
  simp only [Complex.ratCast_re, Complex.re_sum] at hre
  rw [hre, ← (placeIdxEquivEmb K).sum_comp, Fintype.sum_sum_type, Fintype.sum_prod_type]
  congr 1
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [Fintype.sum_bool]
  change (ComplexEmbedding.conjugate w.1.embedding x).re + (w.1.embedding x).re =
    2 * (w.1.embedding x).re
  rw [ComplexEmbedding.conjugate_coe_eq, Complex.conj_re]
  ring

private lemma real_embedding_im_eq_zero {K : Type*} [Field K] {w : InfinitePlace K}
    (hw : InfinitePlace.IsReal w) (x : K) : (w.embedding x).im = 0 := by
  have h := ComplexEmbedding.isReal_iff.mp (InfinitePlace.isReal_iff.mp hw)
  have hconj : starRingEnd ℂ (w.embedding x) = w.embedding x := RingHom.congr_fun h x
  exact Complex.conj_eq_iff_im.mp hconj

private lemma place_sq_eq_re_im {K : Type*} [Field K] (w : InfinitePlace K) (x : K) :
    (w x) ^ 2 = (w.embedding x).re ^ 2 + (w.embedding x).im ^ 2 := by
  rw [← InfinitePlace.norm_embedding_eq w x, Complex.sq_norm, Complex.normSq_apply]
  ring

private noncomputable def embRealMatrix {K : Type*} [Field K] [NumberField K] {n : ℕ}
    (eIdx : PlaceIdx K ≃ Fin n) (b : Module.Basis (Fin n) ℚ K) : Matrix (Fin n) (Fin n) ℝ :=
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

private lemma embRealMatrix_mul_sign_mul {K : Type*} [Field K] [NumberField K] {n : ℕ}
    (eIdx : PlaceIdx K ≃ Fin n) (b₁ b₂ : Module.Basis (Fin n) ℚ K) :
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
    ring_nf; rw [hsq]; ring

private lemma embRealMatrix_mulVec_apply {K : Type*} [Field K] [NumberField K] {n : ℕ}
    (eIdx : PlaceIdx K ≃ Fin n) (b : Module.Basis (Fin n) ℚ K) (u : Fin n → ℤ) (r : Fin n) :
    let x : K := ∑ i, (u i : ℚ) • b i
    (embRealMatrix eIdx b).mulVec (fun i => (u i : ℝ)) r =
      match eIdx.symm r with
      | Sum.inl w => (w.1.embedding x).re
      | Sum.inr (w, false) => Real.sqrt 2 * (w.1.embedding x).re
      | Sum.inr (w, true) => Real.sqrt 2 * (w.1.embedding x).im := by
  intro x
  have hmap : ∀ (φ : K →+* ℂ), φ x = ∑ i : Fin n, (u i : ℂ) * φ (b i) := by
    intro φ
    simp only [x, map_sum, Algebra.smul_def, map_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hq : φ (algebraMap ℚ K (u i : ℚ)) = (u i : ℂ) := by
      have h1 : (algebraMap ℚ K) (u i : ℚ) = (u i : K) := by simp
      rw [h1, map_intCast]
    rw [hq]
  have hre : ∀ (φ : K →+* ℂ), (φ x).re = ∑ i : Fin n, (u i : ℝ) * (φ (b i)).re := by
    intro φ; rw [hmap φ, Complex.re_sum]; refine Finset.sum_congr rfl fun i _ => by simp
  have him : ∀ (φ : K →+* ℂ), (φ x).im = ∑ i : Fin n, (u i : ℝ) * (φ (b i)).im := by
    intro φ; rw [hmap φ, Complex.im_sum]; refine Finset.sum_congr rfl fun i _ => by simp
  dsimp only [Matrix.mulVec, dotProduct, embRealMatrix, Matrix.of_apply]
  cases h : eIdx.symm r with
  | inl w =>
    dsimp only; rw [hre w.1.embedding]; refine Finset.sum_congr rfl fun i _ => by ring
  | inr p =>
    rcases p with ⟨w, b0⟩
    cases b0 <;> dsimp only
    · rw [hre w.1.embedding, Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
    · rw [him w.1.embedding, Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring

/-- Determinant squared of the real embedding matrix of an integral basis is `|discr K|`. -/
private lemma embRealMatrix_integralBasis_det_sq (K : Type*) [Field K] [NumberField K] {n : ℕ}
    (eIdx : PlaceIdx K ≃ Fin n) (eO : Module.Free.ChooseBasisIndex ℤ (𝓞 K) ≃ Fin n) :
    let b : Module.Basis (Fin n) ℚ K := (NumberField.integralBasis K).reindex eO
    (embRealMatrix eIdx b).det ^ 2 = ((discr K).natAbs : ℝ) := by
  intro b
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
  have hJ_det_abs : |J.det| = 1 := by
    have h1 := congrArg Matrix.det hJJ
    rw [Matrix.det_mul, Matrix.det_one] at h1
    have h2 : |J.det| * |J.det| = 1 := by rw [← abs_mul, h1, abs_one]
    nlinarith [abs_nonneg J.det]
  have htr_mat : (Eᵀ * J * E).det = ((Algebra.discr ℚ b : ℚ) : ℝ) := by
    rw [embRealMatrix_mul_sign_mul]
    have h1 : Matrix.of (fun i j => ((Algebra.trace ℚ K (b i * b j) : ℚ) : ℝ)) =
        (algebraMap ℚ ℝ).mapMatrix (Algebra.traceMatrix ℚ b) := by
      ext i j; simp [Algebra.traceMatrix_apply, Algebra.traceForm_apply]
    rw [h1, ← RingHom.map_det, Algebra.discr_def]; rfl
  have hdet_abs : E.det ^ 2 = |((Algebra.discr ℚ b : ℚ) : ℝ)| := by
    have h1 : (Eᵀ * J * E).det = E.det ^ 2 * J.det := by
      rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]; ring
    rw [← htr_mat, h1, abs_mul, hJ_det_abs, mul_one, abs_of_nonneg (sq_nonneg _)]
  rw [hdet_abs]
  have hdiscr_re : Algebra.discr ℚ b = Algebra.discr ℚ (NumberField.integralBasis K) := by
    simp only [b, Module.Basis.coe_reindex, Algebra.discr_reindex]
  have hdiscr_K : (Algebra.discr ℚ (NumberField.integralBasis K) : ℚ) = (discr K : ℚ) := by
    rw [NumberField.discr, ← NumberField.coe_discr]
  rw [hdiscr_re, hdiscr_K]
  push_cast
  rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]

/-- 2D complex Gaussian integral for the complex-place block `[[t - 2 i p, 2 i q], [2 i q, t + 2 i p]]`. -/
private lemma complex_place_gauss_2d {t : ℝ} (ht : 0 < t) (p q : ℝ) :
    (∫ v : Bool → ℝ,
      cexp (-(Real.pi : ℂ) * ((((t : ℂ) - 2 * I * (p : ℂ)) * (v false : ℂ) ^ 2) +
        4 * I * (q : ℂ) * (v false : ℂ) * (v true : ℂ) +
        (((t : ℂ) + 2 * I * (p : ℂ)) * (v true : ℂ) ^ 2)))) =
      (((t ^ 2 + 4 * (p ^ 2 + q ^ 2)) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) := by
  let z₀ : ℂ := (t : ℂ) + 2 * I * (p : ℂ)
  let r2 : ℝ := t ^ 2 + 4 * (p ^ 2 + q ^ 2)
  have hr2 : 0 < r2 := by positivity
  have hz₀_re : 0 < z₀.re := by simp [z₀, ht]
  have hz₀_ne : z₀ ≠ 0 := by intro h0; rw [h0, Complex.zero_re] at hz₀_re; exact lt_irrefl _ hz₀_re
  let s : ℂ := (r2 : ℂ) / z₀
  have hs_re : 0 < s.re := by
    simp only [s, Complex.div_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, zero_div, add_zero]
    exact div_pos (mul_pos hr2 hz₀_re) (Complex.normSq_pos.mpr hz₀_ne)
  let eB : (ℝ × ℝ) ≃ᵐ (Bool → ℝ) :=
    { toFun := fun xy b => if b then xy.2 else xy.1
      invFun := fun v => (v false, v true)
      left_inv := fun ⟨_, _⟩ => rfl
      right_inv := fun v => by ext b; cases b <;> rfl
      measurable_toFun := by
        refine measurable_pi_lambda _ fun b => ?_
        cases b <;> simp [measurable_fst, measurable_snd]
      measurable_invFun := (measurable_pi_apply false).prodMk (measurable_pi_apply true) }
  have hmp : MeasurePreserving eB (volume.prod volume) volume := by
    refine ⟨eB.measurable, (Measure.pi_eq fun s hs => ?_).symm⟩
    rw [eB.map_apply]
    have hpre : eB ⁻¹' (Set.univ.pi s) = s false ×ˢ s true := by
      ext ⟨x, y⟩
      simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_const, Set.mem_prod,
        eB, MeasurableEquiv.coe_mk, Equiv.coe_fn_mk]
      constructor
      · intro h; exact ⟨h false, h true⟩
      · rintro ⟨h0, h1⟩ b; cases b <;> assumption
    rw [hpre, Measure.prod_prod, Fintype.prod_bool, mul_comm]
  have hint_prod : Integrable (fun xy : ℝ × ℝ =>
      cexp (-(Real.pi : ℂ) * ((((t : ℂ) - 2 * I * (p : ℂ)) * (xy.1 : ℂ) ^ 2) +
        4 * I * (q : ℂ) * (xy.1 : ℂ) * (xy.2 : ℂ) +
        (((t : ℂ) + 2 * I * (p : ℂ)) * (xy.2 : ℂ) ^ 2)))) (volume.prod volume) := by
    have hdom : Integrable (fun xy : ℝ × ℝ =>
        Real.exp (-(Real.pi * t) * xy.1 ^ 2) * Real.exp (-(Real.pi * t) * xy.2 ^ 2))
        (volume.prod volume) :=
      (integrable_exp_neg_mul_sq (mul_pos Real.pi_pos ht)).mul_prod
        (integrable_exp_neg_mul_sq (mul_pos Real.pi_pos ht))
    refine hdom.mono' (by fun_prop) (Filter.Eventually.of_forall fun ⟨x, y⟩ => ?_)
    rw [Complex.norm_exp, ← Real.exp_add]
    refine le_of_eq (congrArg Real.exp ?_)
    simp only [sq, Complex.neg_re, Complex.neg_im, Complex.mul_re, Complex.mul_im, Complex.add_re,
      Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, Complex.re_ofNat, Complex.im_ofNat]
    ring
  rw [(hmp.integral_comp' (g := fun v : Bool → ℝ =>
      cexp (-(Real.pi : ℂ) * ((((t : ℂ) - 2 * I * (p : ℂ)) * (v false : ℂ) ^ 2) +
        4 * I * (q : ℂ) * (v false : ℂ) * (v true : ℂ) +
        (((t : ℂ) + 2 * I * (p : ℂ)) * (v true : ℂ) ^ 2))))).symm]
  simp only [eB, MeasurableEquiv.coe_mk, Equiv.coe_fn_mk, Bool.false_eq_true, ↓reduceIte]
  rw [MeasureTheory.integral_prod _ hint_prod]
  have hinner : ∀ x : ℝ,
      (∫ y : ℝ, cexp (-(Real.pi : ℂ) * ((((t : ℂ) - 2 * I * (p : ℂ)) * (x : ℂ) ^ 2) +
        4 * I * (q : ℂ) * (x : ℂ) * (y : ℂ) +
        (((t : ℂ) + 2 * I * (p : ℂ)) * (y : ℂ) ^ 2)))) =
      (1 / z₀ ^ (1 / 2 : ℂ)) * cexp (-(Real.pi : ℂ) * s * (x : ℂ) ^ 2) := by
    intro x
    have harg : ∀ y : ℝ,
        -(Real.pi : ℂ) * ((((t : ℂ) - 2 * I * (p : ℂ)) * (x : ℂ) ^ 2) +
          4 * I * (q : ℂ) * (x : ℂ) * (y : ℂ) +
          (((t : ℂ) + 2 * I * (p : ℂ)) * (y : ℂ) ^ 2)) =
        (-(Real.pi : ℂ) * z₀) * (y : ℂ) ^ 2 +
          (-(4 * (Real.pi : ℂ) * I * (q : ℂ) * (x : ℂ))) * (y : ℂ) +
          (-(Real.pi : ℂ) * ((t : ℂ) - 2 * I * (p : ℂ)) * (x : ℂ) ^ 2) := fun y => by
      simp only [z₀]; ring
    simp_rw [harg]
    have hb_neg : (-(Real.pi : ℂ) * z₀).re < 0 := by
      simp only [neg_mul, Complex.neg_re, Complex.re_ofReal_mul, neg_lt_zero]
      exact mul_pos Real.pi_pos hz₀_re
    rw [integral_cexp_quadratic hb_neg]
    congr 1
    · have hneg : -(-(Real.pi : ℂ) * z₀) = (Real.pi : ℂ) * z₀ := by ring
      rw [hneg, ← div_div, div_self (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero),
        one_div, Complex.inv_cpow, ← one_div]
      rw [Ne, Complex.arg_eq_pi_iff, not_and_or, not_lt]
      exact Or.inl hz₀_re.le
    · congr 1
      have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      have hI2 : I ^ 2 = -1 := I_sq
      have hz0_eq : z₀ = (t : ℂ) + 2 * I * (p : ℂ) := rfl
      have hr2_eq : (r2 : ℂ) = (t : ℂ) ^ 2 + 4 * ((p : ℂ) ^ 2 + (q : ℂ) ^ 2) := by
        simp only [r2]; push_cast; ring
      simp only [s]
      rw [hr2_eq]
      field_simp [hz₀_ne, hpi_ne]
      rw [hz0_eq]
      ring_nf; rw [hI2]; ring
  simp_rw [hinner]
  rw [MeasureTheory.integral_const_mul]
  have houter : (∫ x : ℝ, cexp (-(Real.pi : ℂ) * s * (x : ℂ) ^ 2)) = 1 / s ^ (1 / 2 : ℂ) := by
    have hb : (-(Real.pi : ℂ) * s).re < 0 := by
      simp only [neg_mul, Complex.neg_re, Complex.re_ofReal_mul, neg_lt_zero]
      exact mul_pos Real.pi_pos hs_re
    have h1 := integral_cexp_quadratic hb 0 0
    simp only [zero_mul, add_zero, zero_pow two_ne_zero, zero_div, sub_zero, Complex.exp_zero,
      mul_one] at h1
    rw [h1]
    have hneg : -(-(Real.pi : ℂ) * s) = (Real.pi : ℂ) * s := by ring
    rw [hneg, ← div_div, div_self (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero),
      one_div, Complex.inv_cpow, ← one_div]
    rw [Ne, Complex.arg_eq_pi_iff, not_and_or, not_lt]
    exact Or.inl hs_re.le
  rw [houter]
  -- Cancel `z₀ ^ (1 / 2)` cleanly via `Complex.log_ofReal_mul`
  have hs_pow : s ^ (1 / 2 : ℂ) = ((r2 ^ (1 / 2 : ℝ) : ℝ) : ℂ) / z₀ ^ (1 / 2 : ℂ) := by
    have hinv_ne : z₀⁻¹ ≠ 0 := inv_ne_zero hz₀_ne
    have hr2_ne : (r2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr2.ne'
    have hs_ne : s ≠ 0 := div_ne_zero hr2_ne hz₀_ne
    rw [Complex.cpow_def_of_ne_zero hs_ne, Complex.ofReal_cpow hr2.le,
      Complex.cpow_def_of_ne_zero hr2_ne, Complex.cpow_def_of_ne_zero hz₀_ne]
    have hlog : Complex.log s = Complex.log (r2 : ℂ) + Complex.log z₀⁻¹ := by
      simp only [s, div_eq_mul_inv]
      rw [Complex.log_ofReal_mul hr2 hinv_ne, Complex.ofReal_log hr2.le]
    have hlog_inv : Complex.log z₀⁻¹ = -Complex.log z₀ := by
      rw [Complex.log_inv]
      rw [Ne, Complex.arg_eq_pi_iff, not_and_or, not_lt]
      exact Or.inl hz₀_re.le
    rw [hlog, hlog_inv, add_mul, neg_mul, Complex.exp_add, Complex.exp_neg, div_eq_mul_inv]
    simp [div_eq_mul_inv]
  rw [hs_pow]
  have hz₀_pow_ne : z₀ ^ (1 / 2 : ℂ) ≠ 0 := by
    rw [Ne, Complex.cpow_eq_zero_iff]; intro ⟨h, _⟩; exact hz₀_ne h
  have hr2_pow : (1 / ((r2 ^ (1 / 2 : ℝ) : ℝ) : ℂ)) = ((r2 ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) := by
    rw [Real.rpow_neg hr2.le, one_div, Complex.ofReal_inv]
  rw [← hr2_pow]
  field_simp [hz₀_pow_ne]

/-- Block-diagonal complex matrix `D(γ, t)` indexed by `Fin n` via `eIdx : PlaceIdx K ≃ Fin n`. -/
private noncomputable def heckeComplexBlock {K : Type*} [Field K] [NumberField K] {n : ℕ}
    (eIdx : PlaceIdx K ≃ Fin n) (γ : K) (t : ℝ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun r s =>
    match eIdx.symm r, eIdx.symm s with
    | Sum.inl w₁, Sum.inl w₂ =>
        if w₁ = w₂ then (t : ℂ) - 2 * I * ((w₁.1.embedding γ).re : ℂ) else 0
    | Sum.inr (w₁, false), Sum.inr (w₂, false) =>
        if w₁ = w₂ then (t : ℂ) - 2 * I * ((w₁.1.embedding γ).re : ℂ) else 0
    | Sum.inr (w₁, false), Sum.inr (w₂, true) =>
        if w₁ = w₂ then 2 * I * ((w₁.1.embedding γ).im : ℂ) else 0
    | Sum.inr (w₁, true), Sum.inr (w₂, false) =>
        if w₁ = w₂ then 2 * I * ((w₁.1.embedding γ).im : ℂ) else 0
    | Sum.inr (w₁, true), Sum.inr (w₂, true) =>
        if w₁ = w₂ then (t : ℂ) + 2 * I * ((w₁.1.embedding γ).re : ℂ) else 0
    | _, _ => 0

/-- Explicit inverse `J * D(γ, t)⁻¹ * J` of the block-diagonal complex matrix (for `γ ≠ 0`, `t > 0`). -/
private noncomputable def heckeComplexBlockDual {K : Type*} [Field K] [NumberField K] {n : ℕ}
    (eIdx : PlaceIdx K ≃ Fin n) (γ : K) (t : ℝ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun r s =>
    match eIdx.symm r, eIdx.symm s with
    | Sum.inl w₁, Sum.inl w₂ =>
        if w₁ = w₂ then
          ((t : ℂ) + 2 * I * ((w₁.1.embedding γ).re : ℂ)) /
            ((t ^ 2 + 4 * (w₁.1 γ) ^ 2 : ℝ) : ℂ)
        else 0
    | Sum.inr (w₁, false), Sum.inr (w₂, false) =>
        if w₁ = w₂ then
          ((t : ℂ) + 2 * I * ((w₁.1.embedding γ).re : ℂ)) /
            ((t ^ 2 + 4 * (w₁.1 γ) ^ 2 : ℝ) : ℂ)
        else 0
    | Sum.inr (w₁, false), Sum.inr (w₂, true) =>
        if w₁ = w₂ then
          (2 * I * ((w₁.1.embedding γ).im : ℂ)) /
            ((t ^ 2 + 4 * (w₁.1 γ) ^ 2 : ℝ) : ℂ)
        else 0
    | Sum.inr (w₁, true), Sum.inr (w₂, false) =>
        if w₁ = w₂ then
          (2 * I * ((w₁.1.embedding γ).im : ℂ)) /
            ((t ^ 2 + 4 * (w₁.1 γ) ^ 2 : ℝ) : ℂ)
        else 0
    | Sum.inr (w₁, true), Sum.inr (w₂, true) =>
        if w₁ = w₂ then
          ((t : ℂ) - 2 * I * ((w₁.1.embedding γ).re : ℂ)) /
            ((t ^ 2 + 4 * (w₁.1 γ) ^ 2 : ℝ) : ℂ)
        else 0
    | _, _ => 0

private lemma heckeComplexBlock_props {K : Type*} [Field K] [NumberField K] {n : ℕ}
    (eIdx : PlaceIdx K ≃ Fin n) (γ : K) {t : ℝ} (ht : 0 < t) :
    let D := heckeComplexBlock eIdx γ t
    let J := (signDiag eIdx).map (algebraMap ℝ ℂ)
    let Ddual := heckeComplexBlockDual eIdx γ t
    D.IsSymm ∧ D.map Complex.re = Matrix.diagonal (fun _ => t) ∧ D * J * Ddual * J = 1 := by
  intro D J Ddual
  have hsym : D.IsSymm := by
    ext r s
    simp only [D, heckeComplexBlock, Matrix.transpose_apply, Matrix.of_apply]
    cases eIdx.symm r with
    | inl w1 =>
      cases eIdx.symm s with
      | inl w2 =>
        by_cases h : w1 = w2
        · subst h; rfl
        · simp [h, Ne.symm h]
      | inr p2 => rcases p2 with ⟨w2, b2⟩; cases b2 <;> rfl
    | inr p1 =>
      rcases p1 with ⟨w1, b1⟩
      cases eIdx.symm s with
      | inl w2 => cases b1 <;> rfl
      | inr p2 =>
        rcases p2 with ⟨w2, b2⟩
        cases b1 <;> cases b2 <;>
          (by_cases h : w1 = w2
           · subst h; rfl
           · simp [h, Ne.symm h])
  have hre : D.map Complex.re = Matrix.diagonal (fun _ => t) := by
    ext r s
    simp only [D, heckeComplexBlock, Matrix.map_apply, Matrix.of_apply, Matrix.diagonal_apply]
    have heq : r = s ↔ eIdx.symm r = eIdx.symm s := eIdx.symm.injective.eq_iff.symm
    simp only [heq]
    cases hr : eIdx.symm r <;> cases hs : eIdx.symm s
    · rename_i w1 w2
      by_cases h : w1 = w2 <;> simp [h]
    · simp
    · simp
    · rename_i p1 p2
      rcases p1 with ⟨w1, b1⟩; rcases p2 with ⟨w2, b2⟩
      cases b1 <;> cases b2
      · by_cases h : w1 = w2 <;> simp [h]
      · by_cases h : w1 = w2 <;> simp [h]
      · by_cases h : w1 = w2 <;> simp [h]
      · by_cases h : w1 = w2 <;> simp [h]
  have hinv : D * J * Ddual * J = 1 := by
    have hJ_diag : J = Matrix.diagonal fun k =>
        match eIdx.symm k with
        | Sum.inl _ => (1 : ℂ)
        | Sum.inr (_, false) => (1 : ℂ)
        | Sum.inr (_, true) => (-1 : ℂ) := by
      ext i j
      simp only [J, signDiag, Matrix.map_apply, Matrix.diagonal_apply]
      split_ifs
      · cases eIdx.symm i with
        | inl _ => simp
        | inr p => rcases p with ⟨_, b0⟩; cases b0 <;> simp
      · simp
    have hD_J_mul : ∀ r s, (D * J) r s = D r s * J s s := fun r s => by
      rw [hJ_diag, Matrix.mul_diagonal]; simp
    have hmul_J : ∀ r s, ((D * J * Ddual) * J) r s = (D * J * Ddual) r s * J s s := fun r s => by
      rw [hJ_diag, Matrix.mul_diagonal]; simp
    ext r s
    rw [hmul_J, Matrix.mul_apply, Matrix.one_apply]
    have heq : r = s ↔ eIdx.symm r = eIdx.symm s := eIdx.symm.injective.eq_iff.symm
    simp only [heq]
    simp_rw [hD_J_mul]
    rw [← eIdx.sum_comp, Fintype.sum_sum_type, Fintype.sum_prod_type]
    have hJ_val : ∀ k : Fin n, J k k = match eIdx.symm k with
        | Sum.inl _ => 1
        | Sum.inr (_, false) => 1
        | Sum.inr (_, true) => -1 := fun k => by
      simp only [J, signDiag, Matrix.map_apply, Matrix.diagonal_apply, ite_true]
      cases eIdx.symm k with
      | inl _ => simp
      | inr p => rcases p with ⟨_, b0⟩; cases b0 <;> simp
    have hden_ne : ∀ w : InfinitePlace K, ((t ^ 2 + 4 * (w γ) ^ 2 : ℝ) : ℂ) ≠ 0 := fun w =>
      Complex.ofReal_ne_zero.mpr (by positivity)
    cases hr : eIdx.symm r with
    | inl w1 =>
      have hsum_inr : ∑ w : {w : InfinitePlace K // InfinitePlace.IsComplex w},
          ∑ b0 : Bool, D r (eIdx (Sum.inr (w, b0))) * J (eIdx (Sum.inr (w, b0))) (eIdx (Sum.inr (w, b0))) *
            Ddual (eIdx (Sum.inr (w, b0))) s = 0 := by
        refine Finset.sum_eq_zero fun w _ => Finset.sum_eq_zero fun b0 _ => ?_
        simp [D, heckeComplexBlock, hr]
      rw [hsum_inr, add_zero]
      rw [Finset.sum_eq_single w1]
      · simp only [D, Ddual, heckeComplexBlock, heckeComplexBlockDual, Matrix.of_apply, hr,
          Equiv.symm_apply_apply, ite_true, hJ_val]
        cases hs : eIdx.symm s with
        | inl w2 =>
          by_cases hw : w1 = w2
          · subst hw
            simp only [ite_true, mul_one]
            have hsq := place_sq_eq_re_im w1.1 γ
            have him := real_embedding_im_eq_zero w1.2 γ
            have hsq' : (w1.1 γ) ^ 2 = (w1.1.embedding γ).re ^ 2 := by rw [hsq, him]; ring
            have hne := hden_ne w1.1
            rw [hsq'] at hne ⊢
            push_cast at hne ⊢
            have hI2 : I ^ 2 = -1 := I_sq
            rw [← mul_div_assoc, div_eq_one_iff_eq hne]
            ring_nf; rw [hI2]; ring
          · simp [hw]
        | inr p2 => simp
      · intro w _ hne; simp [D, heckeComplexBlock, hr, Ne.symm hne]
      · intro h; exact absurd (Finset.mem_univ w1) h
    | inr p1 =>
      rcases p1 with ⟨w1, b1⟩
      have hsum_inl : ∑ w : {w : InfinitePlace K // InfinitePlace.IsReal w},
          D r (eIdx (Sum.inl w)) * J (eIdx (Sum.inl w)) (eIdx (Sum.inl w)) *
            Ddual (eIdx (Sum.inl w)) s = 0 := by
        refine Finset.sum_eq_zero fun w _ => ?_
        simp [D, heckeComplexBlock, hr]
      rw [hsum_inl, zero_add]
      rw [Finset.sum_eq_single w1]
      · cases hs : eIdx.symm s with
        | inl w2 =>
          simp only [Fintype.sum_bool, D, Ddual, heckeComplexBlock, heckeComplexBlockDual,
            Matrix.of_apply, hr, hs, Equiv.symm_apply_apply, hJ_val]
          cases b1 <;> simp
        | inr p2 =>
          rcases p2 with ⟨w2, b2⟩
          by_cases hw : w1 = w2
          · subst hw
            have hsq := place_sq_eq_re_im w1.1 γ
            have hne := hden_ne w1.1
            have hI2 : I ^ 2 = -1 := I_sq
            cases b1 <;> cases b2 <;>
              simp only [Fintype.sum_bool, D, Ddual, heckeComplexBlock, heckeComplexBlockDual,
                Matrix.of_apply, hr, hs, Equiv.symm_apply_apply, hJ_val, ite_true,
                Sum.inr.injEq, Prod.mk.injEq, true_and, Bool.false_eq_true, Bool.true_eq_false,
                ite_false]
            · rw [hsq] at hne ⊢; push_cast at hne ⊢; field_simp [hne]; ring_nf; rw [hI2]; ring
            · ring
            · ring
            · rw [hsq] at hne ⊢; push_cast at hne ⊢; field_simp [hne]; ring_nf; rw [hI2]; ring
          · simp only [Fintype.sum_bool, D, Ddual, heckeComplexBlock, heckeComplexBlockDual,
              Matrix.of_apply, hr, hs, Equiv.symm_apply_apply, hJ_val, hw, ite_false,
              Sum.inr.injEq, Prod.mk.injEq, false_and]
            cases b1 <;> cases b2 <;> simp [hw]
      · intro w _ hne
        refine Finset.sum_eq_zero fun b0 _ => ?_
        cases b1 <;> cases b0 <;> simp [D, heckeComplexBlock, hr, Ne.symm hne]
      · intro h; exact absurd (Finset.mem_univ w1) h
  exact ⟨hsym, hre, hinv⟩

/-- Evaluation of `∫ v : Fin n → ℝ, cexp (-π cquad (heckeComplexBlock eIdx γ t) v)`. -/
private lemma integral_heckeComplexBlock {K : Type*} [Field K] [NumberField K] {n : ℕ}
    (eIdx : PlaceIdx K ≃ Fin n) (γ : K) {t : ℝ} (ht : 0 < t) :
    (∫ v : Fin n → ℝ, cexp (-(Real.pi : ℂ) * cquad (heckeComplexBlock eIdx γ t) v)) =
      (∏ w : {w : InfinitePlace K // InfinitePlace.IsReal w},
        1 / ((t : ℂ) - 2 * I * ((w.1.embedding γ).re : ℂ)) ^ (1 / 2 : ℂ)) *
      ∏ w : {w : InfinitePlace K // InfinitePlace.IsComplex w},
        (((t ^ 2 + 4 * (w.1 γ) ^ 2) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) := by
  let e1 : (PlaceIdx K → ℝ) ≃ᵐ (Fin n → ℝ) :=
    MeasurableEquiv.piCongrLeft (fun _ => ℝ) eIdx
  have hmp1 : MeasurePreserving e1 volume volume :=
    MeasureTheory.volume_measurePreserving_piCongrLeft (fun _ => ℝ) eIdx
  rw [(hmp1.integral_comp' (g := fun v : Fin n → ℝ =>
      cexp (-(Real.pi : ℂ) * cquad (heckeComplexBlock eIdx γ t) v))).symm]
  -- Split `PlaceIdx K → ℝ` into `({IsReal} → ℝ) × ({IsComplex} → Bool → ℝ)`
  let e2 : (({w : InfinitePlace K // InfinitePlace.IsReal w} → ℝ) ×
      ({w : InfinitePlace K // InfinitePlace.IsComplex w} → (Bool → ℝ))) ≃ᵐ (PlaceIdx K → ℝ) :=
    { toFun := fun p idx => match idx with
        | Sum.inl w => p.1 w
        | Sum.inr (w, b) => p.2 w b
      invFun := fun f => (fun w => f (Sum.inl w), fun w b => f (Sum.inr (w, b)))
      left_inv := fun ⟨_, _⟩ => rfl
      right_inv := fun f => by ext idx; rcases idx with w | ⟨w, b⟩ <;> rfl
      measurable_toFun := by
        refine measurable_pi_lambda _ fun idx => ?_
        rcases idx with w | ⟨w, b⟩
        · exact (measurable_pi_apply w).comp measurable_fst
        · exact (measurable_pi_apply b).comp ((measurable_pi_apply w).comp measurable_snd)
      measurable_invFun :=
        (measurable_pi_lambda _ fun w => measurable_pi_apply (Sum.inl w)).prodMk
          (measurable_pi_lambda _ fun w => measurable_pi_lambda _ fun b =>
            measurable_pi_apply (Sum.inr (w, b))) }
  have hmp2 : MeasurePreserving e2 (volume.prod volume) volume := by
    refine ⟨e2.measurable, (Measure.pi_eq fun s hs => ?_).symm⟩
    rw [e2.map_apply]
    have hpre : e2 ⁻¹' (Set.univ.pi s) =
        (Set.univ.pi fun w => s (Sum.inl w)) ×ˢ
          (Set.univ.pi fun w => Set.univ.pi fun b => s (Sum.inr (w, b))) := by
      ext ⟨f1, f2⟩
      simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_const, Set.mem_prod,
        e2, MeasurableEquiv.coe_mk, Equiv.coe_fn_mk]
      constructor
      · intro h; exact ⟨fun w => h (Sum.inl w), fun w b => h (Sum.inr (w, b))⟩
      · rintro ⟨h1, h2⟩ idx; rcases idx with w | ⟨w, b⟩; exact h1 w; exact h2 w b
    rw [hpre, Measure.prod_prod, MeasureTheory.volume_pi_pi, MeasureTheory.volume_pi_pi]
    simp_rw [MeasureTheory.volume_pi_pi]
    rw [Fintype.prod_sum_type, Fintype.prod_prod_type]
  rw [(hmp2.integral_comp' (g := fun f : PlaceIdx K → ℝ =>
      cexp (-(Real.pi : ℂ) * cquad (heckeComplexBlock eIdx γ t) (e1 f)))).symm]
  have hfactor : ∀ p : ({w : InfinitePlace K // InfinitePlace.IsReal w} → ℝ) ×
      ({w : InfinitePlace K // InfinitePlace.IsComplex w} → (Bool → ℝ)),
      cexp (-(Real.pi : ℂ) * cquad (heckeComplexBlock eIdx γ t) (e1 (e2 p))) =
      (∏ w : {w : InfinitePlace K // InfinitePlace.IsReal w},
        cexp (-(Real.pi : ℂ) * ((t : ℂ) - 2 * I * ((w.1.embedding γ).re : ℂ)) * (p.1 w : ℂ) ^ 2)) *
      ∏ w : {w : InfinitePlace K // InfinitePlace.IsComplex w},
        cexp (-(Real.pi : ℂ) * ((((t : ℂ) - 2 * I * ((w.1.embedding γ).re : ℂ)) * (p.2 w false : ℂ) ^ 2) +
          4 * I * ((w.1.embedding γ).im : ℂ) * (p.2 w false : ℂ) * (p.2 w true : ℂ) +
          (((t : ℂ) + 2 * I * ((w.1.embedding γ).re : ℂ)) * (p.2 w true : ℂ) ^ 2))) := by
    intro ⟨f1, f2⟩
    rw [← Complex.exp_sum, ← Complex.exp_sum, ← Complex.exp_add]
    congr 1
    simp only [cquad, dotProduct, Matrix.mulVec]
    rw [← eIdx.sum_comp, Fintype.sum_sum_type, Fintype.sum_prod_type]
    have he12 : ∀ idx : PlaceIdx K, e1 (e2 (f1, f2)) (eIdx idx) = e2 (f1, f2) idx := fun idx => by
      simp [e1, MeasurableEquiv.piCongrLeft]
    have hmul_sum : -(Real.pi : ℂ) * ((∑ w : {w : InfinitePlace K // InfinitePlace.IsReal w},
          (e1 (e2 (f1, f2)) (eIdx (Sum.inl w)) : ℂ) *
            ∑ j : Fin n, heckeComplexBlock eIdx γ t (eIdx (Sum.inl w)) j * (e1 (e2 (f1, f2)) j : ℂ)) +
        ∑ w : {w : InfinitePlace K // InfinitePlace.IsComplex w},
          ∑ b0 : Bool, (e1 (e2 (f1, f2)) (eIdx (Sum.inr (w, b0))) : ℂ) *
            ∑ j : Fin n, heckeComplexBlock eIdx γ t (eIdx (Sum.inr (w, b0))) j * (e1 (e2 (f1, f2)) j : ℂ)) =
        (∑ w : {w : InfinitePlace K // InfinitePlace.IsReal w},
          -(Real.pi : ℂ) * ((t : ℂ) - 2 * I * ((w.1.embedding γ).re : ℂ)) * (f1 w : ℂ) ^ 2) +
        ∑ w : {w : InfinitePlace K // InfinitePlace.IsComplex w},
          -(Real.pi : ℂ) * ((((t : ℂ) - 2 * I * ((w.1.embedding γ).re : ℂ)) * (f2 w false : ℂ) ^ 2) +
            4 * I * ((w.1.embedding γ).im : ℂ) * (f2 w false : ℂ) * (f2 w true : ℂ) +
            (((t : ℂ) + 2 * I * ((w.1.embedding γ).re : ℂ)) * (f2 w true : ℂ) ^ 2)) := by
      rw [mul_add, Finset.mul_sum, Finset.mul_sum]
      congr 1
      · refine Finset.sum_congr rfl fun w _ => ?_
        rw [Finset.sum_eq_single (eIdx (Sum.inl w))]
        · rw [he12]; simp [heckeComplexBlock, e2]; ring
        · intro j _ hj
          have hne : eIdx.symm j ≠ Sum.inl w := fun h => hj (by rw [← h, Equiv.apply_symm_apply])
          cases hj' : eIdx.symm j with
          | inl w2 =>
            have hwne : w ≠ w2 := fun h => hne (by rw [hj', h])
            simp [heckeComplexBlock, hj', hwne]
          | inr _ => simp [heckeComplexBlock, hj']
        · intro h; exact absurd (Finset.mem_univ _) h
      · refine Finset.sum_congr rfl fun w _ => ?_
        have hinner_j : ∀ b0 : Bool,
            (e1 (e2 (f1, f2)) (eIdx (Sum.inr (w, b0))) : ℂ) *
              ∑ j : Fin n, heckeComplexBlock eIdx γ t (eIdx (Sum.inr (w, b0))) j * (e1 (e2 (f1, f2)) j : ℂ) =
            (f2 w b0 : ℂ) *
              ∑ b1 : Bool, heckeComplexBlock eIdx γ t (eIdx (Sum.inr (w, b0))) (eIdx (Sum.inr (w, b1))) *
                (f2 w b1 : ℂ) := by
          intro b0
          rw [he12]
          congr 1
          rw [← eIdx.sum_comp, Fintype.sum_sum_type, Fintype.sum_prod_type]
          have hzero1 : ∑ w' : {w : InfinitePlace K // InfinitePlace.IsReal w},
              heckeComplexBlock eIdx γ t (eIdx (Sum.inr (w, b0))) (eIdx (Sum.inl w')) *
                (e1 (e2 (f1, f2)) (eIdx (Sum.inl w')) : ℂ) = 0 :=
            Finset.sum_eq_zero fun w' _ => by cases b0 <;> simp [heckeComplexBlock]
          rw [hzero1, zero_add, Finset.sum_eq_single w]
          · refine Finset.sum_congr rfl fun b1 _ => by rw [he12]; rfl
          · intro w' _ hne
            refine Finset.sum_eq_zero fun b1 _ => ?_
            cases b0 <;> cases b1 <;> simp [heckeComplexBlock, Ne.symm hne]
          · intro h; exact absurd (Finset.mem_univ w) h
        simp_rw [hinner_j, Fintype.sum_bool]
        simp only [heckeComplexBlock, Matrix.of_apply, Equiv.symm_apply_apply, ite_true]
        ring
    exact hmul_sum
  simp_rw [hfactor]
  rw [MeasureTheory.integral_prod_mul
    (f := fun f1 : {w : InfinitePlace K // InfinitePlace.IsReal w} → ℝ =>
      ∏ w, cexp (-(Real.pi : ℂ) * ((t : ℂ) - 2 * I * ((w.1.embedding γ).re : ℂ)) * (f1 w : ℂ) ^ 2))
    (g := fun f2 : {w : InfinitePlace K // InfinitePlace.IsComplex w} → (Bool → ℝ) =>
      ∏ w, cexp (-(Real.pi : ℂ) * ((((t : ℂ) - 2 * I * ((w.1.embedding γ).re : ℂ)) * (f2 w false : ℂ) ^ 2) +
        4 * I * ((w.1.embedding γ).im : ℂ) * (f2 w false : ℂ) * (f2 w true : ℂ) +
        (((t : ℂ) + 2 * I * ((w.1.embedding γ).re : ℂ)) * (f2 w true : ℂ) ^ 2))))]
  congr 1
  · rw [MeasureTheory.integral_fintype_prod_volume_eq_prod
      (f := fun (w : {w : InfinitePlace K // InfinitePlace.IsReal w}) (x : ℝ) =>
        cexp (-(Real.pi : ℂ) * ((t : ℂ) - 2 * I * ((w.1.embedding γ).re : ℂ)) * (x : ℂ) ^ 2))]
    refine Finset.prod_congr rfl fun w _ => ?_
    have hre : 0 < ((t : ℂ) - 2 * I * ((w.1.embedding γ).re : ℂ)).re := by simp [ht]
    have hb : (-(Real.pi : ℂ) * ((t : ℂ) - 2 * I * ((w.1.embedding γ).re : ℂ))).re < 0 := by
      simp only [neg_mul, Complex.neg_re, Complex.re_ofReal_mul, neg_lt_zero]
      exact mul_pos Real.pi_pos hre
    have h1 := integral_cexp_quadratic hb 0 0
    simp only [zero_mul, add_zero, zero_pow two_ne_zero, zero_div, sub_zero, Complex.exp_zero,
      mul_one] at h1
    rw [h1]
    have hneg : -(-(Real.pi : ℂ) * ((t : ℂ) - 2 * I * ((w.1.embedding γ).re : ℂ))) =
        (Real.pi : ℂ) * ((t : ℂ) - 2 * I * ((w.1.embedding γ).re : ℂ)) := by ring
    rw [hneg, ← div_div, div_self (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero),
      one_div, Complex.inv_cpow, ← one_div]
    rw [Ne, Complex.arg_eq_pi_iff, not_and_or, not_lt]
    exact Or.inl hre.le
  · rw [MeasureTheory.integral_fintype_prod_volume_eq_prod
      (f := fun (w : {w : InfinitePlace K // InfinitePlace.IsComplex w}) (v : Bool → ℝ) =>
        cexp (-(Real.pi : ℂ) * ((((t : ℂ) - 2 * I * ((w.1.embedding γ).re : ℂ)) * (v false : ℂ) ^ 2) +
          4 * I * ((w.1.embedding γ).im : ℂ) * (v false : ℂ) * (v true : ℂ) +
          (((t : ℂ) + 2 * I * ((w.1.embedding γ).re : ℂ)) * (v true : ℂ) ^ 2))))]
    refine Finset.prod_congr rfl fun w _ => ?_
    rw [complex_place_gauss_2d ht (w.1.embedding γ).re (w.1.embedding γ).im,
      ← place_sq_eq_re_im w.1 γ]

/-- Complex Gaussian integral on `Fin n → ℝ` for `Z = Eᵀ * D(γ, t) * E`. -/
private lemma integral_hecke_complex_gram {K : Type*} [Field K] [NumberField K] {n : ℕ}
    (eIdx : PlaceIdx K ≃ Fin n) (eO : Module.Free.ChooseBasisIndex ℤ (𝓞 K) ≃ Fin n)
    (γ : K) {t : ℝ} (ht : 0 < t) :
    let b : Module.Basis (Fin n) ℚ K := (NumberField.integralBasis K).reindex eO
    let E : Matrix (Fin n) (Fin n) ℝ := embRealMatrix eIdx b
    let Ec : Matrix (Fin n) (Fin n) ℂ := E.map (algebraMap ℝ ℂ)
    let Z : Matrix (Fin n) (Fin n) ℂ := Ecᵀ * heckeComplexBlock eIdx γ t * Ec
    (∫ x : Fin n → ℝ, cexp (-(Real.pi : ℂ) * cquad Z x)) =
      ((Real.sqrt ((discr K).natAbs : ℝ))⁻¹ : ℝ) *
        (∏ w : {w : InfinitePlace K // InfinitePlace.IsReal w},
          1 / ((t : ℂ) - 2 * I * ((w.1.embedding γ).re : ℂ)) ^ (1 / 2 : ℂ)) *
        ∏ w : {w : InfinitePlace K // InfinitePlace.IsComplex w},
          (((t ^ 2 + 4 * (w.1 γ) ^ 2) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) := by
  intro b E Ec Z
  have hE_det_sq : E.det ^ 2 = ((discr K).natAbs : ℝ) :=
    embRealMatrix_integralBasis_det_sq K eIdx eO
  have hdiscr_pos : (0 : ℝ) < ((discr K).natAbs : ℝ) := by
    exact_mod_cast Int.natAbs_pos.mpr (NumberField.discr_ne_zero K)
  have hE_det_abs : |E.det| = Real.sqrt ((discr K).natAbs : ℝ) := by
    rw [← Real.sqrt_sq_eq_abs, hE_det_sq]
  have hE_det_ne : E.det ≠ 0 := by
    intro h0; rw [h0, zero_pow two_ne_zero] at hE_det_sq; linarith
  have hquad_eq : ∀ x : Fin n → ℝ,
      cquad Z x = cquad (heckeComplexBlock eIdx γ t) (E.mulVec x) := by
    intro x
    let xc : Fin n → ℂ := fun i => (x i : ℂ)
    have hEx : (fun i => (E.mulVec x i : ℂ)) = Ec.mulVec xc := by
      ext i
      simp only [Ec, xc, Matrix.mulVec, dotProduct, Matrix.map_apply, Complex.ofReal_sum,
        Complex.ofReal_mul]
      rfl
    change xc ⬝ᵥ Z.mulVec xc = (fun i => (E.mulVec x i : ℂ)) ⬝ᵥ
      (heckeComplexBlock eIdx γ t).mulVec (fun i => (E.mulVec x i : ℂ))
    rw [hEx]
    have hZ : Z.mulVec xc = Ecᵀ.mulVec ((heckeComplexBlock eIdx γ t).mulVec (Ec.mulVec xc)) := by
      simp only [Z, Matrix.mul_assoc, Matrix.mulVec_mulVec]
    rw [hZ, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
  simp_rw [hquad_eq]
  let f : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) := Matrix.toLin' E
  have hf_det : LinearMap.det f ≠ 0 := by
    rw [LinearMap.det_toLin']; exact hE_det_ne
  let eLin : (Fin n → ℝ) ≃ᵐ (Fin n → ℝ) :=
    (f.equivOfDetNeZero hf_det).toContinuousLinearEquiv.toHomeomorph.toMeasurableEquiv
  have hmap : Measure.map eLin volume = ENNReal.ofReal |(LinearMap.det f)⁻¹| • volume := by
    have hcoe : (eLin : (Fin n → ℝ) → (Fin n → ℝ)) = f := rfl
    rw [hcoe]
    exact MeasureTheory.Measure.map_linearMap_addHaar_eq_smul_addHaar (volume : Measure (Fin n → ℝ)) hf_det
  have hchg : (∫ x : Fin n → ℝ, cexp (-(Real.pi : ℂ) * cquad (heckeComplexBlock eIdx γ t) (E.mulVec x))) =
      ∫ v : Fin n → ℝ, cexp (-(Real.pi : ℂ) * cquad (heckeComplexBlock eIdx γ t) v) ∂(Measure.map eLin volume) := by
    rw [MeasureTheory.integral_map_equiv eLin]
    rfl
  rw [hchg, hmap, MeasureTheory.integral_smul_measure, ENNReal.toReal_ofReal (abs_nonneg _),
    LinearMap.det_toLin', abs_inv, hE_det_abs, Complex.real_smul, integral_heckeComplexBlock eIdx γ ht,
    mul_assoc]

/-- Quadratic form of `Z = Eᵀ * D(γ, t) * E` on lattice points `x ∈ 𝓞 K`. -/
private lemma cquad_hecke_complex_lat {K : Type*} [Field K] [NumberField K] {n : ℕ}
    (eIdx : PlaceIdx K ≃ Fin n) (b : Module.Basis (Fin n) ℚ K) (γ : K) (t : ℝ) (u : Fin n → ℤ) :
    let x : K := ∑ i, (u i : ℚ) • b i
    let Ec : Matrix (Fin n) (Fin n) ℂ := (embRealMatrix eIdx b).map (algebraMap ℝ ℂ)
    let Z : Matrix (Fin n) (Fin n) ℂ := Ecᵀ * heckeComplexBlock eIdx γ t * Ec
    (-(Real.pi : ℂ)) * cquad Z (fun i => (u i : ℝ)) =
      -((Real.pi : ℂ) * (t : ℂ) * (((∑ w : InfinitePlace K, (InfinitePlace.mult w : ℝ) * (w x) ^ 2) : ℝ) : ℂ)) +
        2 * (Real.pi : ℂ) * I * (((Algebra.trace ℚ K (γ * x ^ 2) : ℚ) : ℝ) : ℂ) := by
  intro x Ec Z
  let v : Fin n → ℝ := (embRealMatrix eIdx b).mulVec (fun i => (u i : ℝ))
  have hquad_v : cquad Z (fun i => (u i : ℝ)) = cquad (heckeComplexBlock eIdx γ t) v := by
    let uc : Fin n → ℂ := fun i => (u i : ℂ)
    have hEv : (fun i => (v i : ℂ)) = Ec.mulVec uc := by
      ext i
      simp only [v, Ec, uc, Matrix.mulVec, dotProduct, Matrix.map_apply, Complex.ofReal_sum,
        Complex.ofReal_mul]
      rfl
    have hcast : (fun i => ((u i : ℝ) : ℂ)) = uc := by ext i; simp [uc]
    change (fun i => ((u i : ℝ) : ℂ)) ⬝ᵥ Z.mulVec (fun i => ((u i : ℝ) : ℂ)) =
      (fun i => (v i : ℂ)) ⬝ᵥ (heckeComplexBlock eIdx γ t).mulVec (fun i => (v i : ℂ))
    rw [hcast, hEv]
    have hZ : Z.mulVec uc = Ecᵀ.mulVec ((heckeComplexBlock eIdx γ t).mulVec (Ec.mulVec uc)) := by
      simp only [Z, Matrix.mul_assoc, Matrix.mulVec_mulVec]
    rw [hZ, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
  rw [hquad_v]
  have hv := embRealMatrix_mulVec_apply eIdx b u
  have hsum_v : cquad (heckeComplexBlock eIdx γ t) v =
      (t : ℂ) * (((∑ w : InfinitePlace K, (InfinitePlace.mult w : ℝ) * (w x) ^ 2) : ℝ) : ℂ) -
        2 * I * (((Algebra.trace ℚ K (γ * x ^ 2) : ℚ) : ℝ) : ℂ) := by
    simp only [cquad, dotProduct, Matrix.mulVec, Finset.mul_sum]
    rw [← eIdx.sum_comp, Fintype.sum_sum_type, Fintype.sum_prod_type]
    have hsplit : ∑ w : InfinitePlace K, (InfinitePlace.mult w : ℝ) * (w x) ^ 2 =
        (∑ w : {w : InfinitePlace K // InfinitePlace.IsReal w}, (w.1.embedding x).re ^ 2) +
        ∑ w : {w : InfinitePlace K // InfinitePlace.IsComplex w},
          2 * ((w.1.embedding x).re ^ 2 + (w.1.embedding x).im ^ 2) := by
      have h1 := Fintype.sum_subtype_add_sum_subtype
        (p := fun w : InfinitePlace K => InfinitePlace.IsReal w)
        (f := fun w : InfinitePlace K => (InfinitePlace.mult w : ℝ) * (w x) ^ 2)
      rw [← h1]
      congr 1
      · refine Finset.sum_congr rfl fun w _ => ?_
        rw [InfinitePlace.mult_isReal w, place_sq_eq_re_im w.1 x, real_embedding_im_eq_zero w.2 x]
        simp
      · refine Fintype.sum_equiv
          (Equiv.subtypeEquivRight fun w => InfinitePlace.not_isReal_iff_isComplex) _ _ fun w => ?_
        let wc : {w : InfinitePlace K // InfinitePlace.IsComplex w} :=
          ⟨w.1, InfinitePlace.not_isReal_iff_isComplex.mp w.2⟩
        change (InfinitePlace.mult wc.1 : ℝ) * (wc.1 x) ^ 2 =
          2 * ((wc.1.embedding x).re ^ 2 + (wc.1.embedding x).im ^ 2)
        rw [InfinitePlace.mult_isComplex wc, place_sq_eq_re_im wc.1 x]
        norm_num
    rw [hsplit, trace_rat_eq_sum_places K (γ * x ^ 2)]
    push_cast
    rw [mul_add, mul_add, add_sub_add_comm]
    congr 1
    · rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun w _ => ?_
      rw [Finset.sum_eq_single (eIdx (Sum.inl w))]
      · have hvr : v (eIdx (Sum.inl w)) = (w.1.embedding x).re := by
          simpa only [Equiv.symm_apply_apply] using hv (eIdx (Sum.inl w))
        rw [hvr]
        simp only [heckeComplexBlock, Matrix.of_apply, Equiv.symm_apply_apply, ite_true,
          map_mul, Complex.mul_re, sq, real_embedding_im_eq_zero w.2]
        push_cast
        ring
      · intro j _ hj
        have hne : eIdx.symm j ≠ Sum.inl w := fun h => hj (by rw [← h, Equiv.apply_symm_apply])
        cases hj' : eIdx.symm j with
        | inl w2 =>
          have hwne : w ≠ w2 := fun h => hne (by rw [hj', h])
          simp [heckeComplexBlock, hj', hwne]
        | inr _ => simp [heckeComplexBlock, hj']
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun w _ => ?_
      have hinner : ∀ b0 : Bool,
          ∑ j : Fin n, (v (eIdx (Sum.inr (w, b0))) : ℂ) *
            (heckeComplexBlock eIdx γ t (eIdx (Sum.inr (w, b0))) j * (v j : ℂ)) =
          ∑ b1 : Bool, (v (eIdx (Sum.inr (w, b0))) : ℂ) *
            (heckeComplexBlock eIdx γ t (eIdx (Sum.inr (w, b0))) (eIdx (Sum.inr (w, b1))) *
              (v (eIdx (Sum.inr (w, b1))) : ℂ)) := by
        intro b0
        rw [← eIdx.sum_comp, Fintype.sum_sum_type, Fintype.sum_prod_type]
        have hzero : ∑ w' : {w : InfinitePlace K // InfinitePlace.IsReal w},
            (v (eIdx (Sum.inr (w, b0))) : ℂ) *
              (heckeComplexBlock eIdx γ t (eIdx (Sum.inr (w, b0))) (eIdx (Sum.inl w')) *
                (v (eIdx (Sum.inl w')) : ℂ)) = 0 :=
          Finset.sum_eq_zero fun w' _ => by cases b0 <;> simp [heckeComplexBlock]
        rw [hzero, zero_add, Finset.sum_eq_single w]
        · intro w' _ hne
          refine Finset.sum_eq_zero fun b1 _ => ?_
          cases b0 <;> cases b1 <;> simp [heckeComplexBlock, Ne.symm hne]
        · intro h; exact absurd (Finset.mem_univ w) h
      simp_rw [hinner, Fintype.sum_bool]
      have hv0 : v (eIdx (Sum.inr (w, false))) = Real.sqrt 2 * (w.1.embedding x).re := by
        simpa only [Equiv.symm_apply_apply] using hv (eIdx (Sum.inr (w, false)))
      have hv1 : v (eIdx (Sum.inr (w, true))) = Real.sqrt 2 * (w.1.embedding x).im := by
        simpa only [Equiv.symm_apply_apply] using hv (eIdx (Sum.inr (w, true)))
      rw [hv0, hv1]
      simp only [heckeComplexBlock, Matrix.of_apply, Equiv.symm_apply_apply, ite_true,
        map_mul, sq, Complex.mul_re, Complex.mul_im]
      push_cast
      have hsq2 : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by
        rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
      have hmul2 : ((Real.sqrt 2 : ℝ) : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ) = 2 := by
        rw [← sq, hsq2]
      calc ((Real.sqrt 2 : ℝ) : ℂ) * ((w.1.embedding x).im : ℂ) *
              (((t : ℂ) + 2 * I * ((w.1.embedding γ).re : ℂ)) * (((Real.sqrt 2 : ℝ) : ℂ) * ((w.1.embedding x).im : ℂ))) +
            ((Real.sqrt 2 : ℝ) : ℂ) * ((w.1.embedding x).im : ℂ) *
              (2 * I * ((w.1.embedding γ).im : ℂ) * (((Real.sqrt 2 : ℝ) : ℂ) * ((w.1.embedding x).re : ℂ))) +
            (((Real.sqrt 2 : ℝ) : ℂ) * ((w.1.embedding x).re : ℂ) *
              (2 * I * ((w.1.embedding γ).im : ℂ) * (((Real.sqrt 2 : ℝ) : ℂ) * ((w.1.embedding x).im : ℂ))) +
            ((Real.sqrt 2 : ℝ) : ℂ) * ((w.1.embedding x).re : ℂ) *
              (((t : ℂ) - 2 * I * ((w.1.embedding γ).re : ℂ)) * (((Real.sqrt 2 : ℝ) : ℂ) * ((w.1.embedding x).re : ℂ))))
          = (((Real.sqrt 2 : ℝ) : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ)) *
              ((t : ℂ) * (((w.1.embedding x).re : ℂ) ^ 2 + ((w.1.embedding x).im : ℂ) ^ 2) -
                2 * I * (((w.1.embedding γ).re : ℂ) * (((w.1.embedding x).re : ℂ) ^ 2 - ((w.1.embedding x).im : ℂ) ^ 2) -
                  2 * ((w.1.embedding γ).im : ℂ) * ((w.1.embedding x).re : ℂ) * ((w.1.embedding x).im : ℂ))) := by ring
        _ = _ := by rw [hmul2]; ring
  rw [hsum_v]; ring

/-- Dual quadratic form of `Z⁻¹ = Edᵀ * Ddual(γ, t) * Ed` on dual lattice points `y ∈ (𝓞 K)^*`. -/
private lemma cquad_hecke_complex_dual {K : Type*} [Field K] [NumberField K] {n : ℕ}
    (eIdx : PlaceIdx K ≃ Fin n) (b : Module.Basis (Fin n) ℚ K) {γ : K} (hγ : γ ≠ 0)
    (t : ℝ) (v : Fin n → ℤ) :
    let y : K := ∑ i, (v i : ℚ) • b.traceDual i
    let Edc : Matrix (Fin n) (Fin n) ℂ := (embRealMatrix eIdx b.traceDual).map (algebraMap ℝ ℂ)
    let Zdual : Matrix (Fin n) (Fin n) ℂ := Edcᵀ * heckeComplexBlockDual eIdx γ t * Edc
    (-(Real.pi : ℂ)) * cquad Zdual (fun i => (v i : ℝ)) =
      -(Real.pi : ℂ) * ∑ w : InfinitePlace K,
        (((InfinitePlace.mult w : ℝ) * t / (t ^ 2 + 4 * (w γ) ^ 2) * (w y) ^ 2 : ℝ) : ℂ) -
        2 * (Real.pi : ℂ) * I * ∑ w : InfinitePlace K,
          (((InfinitePlace.mult w : ℝ) * (w γ) ^ 2 / (t ^ 2 + 4 * (w γ) ^ 2) *
            (w.embedding (γ⁻¹ * y ^ 2)).re : ℝ) : ℂ) := by
  intro y Edc Zdual
  let u : Fin n → ℝ := (embRealMatrix eIdx b.traceDual).mulVec (fun i => (v i : ℝ))
  have hquad_u : cquad Zdual (fun i => (v i : ℝ)) = cquad (heckeComplexBlockDual eIdx γ t) u := by
    let vc : Fin n → ℂ := fun i => (v i : ℂ)
    have hEu : (fun i => (u i : ℂ)) = Edc.mulVec vc := by
      ext i
      simp only [u, Edc, vc, Matrix.mulVec, dotProduct, Matrix.map_apply, Complex.ofReal_sum,
        Complex.ofReal_mul]
      rfl
    have hcast : (fun i => ((v i : ℝ) : ℂ)) = vc := by ext i; simp [vc]
    change (fun i => ((v i : ℝ) : ℂ)) ⬝ᵥ Zdual.mulVec (fun i => ((v i : ℝ) : ℂ)) =
      (fun i => (u i : ℂ)) ⬝ᵥ (heckeComplexBlockDual eIdx γ t).mulVec (fun i => (u i : ℂ))
    rw [hcast, hEu]
    have hZ : Zdual.mulVec vc = Edcᵀ.mulVec ((heckeComplexBlockDual eIdx γ t).mulVec (Edc.mulVec vc)) := by
      simp only [Zdual, Matrix.mul_assoc, Matrix.mulVec_mulVec]
    rw [hZ, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
  rw [hquad_u]
  have hu := embRealMatrix_mulVec_apply eIdx b.traceDual v
  suffices hsum : cquad (heckeComplexBlockDual eIdx γ t) u =
      (∑ w : InfinitePlace K,
        (((InfinitePlace.mult w : ℝ) * t / (t ^ 2 + 4 * (w γ) ^ 2) * (w y) ^ 2 : ℝ) : ℂ)) +
      2 * I * ∑ w : InfinitePlace K,
        (((InfinitePlace.mult w : ℝ) * (w γ) ^ 2 / (t ^ 2 + 4 * (w γ) ^ 2) *
          (w.embedding (γ⁻¹ * y ^ 2)).re : ℝ) : ℂ) by
    rw [hsum]; ring
  have hsplit_fn : ∀ F : InfinitePlace K → ℂ,
      ∑ w : InfinitePlace K, F w =
        (∑ w : {w : InfinitePlace K // InfinitePlace.IsReal w}, F w.1) +
        ∑ w : {w : InfinitePlace K // InfinitePlace.IsComplex w}, F w.1 := fun F => by
    have h1 := Fintype.sum_subtype_add_sum_subtype
      (p := fun w : InfinitePlace K => InfinitePlace.IsReal w) (f := F)
    rw [← h1]
    congr 1
    exact Fintype.sum_equiv
      (Equiv.subtypeEquivRight fun w => InfinitePlace.not_isReal_iff_isComplex) _ _ (fun _ => rfl)
  rw [hsplit_fn, hsplit_fn, mul_add, add_add_add_comm]
  simp only [cquad, dotProduct, Matrix.mulVec, Finset.mul_sum]
  rw [← eIdx.sum_comp, Fintype.sum_sum_type, Fintype.sum_prod_type]
  congr 1
  · rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [Finset.sum_eq_single (eIdx (Sum.inl w))]
    · have hur : u (eIdx (Sum.inl w)) = (w.1.embedding y).re := by
        simpa only [Equiv.symm_apply_apply] using hu (eIdx (Sum.inl w))
      rw [hur]
      have hγ_re_ne : (w.1.embedding γ).re ≠ 0 := by
        intro h0
        have hγ0 : w.1.embedding γ = 0 := Complex.ext h0 (real_embedding_im_eq_zero w.2 γ)
        exact hγ ((map_eq_zero_iff w.1.embedding w.1.embedding.injective).mp hγ0)
      have hγ_inv_re : (w.1.embedding γ⁻¹).re = (w.1.embedding γ).re⁻¹ := by
        have h2 : w.1.embedding γ = ((w.1.embedding γ).re : ℂ) :=
          Complex.ext rfl (real_embedding_im_eq_zero w.2 γ)
        have h1 : w.1.embedding γ⁻¹ = (((w.1.embedding γ).re⁻¹ : ℝ) : ℂ) := by
          rw [map_inv₀, Complex.ofReal_inv]
          exact congrArg Inv.inv h2
        rw [h1, Complex.ofReal_re]
      have hsq_γ : (w.1 γ) ^ 2 = (w.1.embedding γ).re ^ 2 := by
        rw [place_sq_eq_re_im w.1 γ, real_embedding_im_eq_zero w.2 γ]; ring
      have hsq_y : (w.1 y) ^ 2 = (w.1.embedding y).re ^ 2 := by
        rw [place_sq_eq_re_im w.1 y, real_embedding_im_eq_zero w.2 y]; ring
      have hre_prod : (w.1.embedding (γ⁻¹ * y ^ 2)).re =
          (w.1.embedding γ).re⁻¹ * (w.1.embedding y).re ^ 2 := by
        rw [map_mul, map_pow, Complex.mul_re, sq, Complex.mul_re, Complex.mul_im,
          real_embedding_im_eq_zero w.2 y, real_embedding_im_eq_zero w.2 γ⁻¹, hγ_inv_re]
        ring
      simp only [heckeComplexBlockDual, Matrix.of_apply, Equiv.symm_apply_apply, ite_true,
        InfinitePlace.mult_isReal w, Nat.cast_one, one_mul, hsq_y, hre_prod]
      rw [hsq_γ]
      have hmul_inv : ((w.1.embedding γ).re : ℂ) ^ 2 * ((w.1.embedding γ).re : ℂ)⁻¹ =
          ((w.1.embedding γ).re : ℂ) := by
        rw [sq, mul_assoc, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hγ_re_ne), mul_one]
      push_cast
      have hterm : ((w.1.embedding γ).re : ℂ) ^ 2 / ((t : ℂ) ^ 2 + 4 * ((w.1.embedding γ).re : ℂ) ^ 2) *
          (((w.1.embedding γ).re : ℂ)⁻¹ * ((w.1.embedding y).re : ℂ) ^ 2) =
          (((w.1.embedding γ).re : ℂ) ^ 2 * ((w.1.embedding γ).re : ℂ)⁻¹) *
            ((w.1.embedding y).re : ℂ) ^ 2 / ((t : ℂ) ^ 2 + 4 * ((w.1.embedding γ).re : ℂ) ^ 2) := by ring
      rw [hterm, hmul_inv]
      ring
    · intro j _ hj
      have hne : eIdx.symm j ≠ Sum.inl w := fun h => hj (by rw [← h, Equiv.apply_symm_apply])
      cases hj' : eIdx.symm j with
      | inl w2 =>
        have hwne : w ≠ w2 := fun h => hne (by rw [hj', h])
        simp [heckeComplexBlockDual, hj', hwne]
      | inr _ => simp [heckeComplexBlockDual, hj']
    · intro h; exact absurd (Finset.mem_univ _) h
  · rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun w _ => ?_
    have hinner : ∀ b0 : Bool,
        ∑ j : Fin n, (u (eIdx (Sum.inr (w, b0))) : ℂ) *
          (heckeComplexBlockDual eIdx γ t (eIdx (Sum.inr (w, b0))) j * (u j : ℂ)) =
        ∑ b1 : Bool, (u (eIdx (Sum.inr (w, b0))) : ℂ) *
          (heckeComplexBlockDual eIdx γ t (eIdx (Sum.inr (w, b0))) (eIdx (Sum.inr (w, b1))) *
            (u (eIdx (Sum.inr (w, b1))) : ℂ)) := by
      intro b0
      rw [← eIdx.sum_comp, Fintype.sum_sum_type, Fintype.sum_prod_type]
      have hzero : ∑ w' : {w : InfinitePlace K // InfinitePlace.IsReal w},
          (u (eIdx (Sum.inr (w, b0))) : ℂ) *
            (heckeComplexBlockDual eIdx γ t (eIdx (Sum.inr (w, b0))) (eIdx (Sum.inl w')) *
              (u (eIdx (Sum.inl w')) : ℂ)) = 0 :=
        Finset.sum_eq_zero fun w' _ => by cases b0 <;> simp [heckeComplexBlockDual]
      rw [hzero, zero_add, Finset.sum_eq_single w]
      · intro w' _ hne
        refine Finset.sum_eq_zero fun b1 _ => ?_
        cases b0 <;> cases b1 <;> simp [heckeComplexBlockDual, Ne.symm hne]
      · intro h; exact absurd (Finset.mem_univ w) h
    simp_rw [hinner, Fintype.sum_bool]
    have hu0 : u (eIdx (Sum.inr (w, false))) = Real.sqrt 2 * (w.1.embedding y).re := by
      simpa only [Equiv.symm_apply_apply] using hu (eIdx (Sum.inr (w, false)))
    have hu1 : u (eIdx (Sum.inr (w, true))) = Real.sqrt 2 * (w.1.embedding y).im := by
      simpa only [Equiv.symm_apply_apply] using hu (eIdx (Sum.inr (w, true)))
    rw [hu0, hu1]
    have hγ_ne : w.1.embedding γ ≠ 0 := by
      intro h0; exact hγ ((map_eq_zero_iff w.1.embedding w.1.embedding.injective).mp h0)
    have hnorm_pos : (0 : ℝ) < (w.1 γ) ^ 2 := sq_pos_of_ne_zero (by
      rw [← InfinitePlace.norm_embedding_eq]; exact norm_ne_zero_iff.mpr hγ_ne)
    have hnorm_eq : Complex.normSq (w.1.embedding γ) = (w.1 γ) ^ 2 := by
      rw [← InfinitePlace.norm_embedding_eq, Complex.sq_norm]
    have hre_prod : (w.1 γ) ^ 2 * (w.1.embedding (γ⁻¹ * y ^ 2)).re =
        (w.1.embedding γ).re * ((w.1.embedding y).re ^ 2 - (w.1.embedding y).im ^ 2) +
          2 * (w.1.embedding γ).im * (w.1.embedding y).re * (w.1.embedding y).im := by
      have hy2_re : (w.1.embedding y ^ 2).re = (w.1.embedding y).re ^ 2 - (w.1.embedding y).im ^ 2 := by
        rw [sq, Complex.mul_re]; ring
      have hy2_im : (w.1.embedding y ^ 2).im = 2 * (w.1.embedding y).re * (w.1.embedding y).im := by
        rw [sq, Complex.mul_im]; ring
      rw [map_mul, map_inv₀, map_pow, Complex.mul_re, Complex.inv_re, Complex.inv_im, hnorm_eq,
        hy2_re, hy2_im]
      have hw_ne : w.1 γ ≠ 0 := by
        intro h0; rw [h0, zero_pow two_ne_zero] at hnorm_pos; exact lt_irrefl _ hnorm_pos
      field_simp [hw_ne]
      ring
    simp only [heckeComplexBlockDual, Matrix.of_apply, Equiv.symm_apply_apply, ite_true,
      InfinitePlace.mult_isComplex w, Nat.cast_ofNat, place_sq_eq_re_im w.1 y]
    have hre_prod_c : ((w.1 γ) ^ 2 : ℂ) * ((w.1.embedding (γ⁻¹ * y ^ 2)).re : ℂ) =
        ((w.1.embedding γ).re : ℂ) * (((w.1.embedding y).re : ℂ) ^ 2 - ((w.1.embedding y).im : ℂ) ^ 2) +
          2 * ((w.1.embedding γ).im : ℂ) * ((w.1.embedding y).re : ℂ) * ((w.1.embedding y).im : ℂ) := by
      exact_mod_cast hre_prod
    have hsq2 : ((Real.sqrt 2 : ℝ) : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ) = 2 := by
      rw [← sq, ← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
    set D0 : ℂ := ((t ^ 2 + 4 * (w.1 γ) ^ 2 : ℝ) : ℂ)
    set gr : ℂ := ((w.1.embedding γ).re : ℂ)
    set gi : ℂ := ((w.1.embedding γ).im : ℂ)
    set yr : ℂ := ((w.1.embedding y).re : ℂ)
    set yi : ℂ := ((w.1.embedding y).im : ℂ)
    have hD0_eq : D0 = (t : ℂ) ^ 2 + 4 * (w.1 γ : ℂ) ^ 2 := by simp only [D0]; push_cast; ring
    have hrhs : (((2 * t / (t ^ 2 + 4 * (w.1 γ) ^ 2) * ((w.1.embedding y).re ^ 2 + (w.1.embedding y).im ^ 2) : ℝ) : ℂ)) +
        2 * I * (((2 * (w.1 γ) ^ 2 / (t ^ 2 + 4 * (w.1 γ) ^ 2) * (w.1.embedding (γ⁻¹ * y ^ 2)).re : ℝ) : ℂ)) =
        (2 * (t : ℂ) * (yr ^ 2 + yi ^ 2) +
          4 * I * (gr * (yr ^ 2 - yi ^ 2) + 2 * gi * yr * yi)) / D0 := by
      push_cast
      rw [← hD0_eq]
      have hsub : 2 * ((w.1 γ : ℂ) ^ 2) / D0 * ((w.1.embedding (γ⁻¹ * y ^ 2)).re : ℂ) =
          2 * (((w.1 γ) ^ 2 : ℂ) * ((w.1.embedding (γ⁻¹ * y ^ 2)).re : ℂ)) / D0 := by ring
      rw [hsub, hre_prod_c]
      change 2 * (t : ℂ) / D0 * (yr ^ 2 + yi ^ 2) +
        2 * I * (2 * (gr * (yr ^ 2 - yi ^ 2) + 2 * gi * yr * yi) / D0) = _
      ring
    rw [hrhs]
    simp only [Complex.ofReal_mul]
    calc ((Real.sqrt 2 : ℝ) : ℂ) * yi * (((t : ℂ) - 2 * I * gr) / D0 * (((Real.sqrt 2 : ℝ) : ℂ) * yi)) +
          ((Real.sqrt 2 : ℝ) : ℂ) * yi * (2 * I * gi / D0 * (((Real.sqrt 2 : ℝ) : ℂ) * yr)) +
          (((Real.sqrt 2 : ℝ) : ℂ) * yr * (2 * I * gi / D0 * (((Real.sqrt 2 : ℝ) : ℂ) * yi)) +
          ((Real.sqrt 2 : ℝ) : ℂ) * yr * (((t : ℂ) + 2 * I * gr) / D0 * (((Real.sqrt 2 : ℝ) : ℂ) * yr)))
        = (((Real.sqrt 2 : ℝ) : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ)) *
            ((t : ℂ) * (yr ^ 2 + yi ^ 2) + 2 * I * (gr * (yr ^ 2 - yi ^ 2) + 2 * gi * yr * yi)) / D0 := by
          ring
      _ = (2 * (t : ℂ) * (yr ^ 2 + yi ^ 2) +
            4 * I * (gr * (yr ^ 2 - yi ^ 2) + 2 * gi * yr * yi)) / D0 := by
          rw [hsq2]; ring

/-- Matrix inverse identity for the complex Gram matrix `Z = Ecᵀ * D(γ, t) * Ec`. -/
private lemma hecke_complex_gram_props {K : Type*} [Field K] [NumberField K] {n : ℕ}
    (eIdx : PlaceIdx K ≃ Fin n) (eO : Module.Free.ChooseBasisIndex ℤ (𝓞 K) ≃ Fin n)
    (γ : K) {t : ℝ} (ht : 0 < t) :
    let b : Module.Basis (Fin n) ℚ K := (NumberField.integralBasis K).reindex eO
    let Ec : Matrix (Fin n) (Fin n) ℂ := (embRealMatrix eIdx b).map (algebraMap ℝ ℂ)
    let Edc : Matrix (Fin n) (Fin n) ℂ := (embRealMatrix eIdx b.traceDual).map (algebraMap ℝ ℂ)
    let Z : Matrix (Fin n) (Fin n) ℂ := Ecᵀ * heckeComplexBlock eIdx γ t * Ec
    let Zdual : Matrix (Fin n) (Fin n) ℂ := Edcᵀ * heckeComplexBlockDual eIdx γ t * Edc
    Z.IsSymm ∧ (∀ x : Fin n → ℝ, x ≠ 0 → 0 < x ⬝ᵥ (Z.map Complex.re).mulVec x) ∧
      Z⁻¹ = Zdual := by
  intro b Ec Edc Z Zdual
  let E : Matrix (Fin n) (Fin n) ℝ := embRealMatrix eIdx b
  let Ed : Matrix (Fin n) (Fin n) ℝ := embRealMatrix eIdx b.traceDual
  let J : Matrix (Fin n) (Fin n) ℝ := signDiag eIdx
  let Jc : Matrix (Fin n) (Fin n) ℂ := J.map (algebraMap ℝ ℂ)
  obtain ⟨hDsym, hDre, hDinv⟩ := heckeComplexBlock_props eIdx γ ht
  have hEJEd : Eᵀ * J * Ed = 1 := by
    rw [embRealMatrix_mul_sign_mul]
    ext i j
    simp only [Matrix.of_apply, Matrix.one_apply]
    have htr : Algebra.trace ℚ K (b i * b.traceDual j) = if i = j then 1 else 0 := by
      have h1 := b.traceDual_repr_apply (b.traceDual j) i
      rw [Module.Basis.repr_self, Algebra.traceForm_apply, mul_comm] at h1
      have h2 : (Finsupp.single j (1 : ℚ)) i = if i = j then 1 else 0 := by
        simp [Finsupp.single_apply, eq_comm]
      exact h1.symm.trans h2
    rw [htr]; split_ifs <;> simp
  have hJJ : J * J = 1 := by
    ext r s
    simp only [J, signDiag, Matrix.diagonal_mul_diagonal, Matrix.one_apply, Matrix.diagonal_apply]
    split_ifs with h
    · cases eIdx.symm r with
      | inl _ => norm_num
      | inr p => rcases p with ⟨_, b0⟩; cases b0 <;> norm_num
    · rfl
  have hJ_sym : Jᵀ = J := Matrix.diagonal_transpose _
  have hE_det_ne : E.det ≠ 0 := by
    intro h0
    have h1 := congrArg Matrix.det hEJEd
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, h0, zero_mul, zero_mul,
      Matrix.det_one] at h1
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
  have hEc_Edc : Ec * Edcᵀ = Jc := by
    ext i j
    have h := congrFun (congrFun hEd_E i) j
    simpa [Ec, Edc, Jc, Matrix.mul_apply, Matrix.transpose_apply, ← Complex.ofReal_mul,
      ← Complex.ofReal_sum] using congrArg Complex.ofReal h
  have hEc_J_Edc : Ecᵀ * Jc * Edc = 1 := by
    ext i j
    have h := congrFun (congrFun hEJEd i) j
    have h1 : (Ecᵀ * Jc * Edc) i j = ((Eᵀ * J * Ed) i j : ℂ) := by
      simp only [Ec, Edc, Jc, E, Ed, Matrix.mul_apply, Matrix.transpose_apply, Matrix.map_apply,
        Complex.coe_algebraMap, Complex.ofReal_sum, Complex.ofReal_mul]
    rw [h1, h]; by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
  have hZsym : Z.IsSymm := by
    rw [Matrix.IsSymm]
    simp only [Z, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
    change Ecᵀ * ((heckeComplexBlock eIdx γ t)ᵀ * Ec) = Ecᵀ * (heckeComplexBlock eIdx γ t * Ec)
    rw [hDsym]
  have hZre : Z.map Complex.re = t • (Eᵀ * E) := by
    ext i j
    simp only [Z, Ec, Matrix.map_apply, Matrix.mul_apply, Matrix.transpose_apply,
      Matrix.smul_apply, smul_eq_mul, Complex.re_sum]
    have hterm : ∀ k : Fin n,
        ((∑ l : Fin n, ((E l i : ℂ) * heckeComplexBlock eIdx γ t l k)) * (E k j : ℂ)).re =
        t * (E k i * E k j) := by
      intro k
      rw [Finset.sum_mul, Complex.re_sum]
      rw [Finset.sum_eq_single k]
      · have hkk : (heckeComplexBlock eIdx γ t k k).re = t := by
          have := congrFun (congrFun hDre k) k
          simpa using this
        have h1 : (((E k i : ℂ) * heckeComplexBlock eIdx γ t k k) * (E k j : ℂ)).re =
            E k i * (heckeComplexBlock eIdx γ t k k).re * E k j := by
          simp [Complex.mul_re]
        rw [h1, hkk]; ring
      · intro l _ hlk
        have hlk_re : (heckeComplexBlock eIdx γ t l k).re = 0 := by
          have := congrFun (congrFun hDre l) k
          simpa [hlk] using this
        have h1 : (((E l i : ℂ) * heckeComplexBlock eIdx γ t l k) * (E k j : ℂ)).re =
            E l i * (heckeComplexBlock eIdx γ t l k).re * E k j := by
          simp [Complex.mul_re]
        rw [h1, hlk_re]; ring
      · intro h; exact absurd (Finset.mem_univ k) h
    have hsum : ∑ k : Fin n,
        ((∑ l : Fin n, ((E l i : ℂ) * heckeComplexBlock eIdx γ t l k)) * (E k j : ℂ)).re =
        ∑ k : Fin n, t * (E k i * E k j) := Finset.sum_congr rfl fun k _ => hterm k
    change (∑ k : Fin n,
        ((∑ l : Fin n, ((E l i : ℂ) * heckeComplexBlock eIdx γ t l k)) * (E k j : ℂ)).re) =
      t * ∑ k : Fin n, E k i * E k j
    rw [hsum, ← Finset.mul_sum]
  have hZpos : ∀ x : Fin n → ℝ, x ≠ 0 → 0 < x ⬝ᵥ (Z.map Complex.re).mulVec x := by
    intro x hx
    rw [hZre, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
    have hEx_ne : E.mulVec x ≠ 0 := by
      intro h0
      have h1 := congrArg E⁻¹.mulVec h0
      rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul E (isUnit_iff_ne_zero.mpr hE_det_ne),
        Matrix.one_mulVec, Matrix.mulVec_zero] at h1
      exact hx h1
    have hq : x ⬝ᵥ (Eᵀ * E).mulVec x = ∑ r : Fin n, (E.mulVec x r) ^ 2 := by
      rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
      simp only [dotProduct, sq]
    rw [hq]
    obtain ⟨r0, hr0⟩ := Function.ne_iff.mp hEx_ne
    exact mul_pos ht (Finset.sum_pos' (fun r _ => sq_nonneg _)
      ⟨r0, Finset.mem_univ _, sq_pos_of_ne_zero hr0⟩)
  have hZ_Zdual : Z * Zdual = 1 := by
    calc Z * Zdual
        = Ecᵀ * heckeComplexBlock eIdx γ t * (Ec * Edcᵀ) * heckeComplexBlockDual eIdx γ t * Edc := by
          simp only [Z, Zdual, Matrix.mul_assoc]
      _ = Ecᵀ * (heckeComplexBlock eIdx γ t * Jc * heckeComplexBlockDual eIdx γ t) * Edc := by
          rw [hEc_Edc]; simp only [Matrix.mul_assoc]
      _ = Ecᵀ * (heckeComplexBlock eIdx γ t * Jc * heckeComplexBlockDual eIdx γ t * (Jc * Jc)) * Edc := by
          have hJcJc : Jc * Jc = 1 := by
            ext i j
            have h := congrFun (congrFun hJJ i) j
            have h1 : (Jc * Jc) i j = ((J * J) i j : ℂ) := by
              simp only [Jc, Matrix.mul_apply, Matrix.map_apply, Complex.coe_algebraMap,
                Complex.ofReal_sum, Complex.ofReal_mul]
            rw [h1, h]; by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
          rw [hJcJc, Matrix.mul_one]
      _ = Ecᵀ * ((heckeComplexBlock eIdx γ t * Jc * heckeComplexBlockDual eIdx γ t * Jc) * Jc) * Edc := by
          simp only [Matrix.mul_assoc]
      _ = Ecᵀ * Jc * Edc := by rw [hDinv, Matrix.one_mul]
      _ = 1 := hEc_J_Edc
  exact ⟨hZsym, hZpos, Matrix.inv_eq_right_inv hZ_Zdual⟩

/-- Hecke-Siegel complex theta functional equation for any `γ ∈ K×` and `t > 0`. -/
private theorem hecke_complex_theta_eq (K : Type*) [Field K] [NumberField K] {n : ℕ}
    (eIdx : PlaceIdx K ≃ Fin n) (eO : Module.Free.ChooseBasisIndex ℤ (𝓞 K) ≃ Fin n)
    {γ : K} (hγ : γ ≠ 0) {t : ℝ} (ht : 0 < t) :
    let b : Module.Basis (Fin n) ℚ K := (NumberField.integralBasis K).reindex eO
    (∑' u : Fin n → ℤ,
      let x : K := ∑ i, (u i : ℚ) • b i
      cexp (-((Real.pi : ℂ) * (t : ℂ) * (((∑ w : InfinitePlace K, (InfinitePlace.mult w : ℝ) * (w x) ^ 2) : ℝ) : ℂ)) +
        2 * (Real.pi : ℂ) * I * (((Algebra.trace ℚ K (γ * x ^ 2) : ℚ) : ℝ) : ℂ))) =
    ((Real.sqrt ((discr K).natAbs : ℝ))⁻¹ : ℝ) *
      (∏ w : {w : InfinitePlace K // InfinitePlace.IsReal w},
        1 / ((t : ℂ) - 2 * I * ((w.1.embedding γ).re : ℂ)) ^ (1 / 2 : ℂ)) *
      (∏ w : {w : InfinitePlace K // InfinitePlace.IsComplex w},
        (((t ^ 2 + 4 * (w.1 γ) ^ 2) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ)) *
      ∑' v : Fin n → ℤ,
        let y : K := ∑ i, (v i : ℚ) • b.traceDual i
        cexp (-(Real.pi : ℂ) * ∑ w : InfinitePlace K,
            (((InfinitePlace.mult w : ℝ) * t / (t ^ 2 + 4 * (w γ) ^ 2) * (w y) ^ 2 : ℝ) : ℂ) -
          2 * (Real.pi : ℂ) * I * ∑ w : InfinitePlace K,
            (((InfinitePlace.mult w : ℝ) * (w γ) ^ 2 / (t ^ 2 + 4 * (w γ) ^ 2) *
              (w.embedding (γ⁻¹ * y ^ 2)).re : ℝ) : ℂ)) := by
  intro b
  let Ec : Matrix (Fin n) (Fin n) ℂ := (embRealMatrix eIdx b).map (algebraMap ℝ ℂ)
  let Edc : Matrix (Fin n) (Fin n) ℂ := (embRealMatrix eIdx b.traceDual).map (algebraMap ℝ ℂ)
  let Z : Matrix (Fin n) (Fin n) ℂ := Ecᵀ * heckeComplexBlock eIdx γ t * Ec
  let Zdual : Matrix (Fin n) (Fin n) ℂ := Edcᵀ * heckeComplexBlockDual eIdx γ t * Edc
  obtain ⟨hZsym, hZpos, hZinv⟩ := hecke_complex_gram_props eIdx eO γ ht
  have hpois := complex_gaussian_poisson_nd n Z hZsym hZpos 0
  simp only [Pi.zero_apply, dotProduct_zero, mul_zero, sub_zero, add_zero] at hpois
  have hlhs : (∑' u : Fin n → ℤ, cexp (-(Real.pi : ℂ) * cquad Z (fun i => (u i : ℝ)))) =
      ∑' u : Fin n → ℤ,
        let x : K := ∑ i, (u i : ℚ) • b i
        cexp (-((Real.pi : ℂ) * (t : ℂ) * (((∑ w : InfinitePlace K, (InfinitePlace.mult w : ℝ) * (w x) ^ 2) : ℝ) : ℂ)) +
          2 * (Real.pi : ℂ) * I * (((Algebra.trace ℚ K (γ * x ^ 2) : ℚ) : ℝ) : ℂ)) :=
    tsum_congr fun u => congrArg cexp (cquad_hecke_complex_lat eIdx b γ t u)
  have hrhs : (∑' v : Fin n → ℤ, cexp (-(Real.pi : ℂ) * ((fun i => (v i : ℂ)) ⬝ᵥ Z⁻¹.mulVec (fun i => (v i : ℂ))))) =
      ∑' v : Fin n → ℤ,
        let y : K := ∑ i, (v i : ℚ) • b.traceDual i
        cexp (-(Real.pi : ℂ) * ∑ w : InfinitePlace K,
            (((InfinitePlace.mult w : ℝ) * t / (t ^ 2 + 4 * (w γ) ^ 2) * (w y) ^ 2 : ℝ) : ℂ) -
          2 * (Real.pi : ℂ) * I * ∑ w : InfinitePlace K,
            (((InfinitePlace.mult w : ℝ) * (w γ) ^ 2 / (t ^ 2 + 4 * (w γ) ^ 2) *
              (w.embedding (γ⁻¹ * y ^ 2)).re : ℝ) : ℂ)) := by
    refine tsum_congr fun v => congrArg cexp ?_
    rw [hZinv]
    have hq := cquad_hecke_complex_dual eIdx b hγ t v
    simpa only [cquad, Complex.ofReal_intCast] using hq
  rw [← hlhs, hpois, integral_hecke_complex_gram eIdx eO γ ht, hrhs]

/-- Real Gaussian integral for `M = t • G` (`G` real symmetric positive definite). -/
private lemma real_gauss_integral_smul {n : ℕ} (E : Matrix (Fin n) (Fin n) ℝ)
    (hE_det : E.det ≠ 0) {t : ℝ} (ht : 0 < t) :
    let G : Matrix (Fin n) (Fin n) ℂ := ((t : ℝ) • (Eᵀ * E)).map (algebraMap ℝ ℂ)
    (∫ x : Fin n → ℝ, cexp (-(Real.pi : ℂ) * cquad G x)) =
      (((t ^ (-(n : ℝ) / 2) * |E.det|⁻¹ : ℝ) : ℂ)) := by
  intro G
  have hquad : ∀ x : Fin n → ℝ,
      -(Real.pi : ℂ) * cquad G x = -(Real.pi : ℂ) * (t : ℂ) * ∑ i : Fin n, ((E.mulVec x i : ℝ) : ℂ) ^ 2 := by
    intro x
    let xc : Fin n → ℂ := fun i => (x i : ℂ)
    have h1 : cquad G x = ((x ⬝ᵥ (t • (Eᵀ * E)).mulVec x : ℝ) : ℂ) := by
      simp only [cquad, G, dotProduct, Matrix.mulVec, Matrix.map_apply, Complex.ofReal_sum,
        Complex.ofReal_mul]
      rfl
    have h2 : x ⬝ᵥ (t • (Eᵀ * E)).mulVec x = t * ∑ i : Fin n, (E.mulVec x i) ^ 2 := by
      rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, ← Matrix.mulVec_mulVec,
        Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
      simp only [dotProduct, sq]
    rw [h1, h2]; push_cast; ring
  simp_rw [hquad]
  let f : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) := Matrix.toLin' E
  have hf_det : LinearMap.det f ≠ 0 := by rw [LinearMap.det_toLin']; exact hE_det
  let eLin : (Fin n → ℝ) ≃ᵐ (Fin n → ℝ) :=
    (f.equivOfDetNeZero hf_det).toContinuousLinearEquiv.toHomeomorph.toMeasurableEquiv
  have hmap : Measure.map eLin volume = ENNReal.ofReal |(LinearMap.det f)⁻¹| • volume := by
    have hcoe : (eLin : (Fin n → ℝ) → (Fin n → ℝ)) = f := rfl
    rw [hcoe]
    exact MeasureTheory.Measure.map_linearMap_addHaar_eq_smul_addHaar (volume : Measure (Fin n → ℝ)) hf_det
  have hchg : (∫ x : Fin n → ℝ, cexp (-(Real.pi : ℂ) * (t : ℂ) * ∑ i : Fin n, ((E.mulVec x i : ℝ) : ℂ) ^ 2)) =
      ∫ v : Fin n → ℝ, cexp (-(Real.pi : ℂ) * (t : ℂ) * ∑ i : Fin n, (v i : ℂ) ^ 2) ∂(Measure.map eLin volume) := by
    rw [MeasureTheory.integral_map_equiv eLin]; rfl
  rw [hchg, hmap, MeasureTheory.integral_smul_measure, ENNReal.toReal_ofReal (abs_nonneg _),
    LinearMap.det_toLin', abs_inv, Complex.real_smul]
  have hprod : ∀ v : Fin n → ℝ,
      cexp (-(Real.pi : ℂ) * (t : ℂ) * ∑ i : Fin n, (v i : ℂ) ^ 2) =
      ∏ i : Fin n, cexp (-(Real.pi : ℂ) * (t : ℂ) * (v i : ℂ) ^ 2) := fun v => by
    rw [Finset.mul_sum, Complex.exp_sum]
  simp_rw [hprod]
  rw [MeasureTheory.integral_fintype_prod_volume_eq_prod
    (f := fun (_ : Fin n) (y : ℝ) => cexp (-(Real.pi : ℂ) * (t : ℂ) * (y : ℂ) ^ 2))]
  have h1d : (∫ y : ℝ, cexp (-(Real.pi : ℂ) * (t : ℂ) * (y : ℂ) ^ 2)) =
      ((t ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) := by
    have hb : (-(Real.pi : ℂ) * (t : ℂ)).re < 0 := by
      simp only [neg_mul, Complex.neg_re, Complex.re_ofReal_mul, Complex.ofReal_re, neg_lt_zero]
      exact mul_pos Real.pi_pos ht
    have hq := integral_cexp_quadratic hb 0 0
    simp only [zero_mul, add_zero, zero_pow two_ne_zero, zero_div, sub_zero, Complex.exp_zero,
      mul_one] at hq
    rw [hq]
    have hneg : -(-(Real.pi : ℂ) * (t : ℂ)) = (Real.pi : ℂ) * (t : ℂ) := by ring
    rw [hneg, ← div_div, div_self (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero), one_div,
      Complex.inv_cpow, show (1 / 2 : ℂ) = (((1 / 2 : ℝ) : ℂ)) by push_cast; ring,
      ← Complex.ofReal_cpow ht.le, ← Complex.ofReal_inv, ← Real.rpow_neg ht.le]
    rw [Ne, Complex.arg_eq_pi_iff, not_and_or, not_lt]; exact Or.inl ht.le
  simp_rw [h1d, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [← Complex.ofReal_pow, ← Complex.ofReal_mul, ← Real.rpow_natCast, ← Real.rpow_mul ht.le]
  congr 1
  rw [mul_comm]
  congr 2
  ring

/-- Dominated convergence for topological sums (self-contained Tannery theorem). -/
private lemma tendsto_tsum_of_dom {α β G : Type*} {F : Filter α}
    [NormedAddCommGroup G] [CompleteSpace G]
    {f : α → β → G} {g : β → G} {bound : β → ℝ} (h_sum : Summable bound)
    (hab : ∀ k : β, Tendsto (f · k) F (𝓝 (g k)))
    (h_bound : ∀ᶠ n in F, ∀ k, ‖f n k‖ ≤ bound k) :
    Tendsto (∑' k, f · k) F (𝓝 (∑' k, g k)) := by
  rcases isEmpty_or_nonempty β
  · simpa only [tsum_empty] using tendsto_const_nhds
  rcases F.eq_or_neBot with rfl | _
  · simp only [tendsto_bot]
  have h_g_le (k : β) : ‖g k‖ ≤ bound k :=
    le_of_tendsto (tendsto_norm.comp (hab k)) <| h_bound.mono (fun n h => h k)
  have h_sumg : Summable (‖g ·‖) :=
    h_sum.of_norm_bounded (fun k => (norm_norm (g k)).symm ▸ h_g_le k)
  have h_suma : ∀ᶠ n in F, Summable (‖f n ·‖) := by
    filter_upwards [h_bound] with n h
    exact h_sum.of_norm_bounded (by simpa only [norm_norm] using h)
  rw [Metric.tendsto_nhds]
  intro ε hε
  let S := ∑' k, bound k
  have hS : HasSum bound S := h_sum.hasSum
  obtain ⟨T, hT⟩ : ∃ (T : Finset β), dist (∑ b ∈ T, bound b) S < ε / 3 := by
    rw [HasSum, Metric.tendsto_nhds] at hS
    exact Eventually.exists <| hS _ (by positivity)
  have hsplitR : ∀ {φ : β → ℝ}, Summable φ →
      Summable (fun k => if k ∈ T then (0 : ℝ) else φ k) ∧
      ∑' k, φ k = (∑ k ∈ T, φ k) + ∑' k, if k ∈ T then (0 : ℝ) else φ k := by
    intro φ hφ
    let φT : β → ℝ := fun k => if k ∈ T then φ k else 0
    have hφT : Summable φT := summable_of_ne_finset_zero (s := T) fun k hk => if_neg hk
    have hφT_eq : ∑' k, φT k = ∑ k ∈ T, φ k := by
      rw [tsum_eq_sum (s := T) (fun k hk => if_neg hk)]
      exact Finset.sum_congr rfl fun k hk => if_pos hk
    have hsub_eq : (fun k => if k ∈ T then (0 : ℝ) else φ k) = fun k => φ k - φT k := by
      ext k; by_cases hk : k ∈ T <;> simp [φT, hk]
    have hφTc : Summable (fun k => if k ∈ T then (0 : ℝ) else φ k) := by
      rw [hsub_eq]; exact hφ.sub hφT
    refine ⟨hφTc, ?_⟩
    have hadd : (fun k => φT k + if k ∈ T then (0 : ℝ) else φ k) = φ := by
      ext k; by_cases hk : k ∈ T <;> simp [φT, hk]
    rw [← hφT_eq, ← hφT.tsum_add hφTc, hadd]
  have hsplitG : ∀ {φ : β → G}, Summable φ →
      Summable (fun k => if k ∈ T then (0 : G) else φ k) ∧
      ∑' k, φ k = (∑ k ∈ T, φ k) + ∑' k, if k ∈ T then (0 : G) else φ k := by
    intro φ hφ
    let φT : β → G := fun k => if k ∈ T then φ k else 0
    have hφT : Summable φT := summable_of_ne_finset_zero (s := T) fun k hk => if_neg hk
    have hφT_eq : ∑' k, φT k = ∑ k ∈ T, φ k := by
      rw [tsum_eq_sum (s := T) (fun k hk => if_neg hk)]
      exact Finset.sum_congr rfl fun k hk => if_pos hk
    have hsub_eq : (fun k => if k ∈ T then (0 : G) else φ k) = fun k => φ k - φT k := by
      ext k; by_cases hk : k ∈ T <;> simp [φT, hk]
    have hφTc : Summable (fun k => if k ∈ T then (0 : G) else φ k) := by
      rw [hsub_eq]; exact hφ.sub hφT
    refine ⟨hφTc, ?_⟩
    have hadd : (fun k => φT k + if k ∈ T then (0 : G) else φ k) = φ := by
      ext k; by_cases hk : k ∈ T <;> simp [φT, hk]
    rw [← hφT_eq, ← hφT.tsum_add hφTc, hadd]
  have h1 : ∑' k, (if k ∈ T then (0 : ℝ) else bound k) < ε / 3 := by
    obtain ⟨_, hsp⟩ := hsplitR h_sum
    have htail : ∑' k, (if k ∈ T then (0 : ℝ) else bound k) = S - ∑ b ∈ T, bound b := by
      linarith [hS.tsum_eq, hsp]
    have htail_nn : 0 ≤ ∑' k, (if k ∈ T then (0 : ℝ) else bound k) :=
      tsum_nonneg fun k => by split_ifs; exact le_rfl; exact (norm_nonneg (g k)).trans (h_g_le k)
    calc ∑' k, (if k ∈ T then (0 : ℝ) else bound k)
        ≤ |∑' k, (if k ∈ T then (0 : ℝ) else bound k)| := le_abs_self _
      _ = ‖S - ∑ b ∈ T, bound b‖ := by rw [htail, Real.norm_eq_abs]
      _ < ε / 3 := by rwa [dist_eq_norm, norm_sub_rev] at hT
  have h2 : Tendsto (∑ k ∈ T, f · k) F (𝓝 (T.sum g)) := tendsto_finsetSum _ (fun i _ => hab i)
  rw [Metric.tendsto_nhds] at h2
  filter_upwards [h2 (ε / 3) (by positivity), h_suma, h_bound] with n hn h_suma h_bound
  obtain ⟨_, hfn_sp⟩ := hsplitG h_suma.of_norm
  obtain ⟨_, hg_sp⟩ := hsplitG h_sumg.of_norm
  obtain ⟨hb_c, _⟩ := hsplitR h_sum
  have hfn_c_norm : Summable (fun k => ‖if k ∈ T then (0 : G) else f n k‖) :=
    hb_c.of_nonneg_of_le (fun _ => norm_nonneg _) fun k => by
      by_cases hk : k ∈ T <;> simp [hk, h_bound k]
  have hg_c_norm : Summable (fun k => ‖if k ∈ T then (0 : G) else g k‖) :=
    hb_c.of_nonneg_of_le (fun _ => norm_nonneg _) fun k => by
      by_cases hk : k ∈ T <;> simp [hk, h_g_le k]
  rw [dist_eq_norm, hfn_sp, hg_sp,
    show ((∑ k ∈ T, f n k) + ∑' k, if k ∈ T then (0 : G) else f n k) -
         ((∑ k ∈ T, g k) + ∑' k, if k ∈ T then (0 : G) else g k) =
         ((∑ k ∈ T, f n k) - ∑ k ∈ T, g k) +
         ((∑' k, if k ∈ T then (0 : G) else f n k) - ∑' k, if k ∈ T then (0 : G) else g k) by abel,
    (by ring : ε = ε / 3 + (ε / 3 + ε / 3))]
  refine (norm_add_le _ _).trans_lt (add_lt_add ?_ ?_)
  · simpa only [dist_eq_norm] using hn
  · refine (norm_sub_le _ _).trans_lt (add_lt_add ?_ ?_)
    · refine ((norm_tsum_le_tsum_norm hfn_c_norm).trans ?_).trans_lt h1
      exact hfn_c_norm.tsum_le_tsum (fun k => by by_cases hk : k ∈ T <;> simp [hk, h_bound k]) hb_c
    · refine ((norm_tsum_le_tsum_norm hg_c_norm).trans ?_).trans_lt h1
      exact hg_c_norm.tsum_le_tsum (fun k => by by_cases hk : k ∈ T <;> simp [hk, h_g_le k]) hb_c

/-- Shifted real Gaussian lattice sum limit as `t → 0⁺`:
`t^(n/2) * ∑'_{u : Fin n → ℤ} exp (-π t ‖E (u + θ)‖²) → |det E|⁻¹`. -/
private lemma tendsto_shifted_real_gauss_lattice {n : ℕ} (E : Matrix (Fin n) (Fin n) ℝ)
    (hE_det : E.det ≠ 0) (θ : Fin n → ℝ) :
    Tendsto (fun t : ℝ =>
      ((t ^ ((n : ℝ) / 2) : ℝ) : ℂ) *
        ∑' u : Fin n → ℤ,
          cexp (-(Real.pi : ℂ) * (t : ℂ) *
            (((fun i => (u i : ℝ) + θ i) ⬝ᵥ (Eᵀ * E).mulVec (fun i => (u i : ℝ) + θ i) : ℝ) : ℂ)))
      (𝓝[>] 0) (𝓝 ((|E.det|⁻¹ : ℝ) : ℂ)) := by
  let G : Matrix (Fin n) (Fin n) ℝ := Eᵀ * E
  have hG_sym : G.IsSymm := by simp [G, Matrix.IsSymm, Matrix.transpose_mul]
  have hG_pos : ∀ x : Fin n → ℝ, x ≠ 0 → 0 < x ⬝ᵥ G.mulVec x := by
    intro x hx
    have hEx_ne : E.mulVec x ≠ 0 := by
      intro h0
      have h1 := congrArg E⁻¹.mulVec h0
      rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul E (isUnit_iff_ne_zero.mpr hE_det),
        Matrix.one_mulVec, Matrix.mulVec_zero] at h1
      exact hx h1
    have hq : x ⬝ᵥ G.mulVec x = ∑ r : Fin n, (E.mulVec x r) ^ 2 := by
      dsimp only [G]
      rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
      simp only [dotProduct, sq]
    rw [hq]
    obtain ⟨r0, hr0⟩ := Function.ne_iff.mp hEx_ne
    exact Finset.sum_pos' (fun r _ => sq_nonneg _) ⟨r0, Finset.mem_univ _, sq_pos_of_ne_zero hr0⟩
  let F : Matrix (Fin n) (Fin n) ℝ := (E⁻¹)ᵀ
  have hunit : IsUnit E.det := isUnit_iff_ne_zero.mpr hE_det
  have hGinv_eq : G⁻¹ = Fᵀ * F := by
    refine Matrix.inv_eq_right_inv ?_
    calc G * (Fᵀ * F)
        = Eᵀ * (E * E⁻¹) * (E⁻¹)ᵀ := by simp only [G, F, Matrix.transpose_transpose, Matrix.mul_assoc]
      _ = Eᵀ * (E⁻¹)ᵀ := by rw [Matrix.mul_nonsing_inv E hunit, Matrix.mul_one]
      _ = (E⁻¹ * E)ᵀ := by rw [Matrix.transpose_mul]
      _ = 1 := by rw [Matrix.nonsing_inv_mul E hunit, Matrix.transpose_one]
  have hF_det_ne : F.det ≠ 0 := by
    simp only [F, Matrix.det_transpose, Matrix.det_nonsing_inv, Ring.inverse_eq_inv']
    exact inv_ne_zero hE_det
  have hF_det_abs : |F.det| = |E.det|⁻¹ := by
    simp only [F, Matrix.det_transpose, Matrix.det_nonsing_inv, Ring.inverse_eq_inv', abs_inv]
  have hGinv_pos : ∀ x : Fin n → ℝ, x ≠ 0 → 0 < x ⬝ᵥ (Fᵀ * F).mulVec x := by
    intro x hx
    have hFx_ne : F.mulVec x ≠ 0 := by
      intro h0
      have h1 := congrArg F⁻¹.mulVec h0
      rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul F (isUnit_iff_ne_zero.mpr hF_det_ne),
        Matrix.one_mulVec, Matrix.mulVec_zero] at h1
      exact hx h1
    have hq : x ⬝ᵥ (Fᵀ * F).mulVec x = ∑ r : Fin n, (F.mulVec x r) ^ 2 := by
      rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
      simp only [dotProduct, sq]
    rw [hq]
    obtain ⟨r0, hr0⟩ := Function.ne_iff.mp hFx_ne
    exact Finset.sum_pos' (fun r _ => sq_nonneg _) ⟨r0, Finset.mem_univ _, sq_pos_of_ne_zero hr0⟩
  -- For `t > 0`, apply `complex_gaussian_poisson_nd` to `Z(t) = t⁻¹ • (Fᵀ * F)` and `η = θ`!
  have hpois_eq : ∀ t : ℝ, 0 < t →
      ((t ^ ((n : ℝ) / 2) : ℝ) : ℂ) *
        (∑' u : Fin n → ℤ,
          cexp (-(Real.pi : ℂ) * (t : ℂ) *
            (((fun i => (u i : ℝ) + θ i) ⬝ᵥ G.mulVec (fun i => (u i : ℝ) + θ i) : ℝ) : ℂ))) =
      ((|E.det|⁻¹ : ℝ) : ℂ) *
        ∑' u : Fin n → ℤ,
          cexp (-(Real.pi : ℂ) * ((t⁻¹ : ℝ) : ℂ) *
              (((fun i => (u i : ℝ)) ⬝ᵥ (Fᵀ * F).mulVec (fun i => (u i : ℝ)) : ℝ) : ℂ) -
            2 * (Real.pi : ℂ) * I * ((fun i => ((u i : ℝ) : ℂ)) ⬝ᵥ (fun i => (θ i : ℂ)))) := by
    intro t ht
    let Z : Matrix (Fin n) (Fin n) ℂ := ((t⁻¹ : ℝ) • (Fᵀ * F)).map (algebraMap ℝ ℂ)
    have hZs : Z.IsSymm := by
      ext i j; simp only [Z, Matrix.transpose_apply, Matrix.map_apply, Matrix.smul_apply,
        smul_eq_mul, Matrix.mul_apply]; congr 1; congr 1
      refine Finset.sum_congr rfl fun k _ => mul_comm _ _
    have hZre : Z.map Complex.re = t⁻¹ • (Fᵀ * F) := by
      ext i j; simp [Z]
    have hZp : ∀ x : Fin n → ℝ, x ≠ 0 → 0 < x ⬝ᵥ (Z.map Complex.re).mulVec x := by
      intro x hx
      rw [hZre, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
      exact mul_pos (inv_pos.mpr ht) (hGinv_pos x hx)
    have hZinv : Z⁻¹ = (t • G).map (algebraMap ℝ ℂ) := by
      refine Matrix.inv_eq_right_inv ?_
      have hreal : (t⁻¹ • (Fᵀ * F)) * (t • G) = 1 := by
        rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ ht.ne', one_smul,
          ← hGinv_eq]
        exact Matrix.nonsing_inv_mul G (isUnit_iff_ne_zero.mpr (by
          simp only [G, Matrix.det_mul, Matrix.det_transpose]; exact mul_ne_zero hE_det hE_det))
      ext i j
      have h := congrFun (congrFun hreal i) j
      have h1 : (Z * (t • G).map (algebraMap ℝ ℂ)) i j =
          (((t⁻¹ • (Fᵀ * F)) * (t • G)) i j : ℂ) := by
        simp only [Z, Matrix.mul_apply, Matrix.map_apply, Complex.coe_algebraMap,
          Complex.ofReal_sum, Complex.ofReal_mul]
      rw [h1, h]; by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
    have hp := complex_gaussian_poisson_nd n Z hZs hZp (fun i => (θ i : ℂ))
    have hint := real_gauss_integral_smul F hF_det_ne (inv_pos.mpr ht)
    rw [hint, hF_det_abs, inv_inv, Real.inv_rpow ht.le, ← Real.rpow_neg ht.le] at hp
    have hpow_eq : -( -(n : ℝ) / 2) = (n : ℝ) / 2 := by ring
    rw [hpow_eq] at hp
    have hquad_lhs : ∀ u : Fin n → ℤ,
        -(Real.pi : ℂ) * cquad Z (fun i => (u i : ℝ)) =
          -(Real.pi : ℂ) * ((t⁻¹ : ℝ) : ℂ) *
            (((fun i => (u i : ℝ)) ⬝ᵥ (Fᵀ * F).mulVec (fun i => (u i : ℝ)) : ℝ) : ℂ) := by
      intro u
      have hc : cquad Z (fun i => (u i : ℝ)) =
          ((t⁻¹ : ℝ) : ℂ) * (((fun i => (u i : ℝ)) ⬝ᵥ (Fᵀ * F).mulVec (fun i => (u i : ℝ)) : ℝ) : ℂ) := by
        simp only [cquad, Z, dotProduct, Matrix.mulVec, Matrix.map_apply, Matrix.smul_apply,
          smul_eq_mul, Complex.coe_algebraMap, Complex.ofReal_sum, Complex.ofReal_mul,
          Complex.ofReal_intCast, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
      rw [hc]; ring
    have hquad_rhs : ∀ m : Fin n → ℤ,
        -(Real.pi : ℂ) * ((fun i => (m i : ℂ) + (θ i : ℂ)) ⬝ᵥ Z⁻¹.mulVec (fun i => (m i : ℂ) + (θ i : ℂ))) =
          -(Real.pi : ℂ) * (t : ℂ) *
            (((fun i => (m i : ℝ) + θ i) ⬝ᵥ G.mulVec (fun i => (m i : ℝ) + θ i) : ℝ) : ℂ) := by
      intro m
      rw [hZinv]
      have hc : (fun i => (m i : ℂ) + (θ i : ℂ)) ⬝ᵥ ((t • G).map (algebraMap ℝ ℂ)).mulVec
          (fun i => (m i : ℂ) + (θ i : ℂ)) =
          (t : ℂ) * (((fun i => (m i : ℝ) + θ i) ⬝ᵥ G.mulVec (fun i => (m i : ℝ) + θ i) : ℝ) : ℂ) := by
        simp only [dotProduct, Matrix.mulVec, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul,
          Complex.coe_algebraMap, Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_add,
          Complex.ofReal_intCast, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
      rw [hc]; ring
    simp_rw [hquad_lhs, hquad_rhs] at hp
    have hmul := congrArg (((|E.det|⁻¹ : ℝ) : ℂ) * ·) hp.symm
    rw [Complex.ofReal_mul, ← mul_assoc, ← mul_assoc, mul_comm ((|E.det|⁻¹ : ℝ) : ℂ) ((t ^ ((n : ℝ) / 2) : ℝ) : ℂ),
      mul_assoc ((t ^ ((n : ℝ) / 2) : ℝ) : ℂ), ← Complex.ofReal_mul, inv_mul_cancel₀ (abs_ne_zero.mpr hE_det),
      Complex.ofReal_one, mul_one] at hmul
    exact hmul
  -- Take `t → 0⁺` via dominated convergence on the RHS series!
  have htsum_tendsto : Tendsto (fun t : ℝ =>
      ∑' u : Fin n → ℤ,
        cexp (-(Real.pi : ℂ) * ((t⁻¹ : ℝ) : ℂ) *
            (((fun i => (u i : ℝ)) ⬝ᵥ (Fᵀ * F).mulVec (fun i => (u i : ℝ)) : ℝ) : ℂ) -
          2 * (Real.pi : ℂ) * I * ((fun i => ((u i : ℝ) : ℂ)) ⬝ᵥ (fun i => (θ i : ℂ)))))
      (𝓝[>] 0) (𝓝 1) := by
    have h1 : (1 : ℂ) = ∑' u : Fin n → ℤ, if u = 0 then (1 : ℂ) else 0 := by
      rw [tsum_ite_eq]
    rw [h1]
    obtain ⟨c0, hc0, hlb⟩ := posDef_quad_lower_bound hGinv_pos
    let bound : (Fin n → ℤ) → ℝ := fun u =>
      ∏ i : Fin n, Real.exp (-(Real.pi * c0 * (u i : ℝ) ^ 2))
    have hbound_sum : Summable bound :=
      summable_fin_prod_int (fun _ k => Real.exp (-(Real.pi * c0 * (k : ℝ) ^ 2)))
        (fun _ _ => (Real.exp_pos _).le) (fun _ => summable_exp_neg_sq_int (mul_pos Real.pi_pos hc0))
    refine tendsto_tsum_of_dom hbound_sum (fun u => ?_) ?_
    · by_cases hu : u = 0
      · subst hu
        simp only [Pi.zero_apply, Int.cast_zero, Complex.ofReal_zero, ite_true]
        have hzero_fun : (fun i : Fin n => (0 : ℝ)) = 0 := rfl
        have hzero_c : (fun i : Fin n => (0 : ℂ)) = 0 := rfl
        simp only [hzero_fun, hzero_c, Matrix.mulVec_zero, dotProduct_zero, zero_dotProduct,
          Complex.ofReal_zero, mul_zero, sub_zero, Complex.exp_zero]
        exact tendsto_const_nhds
      · simp only [hu, ite_false]
        rw [tendsto_zero_iff_norm_tendsto_zero]
        have hq_pos : 0 < (fun i => (u i : ℝ)) ⬝ᵥ (Fᵀ * F).mulVec (fun i => (u i : ℝ)) := by
          refine hGinv_pos (fun i => (u i : ℝ)) ?_
          intro h0; apply hu; ext i; exact Int.cast_eq_zero.mp (congrFun h0 i)
        have hnorm : ∀ t : ℝ,
            ‖cexp (-(Real.pi : ℂ) * ((t⁻¹ : ℝ) : ℂ) *
                (((fun i => (u i : ℝ)) ⬝ᵥ (Fᵀ * F).mulVec (fun i => (u i : ℝ)) : ℝ) : ℂ) -
              2 * (Real.pi : ℂ) * I * ((fun i => ((u i : ℝ) : ℂ)) ⬝ᵥ (fun i => (θ i : ℂ))))‖ =
            Real.exp (-(Real.pi * ((fun i => (u i : ℝ)) ⬝ᵥ (Fᵀ * F).mulVec (fun i => (u i : ℝ)))) * t⁻¹) := by
          intro t
          rw [Complex.norm_exp]
          congr 1
          have h1' : (-(Real.pi : ℂ) * ((t⁻¹ : ℝ) : ℂ) *
              (((fun i => (u i : ℝ)) ⬝ᵥ (Fᵀ * F).mulVec (fun i => (u i : ℝ)) : ℝ) : ℂ)).re =
              -(Real.pi * t⁻¹ * ((fun i => (u i : ℝ)) ⬝ᵥ (Fᵀ * F).mulVec (fun i => (u i : ℝ)))) := by
            have : -(Real.pi : ℂ) * ((t⁻¹ : ℝ) : ℂ) *
                (((fun i => (u i : ℝ)) ⬝ᵥ (Fᵀ * F).mulVec (fun i => (u i : ℝ)) : ℝ) : ℂ) =
                ((-(Real.pi * t⁻¹ * ((fun i => (u i : ℝ)) ⬝ᵥ (Fᵀ * F).mulVec (fun i => (u i : ℝ)))) : ℝ) : ℂ) := by
              push_cast; ring
            rw [this, Complex.ofReal_re]
          have h2' : (2 * (Real.pi : ℂ) * I * ((fun i => ((u i : ℝ) : ℂ)) ⬝ᵥ (fun i => (θ i : ℂ)))).re = 0 := by
            have hdot : (fun i => ((u i : ℝ) : ℂ)) ⬝ᵥ (fun i => (θ i : ℂ)) =
                (((fun i => (u i : ℝ)) ⬝ᵥ θ : ℝ) : ℂ) := by
              simp [dotProduct]
            rw [hdot]
            have : 2 * (Real.pi : ℂ) * I * (((fun i => (u i : ℝ)) ⬝ᵥ θ : ℝ) : ℂ) =
                ((2 * Real.pi * ((fun i => (u i : ℝ)) ⬝ᵥ θ) : ℝ) : ℂ) * I := by push_cast; ring
            rw [this, Complex.mul_I_re, Complex.ofReal_im, neg_zero]
          rw [Complex.sub_re, h1', h2', sub_zero]; ring
        simp_rw [hnorm]
        have hcoeff : 0 < Real.pi * ((fun i => (u i : ℝ)) ⬝ᵥ (Fᵀ * F).mulVec (fun i => (u i : ℝ))) :=
          mul_pos Real.pi_pos hq_pos
        have hinv_top : Tendsto (fun t : ℝ => t⁻¹) (𝓝[>] 0) atTop := tendsto_inv_nhdsGT_zero
        have hneg_bot : Tendsto (fun t : ℝ => -(Real.pi * ((fun i => (u i : ℝ)) ⬝ᵥ (Fᵀ * F).mulVec (fun i => (u i : ℝ)))) * t⁻¹)
            (𝓝[>] 0) atBot := by
          refine (tendsto_neg_atTop_atBot.comp (hinv_top.const_mul_atTop hcoeff)).congr fun x => ?_
          simp only [Function.comp_apply, neg_mul]
        exact Real.tendsto_exp_atBot.comp hneg_bot
    · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht u
      rw [Complex.norm_exp]
      have hre : (-(Real.pi : ℂ) * ((t⁻¹ : ℝ) : ℂ) *
            (((fun i => (u i : ℝ)) ⬝ᵥ (Fᵀ * F).mulVec (fun i => (u i : ℝ)) : ℝ) : ℂ) -
          2 * (Real.pi : ℂ) * I * ((fun i => ((u i : ℝ) : ℂ)) ⬝ᵥ (fun i => (θ i : ℂ)))).re =
          -(Real.pi * t⁻¹ * ((fun i => (u i : ℝ)) ⬝ᵥ (Fᵀ * F).mulVec (fun i => (u i : ℝ)))) := by
        have hdot : (fun i => ((u i : ℝ) : ℂ)) ⬝ᵥ (fun i => (θ i : ℂ)) =
            (((fun i => (u i : ℝ)) ⬝ᵥ θ : ℝ) : ℂ) := by simp [dotProduct]
        rw [Complex.sub_re, hdot]
        have h1' : -(Real.pi : ℂ) * ((t⁻¹ : ℝ) : ℂ) *
            (((fun i => (u i : ℝ)) ⬝ᵥ (Fᵀ * F).mulVec (fun i => (u i : ℝ)) : ℝ) : ℂ) =
            ((-(Real.pi * t⁻¹ * ((fun i => (u i : ℝ)) ⬝ᵥ (Fᵀ * F).mulVec (fun i => (u i : ℝ)))) : ℝ) : ℂ) := by
          push_cast; ring
        have h2' : 2 * (Real.pi : ℂ) * I * (((fun i => (u i : ℝ)) ⬝ᵥ θ : ℝ) : ℂ) =
            ((2 * Real.pi * ((fun i => (u i : ℝ)) ⬝ᵥ θ) : ℝ) : ℂ) * I := by push_cast; ring
        rw [h1', h2', Complex.ofReal_re, Complex.mul_I_re, Complex.ofReal_im, neg_zero, sub_zero]
      rw [hre]
      simp only [bound, ← Real.exp_sum]
      apply Real.exp_le_exp.mpr
      have h1le : 1 ≤ t⁻¹ := (one_le_inv₀ ht.1).mpr ht.2.le
      have hq_nn : 0 ≤ (fun i => (u i : ℝ)) ⬝ᵥ (Fᵀ * F).mulVec (fun i => (u i : ℝ)) := by
        by_cases hu : u = 0
        · subst hu; simp
        · exact (hGinv_pos _ (fun h0 => hu (by ext i; exact Int.cast_eq_zero.mp (congrFun h0 i)))).le
      have hsum_eq : ∑ i : Fin n, -(Real.pi * c0 * (u i : ℝ) ^ 2) =
          -(Real.pi * (c0 * ∑ i : Fin n, (u i : ℝ) ^ 2)) := by
        rw [Finset.sum_neg_distrib, ← Finset.mul_sum]; ring
      rw [hsum_eq]
      have h2 := hlb (fun i => (u i : ℝ))
      have h3 : (fun i => (u i : ℝ)) ⬝ᵥ (Fᵀ * F).mulVec (fun i => (u i : ℝ)) ≤
          t⁻¹ * ((fun i => (u i : ℝ)) ⬝ᵥ (Fᵀ * F).mulVec (fun i => (u i : ℝ))) := by
        nlinarith [h1le, hq_nn]
      nlinarith [Real.pi_pos, h2, h3]
  have hlim : Tendsto (fun t : ℝ =>
      ((|E.det|⁻¹ : ℝ) : ℂ) *
        ∑' u : Fin n → ℤ,
          cexp (-(Real.pi : ℂ) * ((t⁻¹ : ℝ) : ℂ) *
              (((fun i => (u i : ℝ)) ⬝ᵥ (Fᵀ * F).mulVec (fun i => (u i : ℝ)) : ℝ) : ℂ) -
            2 * (Real.pi : ℂ) * I * ((fun i => ((u i : ℝ) : ℂ)) ⬝ᵥ (fun i => (θ i : ℂ)))))
      (𝓝[>] 0) (𝓝 ((|E.det|⁻¹ : ℝ) : ℂ)) := by
    simpa only [mul_one] using htsum_tendsto.const_mul ((|E.det|⁻¹ : ℝ) : ℂ)
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact (hpois_eq t ht).symm

/-- Weight-diagonal real matrix indexed by `Fin n` via `eIdx : PlaceIdx K ≃ Fin n`. -/
private noncomputable def placeWeightDiag {K : Type*} [Field K] [NumberField K] {n : ℕ}
    (eIdx : PlaceIdx K ≃ Fin n) (s : InfinitePlace K → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.diagonal fun r =>
    match eIdx.symm r with
    | Sum.inl w => s w.1
    | Sum.inr (w, _) => s w.1

private lemma placeWeightDiag_quad {K : Type*} [Field K] [NumberField K] {n : ℕ}
    (eIdx : PlaceIdx K ≃ Fin n) (b : Module.Basis (Fin n) ℚ K)
    (s : InfinitePlace K → ℝ) (u : Fin n → ℤ) :
    let x : K := ∑ i, (u i : ℚ) • b i
    let E : Matrix (Fin n) (Fin n) ℝ := embRealMatrix eIdx b
    (fun i => (u i : ℝ)) ⬝ᵥ (Eᵀ * placeWeightDiag eIdx s * E).mulVec (fun i => (u i : ℝ)) =
      ∑ w : InfinitePlace K, (InfinitePlace.mult w : ℝ) * s w * (w x) ^ 2 := by
  intro x E
  let v : Fin n → ℝ := E.mulVec (fun i => (u i : ℝ))
  have h1 : (fun i => (u i : ℝ)) ⬝ᵥ (Eᵀ * placeWeightDiag eIdx s * E).mulVec (fun i => (u i : ℝ)) =
      ∑ r : Fin n, (match eIdx.symm r with | Sum.inl w => s w.1 | Sum.inr (w, _) => s w.1) * v r ^ 2 := by
    have hM : (Eᵀ * placeWeightDiag eIdx s * E).mulVec (fun i => (u i : ℝ)) =
        Eᵀ.mulVec ((placeWeightDiag eIdx s).mulVec v) := by
      simp only [v, Matrix.mul_assoc, Matrix.mulVec_mulVec]
    rw [hM, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
    change v ⬝ᵥ (placeWeightDiag eIdx s).mulVec v = _
    simp only [dotProduct, placeWeightDiag, Matrix.mulVec_diagonal]
    refine Finset.sum_congr rfl fun r _ => by ring
  rw [h1, ← eIdx.sum_comp, Fintype.sum_sum_type, Fintype.sum_prod_type]
  have hsplit : ∑ w : InfinitePlace K, (InfinitePlace.mult w : ℝ) * s w * (w x) ^ 2 =
      (∑ w : {w : InfinitePlace K // InfinitePlace.IsReal w}, s w.1 * (w.1.embedding x).re ^ 2) +
      ∑ w : {w : InfinitePlace K // InfinitePlace.IsComplex w},
        2 * s w.1 * ((w.1.embedding x).re ^ 2 + (w.1.embedding x).im ^ 2) := by
    have hs := Fintype.sum_subtype_add_sum_subtype
      (p := fun w : InfinitePlace K => InfinitePlace.IsReal w)
      (f := fun w : InfinitePlace K => (InfinitePlace.mult w : ℝ) * s w * (w x) ^ 2)
    rw [← hs]
    congr 1
    · refine Finset.sum_congr rfl fun w _ => ?_
      rw [InfinitePlace.mult_isReal w, place_sq_eq_re_im w.1 x, real_embedding_im_eq_zero w.2 x]
      simp
    · refine Fintype.sum_equiv
        (Equiv.subtypeEquivRight fun w => InfinitePlace.not_isReal_iff_isComplex) _ _ fun w => ?_
      let wc : {w : InfinitePlace K // InfinitePlace.IsComplex w} :=
        ⟨w.1, InfinitePlace.not_isReal_iff_isComplex.mp w.2⟩
      change (InfinitePlace.mult wc.1 : ℝ) * s wc.1 * (wc.1 x) ^ 2 =
        2 * s wc.1 * ((wc.1.embedding x).re ^ 2 + (wc.1.embedding x).im ^ 2)
      rw [InfinitePlace.mult_isComplex wc, place_sq_eq_re_im wc.1 x]; norm_num
  rw [hsplit]
  have hv := embRealMatrix_mulVec_apply eIdx b u
  congr 1
  · refine Finset.sum_congr rfl fun w _ => ?_
    have hvr : v (eIdx (Sum.inl w)) = (w.1.embedding x).re := by
      simpa only [Equiv.symm_apply_apply] using hv (eIdx (Sum.inl w))
    simp only [Equiv.symm_apply_apply, hvr]
  · refine Finset.sum_congr rfl fun w _ => ?_
    have hv0 : v (eIdx (Sum.inr (w, false))) = Real.sqrt 2 * (w.1.embedding x).re := by
      simpa only [Equiv.symm_apply_apply] using hv (eIdx (Sum.inr (w, false)))
    have hv1 : v (eIdx (Sum.inr (w, true))) = Real.sqrt 2 * (w.1.embedding x).im := by
      simpa only [Equiv.symm_apply_apply] using hv (eIdx (Sum.inr (w, true)))
    rw [Fintype.sum_bool]
    simp only [Equiv.symm_apply_apply, hv0, hv1, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    ring

/-- Sum of multiplicities of infinite places equals `Module.finrank ℚ K`. -/
private lemma sum_mult_infinitePlace (K : Type*) [Field K] [NumberField K] :
    (∑ w : InfinitePlace K, InfinitePlace.mult w) = Module.finrank ℚ K := by
  have hcard : Fintype.card (PlaceIdx K) = Module.finrank ℚ K := by
    rw [Fintype.card_congr (placeIdxEquivEmb K), NumberField.Embeddings.card]
  rw [← hcard, Fintype.card_sum, Fintype.card_prod, Fintype.card_bool]
  have hs := Fintype.sum_subtype_add_sum_subtype
    (p := fun w : InfinitePlace K => InfinitePlace.IsReal w)
    (f := fun w : InfinitePlace K => InfinitePlace.mult w)
  rw [← hs]
  congr 1
  · trans ∑ _ : {w : InfinitePlace K // InfinitePlace.IsReal w}, (1 : ℕ)
    · exact Finset.sum_congr rfl fun w _ => InfinitePlace.mult_isReal w
    · simp
  · trans ∑ _ : {w : InfinitePlace K // InfinitePlace.IsComplex w}, (2 : ℕ)
    · refine Fintype.sum_equiv
        (Equiv.subtypeEquivRight fun w => InfinitePlace.not_isReal_iff_isComplex) _ _ fun w => ?_
      let wc : {w : InfinitePlace K // InfinitePlace.IsComplex w} :=
        ⟨w.1, InfinitePlace.not_isReal_iff_isComplex.mp w.2⟩
      exact InfinitePlace.mult_isComplex wc
    · simp

/-- Real Hecke theta functional equation on `𝓞 K` vs `(𝓞 K)^*` with arbitrary positive place weights. -/
private lemma hecke_real_theta_dual_eq (K : Type*) [Field K] [NumberField K] {n : ℕ}
    (eIdx : PlaceIdx K ≃ Fin n) (eO : Module.Free.ChooseBasisIndex ℤ (𝓞 K) ≃ Fin n)
    (s : InfinitePlace K → ℝ) (hs : ∀ w, 0 < s w) :
    let b : Module.Basis (Fin n) ℚ K := (NumberField.integralBasis K).reindex eO
    (∑' u : Fin n → ℤ,
      let x : K := ∑ i, (u i : ℚ) • b i
      cexp (-(Real.pi : ℂ) * (((∑ w : InfinitePlace K, (InfinitePlace.mult w : ℝ) * s w * (w x) ^ 2) : ℝ) : ℂ))) =
    ((Real.sqrt ((discr K).natAbs : ℝ) * ∏ w : InfinitePlace K, (s w) ^ ((InfinitePlace.mult w : ℝ) / 2))⁻¹ : ℝ) *
      ∑' v : Fin n → ℤ,
        let y : K := ∑ i, (v i : ℚ) • b.traceDual i
        cexp (-(Real.pi : ℂ) * (((∑ w : InfinitePlace K, (InfinitePlace.mult w : ℝ) * (s w)⁻¹ * (w y) ^ 2) : ℝ) : ℂ)) := by
  intro b
  let E : Matrix (Fin n) (Fin n) ℝ := embRealMatrix eIdx b
  let Ed : Matrix (Fin n) (Fin n) ℝ := embRealMatrix eIdx b.traceDual
  let D_sqrt : Matrix (Fin n) (Fin n) ℝ := placeWeightDiag eIdx (fun w => Real.sqrt (s w))
  let E_s : Matrix (Fin n) (Fin n) ℝ := D_sqrt * E
  let Z : Matrix (Fin n) (Fin n) ℂ := (E_sᵀ * E_s).map (algebraMap ℝ ℂ)
  have hE_det_sq : E.det ^ 2 = ((discr K).natAbs : ℝ) :=
    embRealMatrix_integralBasis_det_sq K eIdx eO
  have hE_det_ne : E.det ≠ 0 := by
    intro h0; rw [h0, zero_pow two_ne_zero] at hE_det_sq
    have : (0 : ℝ) < ((discr K).natAbs : ℝ) := by
      exact_mod_cast Int.natAbs_pos.mpr (NumberField.discr_ne_zero K)
    linarith
  have hD_det : D_sqrt.det = ∏ w : InfinitePlace K, (s w) ^ ((InfinitePlace.mult w : ℝ) / 2) := by
    simp only [D_sqrt, placeWeightDiag, Matrix.det_diagonal]
    rw [← eIdx.prod_comp, Fintype.prod_sum_type, Fintype.prod_prod_type]
    have hsp := Fintype.prod_subtype_mul_prod_subtype
      (p := fun w : InfinitePlace K => InfinitePlace.IsReal w)
      (f := fun w : InfinitePlace K => (s w) ^ ((InfinitePlace.mult w : ℝ) / 2))
    rw [← hsp]
    congr 1
    · refine Finset.prod_congr rfl fun w _ => ?_
      simp only [Equiv.symm_apply_apply, InfinitePlace.mult_isReal w, Nat.cast_one, Real.sqrt_eq_rpow]
    · refine (Fintype.prod_equiv
        (Equiv.subtypeEquivRight fun w => InfinitePlace.not_isReal_iff_isComplex) _ _ fun w => ?_).symm
      let wc : {w : InfinitePlace K // InfinitePlace.IsComplex w} :=
        ⟨w.1, InfinitePlace.not_isReal_iff_isComplex.mp w.2⟩
      change (s wc.1) ^ ((InfinitePlace.mult wc.1 : ℝ) / 2) =
        ∏ b0 : Bool, _
      simp only [Equiv.symm_apply_apply]
      rw [InfinitePlace.mult_isComplex wc, Fintype.prod_bool]
      have hsq : Real.sqrt (s wc.1) * Real.sqrt (s wc.1) = s wc.1 := Real.mul_self_sqrt (hs wc.1).le
      change (s wc.1) ^ ((2 : ℝ) / 2) = Real.sqrt (s wc.1) * Real.sqrt (s wc.1)
      rw [hsq]; norm_num
  have hD_det_pos : 0 < D_sqrt.det := by
    rw [hD_det]; exact Finset.prod_pos fun w _ => Real.rpow_pos_of_pos (hs w) _
  have hEs_det_ne : E_s.det ≠ 0 := by
    simp only [E_s, Matrix.det_mul]; exact mul_ne_zero hD_det_pos.ne' hE_det_ne
  have hEs_det_abs : |E_s.det| =
      Real.sqrt ((discr K).natAbs : ℝ) * ∏ w : InfinitePlace K, (s w) ^ ((InfinitePlace.mult w : ℝ) / 2) := by
    rw [Matrix.det_mul, abs_mul, abs_of_pos hD_det_pos, hD_det, ← Real.sqrt_sq_eq_abs, hE_det_sq, mul_comm]
  have hEsT_Es : E_sᵀ * E_s = Eᵀ * placeWeightDiag eIdx s * E := by
    have hDsq : D_sqrtᵀ * D_sqrt = placeWeightDiag eIdx s := by
      simp only [D_sqrt, placeWeightDiag, Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal]
      congr 1; ext r
      cases eIdx.symm r with
      | inl w => exact Real.mul_self_sqrt (hs w.1).le
      | inr p => exact Real.mul_self_sqrt (hs p.1.1).le
    calc E_sᵀ * E_s = Eᵀ * (D_sqrtᵀ * D_sqrt) * E := by simp only [E_s, Matrix.transpose_mul, Matrix.mul_assoc]
      _ = Eᵀ * placeWeightDiag eIdx s * E := by rw [hDsq]
  have hZs : Z.IsSymm := by
    ext i j; simp only [Z, Matrix.transpose_apply, Matrix.map_apply, Matrix.mul_apply]
    congr 1; refine Finset.sum_congr rfl fun k _ => mul_comm _ _
  have hZp : ∀ x : Fin n → ℝ, x ≠ 0 → 0 < x ⬝ᵥ (Z.map Complex.re).mulVec x := by
    intro x hx
    have hre : Z.map Complex.re = E_sᵀ * E_s := by
      ext i j; simp only [Z, Matrix.map_apply, Complex.coe_algebraMap, Complex.ofReal_re]
    rw [hre]
    have hEx_ne : E_s.mulVec x ≠ 0 := by
      intro h0
      have h1 := congrArg E_s⁻¹.mulVec h0
      rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul E_s (isUnit_iff_ne_zero.mpr hEs_det_ne),
        Matrix.one_mulVec, Matrix.mulVec_zero] at h1
      exact hx h1
    have hq : x ⬝ᵥ (E_sᵀ * E_s).mulVec x = ∑ r : Fin n, (E_s.mulVec x r) ^ 2 := by
      rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
      simp only [dotProduct, sq]
    rw [hq]
    obtain ⟨r0, hr0⟩ := Function.ne_iff.mp hEx_ne
    exact Finset.sum_pos' (fun r _ => sq_nonneg _) ⟨r0, Finset.mem_univ _, sq_pos_of_ne_zero hr0⟩
  have hZinv : Z⁻¹ = (Edᵀ * placeWeightDiag eIdx (fun w => (s w)⁻¹) * Ed).map (algebraMap ℝ ℂ) := by
    let J : Matrix (Fin n) (Fin n) ℝ := signDiag eIdx
    have hEJEd : Eᵀ * J * Ed = 1 := by
      rw [embRealMatrix_mul_sign_mul]
      ext i j; simp only [Matrix.of_apply, Matrix.one_apply]
      have htr : Algebra.trace ℚ K (b i * b.traceDual j) = if i = j then 1 else 0 := by
        have h1 := b.traceDual_repr_apply (b.traceDual j) i
        rw [Module.Basis.repr_self, Algebra.traceForm_apply, mul_comm] at h1
        have h2 : (Finsupp.single j (1 : ℚ)) i = if i = j then 1 else 0 := by
          simp [Finsupp.single_apply, eq_comm]
        exact h1.symm.trans h2
      rw [htr]; split_ifs <;> simp
    have hJJ : J * J = 1 := by
      ext r t; simp only [J, signDiag, Matrix.diagonal_mul_diagonal, Matrix.one_apply, Matrix.diagonal_apply]
      split_ifs with h
      · cases eIdx.symm r with | inl _ => norm_num | inr p => rcases p with ⟨_, b0⟩; cases b0 <;> norm_num
      · rfl
    have hEd_E : E * Edᵀ = J := by
      have h1 : (Edᵀ * J) * E = 1 := by
        have ht1 := congrArg Matrix.transpose hEJEd
        simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.diagonal_transpose,
          Matrix.transpose_one, Matrix.mul_assoc, J, signDiag] at ht1
        simpa [J, signDiag, Matrix.mul_assoc] using ht1
      have hEinv : E⁻¹ = Edᵀ * J := Matrix.inv_eq_left_inv h1
      have h2 : E * (Edᵀ * J) = 1 := by
        rw [← hEinv]; exact Matrix.mul_nonsing_inv E (isUnit_iff_ne_zero.mpr hE_det_ne)
      calc E * Edᵀ = E * Edᵀ * (J * J) := by rw [hJJ, Matrix.mul_one]
        _ = E * (Edᵀ * J) * J := by simp only [Matrix.mul_assoc]
        _ = J := by rw [h2, Matrix.one_mul]
    have hreal : (E_sᵀ * E_s) * (Edᵀ * placeWeightDiag eIdx (fun w => (s w)⁻¹) * Ed) = 1 := by
      rw [hEsT_Es]
      have hDsJ : placeWeightDiag eIdx s * J = J * placeWeightDiag eIdx s := by
        ext r t
        simp only [placeWeightDiag, J, signDiag, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply]
        split_ifs <;> [exact mul_comm _ _; rfl]
      have hDs_inv : placeWeightDiag eIdx s * placeWeightDiag eIdx (fun w => (s w)⁻¹) = 1 := by
        ext r t; simp only [placeWeightDiag, Matrix.diagonal_mul_diagonal, Matrix.one_apply, Matrix.diagonal_apply]
        split_ifs with h
        · cases eIdx.symm r with
          | inl w => exact mul_inv_cancel₀ (hs w.1).ne'
          | inr p => exact mul_inv_cancel₀ (hs p.1.1).ne'
        · rfl
      calc Eᵀ * placeWeightDiag eIdx s * E * (Edᵀ * placeWeightDiag eIdx (fun w => (s w)⁻¹) * Ed)
          = Eᵀ * placeWeightDiag eIdx s * (E * Edᵀ) * placeWeightDiag eIdx (fun w => (s w)⁻¹) * Ed := by
            simp only [Matrix.mul_assoc]
        _ = Eᵀ * (J * (placeWeightDiag eIdx s * placeWeightDiag eIdx (fun w => (s w)⁻¹))) * Ed := by
            rw [hEd_E, Matrix.mul_assoc Eᵀ _ J, hDsJ]; simp only [Matrix.mul_assoc]
        _ = Eᵀ * J * Ed := by rw [hDs_inv, Matrix.mul_one]
        _ = 1 := hEJEd
    refine Matrix.inv_eq_right_inv ?_
    ext i j
    have h := congrFun (congrFun hreal i) j
    have h1 : (Z * (Edᵀ * placeWeightDiag eIdx (fun w => (s w)⁻¹) * Ed).map (algebraMap ℝ ℂ)) i j =
        (((E_sᵀ * E_s) * (Edᵀ * placeWeightDiag eIdx (fun w => (s w)⁻¹) * Ed)) i j : ℂ) := by
      simp only [Z, Matrix.mul_apply, Matrix.map_apply, Complex.coe_algebraMap,
        Complex.ofReal_sum, Complex.ofReal_mul]
    rw [h1, h]; by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
  have hpois := complex_gaussian_poisson_nd n Z hZs hZp 0
  simp only [Pi.zero_apply, dotProduct_zero, mul_zero, sub_zero, add_zero] at hpois
  have hint := real_gauss_integral_smul E_s hEs_det_ne one_pos
  simp only [one_smul, Real.one_rpow, one_mul] at hint
  rw [hint, hEs_det_abs] at hpois
  have hlhs : ∀ u : Fin n → ℤ,
      cquad Z (fun i => (u i : ℝ)) =
        (((∑ w : InfinitePlace K, (InfinitePlace.mult w : ℝ) * s w * (w (∑ i, (u i : ℚ) • b i)) ^ 2) : ℝ) : ℂ) := by
    intro u
    have h1 : cquad Z (fun i => (u i : ℝ)) =
        (((fun i => (u i : ℝ)) ⬝ᵥ (E_sᵀ * E_s).mulVec (fun i => (u i : ℝ)) : ℝ) : ℂ) := by
      simp only [cquad, Z, dotProduct, Matrix.mulVec, Matrix.map_apply, Complex.ofReal_sum,
        Complex.ofReal_mul]; rfl
    rw [h1, hEsT_Es, placeWeightDiag_quad eIdx b s u]
  have hrhs : ∀ v : Fin n → ℤ,
      ((fun i => (v i : ℂ)) ⬝ᵥ Z⁻¹.mulVec (fun i => (v i : ℂ))) =
        (((∑ w : InfinitePlace K, (InfinitePlace.mult w : ℝ) * (s w)⁻¹ * (w (∑ i, (v i : ℚ) • b.traceDual i)) ^ 2) : ℝ) : ℂ) := by
    intro v
    rw [hZinv]
    have h1 : (fun i => (v i : ℂ)) ⬝ᵥ ((Edᵀ * placeWeightDiag eIdx (fun w => (s w)⁻¹) * Ed).map (algebraMap ℝ ℂ)).mulVec (fun i => (v i : ℂ)) =
        (((fun i => (v i : ℝ)) ⬝ᵥ (Edᵀ * placeWeightDiag eIdx (fun w => (s w)⁻¹) * Ed).mulVec (fun i => (v i : ℝ)) : ℝ) : ℂ) := by
      simp only [dotProduct, Matrix.mulVec, Matrix.map_apply, Complex.ofReal_sum, Complex.ofReal_mul,
        Complex.ofReal_intCast]; rfl
    rw [h1, placeWeightDiag_quad eIdx b.traceDual (fun w => (s w)⁻¹) v]
  simp_rw [hlhs, hrhs] at hpois
  exact hpois

/-- Limit as `t → 0⁺` of the real main term on the dual side of Hecke-Siegel's theta identity. -/
private lemma tendsto_hecke_dual_real_main (K : Type*) [Field K] [NumberField K] {n : ℕ}
    (eIdx : PlaceIdx K ≃ Fin n) (eO : Module.Free.ChooseBasisIndex ℤ (𝓞 K) ≃ Fin n)
    (hn : n = Module.finrank ℚ K) {γ : K} (hγ : γ ≠ 0) :
    let b : Module.Basis (Fin n) ℚ K := (NumberField.integralBasis K).reindex eO
    Tendsto (fun t : ℝ =>
      ((t ^ ((n : ℝ) / 2) : ℝ) : ℂ) *
        ∑' v : Fin n → ℤ,
          let y : K := ∑ i, (v i : ℚ) • b.traceDual i
          cexp (-(Real.pi : ℂ) * ∑ w : InfinitePlace K,
            (((InfinitePlace.mult w : ℝ) * t / (t ^ 2 + 4 * (w γ) ^ 2) * (w y) ^ 2 : ℝ) : ℂ)))
      (𝓝[>] 0)
      (𝓝 ((((Real.sqrt ((discr K).natAbs : ℝ) *
        ∏ w : InfinitePlace K, (2 * w γ) ^ InfinitePlace.mult w) : ℝ) : ℂ))) := by
  intro b
  have hwγ_pos : ∀ w : InfinitePlace K, 0 < w γ := fun w => by
    rw [← InfinitePlace.norm_embedding_eq]
    exact norm_pos_iff.mpr (by intro h0; exact hγ ((map_eq_zero_iff _ w.embedding.injective).mp h0))
  have hsum_mult : (∑ w : InfinitePlace K, (InfinitePlace.mult w : ℝ) / 2) = (n : ℝ) / 2 := by
    rw [← Finset.sum_div, ← Nat.cast_sum, sum_mult_infinitePlace K, hn]
  -- Apply `hecke_real_theta_dual_eq` with `s w = (t^2 + 4 (w γ)^2) / t`
  have heq : ∀ t : ℝ, 0 < t →
      ((t ^ ((n : ℝ) / 2) : ℝ) : ℂ) *
        (∑' v : Fin n → ℤ,
          let y : K := ∑ i, (v i : ℚ) • b.traceDual i
          cexp (-(Real.pi : ℂ) * ∑ w : InfinitePlace K,
            (((InfinitePlace.mult w : ℝ) * t / (t ^ 2 + 4 * (w γ) ^ 2) * (w y) ^ 2 : ℝ) : ℂ))) =
      (((Real.sqrt ((discr K).natAbs : ℝ) *
        ∏ w : InfinitePlace K, (t ^ 2 + 4 * (w γ) ^ 2) ^ ((InfinitePlace.mult w : ℝ) / 2)) : ℝ) : ℂ) *
        ∑' u : Fin n → ℤ,
          let x : K := ∑ i, (u i : ℚ) • b i
          cexp (-(Real.pi : ℂ) *
            (((∑ w : InfinitePlace K, (InfinitePlace.mult w : ℝ) * ((t ^ 2 + 4 * (w γ) ^ 2) / t) * (w x) ^ 2) : ℝ) : ℂ)) := by
    intro t ht
    let s : InfinitePlace K → ℝ := fun w => (t ^ 2 + 4 * (w γ) ^ 2) / t
    have hs : ∀ w, 0 < s w := fun w => div_pos (by positivity) ht
    have hth := hecke_real_theta_dual_eq K eIdx eO s hs
    have hprod_s : ∏ w : InfinitePlace K, (s w) ^ ((InfinitePlace.mult w : ℝ) / 2) =
        (∏ w : InfinitePlace K, (t ^ 2 + 4 * (w γ) ^ 2) ^ ((InfinitePlace.mult w : ℝ) / 2)) /
          t ^ ((n : ℝ) / 2) := by
      have hterm : ∀ w : InfinitePlace K,
          (s w) ^ ((InfinitePlace.mult w : ℝ) / 2) =
            (t ^ 2 + 4 * (w γ) ^ 2) ^ ((InfinitePlace.mult w : ℝ) / 2) /
              t ^ ((InfinitePlace.mult w : ℝ) / 2) := fun w =>
        Real.div_rpow (by positivity) ht.le _
      simp_rw [hterm, Finset.prod_div_distrib, ← Real.rpow_sum_of_pos ht, hsum_mult]
    have hpref_pos : 0 < Real.sqrt ((discr K).natAbs : ℝ) *
        ∏ w : InfinitePlace K, (s w) ^ ((InfinitePlace.mult w : ℝ) / 2) := by
      have h1 : 0 < Real.sqrt ((discr K).natAbs : ℝ) :=
        Real.sqrt_pos.mpr (by exact_mod_cast Int.natAbs_pos.mpr (NumberField.discr_ne_zero K))
      have h2 : 0 < ∏ w : InfinitePlace K, (s w) ^ ((InfinitePlace.mult w : ℝ) / 2) :=
        Finset.prod_pos fun w _ => Real.rpow_pos_of_pos (hs w) _
      exact mul_pos h1 h2
    have hmul := congrArg ((((Real.sqrt ((discr K).natAbs : ℝ) *
        ∏ w : InfinitePlace K, (t ^ 2 + 4 * (w γ) ^ 2) ^ ((InfinitePlace.mult w : ℝ) / 2)) : ℝ) : ℂ) * ·) hth
    dsimp only at hmul
    rw [← mul_assoc, ← Complex.ofReal_mul] at hmul
    have hcoeff : Real.sqrt ((discr K).natAbs : ℝ) *
        (∏ w : InfinitePlace K, (t ^ 2 + 4 * (w γ) ^ 2) ^ ((InfinitePlace.mult w : ℝ) / 2)) *
        (Real.sqrt ((discr K).natAbs : ℝ) *
          ∏ w : InfinitePlace K, (s w) ^ ((InfinitePlace.mult w : ℝ) / 2))⁻¹ =
        t ^ ((n : ℝ) / 2) := by
      rw [hprod_s]
      have hsq_ne : Real.sqrt ((discr K).natAbs : ℝ) ≠ 0 :=
        (Real.sqrt_pos.mpr (by exact_mod_cast Int.natAbs_pos.mpr (NumberField.discr_ne_zero K))).ne'
      have hP_ne : (∏ w : InfinitePlace K, (t ^ 2 + 4 * (w γ) ^ 2) ^ ((InfinitePlace.mult w : ℝ) / 2)) ≠ 0 :=
        (Finset.prod_pos fun w _ => Real.rpow_pos_of_pos (by positivity) _).ne'
      have ht_ne : t ^ ((n : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos ht _).ne'
      field_simp [hsq_ne, hP_ne, ht_ne]
    rw [hcoeff] at hmul
    have hsum_eq : (∑' v : Fin n → ℤ,
          let y : K := ∑ i, (v i : ℚ) • b.traceDual i
          cexp (-(Real.pi : ℂ) * ∑ w : InfinitePlace K,
            (((InfinitePlace.mult w : ℝ) * t / (t ^ 2 + 4 * (w γ) ^ 2) * (w y) ^ 2 : ℝ) : ℂ))) =
        ∑' v : Fin n → ℤ,
          let y : K := ∑ i, (v i : ℚ) • b.traceDual i
          cexp (-(Real.pi : ℂ) *
            (((∑ w : InfinitePlace K, (InfinitePlace.mult w : ℝ) * (s w)⁻¹ * (w y) ^ 2) : ℝ) : ℂ)) := by
      refine tsum_congr fun v => congrArg cexp ?_
      congr 1
      rw [Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun w _ => ?_
      simp only [s, inv_div]
      congr 1; ring
    rw [hsum_eq, ← hmul]
  -- Take `t → 0⁺`: prefactor tends to `√|D_K| * ∏ (2 w γ)^{mult w}` and lattice sum tends to `1`!
  have hpref_tend : Tendsto (fun t : ℝ =>
      (((Real.sqrt ((discr K).natAbs : ℝ) *
        ∏ w : InfinitePlace K, (t ^ 2 + 4 * (w γ) ^ 2) ^ ((InfinitePlace.mult w : ℝ) / 2)) : ℝ) : ℂ))
      (𝓝[>] 0)
      (𝓝 ((((Real.sqrt ((discr K).natAbs : ℝ) *
        ∏ w : InfinitePlace K, (2 * w γ) ^ InfinitePlace.mult w) : ℝ) : ℂ))) := by
    refine Complex.continuous_ofReal.continuousAt.tendsto.comp ?_
    refine Tendsto.const_mul _ ?_
    refine tendsto_finsetProd Finset.univ fun w _ => ?_
    have hbase : Tendsto (fun t : ℝ => t ^ 2 + 4 * (w γ) ^ 2) (𝓝[>] 0) (𝓝 (4 * (w γ) ^ 2)) := by
      have h0 : (0 : ℝ) ^ 2 + 4 * (w γ) ^ 2 = 4 * (w γ) ^ 2 := by ring
      have h1 : Tendsto (fun t : ℝ => t ^ 2 + 4 * (w γ) ^ 2) (𝓝[>] 0) (𝓝 ((0 : ℝ) ^ 2 + 4 * (w γ) ^ 2)) :=
        (((continuous_pow 2).tendsto (0 : ℝ)).add tendsto_const_nhds).mono_left nhdsWithin_le_nhds
      rwa [h0] at h1
    have hpos4 : 0 < 4 * (w γ) ^ 2 := by have := hwγ_pos w; positivity
    have hrp := (Real.continuousAt_rpow_const (4 * (w γ) ^ 2) ((InfinitePlace.mult w : ℝ) / 2)
      (Or.inl hpos4.ne')).tendsto.comp hbase
    have hval : (4 * (w γ) ^ 2) ^ ((InfinitePlace.mult w : ℝ) / 2) = (2 * w γ) ^ InfinitePlace.mult w := by
      have h4 : 4 * (w γ) ^ 2 = (2 * w γ) ^ (2 : ℕ) := by ring
      rw [h4, ← Real.rpow_natCast (2 * w γ) 2, ← Real.rpow_mul (by have := hwγ_pos w; positivity)]
      rw [← Real.rpow_natCast (2 * w γ) (InfinitePlace.mult w)]
      congr 1; push_cast; ring
    rwa [hval] at hrp
  have hsum_tend : Tendsto (fun t : ℝ =>
      ∑' u : Fin n → ℤ,
        let x : K := ∑ i, (u i : ℚ) • b i
        cexp (-(Real.pi : ℂ) *
          (((∑ w : InfinitePlace K, (InfinitePlace.mult w : ℝ) * ((t ^ 2 + 4 * (w γ) ^ 2) / t) * (w x) ^ 2) : ℝ) : ℂ)))
      (𝓝[>] 0) (𝓝 1) := by
    have h1 : (1 : ℂ) = ∑' u : Fin n → ℤ, if u = 0 then (1 : ℂ) else 0 := by rw [tsum_ite_eq]
    rw [h1]
    let E : Matrix (Fin n) (Fin n) ℝ := embRealMatrix eIdx b
    have hE_det_sq : E.det ^ 2 = ((discr K).natAbs : ℝ) :=
      embRealMatrix_integralBasis_det_sq K eIdx eO
    have hE_det_ne : E.det ≠ 0 := by
      intro h0; rw [h0, zero_pow two_ne_zero] at hE_det_sq
      have : (0 : ℝ) < ((discr K).natAbs : ℝ) := by
        exact_mod_cast Int.natAbs_pos.mpr (NumberField.discr_ne_zero K)
      linarith
    have hG_pos : ∀ x : Fin n → ℝ, x ≠ 0 → 0 < x ⬝ᵥ (Eᵀ * E).mulVec x := by
      intro x hx
      have hEx_ne : E.mulVec x ≠ 0 := by
        intro h0; have h2 := congrArg E⁻¹.mulVec h0
        rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul E (isUnit_iff_ne_zero.mpr hE_det_ne),
          Matrix.one_mulVec, Matrix.mulVec_zero] at h2
        exact hx h2
      have hq : x ⬝ᵥ (Eᵀ * E).mulVec x = ∑ r : Fin n, (E.mulVec x r) ^ 2 := by
        rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
        simp only [dotProduct, sq]
      rw [hq]
      obtain ⟨r0, hr0⟩ := Function.ne_iff.mp hEx_ne
      exact Finset.sum_pos' (fun r _ => sq_nonneg _) ⟨r0, Finset.mem_univ _, sq_pos_of_ne_zero hr0⟩
    obtain ⟨c0, hc0, hlb⟩ := posDef_quad_lower_bound hG_pos
    -- Lower bound on `4 * (w γ)^2` over all `w : InfinitePlace K`
    have hplace_ne : (Finset.univ : Finset (InfinitePlace K)).Nonempty := by
      have : Nonempty (K →+* ℂ) := NumberField.Embeddings.instNonemptyRingHom K ℂ
      exact ⟨InfinitePlace.mk (Classical.arbitrary _), Finset.mem_univ _⟩
    obtain ⟨w0, _, hw0_min⟩ := Finset.exists_min_image Finset.univ (fun w : InfinitePlace K => 4 * (w γ) ^ 2) hplace_ne
    let m0 : ℝ := 4 * (w0 γ) ^ 2
    have hm0_pos : 0 < m0 := by have := hwγ_pos w0; positivity
    have hquad_u : ∀ u : Fin n → ℤ,
        let x : K := ∑ i, (u i : ℚ) • b i
        (fun i => (u i : ℝ)) ⬝ᵥ (Eᵀ * E).mulVec (fun i => (u i : ℝ)) =
          ∑ w : InfinitePlace K, (InfinitePlace.mult w : ℝ) * (w x) ^ 2 := by
      intro u
      have h1' := placeWeightDiag_quad eIdx b (fun _ => 1) u
      have hdiag : placeWeightDiag eIdx (fun _ => (1 : ℝ)) = 1 := by
        ext r s; simp only [placeWeightDiag, Matrix.diagonal_apply, Matrix.one_apply]
        split_ifs <;> cases eIdx.symm r <;> rfl
      simpa [hdiag] using h1'
    let bound : (Fin n → ℤ) → ℝ := fun u =>
      ∏ i : Fin n, Real.exp (-(Real.pi * m0 * c0 * (u i : ℝ) ^ 2))
    have hbound_sum : Summable bound :=
      summable_fin_prod_int (fun _ k => Real.exp (-(Real.pi * m0 * c0 * (k : ℝ) ^ 2)))
        (fun _ _ => (Real.exp_pos _).le) (fun _ => summable_exp_neg_sq_int (by positivity))
    refine tendsto_tsum_of_dom hbound_sum (fun u => ?_) ?_
    · by_cases hu : u = 0
      · subst hu
        simp only [Pi.zero_apply, Int.cast_zero, zero_smul, Finset.sum_const_zero, map_zero,
          zero_pow two_ne_zero, mul_zero, Complex.ofReal_zero, Complex.exp_zero, ite_true]
        exact tendsto_const_nhds
      · simp only [hu, ite_false]
        rw [tendsto_zero_iff_norm_tendsto_zero]
        have hq_pos : 0 < ∑ w : InfinitePlace K, (InfinitePlace.mult w : ℝ) * (w (∑ i, (u i : ℚ) • b i)) ^ 2 := by
          rw [← hquad_u u]
          exact hG_pos _ (fun h0 => hu (by ext i; exact Int.cast_eq_zero.mp (congrFun h0 i)))
        refine squeeze_zero_norm' ?_ (Real.tendsto_exp_atBot.comp
          (tendsto_neg_atTop_atBot.comp (tendsto_inv_nhdsGT_zero.const_mul_atTop
            (mul_pos Real.pi_pos (mul_pos hm0_pos hq_pos)))))
        filter_upwards [self_mem_nhdsWithin] with t ht
        rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _), Complex.norm_exp]
        have hre : (-(Real.pi : ℂ) * (((∑ w : InfinitePlace K, (InfinitePlace.mult w : ℝ) * ((t ^ 2 + 4 * (w γ) ^ 2) / t) *
            (w (∑ i, (u i : ℚ) • b i)) ^ 2) : ℝ) : ℂ)).re =
            -(Real.pi * ∑ w : InfinitePlace K, (InfinitePlace.mult w : ℝ) * ((t ^ 2 + 4 * (w γ) ^ 2) / t) *
              (w (∑ i, (u i : ℚ) • b i)) ^ 2) := by
          rw [neg_mul, Complex.neg_re, Complex.re_ofReal_mul, Complex.ofReal_re]
        rw [hre]
        apply Real.exp_le_exp.mpr
        have hle_sum : m0 / t * (∑ w : InfinitePlace K, (InfinitePlace.mult w : ℝ) * (w (∑ i, (u i : ℚ) • b i)) ^ 2) ≤
            ∑ w : InfinitePlace K, (InfinitePlace.mult w : ℝ) * ((t ^ 2 + 4 * (w γ) ^ 2) / t) *
              (w (∑ i, (u i : ℚ) • b i)) ^ 2 := by
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun w _ => ?_
          have hmw : m0 ≤ t ^ 2 + 4 * (w γ) ^ 2 := by
            have := hw0_min w (Finset.mem_univ w); nlinarith [sq_nonneg t]
          have hdiv : m0 / t ≤ (t ^ 2 + 4 * (w γ) ^ 2) / t := div_le_div_of_nonneg_right hmw ht.le
          have hnn : 0 ≤ (InfinitePlace.mult w : ℝ) * (w (∑ i, (u i : ℚ) • b i)) ^ 2 := by positivity
          nlinarith
        have hrew : -(Real.pi * (m0 * ∑ w : InfinitePlace K, (InfinitePlace.mult w : ℝ) *
            (w (∑ i, (u i : ℚ) • b i)) ^ 2) * t⁻¹) =
            -(Real.pi * (m0 / t * ∑ w : InfinitePlace K, (InfinitePlace.mult w : ℝ) *
              (w (∑ i, (u i : ℚ) • b i)) ^ 2)) := by ring
        dsimp only [Function.comp_apply]
        rw [hrew]
        exact neg_le_neg (mul_le_mul_of_nonneg_left hle_sum Real.pi_pos.le)
    · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht u
      rw [Complex.norm_exp]
      have hre : (-(Real.pi : ℂ) * (((∑ w : InfinitePlace K, (InfinitePlace.mult w : ℝ) * ((t ^ 2 + 4 * (w γ) ^ 2) / t) *
          (w (∑ i, (u i : ℚ) • b i)) ^ 2) : ℝ) : ℂ)).re =
          -(Real.pi * ∑ w : InfinitePlace K, (InfinitePlace.mult w : ℝ) * ((t ^ 2 + 4 * (w γ) ^ 2) / t) *
            (w (∑ i, (u i : ℚ) • b i)) ^ 2) := by
        rw [neg_mul, Complex.neg_re, Complex.re_ofReal_mul, Complex.ofReal_re]
      rw [hre]
      simp only [bound, ← Real.exp_sum]
      apply Real.exp_le_exp.mpr
      have hsum_eq : ∑ i : Fin n, -(Real.pi * m0 * c0 * (u i : ℝ) ^ 2) =
          -(Real.pi * m0 * (c0 * ∑ i : Fin n, (u i : ℝ) ^ 2)) := by
        rw [Finset.sum_neg_distrib, ← Finset.mul_sum]; ring
      rw [hsum_eq]
      have hle_sum : m0 * (∑ w : InfinitePlace K, (InfinitePlace.mult w : ℝ) * (w (∑ i, (u i : ℚ) • b i)) ^ 2) ≤
          ∑ w : InfinitePlace K, (InfinitePlace.mult w : ℝ) * ((t ^ 2 + 4 * (w γ) ^ 2) / t) *
            (w (∑ i, (u i : ℚ) • b i)) ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun w _ => ?_
        have hmw : m0 ≤ (t ^ 2 + 4 * (w γ) ^ 2) / t := by
          rw [le_div_iff₀ ht.1]
          have := hw0_min w (Finset.mem_univ w)
          nlinarith [ht.2, sq_nonneg t]
        have hnn : 0 ≤ (InfinitePlace.mult w : ℝ) * (w (∑ i, (u i : ℚ) • b i)) ^ 2 := by positivity
        nlinarith
      have h2 := hlb (fun i => (u i : ℝ))
      rw [hquad_u u] at h2
      have h3 : m0 * (c0 * ∑ i : Fin n, (u i : ℝ) ^ 2) ≤
          m0 * ∑ w : InfinitePlace K, (InfinitePlace.mult w : ℝ) * (w (∑ i, (u i : ℚ) • b i)) ^ 2 :=
        mul_le_mul_of_nonneg_left h2 hm0_pos.le
      have h4 := h3.trans hle_sum
      nlinarith [Real.pi_pos]
  have hprod_tend := hpref_tend.mul hsum_tend
  rw [mul_one] at hprod_tend
  refine hprod_tend.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact (heq t ht).symm

/-- Elementary bound `‖cexp (I * θ) - 1‖ ≤ |θ|` for real `θ`. -/
private lemma norm_cexp_I_mul_sub_one_le (θ : ℝ) :
    ‖cexp (I * (θ : ℂ)) - 1‖ ≤ |θ| := by
  have h1 : ‖cexp (I * (θ : ℂ)) - 1‖ = 2 * |Real.sin (θ / 2)| := by
    have hsq : ‖cexp (I * (θ : ℂ)) - 1‖ ^ 2 = (2 * |Real.sin (θ / 2)|) ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply, mul_pow, sq_abs]
      have hre : (cexp (I * (θ : ℂ)) - 1).re = Real.cos θ - 1 := by
        rw [Complex.sub_re, mul_comm, Complex.exp_ofReal_mul_I_re, Complex.one_re]
      have him : (cexp (I * (θ : ℂ)) - 1).im = Real.sin θ := by
        rw [Complex.sub_im, mul_comm, Complex.exp_ofReal_mul_I_im, Complex.one_im, sub_zero]
      rw [hre, him]
      have hcos : Real.cos θ = 1 - 2 * Real.sin (θ / 2) ^ 2 := by
        have := Real.cos_two_mul (θ / 2)
        have h2 : 2 * (θ / 2) = θ := by ring
        rw [h2] at this
        have hsc := Real.sin_sq_add_cos_sq (θ / 2)
        linarith
      have hsin : Real.sin θ = 2 * Real.sin (θ / 2) * Real.cos (θ / 2) := by
        have := Real.sin_two_mul (θ / 2)
        have h2 : 2 * (θ / 2) = θ := by ring
        rwa [h2] at this
      have hsc := Real.sin_sq_add_cos_sq (θ / 2)
      rw [hcos, hsin]
      nlinarith
    have hnn1 : 0 ≤ ‖cexp (I * (θ : ℂ)) - 1‖ := norm_nonneg _
    have hnn2 : 0 ≤ 2 * |Real.sin (θ / 2)| := by positivity
    nlinarith
  rw [h1]
  have hsin_le := Real.abs_sin_le_abs (x := θ / 2)
  rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at hsin_le
  linarith

/-- Elementary bound `u * exp (-u) ≤ 1` for `u ≥ 0`. -/
private lemma mul_exp_neg_le_one {u : ℝ} (_hu : 0 ≤ u) : u * Real.exp (-u) ≤ 1 := by
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos u)]
  linarith [Real.add_one_le_exp u]

/-- Phase-difference bound `|2π (k - Φ)| ≤ (π / (8 g_min^3)) t^2 Q` for Hecke-Siegel dual series. -/
private lemma hecke_dual_phase_diff_le (K : Type*) [Field K] [NumberField K]
    {γ y : K} {t g_min : ℝ} (hg_min_pos : 0 < g_min) (hg_min_le : ∀ w : InfinitePlace K, g_min ≤ w γ)
    {k : ℤ}
    (htr_sum : (k : ℝ) = (1 / 4 : ℝ) *
      ∑ w : InfinitePlace K, (InfinitePlace.mult w : ℝ) * (w.embedding (γ⁻¹ * y ^ 2)).re) :
    let Φ : ℝ := ∑ w : InfinitePlace K, (InfinitePlace.mult w : ℝ) * (w γ) ^ 2 / (t ^ 2 + 4 * (w γ) ^ 2) *
      (w.embedding (γ⁻¹ * y ^ 2)).re
    let Q : ℝ := ∑ w : InfinitePlace K, (InfinitePlace.mult w : ℝ) * (w y) ^ 2
    |2 * Real.pi * ((k : ℝ) - Φ)| ≤ (Real.pi / (8 * g_min ^ 3)) * t ^ 2 * Q := by
  intro Φ Q
  have hwγ_pos : ∀ w : InfinitePlace K, 0 < w γ := fun w => lt_of_lt_of_le hg_min_pos (hg_min_le w)
  have hdiff_eq : (k : ℝ) - Φ =
      ∑ w : InfinitePlace K, (InfinitePlace.mult w : ℝ) *
        (t ^ 2 / (4 * (t ^ 2 + 4 * (w γ) ^ 2))) * (w.embedding (γ⁻¹ * y ^ 2)).re := by
    rw [htr_sum, Finset.mul_sum]
    simp only [Φ, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun w _ => ?_
    have hpos : 0 < t ^ 2 + 4 * (w γ) ^ 2 := by have := hwγ_pos w; positivity
    field_simp [hpos.ne']; ring
  have hΔ_abs : |2 * Real.pi * ((k : ℝ) - Φ)| ≤ 2 * Real.pi * ∑ w : InfinitePlace K,
      |(InfinitePlace.mult w : ℝ) * (t ^ 2 / (4 * (t ^ 2 + 4 * (w γ) ^ 2))) *
        (w.embedding (γ⁻¹ * y ^ 2)).re| := by
    rw [hdiff_eq, abs_mul, abs_of_pos (mul_pos (by norm_num : (0 : ℝ) < 2) Real.pi_pos)]
    exact mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
  refine hΔ_abs.trans ?_
  simp only [Q, Finset.mul_sum]
  refine Finset.sum_le_sum fun w _ => ?_
  have hw_ge : g_min ≤ w γ := hg_min_le w
  have hre_le : |(w.embedding (γ⁻¹ * y ^ 2)).re| ≤ (w γ)⁻¹ * (w y) ^ 2 := by
    calc |(w.embedding (γ⁻¹ * y ^ 2)).re|
        ≤ ‖w.embedding (γ⁻¹ * y ^ 2)‖ := Complex.abs_re_le_norm _
      _ = w (γ⁻¹ * y ^ 2) := InfinitePlace.norm_embedding_eq w _
      _ = (w γ)⁻¹ * (w y) ^ 2 := by rw [map_mul, map_inv₀, map_pow]
  have hden_ge : 16 * g_min ^ 2 ≤ 4 * (t ^ 2 + 4 * (w γ) ^ 2) := by
    have : g_min ^ 2 ≤ (w γ) ^ 2 := pow_le_pow_left₀ hg_min_pos.le hw_ge 2
    nlinarith [sq_nonneg t]
  have hinv1 : (4 * (t ^ 2 + 4 * (w γ) ^ 2))⁻¹ ≤ (16 * g_min ^ 2)⁻¹ :=
    inv_anti₀ (by positivity) hden_ge
  have hinv2 : (w γ)⁻¹ ≤ g_min⁻¹ := inv_anti₀ hg_min_pos hw_ge
  have hden_pos : 0 < 4 * (t ^ 2 + 4 * (w γ) ^ 2) := by have := hwγ_pos w; positivity
  have habs_fac : |(InfinitePlace.mult w : ℝ) * (t ^ 2 / (4 * (t ^ 2 + 4 * (w γ) ^ 2))) *
      (w.embedding (γ⁻¹ * y ^ 2)).re| =
      (InfinitePlace.mult w : ℝ) * (t ^ 2 * (4 * (t ^ 2 + 4 * (w γ) ^ 2))⁻¹) *
        |(w.embedding (γ⁻¹ * y ^ 2)).re| := by
    rw [abs_mul, abs_of_nonneg (by positivity), div_eq_mul_inv]
  rw [habs_fac]
  have hstep : (t ^ 2 * (4 * (t ^ 2 + 4 * (w γ) ^ 2))⁻¹) * |(w.embedding (γ⁻¹ * y ^ 2)).re| ≤
      t ^ 2 * (16 * g_min ^ 2)⁻¹ * (g_min⁻¹ * (w y) ^ 2) := by
    have ha1 : t ^ 2 * (4 * (t ^ 2 + 4 * (w γ) ^ 2))⁻¹ ≤ t ^ 2 * (16 * g_min ^ 2)⁻¹ :=
      mul_le_mul_of_nonneg_left hinv1 (sq_nonneg t)
    have ha2 : |(w.embedding (γ⁻¹ * y ^ 2)).re| ≤ g_min⁻¹ * (w y) ^ 2 :=
      hre_le.trans (mul_le_mul_of_nonneg_right hinv2 (sq_nonneg _))
    exact mul_le_mul ha1 ha2 (abs_nonneg _) (by positivity)
  have hmult_nn : 0 ≤ 2 * Real.pi * (InfinitePlace.mult w : ℝ) := by positivity
  calc 2 * Real.pi * ((InfinitePlace.mult w : ℝ) * (t ^ 2 * (4 * (t ^ 2 + 4 * (w γ) ^ 2))⁻¹) *
          |(w.embedding (γ⁻¹ * y ^ 2)).re|)
      = (2 * Real.pi * (InfinitePlace.mult w : ℝ)) *
          ((t ^ 2 * (4 * (t ^ 2 + 4 * (w γ) ^ 2))⁻¹) * |(w.embedding (γ⁻¹ * y ^ 2)).re|) := by ring
    _ ≤ (2 * Real.pi * (InfinitePlace.mult w : ℝ)) *
          (t ^ 2 * (16 * g_min ^ 2)⁻¹ * (g_min⁻¹ * (w y) ^ 2)) :=
        mul_le_mul_of_nonneg_left hstep hmult_nn
    _ = Real.pi / (8 * g_min ^ 3) * t ^ 2 * ((InfinitePlace.mult w : ℝ) * (w y) ^ 2) := by
        field_simp [hg_min_pos.ne']; ring

/-- Pointwise bound on each term difference in the Hecke-Siegel dual phase-error series. -/
private lemma hecke_dual_phase_error_pt_le (K : Type*) [Field K] [NumberField K]
    {γ y : K} (_hγ : γ ≠ 0) {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1)
    {M_hi g_min : ℝ} (hM_hi : M_hi = 1 + 4 * ∑ w : InfinitePlace K, (w γ) ^ 2)
    (hg_min_pos : 0 < g_min) (hg_min_le : ∀ w : InfinitePlace K, g_min ≤ w γ)
    (hint : Algebra.trace ℚ K ((4 * γ)⁻¹ * y ^ 2) ∈ Set.range (algebraMap ℤ ℚ)) :
    let c_lo : ℝ := M_hi⁻¹
    let C1 : ℝ := Real.pi / (8 * g_min ^ 3)
    ‖cexp (-(Real.pi : ℂ) * ∑ w : InfinitePlace K,
          (((InfinitePlace.mult w : ℝ) * t / (t ^ 2 + 4 * (w γ) ^ 2) * (w y) ^ 2 : ℝ) : ℂ) -
        2 * (Real.pi : ℂ) * I * ∑ w : InfinitePlace K,
          (((InfinitePlace.mult w : ℝ) * (w γ) ^ 2 / (t ^ 2 + 4 * (w γ) ^ 2) *
            (w.embedding (γ⁻¹ * y ^ 2)).re : ℝ) : ℂ)) -
      cexp (-(Real.pi : ℂ) * ∑ w : InfinitePlace K,
          (((InfinitePlace.mult w : ℝ) * t / (t ^ 2 + 4 * (w γ) ^ 2) * (w y) ^ 2 : ℝ) : ℂ))‖ ≤
    (2 * C1 / (Real.pi * c_lo)) * t *
      Real.exp (-(Real.pi * t * (c_lo / 2) *
        ∑ w : InfinitePlace K, (InfinitePlace.mult w : ℝ) * (w y) ^ 2)) := by
  intro c_lo C1
  have hwγ_pos : ∀ w : InfinitePlace K, 0 < w γ := fun w => lt_of_lt_of_le hg_min_pos (hg_min_le w)
  have hM_hi_pos : 0 < M_hi := by
    rw [hM_hi]
    have : 0 ≤ ∑ w : InfinitePlace K, (w γ) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    linarith
  have hc_lo_pos : 0 < c_lo := inv_pos.mpr hM_hi_pos
  have hC1_pos : 0 < C1 := by positivity
  set R : ℝ := ∑ w : InfinitePlace K, (InfinitePlace.mult w : ℝ) * t / (t ^ 2 + 4 * (w γ) ^ 2) * (w y) ^ 2
  set Q : ℝ := ∑ w : InfinitePlace K, (InfinitePlace.mult w : ℝ) * (w y) ^ 2
  set Φ : ℝ := ∑ w : InfinitePlace K, (InfinitePlace.mult w : ℝ) * (w γ) ^ 2 / (t ^ 2 + 4 * (w γ) ^ 2) *
    (w.embedding (γ⁻¹ * y ^ 2)).re
  have hR_ge : c_lo * t * Q ≤ R := by
    simp only [R, Q, Finset.mul_sum]
    refine Finset.sum_le_sum fun w _ => ?_
    have hden_le : t ^ 2 + 4 * (w γ) ^ 2 ≤ M_hi := by
      have hmem : (w γ) ^ 2 ≤ ∑ w' : InfinitePlace K, (w' γ) ^ 2 :=
        Finset.single_le_sum (f := fun w' : InfinitePlace K => (w' γ) ^ 2)
          (fun _ _ => sq_nonneg _) (Finset.mem_univ w)
      have ht2 : t ^ 2 ≤ 1 := by nlinarith
      rw [hM_hi]; linarith
    have hden_pos : 0 < t ^ 2 + 4 * (w γ) ^ 2 := by have := hwγ_pos w; positivity
    have hc_le : c_lo ≤ (t ^ 2 + 4 * (w γ) ^ 2)⁻¹ := inv_anti₀ hden_pos hden_le
    have hwy_nn : 0 ≤ (w y) ^ 2 := sq_nonneg _
    have hnn : 0 ≤ (InfinitePlace.mult w : ℝ) * t * (w y) ^ 2 := by positivity
    calc c_lo * t * ((InfinitePlace.mult w : ℝ) * (w y) ^ 2)
        = c_lo * ((InfinitePlace.mult w : ℝ) * t * (w y) ^ 2) := by ring
      _ ≤ (t ^ 2 + 4 * (w γ) ^ 2)⁻¹ * ((InfinitePlace.mult w : ℝ) * t * (w y) ^ 2) :=
          mul_le_mul_of_nonneg_right hc_le hnn
      _ = (InfinitePlace.mult w : ℝ) * t / (t ^ 2 + 4 * (w γ) ^ 2) * (w y) ^ 2 := by ring
  obtain ⟨k, hk⟩ := hint
  have htr_sum : ((k : ℝ)) = (1 / 4 : ℝ) *
      ∑ w : InfinitePlace K, (InfinitePlace.mult w : ℝ) * (w.embedding (γ⁻¹ * y ^ 2)).re := by
    have hk' : (Algebra.trace ℚ K ((4 * γ)⁻¹ * y ^ 2) : ℚ) = (k : ℚ) := hk.symm
    have h4 : (4 * γ)⁻¹ * y ^ 2 = (1 / 4 : ℚ) • (γ⁻¹ * y ^ 2) := by
      simp only [Algebra.smul_def, map_div₀, map_one, map_ofNat]
      ring
    rw [h4, map_smul, smul_eq_mul] at hk'
    have hcast := congrArg (algebraMap ℚ ℝ) hk'
    simp only [map_mul, map_div₀, map_one, map_ofNat, map_intCast] at hcast
    have htr_p := trace_rat_eq_sum_places K (γ⁻¹ * y ^ 2)
    have hsp : ∑ w : InfinitePlace K, (InfinitePlace.mult w : ℝ) * (w.embedding (γ⁻¹ * y ^ 2)).re =
        (∑ w : {w : InfinitePlace K // InfinitePlace.IsReal w}, (w.1.embedding (γ⁻¹ * y ^ 2)).re) +
        ∑ w : {w : InfinitePlace K // InfinitePlace.IsComplex w}, 2 * (w.1.embedding (γ⁻¹ * y ^ 2)).re := by
      have hs := Fintype.sum_subtype_add_sum_subtype
        (p := fun w : InfinitePlace K => InfinitePlace.IsReal w)
        (f := fun w : InfinitePlace K => (InfinitePlace.mult w : ℝ) * (w.embedding (γ⁻¹ * y ^ 2)).re)
      rw [← hs]
      congr 1
      · refine Finset.sum_congr rfl fun w _ => by rw [InfinitePlace.mult_isReal w]; simp
      · refine Fintype.sum_equiv
          (Equiv.subtypeEquivRight fun w => InfinitePlace.not_isReal_iff_isComplex) _ _ fun w => ?_
        let wc : {w : InfinitePlace K // InfinitePlace.IsComplex w} :=
          ⟨w.1, InfinitePlace.not_isReal_iff_isComplex.mp w.2⟩
        change (InfinitePlace.mult wc.1 : ℝ) * (wc.1.embedding (γ⁻¹ * y ^ 2)).re =
          2 * (wc.1.embedding (γ⁻¹ * y ^ 2)).re
        rw [InfinitePlace.mult_isComplex wc]; norm_num
    rw [← hsp] at htr_p
    change (1 / 4 : ℝ) * ((Algebra.trace ℚ K (γ⁻¹ * y ^ 2) : ℚ) : ℝ) = (k : ℝ) at hcast
    linarith
  let Δ : ℝ := 2 * Real.pi * ((k : ℝ) - Φ)
  have hcexp_eq : cexp (-(Real.pi : ℂ) * (R : ℂ) - 2 * (Real.pi : ℂ) * I * (Φ : ℂ)) =
      cexp (-(Real.pi : ℂ) * (R : ℂ)) * cexp (I * (Δ : ℂ)) := by
    have hk_one : cexp (2 * (Real.pi : ℂ) * I * (k : ℂ)) = 1 := by
      rw [show 2 * (Real.pi : ℂ) * I * (k : ℂ) = (k : ℂ) * (2 * (Real.pi : ℂ) * I) by ring]
      exact Complex.exp_int_mul_two_pi_mul_I k
    rw [← mul_one (cexp (-(Real.pi : ℂ) * (R : ℂ) - 2 * (Real.pi : ℂ) * I * (Φ : ℂ))),
      ← hk_one, ← Complex.exp_add, ← Complex.exp_add]
    congr 1
    simp only [Δ]; push_cast; ring
  have hrew : cexp (-(Real.pi : ℂ) * ∑ w : InfinitePlace K,
          (((InfinitePlace.mult w : ℝ) * t / (t ^ 2 + 4 * (w γ) ^ 2) * (w y) ^ 2 : ℝ) : ℂ) -
        2 * (Real.pi : ℂ) * I * ∑ w : InfinitePlace K,
          (((InfinitePlace.mult w : ℝ) * (w γ) ^ 2 / (t ^ 2 + 4 * (w γ) ^ 2) *
            (w.embedding (γ⁻¹ * y ^ 2)).re : ℝ) : ℂ)) -
      cexp (-(Real.pi : ℂ) * ∑ w : InfinitePlace K,
          (((InfinitePlace.mult w : ℝ) * t / (t ^ 2 + 4 * (w γ) ^ 2) * (w y) ^ 2 : ℝ) : ℂ)) =
      cexp (-(Real.pi : ℂ) * (R : ℂ)) * (cexp (I * (Δ : ℂ)) - 1) := by
    simp only [← Complex.ofReal_sum]
    change cexp (-(Real.pi : ℂ) * (R : ℂ) - 2 * (Real.pi : ℂ) * I * (Φ : ℂ)) -
      cexp (-(Real.pi : ℂ) * (R : ℂ)) = _
    rw [hcexp_eq]; ring
  rw [hrew, norm_mul]
  have hnormR : ‖cexp (-(Real.pi : ℂ) * (R : ℂ))‖ = Real.exp (-(Real.pi * R)) := by
    rw [Complex.norm_exp, neg_mul, Complex.neg_re, Complex.re_ofReal_mul, Complex.ofReal_re]
  rw [hnormR]
  have hΔ_le : |Δ| ≤ C1 * t ^ 2 * Q := hecke_dual_phase_diff_le K hg_min_pos hg_min_le htr_sum
  have hQ_nn : 0 ≤ Q := Finset.sum_nonneg fun _ _ => mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)
  let u : ℝ := Real.pi * t * (c_lo / 2) * Q
  have hu_nn : 0 ≤ u := by positivity
  have hR_exp : Real.exp (-(Real.pi * R)) ≤ Real.exp (-u) * Real.exp (-u) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have : -u + -u = -(Real.pi * (c_lo * t * Q)) := by simp only [u]; ring
    rw [this]
    exact neg_le_neg (mul_le_mul_of_nonneg_left hR_ge Real.pi_pos.le)
  calc Real.exp (-(Real.pi * R)) * ‖cexp (I * (Δ : ℂ)) - 1‖
      ≤ (Real.exp (-u) * Real.exp (-u)) * (C1 * t ^ 2 * Q) :=
        mul_le_mul hR_exp ((norm_cexp_I_mul_sub_one_le Δ).trans hΔ_le) (norm_nonneg _) (by positivity)
    _ = (2 * C1 / (Real.pi * c_lo)) * t * (u * Real.exp (-u)) * Real.exp (-u) := by
        simp only [u]; field_simp [Real.pi_ne_zero, hc_lo_pos.ne', ht0.ne']
    _ ≤ (2 * C1 / (Real.pi * c_lo)) * t * 1 * Real.exp (-u) := by
        have h1 := mul_exp_neg_le_one hu_nn
        have hcoeff_nn : 0 ≤ (2 * C1 / (Real.pi * c_lo)) * t := by positivity
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 hcoeff_nn) (Real.exp_pos _).le
    _ = (2 * C1 / (Real.pi * c_lo)) * t *
          Real.exp (-(Real.pi * t * (c_lo / 2) *
            ∑ w : InfinitePlace K, (InfinitePlace.mult w : ℝ) * (w y) ^ 2)) := by
        simp only [u, Q, mul_one]

/-- The phase-error sum on the dual side of Hecke-Siegel's theta identity tends to `0` as `t → 0⁺`. -/
private lemma tendsto_hecke_dual_phase_error (K : Type*) [Field K] [NumberField K] {n : ℕ}
    (eIdx : PlaceIdx K ≃ Fin n) (eO : Module.Free.ChooseBasisIndex ℤ (𝓞 K) ≃ Fin n)
    (_hn : n = Module.finrank ℚ K) {γ : K} (hγ : γ ≠ 0)
    (hdual_int : ∀ v : Fin n → ℤ,
      let y : K := ∑ i, (v i : ℚ) • ((NumberField.integralBasis K).reindex eO).traceDual i
      Algebra.trace ℚ K ((4 * γ)⁻¹ * y ^ 2) ∈ Set.range (algebraMap ℤ ℚ)) :
    let b : Module.Basis (Fin n) ℚ K := (NumberField.integralBasis K).reindex eO
    Tendsto (fun t : ℝ =>
      ((t ^ ((n : ℝ) / 2) : ℝ) : ℂ) *
        (∑' v : Fin n → ℤ,
          let y : K := ∑ i, (v i : ℚ) • b.traceDual i
          cexp (-(Real.pi : ℂ) * ∑ w : InfinitePlace K,
              (((InfinitePlace.mult w : ℝ) * t / (t ^ 2 + 4 * (w γ) ^ 2) * (w y) ^ 2 : ℝ) : ℂ) -
            2 * (Real.pi : ℂ) * I * ∑ w : InfinitePlace K,
              (((InfinitePlace.mult w : ℝ) * (w γ) ^ 2 / (t ^ 2 + 4 * (w γ) ^ 2) *
                (w.embedding (γ⁻¹ * y ^ 2)).re : ℝ) : ℂ))) -
      ((t ^ ((n : ℝ) / 2) : ℝ) : ℂ) *
        (∑' v : Fin n → ℤ,
          let y : K := ∑ i, (v i : ℚ) • b.traceDual i
          cexp (-(Real.pi : ℂ) * ∑ w : InfinitePlace K,
              (((InfinitePlace.mult w : ℝ) * t / (t ^ 2 + 4 * (w γ) ^ 2) * (w y) ^ 2 : ℝ) : ℂ))))
      (𝓝[>] 0) (𝓝 0) := by
  intro b
  have hwγ_pos : ∀ w : InfinitePlace K, 0 < w γ := fun w => by
    rw [← InfinitePlace.norm_embedding_eq]
    exact norm_pos_iff.mpr (by intro h0; exact hγ ((map_eq_zero_iff _ w.embedding.injective).mp h0))
  have hplace_ne : (Finset.univ : Finset (InfinitePlace K)).Nonempty := by
    have : Nonempty (K →+* ℂ) := NumberField.Embeddings.instNonemptyRingHom K ℂ
    exact ⟨InfinitePlace.mk (Classical.arbitrary _), Finset.mem_univ _⟩
  let M_hi : ℝ := 1 + 4 * ∑ w : InfinitePlace K, (w γ) ^ 2
  have hM_hi_pos : 0 < M_hi := by
    have : 0 ≤ ∑ w : InfinitePlace K, (w γ) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    linarith
  let c_lo : ℝ := M_hi⁻¹
  have hc_lo_pos : 0 < c_lo := inv_pos.mpr hM_hi_pos
  obtain ⟨w_min, _, hw_min⟩ := Finset.exists_min_image Finset.univ (fun w : InfinitePlace K => w γ) hplace_ne
  let g_min : ℝ := w_min γ
  have hg_min_pos : 0 < g_min := hwγ_pos w_min
  let C1 : ℝ := Real.pi / (8 * g_min ^ 3)
  have hC1_pos : 0 < C1 := by positivity
  -- Bound norm of each term difference for `t ∈ (0, 1)`
  let Ed : Matrix (Fin n) (Fin n) ℝ := embRealMatrix eIdx b.traceDual
  have hE_det_sq : (embRealMatrix eIdx b).det ^ 2 = ((discr K).natAbs : ℝ) :=
    embRealMatrix_integralBasis_det_sq K eIdx eO
  have hE_det_ne : (embRealMatrix eIdx b).det ≠ 0 := by
    intro h0; rw [h0, zero_pow two_ne_zero] at hE_det_sq
    have : (0 : ℝ) < ((discr K).natAbs : ℝ) := by
      exact_mod_cast Int.natAbs_pos.mpr (NumberField.discr_ne_zero K)
    linarith
  have hEd_det_ne : Ed.det ≠ 0 := by
    let J := signDiag eIdx
    have hEJEd : (embRealMatrix eIdx b)ᵀ * J * Ed = 1 := by
      rw [embRealMatrix_mul_sign_mul]
      ext i j; simp only [Matrix.of_apply, Matrix.one_apply]
      have htr : Algebra.trace ℚ K (b i * b.traceDual j) = if i = j then 1 else 0 := by
        have h1 := b.traceDual_repr_apply (b.traceDual j) i
        rw [Module.Basis.repr_self, Algebra.traceForm_apply, mul_comm] at h1
        have h2 : (Finsupp.single j (1 : ℚ)) i = if i = j then 1 else 0 := by
          simp [Finsupp.single_apply, eq_comm]
        exact h1.symm.trans h2
      rw [htr]; split_ifs <;> simp
    intro h0
    have h1 := congrArg Matrix.det hEJEd
    rw [Matrix.det_mul, Matrix.det_mul, h0, mul_zero, Matrix.det_one] at h1
    exact zero_ne_one h1
  let F_scale : Matrix (Fin n) (Fin n) ℝ := Real.sqrt (c_lo / 2) • Ed
  have hF_det_ne : F_scale.det ≠ 0 := by
    simp only [F_scale, Matrix.det_smul]
    exact mul_ne_zero (pow_ne_zero _ (Real.sqrt_pos.mpr (by positivity)).ne') hEd_det_ne
  have hsum_F_lim := tendsto_shifted_real_gauss_lattice F_scale hF_det_ne 0
  have hzero_lim : Tendsto (fun t : ℝ =>
      (2 * C1 / (Real.pi * c_lo)) * t *
        (((t ^ ((n : ℝ) / 2) : ℝ) : ℂ) *
          ∑' v : Fin n → ℤ,
            cexp (-(Real.pi : ℂ) * (t : ℂ) *
              (((fun i => (v i : ℝ) + (0 : Fin n → ℝ) i) ⬝ᵥ
                (F_scaleᵀ * F_scale).mulVec (fun i => (v i : ℝ) + (0 : Fin n → ℝ) i) : ℝ) : ℂ))).re)
      (𝓝[>] 0) (𝓝 0) := by
    have ht0 : Tendsto (fun t : ℝ => (2 * C1 / (Real.pi * c_lo)) * t) (𝓝[>] 0) (𝓝 0) := by
      have h1 : Tendsto (fun t : ℝ => (2 * C1 / (Real.pi * c_lo)) * t) (𝓝[>] 0)
          (𝓝 ((2 * C1 / (Real.pi * c_lo)) * 0)) :=
        ((continuous_const_mul (2 * C1 / (Real.pi * c_lo))).tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
      simpa using h1
    have hre_lim := (Complex.continuous_re.tendsto _).comp hsum_F_lim
    simpa using ht0.mul hre_lim
  refine squeeze_zero_norm' ?_ hzero_lim
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
  rw [← mul_sub, norm_mul]
  have htn_norm : ‖((t ^ ((n : ℝ) / 2) : ℝ) : ℂ)‖ = t ^ ((n : ℝ) / 2) := by
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg ht.1.le _)]
  rw [htn_norm]
  -- Prepare summability of both series and the bounding real Gaussian series
  have hEd_quad : ∀ v : Fin n → ℤ,
      let y : K := ∑ i, (v i : ℚ) • b.traceDual i
      (fun i => (v i : ℝ)) ⬝ᵥ (Edᵀ * Ed).mulVec (fun i => (v i : ℝ)) =
        ∑ w : InfinitePlace K, (InfinitePlace.mult w : ℝ) * (w y) ^ 2 := by
    intro v
    have h1 := placeWeightDiag_quad eIdx b.traceDual (fun _ => 1) v
    have hdiag : placeWeightDiag eIdx (fun _ => (1 : ℝ)) = 1 := by
      ext r s; simp only [placeWeightDiag, Matrix.diagonal_apply, Matrix.one_apply]
      split_ifs <;> cases eIdx.symm r <;> rfl
    simpa [Ed, hdiag] using h1
  have hF_quad : ∀ v : Fin n → ℤ,
      let y : K := ∑ i, (v i : ℚ) • b.traceDual i
      (fun i => (v i : ℝ) + (0 : Fin n → ℝ) i) ⬝ᵥ
        (F_scaleᵀ * F_scale).mulVec (fun i => (v i : ℝ) + (0 : Fin n → ℝ) i) =
      (c_lo / 2) * ∑ w : InfinitePlace K, (InfinitePlace.mult w : ℝ) * (w y) ^ 2 := by
    intro v
    simp only [Pi.zero_apply, add_zero, F_scale, Matrix.transpose_smul, Matrix.smul_mul,
      Matrix.mul_smul, smul_smul, Real.mul_self_sqrt (by positivity : 0 ≤ c_lo / 2),
      Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, hEd_quad v]
  let g_dom : (Fin n → ℤ) → ℝ := fun v =>
    let y : K := ∑ i, (v i : ℚ) • b.traceDual i
    (2 * C1 / (Real.pi * c_lo)) * t *
      Real.exp (-(Real.pi * t * (c_lo / 2) * ∑ w : InfinitePlace K, (InfinitePlace.mult w : ℝ) * (w y) ^ 2))
  have hF_pos : ∀ x : Fin n → ℝ, x ≠ 0 → 0 < x ⬝ᵥ (F_scaleᵀ * F_scale).mulVec x := by
    intro x hx
    have hFx_ne : F_scale.mulVec x ≠ 0 := by
      intro h0; have h2 := congrArg F_scale⁻¹.mulVec h0
      rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul F_scale (isUnit_iff_ne_zero.mpr hF_det_ne),
        Matrix.one_mulVec, Matrix.mulVec_zero] at h2
      exact hx h2
    have hq : x ⬝ᵥ (F_scaleᵀ * F_scale).mulVec x = ∑ r : Fin n, (F_scale.mulVec x r) ^ 2 := by
      rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
      simp only [dotProduct, sq]
    rw [hq]
    obtain ⟨r0, hr0⟩ := Function.ne_iff.mp hFx_ne
    exact Finset.sum_pos' (fun r _ => sq_nonneg _) ⟨r0, Finset.mem_univ _, sq_pos_of_ne_zero hr0⟩
  have hsum_F_real : Summable fun v : Fin n → ℤ =>
      let y : K := ∑ i, (v i : ℚ) • b.traceDual i
      Real.exp (-(Real.pi * t * (c_lo / 2) * ∑ w : InfinitePlace K, (InfinitePlace.mult w : ℝ) * (w y) ^ 2)) := by
    obtain ⟨lam, hlam, hlb⟩ := posDef_quad_lower_bound hF_pos
    refine Summable.of_nonneg_of_le (fun _ => (Real.exp_pos _).le) (fun v => ?_)
      (summable_fin_prod_int (fun _ k => Real.exp (-(Real.pi * t * lam * (k : ℝ) ^ 2)))
        (fun _ _ => (Real.exp_pos _).le) (fun _ => summable_exp_neg_sq_int (by have := ht.1; positivity)))
    rw [← Real.exp_sum]
    apply Real.exp_le_exp.mpr
    have h1 : ∑ i : Fin n, -(Real.pi * t * lam * (v i : ℝ) ^ 2) =
        -(Real.pi * t * (lam * ∑ i : Fin n, (v i : ℝ) ^ 2)) := by
      rw [Finset.sum_neg_distrib, ← Finset.mul_sum]; ring
    rw [h1]
    have h2 := hlb (fun i => (v i : ℝ))
    have hfq := hF_quad v
    simp only [Pi.zero_apply, add_zero] at hfq
    rw [hfq] at h2
    have hpt : 0 ≤ Real.pi * t := by have := ht.1; positivity
    nlinarith
  have hg_dom_sum : Summable g_dom := hsum_F_real.mul_left _
  -- Pointwise norm bound on the difference of the two integrands
  have hpt_le : ∀ v : Fin n → ℤ,
      let y : K := ∑ i, (v i : ℚ) • b.traceDual i
      ‖cexp (-(Real.pi : ℂ) * ∑ w : InfinitePlace K,
            (((InfinitePlace.mult w : ℝ) * t / (t ^ 2 + 4 * (w γ) ^ 2) * (w y) ^ 2 : ℝ) : ℂ) -
          2 * (Real.pi : ℂ) * I * ∑ w : InfinitePlace K,
            (((InfinitePlace.mult w : ℝ) * (w γ) ^ 2 / (t ^ 2 + 4 * (w γ) ^ 2) *
              (w.embedding (γ⁻¹ * y ^ 2)).re : ℝ) : ℂ)) -
        cexp (-(Real.pi : ℂ) * ∑ w : InfinitePlace K,
            (((InfinitePlace.mult w : ℝ) * t / (t ^ 2 + 4 * (w γ) ^ 2) * (w y) ^ 2 : ℝ) : ℂ))‖ ≤
      g_dom v := fun v =>
    hecke_dual_phase_error_pt_le K hγ ht.1 ht.2 rfl hg_min_pos (fun w => hw_min w (Finset.mem_univ w))
      (hdual_int v)
  -- Summability of both dual series via `hR_ge` and `hsum_F_real`
  have hsum_real_dual : Summable fun v : Fin n → ℤ =>
      let y : K := ∑ i, (v i : ℚ) • b.traceDual i
      cexp (-(Real.pi : ℂ) * ∑ w : InfinitePlace K,
        (((InfinitePlace.mult w : ℝ) * t / (t ^ 2 + 4 * (w γ) ^ 2) * (w y) ^ 2 : ℝ) : ℂ)) := by
    refine Summable.of_norm_bounded hsum_F_real fun v => ?_
    dsimp only
    let y : K := ∑ i, (v i : ℚ) • b.traceDual i
    rw [← Complex.ofReal_sum, Complex.norm_exp, neg_mul, Complex.neg_re, Complex.re_ofReal_mul,
      Complex.ofReal_re]
    apply Real.exp_le_exp.mpr
    have hR_ge : c_lo / 2 * t * ∑ w : InfinitePlace K, (InfinitePlace.mult w : ℝ) * (w y) ^ 2 ≤
        ∑ w : InfinitePlace K, (InfinitePlace.mult w : ℝ) * t / (t ^ 2 + 4 * (w γ) ^ 2) * (w y) ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun w _ => ?_
      have hden_le : t ^ 2 + 4 * (w γ) ^ 2 ≤ M_hi := by
        have hmem : (w γ) ^ 2 ≤ ∑ w' : InfinitePlace K, (w' γ) ^ 2 :=
          Finset.single_le_sum (f := fun w' : InfinitePlace K => (w' γ) ^ 2)
            (fun _ _ => sq_nonneg _) (Finset.mem_univ w)
        have ht2 : t ^ 2 ≤ 1 := by nlinarith [ht.1, ht.2]
        dsimp only [M_hi]; linarith
      have hden_pos : 0 < t ^ 2 + 4 * (w γ) ^ 2 := by have := hwγ_pos w; positivity
      have hc_le : c_lo / 2 ≤ (t ^ 2 + 4 * (w γ) ^ 2)⁻¹ :=
        (by linarith [hc_lo_pos] : c_lo / 2 ≤ c_lo).trans (inv_anti₀ hden_pos hden_le)
      have hwy_nn : 0 ≤ (w y) ^ 2 := sq_nonneg _
      have hnn : 0 ≤ (InfinitePlace.mult w : ℝ) * t * (w y) ^ 2 := by have := ht.1; positivity
      calc c_lo / 2 * t * ((InfinitePlace.mult w : ℝ) * (w y) ^ 2)
          = (c_lo / 2) * ((InfinitePlace.mult w : ℝ) * t * (w y) ^ 2) := by ring
        _ ≤ (t ^ 2 + 4 * (w γ) ^ 2)⁻¹ * ((InfinitePlace.mult w : ℝ) * t * (w y) ^ 2) :=
            mul_le_mul_of_nonneg_right hc_le hnn
        _ = (InfinitePlace.mult w : ℝ) * t / (t ^ 2 + 4 * (w γ) ^ 2) * (w y) ^ 2 := by ring
    nlinarith [Real.pi_pos]
  have hsum_cplx_dual : Summable fun v : Fin n → ℤ =>
      let y : K := ∑ i, (v i : ℚ) • b.traceDual i
      cexp (-(Real.pi : ℂ) * ∑ w : InfinitePlace K,
          (((InfinitePlace.mult w : ℝ) * t / (t ^ 2 + 4 * (w γ) ^ 2) * (w y) ^ 2 : ℝ) : ℂ) -
        2 * (Real.pi : ℂ) * I * ∑ w : InfinitePlace K,
          (((InfinitePlace.mult w : ℝ) * (w γ) ^ 2 / (t ^ 2 + 4 * (w γ) ^ 2) *
            (w.embedding (γ⁻¹ * y ^ 2)).re : ℝ) : ℂ)) := by
    refine Summable.of_norm_bounded hsum_real_dual.norm fun v => le_of_eq ?_
    simp only [← Complex.ofReal_sum, Complex.norm_exp]
    congr 1
    rw [Complex.sub_re]
    have h2 : (2 * (Real.pi : ℂ) * I * (((∑ w : InfinitePlace K, (InfinitePlace.mult w : ℝ) * (w γ) ^ 2 /
        (t ^ 2 + 4 * (w γ) ^ 2) * (w.embedding (γ⁻¹ * (∑ i, (v i : ℚ) • b.traceDual i) ^ 2)).re) : ℝ) : ℂ)).re = 0 := by
      have : ∀ r : ℝ, (2 * (Real.pi : ℂ) * I * (r : ℂ)).re = 0 := fun r => by
        rw [show 2 * (Real.pi : ℂ) * I * (r : ℂ) = ((2 * Real.pi * r : ℝ) : ℂ) * I by push_cast; ring,
          Complex.mul_I_re, Complex.ofReal_im, neg_zero]
      exact this _
    rw [h2, sub_zero]
  rw [← hsum_cplx_dual.tsum_sub hsum_real_dual]
  have htsum_le := norm_tsum_le_tsum_norm (hsum_cplx_dual.sub hsum_real_dual).norm
  have hdom_le : (∑' v : Fin n → ℤ,
      ‖cexp (-(Real.pi : ℂ) * ∑ w : InfinitePlace K,
            (((InfinitePlace.mult w : ℝ) * t / (t ^ 2 + 4 * (w γ) ^ 2) *
              (w (∑ i, (v i : ℚ) • b.traceDual i)) ^ 2 : ℝ) : ℂ) -
          2 * (Real.pi : ℂ) * I * ∑ w : InfinitePlace K,
            (((InfinitePlace.mult w : ℝ) * (w γ) ^ 2 / (t ^ 2 + 4 * (w γ) ^ 2) *
              (w.embedding (γ⁻¹ * (∑ i, (v i : ℚ) • b.traceDual i) ^ 2)).re : ℝ) : ℂ)) -
        cexp (-(Real.pi : ℂ) * ∑ w : InfinitePlace K,
            (((InfinitePlace.mult w : ℝ) * t / (t ^ 2 + 4 * (w γ) ^ 2) *
              (w (∑ i, (v i : ℚ) • b.traceDual i)) ^ 2 : ℝ) : ℂ))‖) ≤ ∑' v, g_dom v :=
    Summable.tsum_le_tsum hpt_le (hsum_cplx_dual.sub hsum_real_dual).norm hg_dom_sum
  have hg_dom_eq : ∑' v : Fin n → ℤ, g_dom v =
      (2 * C1 / (Real.pi * c_lo)) * t *
        (∑' v : Fin n → ℤ, cexp (-(Real.pi : ℂ) * (t : ℂ) *
          (((fun i => (v i : ℝ) + (0 : Fin n → ℝ) i) ⬝ᵥ
            (F_scaleᵀ * F_scale).mulVec (fun i => (v i : ℝ) + (0 : Fin n → ℝ) i) : ℝ) : ℂ))).re := by
    simp only [g_dom, tsum_mul_left]
    congr 1
    have hterm_re : ∀ v : Fin n → ℤ,
        cexp (-(Real.pi : ℂ) * (t : ℂ) *
          (((fun i => (v i : ℝ) + (0 : Fin n → ℝ) i) ⬝ᵥ
            (F_scaleᵀ * F_scale).mulVec (fun i => (v i : ℝ) + (0 : Fin n → ℝ) i) : ℝ) : ℂ)) =
        ((Real.exp (-(Real.pi * t * (c_lo / 2) *
          ∑ w : InfinitePlace K, (InfinitePlace.mult w : ℝ) * (w (∑ i, (v i : ℚ) • b.traceDual i)) ^ 2)) : ℝ) : ℂ) := by
      intro v
      rw [hF_quad v, Complex.ofReal_exp]
      congr 1; push_cast; ring
    simp_rw [hterm_re, ← Complex.ofReal_tsum, Complex.ofReal_re]
  have hre_mul : (((t ^ ((n : ℝ) / 2) : ℝ) : ℂ) *
      ∑' v : Fin n → ℤ, cexp (-(Real.pi : ℂ) * (t : ℂ) *
        (((fun i => (v i : ℝ) + (0 : Fin n → ℝ) i) ⬝ᵥ
          (F_scaleᵀ * F_scale).mulVec (fun i => (v i : ℝ) + (0 : Fin n → ℝ) i) : ℝ) : ℂ))).re =
      t ^ ((n : ℝ) / 2) *
        (∑' v : Fin n → ℤ, cexp (-(Real.pi : ℂ) * (t : ℂ) *
          (((fun i => (v i : ℝ) + (0 : Fin n → ℝ) i) ⬝ᵥ
            (F_scaleᵀ * F_scale).mulVec (fun i => (v i : ℝ) + (0 : Fin n → ℝ) i) : ℝ) : ℂ))).re := by
    rw [Complex.re_ofReal_mul]
  rw [hre_mul]
  have hbound_tot := mul_le_mul_of_nonneg_left (htsum_le.trans hdom_le) (Real.rpow_nonneg ht.1.le ((n : ℝ) / 2))
  rw [hg_dom_eq] at hbound_tot
  calc t ^ ((n : ℝ) / 2) * ‖∑' (b_1 : Fin n → ℤ),
          ((let y := ∑ i, (b_1 i : ℚ) • b.traceDual i
            cexp (-(Real.pi : ℂ) * ∑ w : InfinitePlace K,
                (((InfinitePlace.mult w : ℝ) * t / (t ^ 2 + 4 * (w γ) ^ 2) * (w y) ^ 2 : ℝ) : ℂ) -
              2 * (Real.pi : ℂ) * I * ∑ w : InfinitePlace K,
                (((InfinitePlace.mult w : ℝ) * (w γ) ^ 2 / (t ^ 2 + 4 * (w γ) ^ 2) *
                  (w.embedding (γ⁻¹ * y ^ 2)).re : ℝ) : ℂ))) -
            (let y := ∑ i, (b_1 i : ℚ) • b.traceDual i
            cexp (-(Real.pi : ℂ) * ∑ w : InfinitePlace K,
                (((InfinitePlace.mult w : ℝ) * t / (t ^ 2 + 4 * (w γ) ^ 2) * (w y) ^ 2 : ℝ) : ℂ))))‖
      ≤ t ^ ((n : ℝ) / 2) * ((2 * C1 / (Real.pi * c_lo)) * t *
          (∑' v : Fin n → ℤ, cexp (-(Real.pi : ℂ) * (t : ℂ) *
            (((fun i => (v i : ℝ) + (0 : Fin n → ℝ) i) ⬝ᵥ
              (F_scaleᵀ * F_scale).mulVec (fun i => (v i : ℝ) + (0 : Fin n → ℝ) i) : ℝ) : ℂ))).re) := hbound_tot
    _ = (2 * C1 / (Real.pi * c_lo)) * t *
          (t ^ ((n : ℝ) / 2) *
            (∑' v : Fin n → ℤ, cexp (-(Real.pi : ℂ) * (t : ℂ) *
              (((fun i => (v i : ℝ) + (0 : Fin n → ℝ) i) ⬝ᵥ
                (F_scaleᵀ * F_scale).mulVec (fun i => (v i : ℝ) + (0 : Fin n → ℝ) i) : ℝ) : ℂ))).re) := by ring

/-- Membership in the inverse different `𝔇_K⁻¹ = {y ∈ K | ∀ x ∈ 𝓞 K, Tr_{K/ℚ}(y x) ∈ ℤ}`. -/
private def IsDualInt (K : Type*) [Field K] [NumberField K] (y : K) : Prop :=
  ∀ x : 𝓞 K, Algebra.trace ℚ K (y * (x : K)) ∈ Set.range (algebraMap ℤ ℚ)

/-- Finite quadratic Gauss average over `𝓞 K / C 𝓞 K` (written with `∑'` to avoid `Fintype` plumbing). -/
private noncomputable def gaussAvg (K : Type*) [Field K] [NumberField K]
    (γ : K) (C : ℕ) : ℂ :=
  ((C : ℂ) ^ (Module.finrank ℚ K))⁻¹ *
    ∑' x : 𝓞 K ⧸ Ideal.span {(C : 𝓞 K)},
      cexp (2 * (Real.pi : ℂ) * I *
        (((Algebra.trace ℚ K (γ * ((Quotient.out x : 𝓞 K) : K) ^ 2) : ℚ) : ℝ) : ℂ))

/-- Congruence invariance of `cexp (2π i Tr(γ x²))` modulo `C 𝓞 K` whenever `C * γ ∈ 𝓞 K`. -/
private lemma cexp_trace_quad_congr {K : Type*} [Field K] [NumberField K]
    {γ : K} {C : ℕ} (hCγ : ∃ g0 : 𝓞 K, (C : K) * γ = (g0 : K))
    {x y : 𝓞 K} (hxy : (x : 𝓞 K ⧸ Ideal.span {(C : 𝓞 K)}) = (y : 𝓞 K ⧸ Ideal.span {(C : 𝓞 K)})) :
    cexp (2 * (Real.pi : ℂ) * I * (((Algebra.trace ℚ K (γ * (x : K) ^ 2) : ℚ) : ℝ) : ℂ)) =
      cexp (2 * (Real.pi : ℂ) * I * (((Algebra.trace ℚ K (γ * (y : K) ^ 2) : ℚ) : ℝ) : ℂ)) := by
  obtain ⟨g0, hg0⟩ := hCγ
  rw [Ideal.Quotient.eq, Ideal.mem_span_singleton] at hxy
  obtain ⟨q, hq⟩ := hxy
  have hdiff_O : γ * (x : K) ^ 2 - γ * (y : K) ^ 2 = ((g0 * q * (x + y) : 𝓞 K) : K) := by
    have hxyK : (x : K) - (y : K) = (C : K) * (q : K) := by
      have := congrArg (algebraMap (𝓞 K) K) hq
      simpa using this
    calc γ * (x : K) ^ 2 - γ * (y : K) ^ 2
        = γ * ((x : K) - (y : K)) * ((x : K) + (y : K)) := by ring
      _ = ((C : K) * γ) * (q : K) * ((x : K) + (y : K)) := by rw [hxyK]; ring
      _ = ((g0 * q * (x + y) : 𝓞 K) : K) := by rw [hg0]; push_cast; ring
  have hint : ∃ m : ℤ, (Algebra.trace ℚ K (γ * (x : K) ^ 2) : ℚ) -
      (Algebra.trace ℚ K (γ * (y : K) ^ 2) : ℚ) = (m : ℚ) := by
    refine ⟨Algebra.trace ℤ (𝓞 K) (g0 * q * (x + y)), ?_⟩
    rw [← map_sub, hdiff_O]
    exact (Algebra.coe_trace_int (K := K) (g0 * q * (x + y))).symm
  obtain ⟨m, hm⟩ := hint
  have hcast : (((Algebra.trace ℚ K (γ * (x : K) ^ 2) : ℚ) : ℝ) : ℂ) =
      (((Algebra.trace ℚ K (γ * (y : K) ^ 2) : ℚ) : ℝ) : ℂ) + (m : ℂ) := by
    have h1 : (Algebra.trace ℚ K (γ * (x : K) ^ 2) : ℚ) =
        (Algebra.trace ℚ K (γ * (y : K) ^ 2) : ℚ) + (m : ℚ) := by linarith
    rw [h1]; push_cast; ring
  rw [hcast, mul_add, Complex.exp_add]
  have hm1 : cexp (2 * (Real.pi : ℂ) * I * (m : ℂ)) = 1 := by
    rw [show 2 * (Real.pi : ℂ) * I * (m : ℂ) = (m : ℂ) * (2 * (Real.pi : ℂ) * I) by ring]
    exact Complex.exp_int_mul_two_pi_mul_I m
  rw [hm1, mul_one]

/-- Hecke-Siegel Gauss-average evaluation theorem (and automatic nonvanishing) for any number field `K`. -/
private theorem hecke_siegel_gauss_avg (K : Type*) [Field K] [NumberField K]
    {γ : K} (hγ : γ ≠ 0) {C : ℕ} (hC : 0 < C)
    (hCγ : ∃ g0 : 𝓞 K, (C : K) * γ = (g0 : K))
    (hdual_int : ∀ y : K, IsDualInt K y →
      Algebra.trace ℚ K ((4 * γ)⁻¹ * y ^ 2) ∈ Set.range (algebraMap ℤ ℚ)) :
    gaussAvg K γ C =
      ((Real.sqrt ((discr K).natAbs : ℝ) : ℝ) : ℂ) *
      (((∏ w : InfinitePlace K, (2 * w γ) ^ InfinitePlace.mult w) : ℝ) : ℂ) *
      (∏ w : {w : InfinitePlace K // InfinitePlace.IsReal w},
        1 / (-(2 : ℂ) * I * ((w.1.embedding γ).re : ℂ)) ^ (1 / 2 : ℂ)) *
      (∏ w : {w : InfinitePlace K // InfinitePlace.IsComplex w},
        (((2 * w.1 γ)⁻¹ : ℝ) : ℂ)) := by
  let n : ℕ := Module.finrank ℚ K
  have hcard_idx : Fintype.card (PlaceIdx K) = n := by
    rw [Fintype.card_congr (placeIdxEquivEmb K), NumberField.Embeddings.card]
  let eIdx : PlaceIdx K ≃ Fin n := Fintype.equivOfCardEq (by rw [hcard_idx, Fintype.card_fin])
  have hcard_O : Fintype.card (Module.Free.ChooseBasisIndex ℤ (𝓞 K)) = n := by
    rw [← Module.finrank_eq_card_chooseBasisIndex, NumberField.RingOfIntegers.rank]
  let eO : Module.Free.ChooseBasisIndex ℤ (𝓞 K) ≃ Fin n :=
    Fintype.equivOfCardEq (by rw [hcard_O, Fintype.card_fin])
  let b : Module.Basis (Fin n) ℚ K := (NumberField.integralBasis K).reindex eO
  let bZ : Module.Basis (Fin n) ℤ (𝓞 K) := (NumberField.RingOfIntegers.basis K).reindex eO
  have hb_coe : ∀ i : Fin n, algebraMap (𝓞 K) K (bZ i) = b i := fun i => by
    simp [b, bZ, NumberField.integralBasis_apply]
  have hdual_v : ∀ v : Fin n → ℤ,
      Algebra.trace ℚ K ((4 * γ)⁻¹ * (∑ i, (v i : ℚ) • b.traceDual i) ^ 2) ∈ Set.range (algebraMap ℤ ℚ) := by
    intro v
    refine hdual_int _ ?_
    intro xO
    have hx_sum : (xO : K) = ∑ i : Fin n, ((bZ.repr xO i : ℤ) : ℚ) • b i := by
      have h1 := congrArg (algebraMap (𝓞 K) K) (bZ.sum_repr xO).symm
      rw [map_sum] at h1
      change (algebraMap (𝓞 K) K) xO = _
      rw [h1]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_zsmul, hb_coe, zsmul_eq_mul, Algebra.smul_def, map_intCast]
    rw [hx_sum]
    simp only [Finset.sum_mul, Finset.mul_sum, map_sum, Algebra.smul_mul_assoc,
      Algebra.mul_smul_comm, map_smul, smul_eq_mul]
    have htr : ∑ j : Fin n, ∑ i : Fin n, (bZ.repr xO j : ℚ) * ((v i : ℚ) *
        Algebra.trace ℚ K (b.traceDual i * b j)) =
        ∑ i : Fin n, ((v i * bZ.repr xO i : ℤ) : ℚ) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_eq_single i]
      · have h1 := b.traceDual_repr_apply (b.traceDual i) i
        rw [Module.Basis.repr_self, Algebra.traceForm_apply] at h1
        have h2 : Algebra.trace ℚ K (b.traceDual i * b i) = 1 := by simp [← h1]
        rw [h2]; push_cast; ring
      · intro j _ hji
        have h1 := b.traceDual_repr_apply (b.traceDual i) j
        rw [Module.Basis.repr_self, Algebra.traceForm_apply] at h1
        have h2 : Algebra.trace ℚ K (b.traceDual i * b j) = 0 := by
          simpa [Finsupp.single_apply, hji.symm] using h1.symm
        rw [h2]; ring
      · intro h; exact absurd (Finset.mem_univ i) h
    rw [htr]
    exact ⟨∑ i : Fin n, v i * bZ.repr xO i, by simp⟩
  -- 1. Compute RHS limit as `t → 0⁺` of `t^(n/2) * LHS_theta(t)` via `hecke_complex_theta_eq`!
  have hrhs_lim : Tendsto (fun t : ℝ =>
      ((t ^ ((n : ℝ) / 2) : ℝ) : ℂ) *
        ∑' u : Fin n → ℤ,
          let x : K := ∑ i, (u i : ℚ) • b i
          cexp (-((Real.pi : ℂ) * (t : ℂ) * (((∑ w : InfinitePlace K, (InfinitePlace.mult w : ℝ) * (w x) ^ 2) : ℝ) : ℂ)) +
            2 * (Real.pi : ℂ) * I * (((Algebra.trace ℚ K (γ * x ^ 2) : ℚ) : ℝ) : ℂ)))
      (𝓝[>] 0)
      (𝓝 ((((∏ w : InfinitePlace K, (2 * w γ) ^ InfinitePlace.mult w) : ℝ) : ℂ) *
        (∏ w : {w : InfinitePlace K // InfinitePlace.IsReal w},
          1 / (-(2 : ℂ) * I * ((w.1.embedding γ).re : ℂ)) ^ (1 / 2 : ℂ)) *
        (∏ w : {w : InfinitePlace K // InfinitePlace.IsComplex w},
          (((2 * w.1 γ)⁻¹ : ℝ) : ℂ)))) := by
    have hmain := tendsto_hecke_dual_real_main K eIdx eO rfl hγ
    have herr := tendsto_hecke_dual_phase_error K eIdx eO rfl hγ hdual_v
    have hdual_lim := herr.add hmain
    simp only [sub_add_cancel, zero_add] at hdual_lim
    -- Limit of the real-place prefactor product
    have hreal_pref : Tendsto (fun t : ℝ =>
        ∏ w : {w : InfinitePlace K // InfinitePlace.IsReal w},
          1 / ((t : ℂ) - 2 * I * ((w.1.embedding γ).re : ℂ)) ^ (1 / 2 : ℂ))
        (𝓝[>] 0)
        (𝓝 (∏ w : {w : InfinitePlace K // InfinitePlace.IsReal w},
          1 / (-(2 : ℂ) * I * ((w.1.embedding γ).re : ℂ)) ^ (1 / 2 : ℂ))) := by
      refine tendsto_finsetProd Finset.univ fun w _ => ?_
      have hre_ne : (w.1.embedding γ).re ≠ 0 := by
        intro h0
        have hγ0 : w.1.embedding γ = 0 := Complex.ext h0 (real_embedding_im_eq_zero w.2 γ)
        exact hγ ((map_eq_zero_iff w.1.embedding w.1.embedding.injective).mp hγ0)
      let z_lim : ℂ := -(2 : ℂ) * I * ((w.1.embedding γ).re : ℂ)
      have hz_slit : z_lim ∈ Complex.slitPlane := by
        right
        simp only [z_lim, neg_mul, Complex.neg_im, Complex.mul_im, Complex.mul_re,
          Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
          Complex.re_ofNat, Complex.im_ofNat]
        intro h0; apply hre_ne; linarith
      have hz_pow_ne : z_lim ^ (1 / 2 : ℂ) ≠ 0 := by
        rw [Ne, Complex.cpow_eq_zero_iff]
        intro ⟨h0, _⟩
        have hne : z_lim ≠ 0 := Complex.slitPlane_ne_zero hz_slit
        exact hne h0
      have hbase : Tendsto (fun t : ℝ => (t : ℂ) - 2 * I * ((w.1.embedding γ).re : ℂ)) (𝓝[>] 0) (𝓝 z_lim) := by
        have h0 : ((0 : ℝ) : ℂ) - 2 * I * ((w.1.embedding γ).re : ℂ) = z_lim := by simp [z_lim]
        rw [← h0]
        exact ((Complex.continuous_ofReal.sub continuous_const).continuousAt.tendsto).mono_left nhdsWithin_le_nhds
      have hpow := (continuousAt_cpow_const (b := (1 / 2 : ℂ)) hz_slit).tendsto.comp hbase
      exact tendsto_const_nhds.div hpow hz_pow_ne
    -- Limit of the complex-place prefactor product
    have hcplx_pref : Tendsto (fun t : ℝ =>
        ∏ w : {w : InfinitePlace K // InfinitePlace.IsComplex w},
          (((t ^ 2 + 4 * (w.1 γ) ^ 2) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ))
        (𝓝[>] 0)
        (𝓝 (∏ w : {w : InfinitePlace K // InfinitePlace.IsComplex w},
          (((2 * w.1 γ)⁻¹ : ℝ) : ℂ))) := by
      refine tendsto_finsetProd Finset.univ fun w _ => ?_
      refine Complex.continuous_ofReal.continuousAt.tendsto.comp ?_
      have hw_pos : 0 < w.1 γ := by
        rw [← InfinitePlace.norm_embedding_eq]
        exact norm_pos_iff.mpr (by intro h0; exact hγ ((map_eq_zero_iff _ w.1.embedding.injective).mp h0))
      have hbase : Tendsto (fun t : ℝ => t ^ 2 + 4 * (w.1 γ) ^ 2) (𝓝[>] 0) (𝓝 (4 * (w.1 γ) ^ 2)) := by
        have h0 : (0 : ℝ) ^ 2 + 4 * (w.1 γ) ^ 2 = 4 * (w.1 γ) ^ 2 := by ring
        have h1 : Tendsto (fun t : ℝ => t ^ 2 + 4 * (w.1 γ) ^ 2) (𝓝[>] 0)
            (𝓝 ((0 : ℝ) ^ 2 + 4 * (w.1 γ) ^ 2)) :=
          (((continuous_pow 2).tendsto (0 : ℝ)).add tendsto_const_nhds).mono_left nhdsWithin_le_nhds
        rwa [h0] at h1
      have hpos4 : 0 < 4 * (w.1 γ) ^ 2 := by positivity
      have hrp := (Real.continuousAt_rpow_const (4 * (w.1 γ) ^ 2) (-(1 / 2 : ℝ))
        (Or.inl hpos4.ne')).tendsto.comp hbase
      have hval : (4 * (w.1 γ) ^ 2) ^ (-(1 / 2 : ℝ)) = (2 * w.1 γ)⁻¹ := by
        have h4 : 4 * (w.1 γ) ^ 2 = (2 * w.1 γ) ^ (2 : ℕ) := by ring
        rw [h4, ← Real.rpow_natCast (2 * w.1 γ) 2, ← Real.rpow_mul (by positivity)]
        have hexp : ((2 : ℕ) : ℝ) * -(1 / 2 : ℝ) = (-1 : ℝ) := by norm_num
        rw [hexp, Real.rpow_neg_one]
      rwa [hval] at hrp
    have htot := ((tendsto_const_nhds (x := (((Real.sqrt ((discr K).natAbs : ℝ))⁻¹ : ℝ) : ℂ))).mul hreal_pref).mul hcplx_pref |>.mul hdual_lim
    have hlim_eq : (((Real.sqrt ((discr K).natAbs : ℝ))⁻¹ : ℝ) : ℂ) *
        (∏ w : {w : InfinitePlace K // InfinitePlace.IsReal w},
          1 / (-(2 : ℂ) * I * ((w.1.embedding γ).re : ℂ)) ^ (1 / 2 : ℂ)) *
        (∏ w : {w : InfinitePlace K // InfinitePlace.IsComplex w}, (((2 * w.1 γ)⁻¹ : ℝ) : ℂ)) *
        (((Real.sqrt ((discr K).natAbs : ℝ) *
          ∏ w : InfinitePlace K, (2 * w γ) ^ InfinitePlace.mult w) : ℝ) : ℂ) =
        (((∏ w : InfinitePlace K, (2 * w γ) ^ InfinitePlace.mult w) : ℝ) : ℂ) *
        (∏ w : {w : InfinitePlace K // InfinitePlace.IsReal w},
          1 / (-(2 : ℂ) * I * ((w.1.embedding γ).re : ℂ)) ^ (1 / 2 : ℂ)) *
        (∏ w : {w : InfinitePlace K // InfinitePlace.IsComplex w}, (((2 * w.1 γ)⁻¹ : ℝ) : ℂ)) := by
      have hsq_ne : (Real.sqrt ((discr K).natAbs : ℝ) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr
          (by exact_mod_cast Int.natAbs_pos.mpr (NumberField.discr_ne_zero K))).ne'
      push_cast
      field_simp [hsq_ne]
    rw [hlim_eq] at htot
    refine htot.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    rw [hecke_complex_theta_eq K eIdx eO hγ ht]
    ring
  -- 2. Compute LHS limit as `t → 0⁺` by splitting `u = r + C * q` (`r : Fin n → Fin C`, `q : Fin n → ℤ`)!
  let E : Matrix (Fin n) (Fin n) ℝ := embRealMatrix eIdx b
  have hE_det_sq : E.det ^ 2 = ((discr K).natAbs : ℝ) :=
    embRealMatrix_integralBasis_det_sq K eIdx eO
  have hE_det_abs : |E.det| = Real.sqrt ((discr K).natAbs : ℝ) := by
    rw [← Real.sqrt_sq_eq_abs, hE_det_sq]
  have hE_det_ne : E.det ≠ 0 := by
    intro h0; rw [h0, zero_pow two_ne_zero] at hE_det_sq
    have : (0 : ℝ) < ((discr K).natAbs : ℝ) := by
      exact_mod_cast Int.natAbs_pos.mpr (NumberField.discr_ne_zero K)
    linarith
  let EC : Matrix (Fin n) (Fin n) ℝ := (C : ℝ) • E
  have hEC_det_ne : EC.det ≠ 0 := by
    simp only [EC, Matrix.det_smul, Fintype.card_fin]
    exact mul_ne_zero (pow_ne_zero _ (Nat.cast_ne_zero.mpr hC.ne')) hE_det_ne
  have hEC_det_abs : |EC.det| = (C : ℝ) ^ n * Real.sqrt ((discr K).natAbs : ℝ) := by
    rw [Matrix.det_smul, Fintype.card_fin, abs_mul, abs_pow, abs_of_pos (Nat.cast_pos.mpr hC), hE_det_abs]
  -- Bijection `(Fin n → Fin C) × (Fin n → ℤ) ≃ (Fin n → ℤ)` via `u i = (r i : ℤ) + C * q i`
  let eSplit : (Fin n → Fin C) × (Fin n → ℤ) ≃ (Fin n → ℤ) :=
    { toFun := fun rq i => (rq.1 i : ℤ) + (C : ℤ) * rq.2 i
      invFun := fun u => (fun i => ⟨(u i % (C : ℤ)).toNat, by
          have hC' : (0 : ℤ) < (C : ℤ) := Int.natCast_pos.mpr hC
          have h1 := Int.emod_nonneg (u i) hC'.ne'
          have h2 := Int.emod_lt_of_pos (u i) hC'
          omega⟩,
        fun i => u i / (C : ℤ))
      left_inv := fun ⟨r, q⟩ => by
        have hC' : (0 : ℤ) < (C : ℤ) := Int.natCast_pos.mpr hC
        ext i
        · simp only [Int.add_mul_emod_self_left]
          have h1 : (r i : ℤ) % (C : ℤ) = (r i : ℤ) := Int.emod_eq_of_lt (Int.natCast_nonneg _) (by exact_mod_cast (r i).isLt)
          rw [h1]; simp
        · simp only [Int.add_mul_ediv_left _ _ hC'.ne']
          have h1 : (r i : ℤ) / (C : ℤ) = 0 := Int.ediv_eq_zero_of_lt (Int.natCast_nonneg _) (by exact_mod_cast (r i).isLt)
          omega
      right_inv := fun u => by
        have hC' : (0 : ℤ) < (C : ℤ) := Int.natCast_pos.mpr hC
        ext i
        have h1 := Int.emod_nonneg (u i) hC'.ne'
        have h2 : ((u i % (C : ℤ)).toNat : ℤ) = u i % (C : ℤ) := Int.toNat_of_nonneg h1
        dsimp only
        rw [h2, add_comm]
        exact Int.mul_ediv_add_emod (u i) (C : ℤ) }
  -- Bijection `(Fin n → Fin C) ≃ (𝓞 K ⧸ Ideal.span {(C : 𝓞 K)})` via `bZ`
  have hQuot_bij : Function.Bijective (fun r : Fin n → Fin C =>
      Ideal.Quotient.mk (Ideal.span {(C : 𝓞 K)}) (∑ i : Fin n, (r i : ℤ) • bZ i)) := by
    refine ⟨?_, ?_⟩
    · intro r₁ r₂ h
      rw [Ideal.Quotient.eq, Ideal.mem_span_singleton] at h
      obtain ⟨q, hq⟩ := h
      ext i
      have hrepr : ∀ r : Fin n → Fin C, bZ.repr (∑ j : Fin n, (r j : ℤ) • bZ j) i = (r i : ℤ) := by
        intro r
        rw [map_sum, Finsupp.coe_finsetSum, Finset.sum_apply, Finset.sum_eq_single i]
        · rw [map_zsmul, Module.Basis.repr_self, Finsupp.coe_smul, Pi.smul_apply,
            Finsupp.single_eq_same, smul_eq_mul, mul_one]
        · intro j _ hji
          rw [map_zsmul, Module.Basis.repr_self, Finsupp.coe_smul, Pi.smul_apply,
            Finsupp.single_eq_of_ne hji.symm, smul_eq_mul, mul_zero]
        · intro h; exact absurd (Finset.mem_univ i) h
      have hi := congrArg (fun z => bZ.repr z i) hq
      rw [map_sub, Finsupp.coe_sub, Pi.sub_apply, hrepr r₁, hrepr r₂] at hi
      have hCq : bZ.repr ((C : 𝓞 K) * q) i = (C : ℤ) * bZ.repr q i := by
        have : (C : 𝓞 K) * q = (C : ℤ) • q := by simp [zsmul_eq_mul]
        rw [this, map_zsmul]; simp
      rw [hCq] at hi
      have hlt1 : ((r₁ i : ℕ) : ℤ) < (C : ℤ) := Int.ofNat_lt.mpr (r₁ i).isLt
      have hlt2 : ((r₂ i : ℕ) : ℤ) < (C : ℤ) := Int.ofNat_lt.mpr (r₂ i).isLt
      have hm0 : bZ.repr q i = 0 := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have : bZ.repr q i ≤ -1 := by omega
          nlinarith
        · have : 1 ≤ bZ.repr q i := by omega
          nlinarith
      rw [hm0, mul_zero] at hi
      exact Int.ofNat.inj (sub_eq_zero.mp hi)
    · intro z
      let zO : 𝓞 K := Quotient.out z
      let r : Fin n → Fin C := fun i => ⟨(bZ.repr zO i % (C : ℤ)).toNat, by
        have hC' : (0 : ℤ) < (C : ℤ) := Int.natCast_pos.mpr hC
        have h1 := Int.emod_nonneg (bZ.repr zO i) hC'.ne'
        have h2 := Int.emod_lt_of_pos (bZ.repr zO i) hC'
        omega⟩
      refine ⟨r, ?_⟩
      rw [← Quotient.out_eq z]
      change Ideal.Quotient.mk (Ideal.span {(C : 𝓞 K)}) (∑ i : Fin n, (r i : ℤ) • bZ i) =
        Ideal.Quotient.mk (Ideal.span {(C : 𝓞 K)}) zO
      rw [Ideal.Quotient.eq, Ideal.mem_span_singleton]
      refine ⟨-(∑ i : Fin n, (bZ.repr zO i / (C : ℤ)) • bZ i), ?_⟩
      conv_lhs => rw [← bZ.sum_repr zO]
      rw [← Finset.sum_sub_distrib]
      have hmulC : (C : 𝓞 K) * -(∑ i : Fin n, (bZ.repr zO i / (C : ℤ)) • bZ i) =
          ∑ i : Fin n, (-(C : ℤ) * (bZ.repr zO i / (C : ℤ))) • bZ i := by
        rw [mul_neg, Finset.mul_sum, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp [zsmul_eq_mul]; ring
      rw [hmulC]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← sub_smul]
      congr 1
      have hC' : (0 : ℤ) < (C : ℤ) := Int.natCast_pos.mpr hC
      have h1 := Int.emod_nonneg (bZ.repr zO i) hC'.ne'
      have h2 : (r i : ℤ) = bZ.repr zO i % (C : ℤ) := Int.toNat_of_nonneg h1
      rw [h2]
      have h3 := Int.mul_ediv_add_emod (bZ.repr zO i) (C : ℤ)
      linarith
  let eQuot : (Fin n → Fin C) ≃ (𝓞 K ⧸ Ideal.span {(C : 𝓞 K)}) :=
    Equiv.ofBijective _ hQuot_bij
  -- Express `t^(n/2) * LHS_theta(t)` as a finite sum over `r : Fin n → Fin C` of shifted real Gaussian sums!
  have hlhs_split : ∀ t : ℝ, 0 < t →
      ((t ^ ((n : ℝ) / 2) : ℝ) : ℂ) *
        (∑' u : Fin n → ℤ,
          let x : K := ∑ i, (u i : ℚ) • b i
          cexp (-((Real.pi : ℂ) * (t : ℂ) * (((∑ w : InfinitePlace K, (InfinitePlace.mult w : ℝ) * (w x) ^ 2) : ℝ) : ℂ)) +
            2 * (Real.pi : ℂ) * I * (((Algebra.trace ℚ K (γ * x ^ 2) : ℚ) : ℝ) : ℂ))) =
      ∑ r : Fin n → Fin C,
        cexp (2 * (Real.pi : ℂ) * I * (((Algebra.trace ℚ K (γ * ((∑ i, (r i : ℤ) • bZ i : 𝓞 K) : K) ^ 2) : ℚ) : ℝ) : ℂ)) *
        (((t ^ ((n : ℝ) / 2) : ℝ) : ℂ) *
          ∑' q : Fin n → ℤ,
            cexp (-(Real.pi : ℂ) * (t : ℂ) *
              (((fun i => (q i : ℝ) + ((r i : ℝ) / (C : ℝ))) ⬝ᵥ
                (ECᵀ * EC).mulVec (fun i => (q i : ℝ) + ((r i : ℝ) / (C : ℝ))) : ℝ) : ℂ))) := by
    intro t ht
    let Ec : Matrix (Fin n) (Fin n) ℂ := E.map (algebraMap ℝ ℂ)
    let Z : Matrix (Fin n) (Fin n) ℂ := Ecᵀ * heckeComplexBlock eIdx γ t * Ec
    obtain ⟨_, hZp, _⟩ := hecke_complex_gram_props eIdx eO γ ht
    have hsum_u : Summable fun u : Fin n → ℤ =>
        let x : K := ∑ i, (u i : ℚ) • b i
        cexp (-((Real.pi : ℂ) * (t : ℂ) * (((∑ w : InfinitePlace K, (InfinitePlace.mult w : ℝ) * (w x) ^ 2) : ℝ) : ℂ)) +
          2 * (Real.pi : ℂ) * I * (((Algebra.trace ℚ K (γ * x ^ 2) : ℚ) : ℝ) : ℂ)) := by
      have hs0 := summable_complex_gauss_nd hZp 0
      simp only [dotProduct_zero, mul_zero, sub_zero] at hs0
      exact hs0.congr fun u => congrArg cexp (cquad_hecke_complex_lat eIdx b γ t u)
    have hsum_e : Summable fun rq : (Fin n → Fin C) × (Fin n → ℤ) =>
        let x : K := ∑ i, (eSplit rq i : ℚ) • b i
        cexp (-((Real.pi : ℂ) * (t : ℂ) * (((∑ w : InfinitePlace K, (InfinitePlace.mult w : ℝ) * (w x) ^ 2) : ℝ) : ℂ)) +
          2 * (Real.pi : ℂ) * I * (((Algebra.trace ℚ K (γ * x ^ 2) : ℚ) : ℝ) : ℂ)) :=
      hsum_u.comp_injective eSplit.injective
    rw [← eSplit.tsum_eq, hsum_e.tsum_prod, tsum_fintype, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [mul_comm (cexp _), mul_assoc ((t ^ ((n : ℝ) / 2) : ℝ) : ℂ), ← tsum_mul_right]
    congr 1
    refine tsum_congr fun q => ?_
    have hx_O : (∑ i : Fin n, ((eSplit (r, q) i : ℚ) • b i)) =
        (((∑ i : Fin n, (r i : ℤ) • bZ i) + (C : 𝓞 K) * (∑ i : Fin n, (q i : ℤ) • bZ i) : 𝓞 K) : K) := by
      push_cast
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [eSplit, Equiv.coe_fn_mk, hb_coe, Algebra.smul_def, map_intCast, map_natCast,
        eq_intCast]
      push_cast; ring
    have hphase_eq : cexp (2 * (Real.pi : ℂ) * I *
          (((Algebra.trace ℚ K (γ * (∑ i : Fin n, (eSplit (r, q) i : ℚ) • b i) ^ 2) : ℚ) : ℝ) : ℂ)) =
        cexp (2 * (Real.pi : ℂ) * I *
          (((Algebra.trace ℚ K (γ * ((∑ i, (r i : ℤ) • bZ i : 𝓞 K) : K) ^ 2) : ℚ) : ℝ) : ℂ)) := by
      rw [hx_O]
      refine cexp_trace_quad_congr hCγ ?_
      rw [Ideal.Quotient.eq, Ideal.mem_span_singleton]
      exact ⟨∑ i, (q i : ℤ) • bZ i, by ring⟩
    have hquad_eq : ∑ w : InfinitePlace K, (InfinitePlace.mult w : ℝ) *
          (w (∑ i : Fin n, (eSplit (r, q) i : ℚ) • b i)) ^ 2 =
        (fun i => (q i : ℝ) + (r i : ℝ) / (C : ℝ)) ⬝ᵥ
          (ECᵀ * EC).mulVec (fun i => (q i : ℝ) + (r i : ℝ) / (C : ℝ)) := by
      have h1 := placeWeightDiag_quad eIdx b (fun _ => 1) (eSplit (r, q))
      have hdiag : placeWeightDiag eIdx (fun _ => (1 : ℝ)) = 1 := by
        ext r0 s0; simp only [placeWeightDiag, Matrix.diagonal_apply, Matrix.one_apply]
        split_ifs <;> cases eIdx.symm r0 <;> rfl
      simp only [hdiag, mul_one] at h1
      rw [← h1]
      have hvec : (fun i : Fin n => (eSplit (r, q) i : ℝ)) =
          (C : ℝ) • (fun i => (q i : ℝ) + (r i : ℝ) / (C : ℝ)) := by
        ext i
        have hC_ne : (C : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hC.ne'
        simp only [eSplit, Equiv.coe_fn_mk, Pi.smul_apply, smul_eq_mul]
        push_cast; field_simp [hC_ne]; ring
      rw [hvec]
      simp only [EC, Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.mulVec_smul,
        Matrix.smul_mulVec, dotProduct_smul, smul_dotProduct, smul_eq_mul]
      ring
    rw [Complex.exp_add, hphase_eq, hquad_eq]
    congr 1; congr 1; ring
  have hlhs_lim : Tendsto (fun t : ℝ =>
      ((t ^ ((n : ℝ) / 2) : ℝ) : ℂ) *
        ∑' u : Fin n → ℤ,
          let x : K := ∑ i, (u i : ℚ) • b i
          cexp (-((Real.pi : ℂ) * (t : ℂ) * (((∑ w : InfinitePlace K, (InfinitePlace.mult w : ℝ) * (w x) ^ 2) : ℝ) : ℂ)) +
            2 * (Real.pi : ℂ) * I * (((Algebra.trace ℚ K (γ * x ^ 2) : ℚ) : ℝ) : ℂ)))
      (𝓝[>] 0)
      (𝓝 ((((Real.sqrt ((discr K).natAbs : ℝ))⁻¹ : ℝ) : ℂ) * gaussAvg K γ C)) := by
    have hsum_tend := tendsto_finsetSum Finset.univ fun (r : Fin n → Fin C) _ =>
      (tendsto_shifted_real_gauss_lattice EC hEC_det_ne (fun i => (r i : ℝ) / (C : ℝ))).const_mul
        (cexp (2 * (Real.pi : ℂ) * I *
          (((Algebra.trace ℚ K (γ * ((∑ i, (r i : ℤ) • bZ i : 𝓞 K) : K) ^ 2) : ℚ) : ℝ) : ℂ)))
    have hval_eq : (∑ r : Fin n → Fin C,
        cexp (2 * (Real.pi : ℂ) * I *
          (((Algebra.trace ℚ K (γ * ((∑ i, (r i : ℤ) • bZ i : 𝓞 K) : K) ^ 2) : ℚ) : ℝ) : ℂ)) *
        ((|EC.det|⁻¹ : ℝ) : ℂ)) =
        (((Real.sqrt ((discr K).natAbs : ℝ))⁻¹ : ℝ) : ℂ) * gaussAvg K γ C := by
      rw [← Finset.sum_mul, hEC_det_abs, mul_inv, Complex.ofReal_mul]
      simp only [gaussAvg]
      have hsum_equiv : (∑ r : Fin n → Fin C,
          cexp (2 * (Real.pi : ℂ) * I *
            (((Algebra.trace ℚ K (γ * ((∑ i, (r i : ℤ) • bZ i : 𝓞 K) : K) ^ 2) : ℚ) : ℝ) : ℂ))) =
          ∑' z : 𝓞 K ⧸ Ideal.span {(C : 𝓞 K)},
            cexp (2 * (Real.pi : ℂ) * I *
              (((Algebra.trace ℚ K (γ * ((Quotient.out z : 𝓞 K) : K) ^ 2) : ℚ) : ℝ) : ℂ)) := by
        have hts : (∑' r : Fin n → Fin C,
            cexp (2 * (Real.pi : ℂ) * I *
              (((Algebra.trace ℚ K (γ * ((∑ i, (r i : ℤ) • bZ i : 𝓞 K) : K) ^ 2) : ℚ) : ℝ) : ℂ))) =
            ∑ r : Fin n → Fin C,
              cexp (2 * (Real.pi : ℂ) * I *
                (((Algebra.trace ℚ K (γ * ((∑ i, (r i : ℤ) • bZ i : 𝓞 K) : K) ^ 2) : ℚ) : ℝ) : ℂ)) :=
          tsum_fintype _
        rw [← hts, ← eQuot.tsum_eq]
        refine tsum_congr fun r => ?_
        refine cexp_trace_quad_congr hCγ ?_
        have hq : Ideal.Quotient.mk (Ideal.span {(C : 𝓞 K)}) (∑ i : Fin n, (r i : ℤ) • bZ i) =
            Ideal.Quotient.mk (Ideal.span {(C : 𝓞 K)}) (Quotient.out (eQuot r)) :=
          (Quotient.out_eq (eQuot r)).symm
        exact hq
      rw [hsum_equiv]
      push_cast; ring
    rw [hval_eq] at hsum_tend
    refine hsum_tend.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact (hlhs_split t ht).symm
  -- 3. Equate the two limits and multiply by `√|D_K|`!
  have heq_lim := tendsto_nhds_unique hlhs_lim hrhs_lim
  have hsq_pos : 0 < Real.sqrt ((discr K).natAbs : ℝ) :=
    Real.sqrt_pos.mpr (by exact_mod_cast Int.natAbs_pos.mpr (NumberField.discr_ne_zero K))
  have hmul := congrArg (((Real.sqrt ((discr K).natAbs : ℝ) : ℝ) : ℂ) * ·) heq_lim
  rw [← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ hsq_pos.ne', Complex.ofReal_one, one_mul] at hmul
  rw [hmul]; ring

/-- Positive-real scaling invariance of the real-place phase factor in Hecke-Siegel's formula. -/
private lemma hecke_real_phase_pos_mul {r lam : ℝ} (hr : r ≠ 0) (hlam : 0 < lam) :
    (1 / (-(2 : ℂ) * I * ((lam * r : ℝ) : ℂ)) ^ (1 / 2 : ℂ)) * ((lam ^ (1 / 2 : ℝ) : ℝ) : ℂ) =
      1 / (-(2 : ℂ) * I * (r : ℂ)) ^ (1 / 2 : ℂ) := by
  have hz_ne : -(2 : ℂ) * I * (r : ℂ) ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero (by norm_num) I_ne_zero) (Complex.ofReal_ne_zero.mpr hr)
  have hlam_ne : (lam : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hlam.ne'
  have hprod_ne : -(2 : ℂ) * I * ((lam * r : ℝ) : ℂ) ≠ 0 := by
    rw [Complex.ofReal_mul]
    have : -(2 : ℂ) * I * ((lam : ℂ) * (r : ℂ)) = (lam : ℂ) * (-(2 : ℂ) * I * (r : ℂ)) := by ring
    rw [this]; exact mul_ne_zero hlam_ne hz_ne
  have hpow : (-(2 : ℂ) * I * ((lam * r : ℝ) : ℂ)) ^ (1 / 2 : ℂ) =
      ((lam ^ (1 / 2 : ℝ) : ℝ) : ℂ) * (-(2 : ℂ) * I * (r : ℂ)) ^ (1 / 2 : ℂ) := by
    have hrew : -(2 : ℂ) * I * ((lam * r : ℝ) : ℂ) = (lam : ℂ) * (-(2 : ℂ) * I * (r : ℂ)) := by
      push_cast; ring
    rw [Complex.cpow_def_of_ne_zero hprod_ne, Complex.ofReal_cpow hlam.le,
      Complex.cpow_def_of_ne_zero hlam_ne, Complex.cpow_def_of_ne_zero hz_ne, hrew,
      Complex.log_ofReal_mul hlam hz_ne, Complex.ofReal_log hlam.le, add_mul, Complex.exp_add]
    simp
  have hlam_pow_ne : ((lam ^ (1 / 2 : ℝ) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos hlam _).ne'
  have hz_pow_ne : (-(2 : ℂ) * I * (r : ℂ)) ^ (1 / 2 : ℂ) ≠ 0 := by
    rw [Ne, Complex.cpow_eq_zero_iff]; intro ⟨h0, _⟩; exact hz_ne h0
  rw [hpow]
  field_simp [hlam_pow_ne, hz_pow_ne]

/-- **4-Term Gauss Average Ratio Identity**:
When `d` is totally positive and all four `γ ∈ {a γ₀, d γ₀, γ₀, a d γ₀}` satisfy the
Hecke-Siegel integrality and dual-integrality conditions,
`gaussAvg K (a * γ₀) C * gaussAvg K (d * γ₀) C = gaussAvg K γ₀ C * gaussAvg K (a * d * γ₀) C ≠ 0`. -/
private theorem four_term_gauss_ratio (K : Type*) [Field K] [NumberField K]
    {a d γ₀ : K} (ha : a ≠ 0) (hd : d ≠ 0) (hγ₀ : γ₀ ≠ 0)
    (hd_pos : ∀ v : K →+* ℝ, 0 < v d)
    {C : ℕ} (hC : 0 < C)
    (hC1 : ∃ g0 : 𝓞 K, (C : K) * (a * γ₀) = (g0 : K))
    (hC2 : ∃ g0 : 𝓞 K, (C : K) * (d * γ₀) = (g0 : K))
    (hC3 : ∃ g0 : 𝓞 K, (C : K) * γ₀ = (g0 : K))
    (hC4 : ∃ g0 : 𝓞 K, (C : K) * (a * d * γ₀) = (g0 : K))
    (hD1 : ∀ y : K, IsDualInt K y →
      Algebra.trace ℚ K ((4 * (a * γ₀))⁻¹ * y ^ 2) ∈ Set.range (algebraMap ℤ ℚ))
    (hD2 : ∀ y : K, IsDualInt K y →
      Algebra.trace ℚ K ((4 * (d * γ₀))⁻¹ * y ^ 2) ∈ Set.range (algebraMap ℤ ℚ))
    (hD3 : ∀ y : K, IsDualInt K y →
      Algebra.trace ℚ K ((4 * γ₀)⁻¹ * y ^ 2) ∈ Set.range (algebraMap ℤ ℚ))
    (hD4 : ∀ y : K, IsDualInt K y →
      Algebra.trace ℚ K ((4 * (a * d * γ₀))⁻¹ * y ^ 2) ∈ Set.range (algebraMap ℤ ℚ)) :
    gaussAvg K (a * γ₀) C * gaussAvg K (d * γ₀) C =
      gaussAvg K γ₀ C * gaussAvg K (a * d * γ₀) C ∧
      gaussAvg K γ₀ C ≠ 0 ∧ gaussAvg K (a * d * γ₀) C ≠ 0 := by
  have h1 := hecke_siegel_gauss_avg K (mul_ne_zero ha hγ₀) hC hC1 hD1
  have h2 := hecke_siegel_gauss_avg K (mul_ne_zero hd hγ₀) hC hC2 hD2
  have h3 := hecke_siegel_gauss_avg K hγ₀ hC hC3 hD3
  have h4 := hecke_siegel_gauss_avg K (mul_ne_zero (mul_ne_zero ha hd) hγ₀) hC hC4 hD4
  have hreal_d_pos : ∀ w : {w : InfinitePlace K // InfinitePlace.IsReal w},
      0 < (w.1.embedding d).re := by
    intro w
    let v : K →+* ℝ :=
      { toFun := fun x => (w.1.embedding x).re
        map_one' := by simp
        map_mul' := fun x y => by
          rw [map_mul, Complex.mul_re, real_embedding_im_eq_zero w.2 x,
            real_embedding_im_eq_zero w.2 y]; ring
        map_zero' := by simp
        map_add' := fun x y => by rw [map_add, Complex.add_re] }
    exact hd_pos v
  have hreal_scale : ∀ (z : K), z ≠ 0 →
      (∏ w : {w : InfinitePlace K // InfinitePlace.IsReal w},
          1 / (-(2 : ℂ) * I * ((w.1.embedding (d * z)).re : ℂ)) ^ (1 / 2 : ℂ)) *
        (∏ w : {w : InfinitePlace K // InfinitePlace.IsReal w},
          (((w.1.embedding d).re ^ (1 / 2 : ℝ) : ℝ) : ℂ)) =
      ∏ w : {w : InfinitePlace K // InfinitePlace.IsReal w},
        1 / (-(2 : ℂ) * I * ((w.1.embedding z).re : ℂ)) ^ (1 / 2 : ℂ) := by
    intro z hz
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun w _ => ?_
    have hmul_re : (w.1.embedding (d * z)).re = (w.1.embedding d).re * (w.1.embedding z).re := by
      rw [map_mul, Complex.mul_re, real_embedding_im_eq_zero w.2 d,
        real_embedding_im_eq_zero w.2 z]; ring
    have hz_re_ne : (w.1.embedding z).re ≠ 0 := by
      intro h0
      have hz0 : w.1.embedding z = 0 := Complex.ext h0 (real_embedding_im_eq_zero w.2 z)
      exact hz ((map_eq_zero_iff w.1.embedding w.1.embedding.injective).mp hz0)
    rw [hmul_re]
    exact hecke_real_phase_pos_mul hz_re_ne (hreal_d_pos w)
  -- Nonvanishing of `gaussAvg` for any `z ≠ 0` satisfying `hecke_siegel_gauss_avg`
  have hne_rhs : ∀ z : K, z ≠ 0 →
      ((Real.sqrt ((discr K).natAbs : ℝ) : ℝ) : ℂ) *
      (((∏ w : InfinitePlace K, (2 * w z) ^ InfinitePlace.mult w) : ℝ) : ℂ) *
      (∏ w : {w : InfinitePlace K // InfinitePlace.IsReal w},
        1 / (-(2 : ℂ) * I * ((w.1.embedding z).re : ℂ)) ^ (1 / 2 : ℂ)) *
      (∏ w : {w : InfinitePlace K // InfinitePlace.IsComplex w},
        (((2 * w.1 z)⁻¹ : ℝ) : ℂ)) ≠ 0 := by
    intro z hz
    have hsq : ((Real.sqrt ((discr K).natAbs : ℝ) : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr
        (by exact_mod_cast Int.natAbs_pos.mpr (NumberField.discr_ne_zero K))).ne'
    have hw_pos : ∀ w : InfinitePlace K, 0 < w z := fun w => by
      rw [← InfinitePlace.norm_embedding_eq]
      exact norm_pos_iff.mpr (by intro h0; exact hz ((map_eq_zero_iff _ w.embedding.injective).mp h0))
    have hnorm : (((∏ w : InfinitePlace K, (2 * w z) ^ InfinitePlace.mult w) : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Finset.prod_pos fun w _ => pow_pos (by have := hw_pos w; positivity) _).ne'
    have hreal : (∏ w : {w : InfinitePlace K // InfinitePlace.IsReal w},
        1 / (-(2 : ℂ) * I * ((w.1.embedding z).re : ℂ)) ^ (1 / 2 : ℂ)) ≠ 0 := by
      refine Finset.prod_ne_zero_iff.mpr fun w _ => ?_
      have hre_ne : (w.1.embedding z).re ≠ 0 := by
        intro h0
        have hz0 : w.1.embedding z = 0 := Complex.ext h0 (real_embedding_im_eq_zero w.2 z)
        exact hz ((map_eq_zero_iff w.1.embedding w.1.embedding.injective).mp hz0)
      have hne : -(2 : ℂ) * I * ((w.1.embedding z).re : ℂ) ≠ 0 :=
        mul_ne_zero (mul_ne_zero (by norm_num) I_ne_zero) (Complex.ofReal_ne_zero.mpr hre_ne)
      exact one_div_ne_zero (by rw [Ne, Complex.cpow_eq_zero_iff]; intro ⟨h0, _⟩; exact hne h0)
    have hcplx : (∏ w : {w : InfinitePlace K // InfinitePlace.IsComplex w},
        (((2 * w.1 z)⁻¹ : ℝ) : ℂ)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun w _ =>
        Complex.ofReal_ne_zero.mpr (inv_ne_zero (by have := hw_pos w.1; positivity))
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero hsq hnorm) hreal) hcplx
  refine ⟨?_, h3 ▸ hne_rhs γ₀ hγ₀, h4 ▸ hne_rhs (a * d * γ₀) (mul_ne_zero (mul_ne_zero ha hd) hγ₀)⟩
  rw [h1, h2, h3, h4]
  -- Cancel the 4-term products component-by-component!
  have hnorm_eq :
      (∏ w : InfinitePlace K, (2 * w (a * γ₀)) ^ InfinitePlace.mult w) *
        (∏ w : InfinitePlace K, (2 * w (d * γ₀)) ^ InfinitePlace.mult w) =
      (∏ w : InfinitePlace K, (2 * w γ₀) ^ InfinitePlace.mult w) *
        (∏ w : InfinitePlace K, (2 * w (a * d * γ₀)) ^ InfinitePlace.mult w) := by
    rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun w _ => ?_
    simp only [map_mul, ← mul_pow]; congr 1; ring
  have hcplx_eq :
      (∏ w : {w : InfinitePlace K // InfinitePlace.IsComplex w}, (((2 * w.1 (a * γ₀))⁻¹ : ℝ) : ℂ)) *
        (∏ w : {w : InfinitePlace K // InfinitePlace.IsComplex w}, (((2 * w.1 (d * γ₀))⁻¹ : ℝ) : ℂ)) =
      (∏ w : {w : InfinitePlace K // InfinitePlace.IsComplex w}, (((2 * w.1 γ₀)⁻¹ : ℝ) : ℂ)) *
        (∏ w : {w : InfinitePlace K // InfinitePlace.IsComplex w}, (((2 * w.1 (a * d * γ₀))⁻¹ : ℝ) : ℂ)) := by
    rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun w _ => ?_
    simp only [map_mul, ← Complex.ofReal_mul, ← mul_inv]; congr 2; ring
  have hP_ne : (∏ w : {w : InfinitePlace K // InfinitePlace.IsReal w},
      (((w.1.embedding d).re ^ (1 / 2 : ℝ) : ℝ) : ℂ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun w _ =>
      Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos (hreal_d_pos w) _).ne'
  have hreal_eq :
      (∏ w : {w : InfinitePlace K // InfinitePlace.IsReal w},
          1 / (-(2 : ℂ) * I * ((w.1.embedding (a * γ₀)).re : ℂ)) ^ (1 / 2 : ℂ)) *
        (∏ w : {w : InfinitePlace K // InfinitePlace.IsReal w},
          1 / (-(2 : ℂ) * I * ((w.1.embedding (d * γ₀)).re : ℂ)) ^ (1 / 2 : ℂ)) =
      (∏ w : {w : InfinitePlace K // InfinitePlace.IsReal w},
          1 / (-(2 : ℂ) * I * ((w.1.embedding γ₀).re : ℂ)) ^ (1 / 2 : ℂ)) *
        (∏ w : {w : InfinitePlace K // InfinitePlace.IsReal w},
          1 / (-(2 : ℂ) * I * ((w.1.embedding (a * d * γ₀)).re : ℂ)) ^ (1 / 2 : ℂ)) := by
    apply mul_right_cancel₀ hP_ne
    have h1' := hreal_scale γ₀ hγ₀
    have h2' := hreal_scale (a * γ₀) (mul_ne_zero ha hγ₀)
    have hrew : a * d * γ₀ = d * (a * γ₀) := by ring
    rw [hrew]
    calc (∏ w : {w : InfinitePlace K // InfinitePlace.IsReal w},
              1 / (-(2 : ℂ) * I * ((w.1.embedding (a * γ₀)).re : ℂ)) ^ (1 / 2 : ℂ)) *
            (∏ w : {w : InfinitePlace K // InfinitePlace.IsReal w},
              1 / (-(2 : ℂ) * I * ((w.1.embedding (d * γ₀)).re : ℂ)) ^ (1 / 2 : ℂ)) *
            (∏ w : {w : InfinitePlace K // InfinitePlace.IsReal w},
              (((w.1.embedding d).re ^ (1 / 2 : ℝ) : ℝ) : ℂ))
        = (∏ w : {w : InfinitePlace K // InfinitePlace.IsReal w},
              1 / (-(2 : ℂ) * I * ((w.1.embedding (a * γ₀)).re : ℂ)) ^ (1 / 2 : ℂ)) *
            (∏ w : {w : InfinitePlace K // InfinitePlace.IsReal w},
              1 / (-(2 : ℂ) * I * ((w.1.embedding γ₀).re : ℂ)) ^ (1 / 2 : ℂ)) := by
          rw [mul_assoc, h1']
      _ = (∏ w : {w : InfinitePlace K // InfinitePlace.IsReal w},
              1 / (-(2 : ℂ) * I * ((w.1.embedding γ₀).re : ℂ)) ^ (1 / 2 : ℂ)) *
            (∏ w : {w : InfinitePlace K // InfinitePlace.IsReal w},
              1 / (-(2 : ℂ) * I * ((w.1.embedding (d * (a * γ₀))).re : ℂ)) ^ (1 / 2 : ℂ)) *
            (∏ w : {w : InfinitePlace K // InfinitePlace.IsReal w},
              (((w.1.embedding d).re ^ (1 / 2 : ℝ) : ℝ) : ℂ)) := by
          rw [mul_assoc, h2', mul_comm]
  have hnorm_eq_c :
      (((∏ w : InfinitePlace K, (2 * w (a * γ₀)) ^ InfinitePlace.mult w) : ℝ) : ℂ) *
        (((∏ w : InfinitePlace K, (2 * w (d * γ₀)) ^ InfinitePlace.mult w) : ℝ) : ℂ) =
      (((∏ w : InfinitePlace K, (2 * w γ₀) ^ InfinitePlace.mult w) : ℝ) : ℂ) *
        (((∏ w : InfinitePlace K, (2 * w (a * d * γ₀)) ^ InfinitePlace.mult w) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, hnorm_eq]
  linear_combination
    (((Real.sqrt ((discr K).natAbs : ℝ) : ℝ) : ℂ) ^ 2 *
      ((∏ w : {w : InfinitePlace K // InfinitePlace.IsReal w},
          1 / (-(2 : ℂ) * I * ((w.1.embedding (a * γ₀)).re : ℂ)) ^ (1 / 2 : ℂ)) *
        (∏ w : {w : InfinitePlace K // InfinitePlace.IsReal w},
          1 / (-(2 : ℂ) * I * ((w.1.embedding (d * γ₀)).re : ℂ)) ^ (1 / 2 : ℂ))) *
      ((∏ w : {w : InfinitePlace K // InfinitePlace.IsComplex w}, (((2 * w.1 (a * γ₀))⁻¹ : ℝ) : ℂ)) *
        (∏ w : {w : InfinitePlace K // InfinitePlace.IsComplex w}, (((2 * w.1 (d * γ₀))⁻¹ : ℝ) : ℂ)))) *
      hnorm_eq_c +
    (((Real.sqrt ((discr K).natAbs : ℝ) : ℝ) : ℂ) ^ 2 *
      ((((∏ w : InfinitePlace K, (2 * w γ₀) ^ InfinitePlace.mult w) : ℝ) : ℂ) *
        (((∏ w : InfinitePlace K, (2 * w (a * d * γ₀)) ^ InfinitePlace.mult w) : ℝ) : ℂ)) *
      ((∏ w : {w : InfinitePlace K // InfinitePlace.IsComplex w}, (((2 * w.1 (a * γ₀))⁻¹ : ℝ) : ℂ)) *
        (∏ w : {w : InfinitePlace K // InfinitePlace.IsComplex w}, (((2 * w.1 (d * γ₀))⁻¹ : ℝ) : ℂ)))) *
      hreal_eq +
    (((Real.sqrt ((discr K).natAbs : ℝ) : ℝ) : ℂ) ^ 2 *
      ((((∏ w : InfinitePlace K, (2 * w γ₀) ^ InfinitePlace.mult w) : ℝ) : ℂ) *
        (((∏ w : InfinitePlace K, (2 * w (a * d * γ₀)) ^ InfinitePlace.mult w) : ℝ) : ℂ)) *
      ((∏ w : {w : InfinitePlace K // InfinitePlace.IsReal w},
          1 / (-(2 : ℂ) * I * ((w.1.embedding γ₀).re : ℂ)) ^ (1 / 2 : ℂ)) *
        (∏ w : {w : InfinitePlace K // InfinitePlace.IsReal w},
          1 / (-(2 : ℂ) * I * ((w.1.embedding (a * d * γ₀)).re : ℂ)) ^ (1 / 2 : ℂ)))) *
      hcplx_eq

/-- Cramer's rule on the integral trace matrix: `((discr K : ℤ) : K) * y ∈ 𝓞 K`
for every `y` in the inverse different (`IsDualInt K y`). -/
private lemma discr_mul_mem_ringOfIntegers (K : Type*) [Field K] [NumberField K]
    {y : K} (hy : IsDualInt K y) :
    ∃ z : 𝓞 K, ((discr K : ℤ) : K) * y = (z : K) := by
  let b := NumberField.integralBasis K
  let bZ := NumberField.RingOfIntegers.basis K
  let ι := Module.Free.ChooseBasisIndex ℤ (𝓞 K)
  let T : Matrix ι ι ℤ := Algebra.traceMatrix ℤ bZ
  have hT_det : T.det = discr K := rfl
  have hT_rat : T.map (algebraMap ℤ ℚ) = Algebra.traceMatrix ℚ b := by
    ext i j
    simp only [T, Matrix.map_apply, Algebra.traceMatrix_apply, Algebra.traceForm_apply]
    change ((Algebra.trace ℤ (𝓞 K) (bZ i * bZ j) : ℤ) : ℚ) = Algebra.trace ℚ K (b i * b j)
    have h1 := Algebra.coe_trace_int (K := K) (bZ i * bZ j)
    simpa [b, bZ, NumberField.integralBasis_apply] using h1
  let c_vec : ι → ℤ := fun i => (hy (bZ i)).choose
  have hc_spec : ∀ i : ι, (c_vec i : ℚ) = Algebra.trace ℚ K (y * b i) := fun i => by
    have h := (hy (bZ i)).choose_spec
    simpa [c_vec, b, bZ, NumberField.integralBasis_apply] using h
  let a_vec : ι → ℤ := T.adjugate.mulVec c_vec
  refine ⟨∑ j : ι, a_vec j • bZ j, ?_⟩
  have hT_eq : (Algebra.traceMatrix ℚ b).mulVec (fun j => b.repr y j) = fun i => (c_vec i : ℚ) := by
    ext i
    rw [hc_spec i]
    conv_rhs => rw [← b.sum_repr y]
    simp only [Matrix.mulVec, dotProduct, Algebra.traceMatrix_apply, Algebra.traceForm_apply,
      Finset.sum_mul, map_sum, Algebra.smul_mul_assoc, map_smul, smul_eq_mul]
    refine Finset.sum_congr rfl fun j _ => by rw [mul_comm (b i) (b j)]; ring
  have hdet_mul : ∀ j : ι, (discr K : ℚ) * b.repr y j = (a_vec j : ℚ) := by
    have h1 : (T.adjugate.map (algebraMap ℤ ℚ)).mulVec ((Algebra.traceMatrix ℚ b).mulVec (fun j => b.repr y j)) =
        (discr K : ℚ) • (fun j => b.repr y j) := by
      rw [Matrix.mulVec_mulVec, ← hT_rat, ← Matrix.map_mul, Matrix.adjugate_mul, hT_det]
      ext j
      simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Pi.smul_apply, smul_eq_mul]
      rw [Finset.sum_eq_single j]
      · simp
      · intro k _ hkj; simp [hkj.symm]
      · intro h; exact absurd (Finset.mem_univ j) h
    have h2 : (T.adjugate.map (algebraMap ℤ ℚ)).mulVec (fun i => (c_vec i : ℚ)) =
        fun j => (a_vec j : ℚ) := by
      ext j
      simp [a_vec, Matrix.mulVec, dotProduct]
    rw [hT_eq, h2] at h1
    intro j
    exact (congrFun h1 j).symm
  conv_lhs => rw [← b.sum_repr y]
  rw [Finset.mul_sum]
  change _ = (algebraMap (𝓞 K) K) (∑ j : ι, a_vec j • bZ j)
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hcoe : (algebraMap (𝓞 K) K) (a_vec j • bZ j) = (a_vec j : ℚ) • b j := by
    rw [map_zsmul, zsmul_eq_mul, Algebra.smul_def, map_intCast]
    simp [b, bZ, NumberField.integralBasis_apply]
  rw [hcoe, ← hdet_mul j, mul_smul, Algebra.smul_def, Algebra.smul_def, map_intCast]

/- ### Section 2: CRT Factorization, Local Gauss Averages, and Odd-Prime Hensel Lifting -/

/-- Local quadratic Gauss average modulo `p^e` weighted by a CRT idempotent `u : 𝓞 K`. -/
private noncomputable def localGaussAvg (K : Type*) [Field K] [NumberField K]
    (γ : K) (p : HeightOneSpectrum (𝓞 K)) (e : ℕ) (u : 𝓞 K) : ℂ :=
  ((Ideal.absNorm (p.asIdeal ^ e) : ℂ))⁻¹ *
    ∑' x : 𝓞 K ⧸ p.asIdeal ^ e,
      cexp (2 * (Real.pi : ℂ) * I *
        (((Algebra.trace ℚ K (γ * (u : K) * ((Quotient.out x : 𝓞 K) : K) ^ 2) : ℚ) : ℝ) : ℂ))

/-- Finiteness of `𝓞 K ⧸ I` for any nonzero ideal `I` of `𝓞 K`. -/
private lemma ringOfInt_quot_finite {K : Type*} [Field K] [NumberField K]
    {I : Ideal (𝓞 K)} (hI : I ≠ ⊥) : Finite (𝓞 K ⧸ I) :=
  Nat.finite_of_card_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr hI)

/-- Order comparison on `WithZero.exp : ℤ → WithZero (Multiplicative ℤ)`. -/
private lemma withZero_exp_le_iff {a b : ℤ} :
    WithZero.exp a ≤ WithZero.exp b ↔ a ≤ b := by
  exact WithZero.exp_le_exp

/-- Strict order comparison on `WithZero.exp : ℤ → WithZero (Multiplicative ℤ)`. -/
private lemma withZero_exp_lt_iff {a b : ℤ} :
    WithZero.exp a < WithZero.exp b ↔ a < b := by
  exact WithZero.exp_lt_exp

/-- If `x * x = 1` in `WithZero (Multiplicative ℤ)`, then `x = 1`. -/
private lemma withZero_mul_self_eq_one {x : WithZero (Multiplicative ℤ)} (hx : x * x = 1) :
    x = 1 := by
  have hne : x ≠ 0 := fun h0 => by rw [h0, zero_mul] at hx; exact zero_ne_one hx
  obtain ⟨m, hm⟩ := WithZero.ne_zero_iff_exists.mp hne
  let k : ℤ := Multiplicative.toAdd m
  have hk : WithZero.exp k = x := hm
  rw [← hk] at hx ⊢
  have h0 : WithZero.exp (k + k) = WithZero.exp (0 : ℤ) := by
    rw [WithZero.exp_add, hx]; rfl
  have hk0 : k + k = 0 := WithZero.exp_injective h0
  have : k = 0 := by omega
  rw [this]; rfl

/-- Valuation of `algebraMap K (p.adicCompletion K) k` equals `p.valuation K k`. -/
private lemma valued_algebraMap_adicCompletion {K : Type*} [Field K] [NumberField K]
    (p : HeightOneSpectrum (𝓞 K)) (k : K) :
    Valued.v (algebraMap K (p.adicCompletion K) k) = p.valuation K k :=
  p.valuedAdicCompletion_eq_valuation' k

/-- Any ideal not contained in a maximal prime `p.asIdeal` is coprime to `p.asIdeal`. -/
private lemma isCoprime_of_not_le_maximal {K : Type*} [Field K] [NumberField K]
    (p : HeightOneSpectrum (𝓞 K)) {I : Ideal (𝓞 K)} (h : ¬ I ≤ p.asIdeal) :
    IsCoprime I p.asIdeal := by
  rw [Ideal.isCoprime_iff_sup_eq]
  by_contra hne
  have heq : p.asIdeal = I ⊔ p.asIdeal := p.isMaximal.eq_of_le hne le_sup_right
  exact h (heq ▸ le_sup_left)

/-- Distinct height-one prime ideals of `𝓞 K` have coprime powers. -/
private lemma heightOneSpectrum_pow_isCoprime {K : Type*} [Field K] [NumberField K]
    {p q : HeightOneSpectrum (𝓞 K)} (hpq : p ≠ q) (a b : ℕ) :
    IsCoprime (p.asIdeal ^ a) (q.asIdeal ^ b) := by
  have hcop : IsCoprime p.asIdeal q.asIdeal := by
    refine isCoprime_of_not_le_maximal q fun hpq_le => ?_
    have hne : p.asIdeal ≠ q.asIdeal := fun h => hpq (HeightOneSpectrum.ext h)
    exact hne (p.isMaximal.eq_of_le q.isMaximal.ne_top hpq_le)
  exact hcop.pow

/-- Exact prime-power factorization of `Ideal.span {(C : 𝓞 K)}` for `C > 0`. -/
private lemma span_nat_factorization (K : Type*) [Field K] [NumberField K]
    {C : ℕ} (hC : 0 < C) :
    let I : Ideal (𝓞 K) := Ideal.span {(C : 𝓞 K)}
    ∃ (P : Finset (HeightOneSpectrum (𝓞 K))) (e : HeightOneSpectrum (𝓞 K) → ℕ),
      (∀ p ∈ P, 1 ≤ e p) ∧
      (∀ p ∉ P, e p = 0) ∧
      I = ∏ p ∈ P, p.asIdeal ^ e p ∧
      I = ⨅ p : P, p.1.asIdeal ^ e p.1 ∧
      (∀ p : HeightOneSpectrum (𝓞 K), p.valuation K (C : K) = WithZero.exp (-(e p : ℤ))) ∧
      (∏ p ∈ P, Ideal.absNorm (p.asIdeal ^ e p)) = C ^ Module.finrank ℚ K := by
  intro I
  have hC0 : (C : 𝓞 K) ≠ 0 := Nat.cast_ne_zero.mpr hC.ne'
  have hI0 : I ≠ 0 := mt Ideal.span_singleton_eq_bot.mp hC0
  let e : HeightOneSpectrum (𝓞 K) → ℕ := fun p =>
    (Associates.mk p.asIdeal).count (Associates.mk I).factors
  have hsupp : Function.mulSupport (fun p : HeightOneSpectrum (𝓞 K) => p.maxPowDividing I) =
      {p | 1 ≤ e p} := by
    ext p
    simp only [Function.mem_mulSupport, Set.mem_ofPred_eq, IsDedekindDomain.HeightOneSpectrum.maxPowDividing, e]
    constructor
    · intro h
      by_contra h0
      have he0 : (Associates.mk p.asIdeal).count (Associates.mk I).factors = 0 := by omega
      rw [he0, pow_zero, Ideal.one_eq_top] at h
      exact h rfl
    · intro h heq
      have hpow : p.asIdeal ^ (Associates.mk p.asIdeal).count (Associates.mk I).factors ≤ p.asIdeal :=
        Ideal.pow_le_self (by omega)
      rw [heq, Ideal.one_eq_top] at hpow
      exact p.isMaximal.ne_top (top_le_iff.mp hpow)
  have hfin : {p : HeightOneSpectrum (𝓞 K) | 1 ≤ e p}.Finite := by
    rw [← hsupp]
    exact Ideal.hasFiniteMulSupport hI0
  let P : Finset (HeightOneSpectrum (𝓞 K)) := hfin.toFinset
  have hP_mem : ∀ p, p ∈ P ↔ 1 ≤ e p := fun p => hfin.mem_toFinset
  have hI_prod : I = ∏ p ∈ P, p.asIdeal ^ e p := by
    have hfp := Ideal.finprod_heightOneSpectrum_factorization hI0
    rw [← hfp, finprod_eq_prod_of_mulSupport_subset _ (s := P)]
    · refine Finset.prod_congr rfl fun p _ => rfl
    · intro p hp; rw [hsupp] at hp; exact (hP_mem p).mpr hp
  have hcop : Pairwise (Function.onFun IsCoprime fun p : P => p.1.asIdeal ^ e p.1) := by
    intro p q hpq
    exact heightOneSpectrum_pow_isCoprime (fun h => hpq (Subtype.ext h)) _ _
  have hI_iInf : I = ⨅ p : P, p.1.asIdeal ^ e p.1 := by
    rw [hI_prod]
    have h1 := Ideal.prod_eq_iInf_of_pairwise_isCoprime (s := P) (J := fun p => p.asIdeal ^ e p)
      (fun p _ q _ hpq => heightOneSpectrum_pow_isCoprime hpq _ _)
    rw [h1]
    ext x
    simp only [Ideal.mem_iInf, Subtype.forall]
  have hval : ∀ p : HeightOneSpectrum (𝓞 K), p.valuation K (C : K) = WithZero.exp (-(e p : ℤ)) := by
    intro p
    have hcoe : (C : K) = algebraMap (𝓞 K) K (C : 𝓞 K) := by simp
    rw [hcoe, p.valuation_of_algebraMap, p.intValuation_if_neg hC0]
  have hnorm : (∏ p ∈ P, Ideal.absNorm (p.asIdeal ^ e p)) = C ^ Module.finrank ℚ K := by
    rw [← map_prod, ← hI_prod]
    simp only [I, Ideal.absNorm_span_natCast, NumberField.RingOfIntegers.rank]
  exact ⟨P, e, fun p hp => (hP_mem p).mp hp, fun p hp => by have := mt (hP_mem p).mpr hp; omega,
    hI_prod, hI_iInf, hval, hnorm⟩

/-- Existence of CRT idempotents `u p : 𝓞 K` for a finite set of prime powers `p^{e p}`. -/
private lemma exists_crt_idempotents (K : Type*) [Field K] [NumberField K]
    (P : Finset (HeightOneSpectrum (𝓞 K))) (e : HeightOneSpectrum (𝓞 K) → ℕ) :
    ∃ u : HeightOneSpectrum (𝓞 K) → 𝓞 K,
      (∀ p ∈ P, u p - 1 ∈ p.asIdeal ^ e p) ∧
      (∀ p ∈ P, ∀ q ∈ P, q ≠ p → u p ∈ q.asIdeal ^ e q) := by
  have hcop : Pairwise (Function.onFun IsCoprime fun q : P => q.1.asIdeal ^ e q.1) := fun p q hpq =>
    heightOneSpectrum_pow_isCoprime (fun h => hpq (Subtype.ext h)) _ _
  have hex : ∀ p : P, ∃ r : 𝓞 K, (r - 1 ∈ p.1.asIdeal ^ e p.1) ∧
      ∀ q : P, q ≠ p → r ∈ q.1.asIdeal ^ e q.1 := by
    intro p
    obtain ⟨r, hr⟩ := Ideal.exists_forall_sub_mem_ideal hcop (fun q : P => if q = p then (1 : 𝓞 K) else 0)
    refine ⟨r, ?_, fun q hqp => ?_⟩
    · simpa using hr p
    · simpa [hqp] using hr q
  classical
  refine ⟨fun p => if hp : p ∈ P then (hex ⟨p, hp⟩).choose else 0, fun p hp => ?_, fun p hp q hq hqp => ?_⟩
  · simp only [dif_pos hp]; exact (hex ⟨p, hp⟩).choose_spec.1
  · simp only [dif_pos hp]; exact (hex ⟨p, hp⟩).choose_spec.2 ⟨q, hq⟩ (fun h => hqp (congrArg Subtype.val h))

/-- Congruence invariance of a single local Gauss summand modulo `p^e`. -/
private lemma local_cexp_congr {K : Type*} [Field K] [NumberField K]
    {γ : K} {C : ℕ} (hCγ : ∃ g0 : 𝓞 K, (C : K) * γ = (g0 : K))
    {P : Finset (HeightOneSpectrum (𝓞 K))} {e : HeightOneSpectrum (𝓞 K) → ℕ}
    {u : HeightOneSpectrum (𝓞 K) → 𝓞 K}
    (hI_iInf : Ideal.span {(C : 𝓞 K)} = ⨅ q : P, q.1.asIdeal ^ e q.1)
    (hu_zero : ∀ p ∈ P, ∀ q ∈ P, q ≠ p → u p ∈ q.asIdeal ^ e q)
    {p : HeightOneSpectrum (𝓞 K)} (hp : p ∈ P)
    {x y : 𝓞 K} (hxy : x - y ∈ p.asIdeal ^ e p) :
    cexp (2 * (Real.pi : ℂ) * I * (((Algebra.trace ℚ K (γ * (u p : K) * (x : K) ^ 2) : ℚ) : ℝ) : ℂ)) =
      cexp (2 * (Real.pi : ℂ) * I * (((Algebra.trace ℚ K (γ * (u p : K) * (y : K) ^ 2) : ℚ) : ℝ) : ℂ)) := by
  obtain ⟨g0, hg0⟩ := hCγ
  have hmemI : u p * (x - y) ∈ Ideal.span {(C : 𝓞 K)} := by
    rw [hI_iInf, Ideal.mem_iInf]
    rintro ⟨q, hq⟩
    by_cases hqp : q = p
    · subst hqp; exact Ideal.mul_mem_left _ _ hxy
    · exact Ideal.mul_mem_right _ _ (hu_zero p hp q hq hqp)
  rw [Ideal.mem_span_singleton] at hmemI
  obtain ⟨r, hr⟩ := hmemI
  have hdiff_O : γ * (u p : K) * (x : K) ^ 2 - γ * (u p : K) * (y : K) ^ 2 =
      ((g0 * r * (x + y) : 𝓞 K) : K) := by
    have hrK : (u p : K) * ((x : K) - (y : K)) = (C : K) * (r : K) := by
      have := congrArg (algebraMap (𝓞 K) K) hr
      simpa using this
    calc γ * (u p : K) * (x : K) ^ 2 - γ * (u p : K) * (y : K) ^ 2
        = γ * ((u p : K) * ((x : K) - (y : K))) * ((x : K) + (y : K)) := by ring
      _ = ((C : K) * γ) * (r : K) * ((x : K) + (y : K)) := by rw [hrK]; ring
      _ = ((g0 * r * (x + y) : 𝓞 K) : K) := by rw [hg0]; push_cast; ring
  have hint : (Algebra.trace ℚ K (γ * (u p : K) * (x : K) ^ 2) : ℚ) -
      (Algebra.trace ℚ K (γ * (u p : K) * (y : K) ^ 2) : ℚ) =
      ((Algebra.trace ℤ (𝓞 K) (g0 * r * (x + y)) : ℤ) : ℚ) := by
    rw [← map_sub, hdiff_O]
    exact (Algebra.coe_trace_int (K := K) (g0 * r * (x + y))).symm
  let m : ℤ := Algebra.trace ℤ (𝓞 K) (g0 * r * (x + y))
  have hcast : (((Algebra.trace ℚ K (γ * (u p : K) * (x : K) ^ 2) : ℚ) : ℝ) : ℂ) =
      (((Algebra.trace ℚ K (γ * (u p : K) * (y : K) ^ 2) : ℚ) : ℝ) : ℂ) + (m : ℂ) := by
    have h1 : (Algebra.trace ℚ K (γ * (u p : K) * (x : K) ^ 2) : ℚ) =
        (Algebra.trace ℚ K (γ * (u p : K) * (y : K) ^ 2) : ℚ) + (m : ℚ) := by linarith
    rw [h1]; push_cast; ring
  rw [hcast, mul_add, Complex.exp_add]
  have hm1 : cexp (2 * (Real.pi : ℂ) * I * (m : ℂ)) = 1 := by
    rw [show 2 * (Real.pi : ℂ) * I * (m : ℂ) = (m : ℂ) * (2 * (Real.pi : ℂ) * I) by ring]
    exact Complex.exp_int_mul_two_pi_mul_I m
  rw [hm1, mul_one]

/-- Chinese Remainder Theorem factorization of `gaussAvg K γ C` into prime-power `localGaussAvg`s. -/
private theorem gaussAvg_eq_prod_local (K : Type*) [Field K] [NumberField K]
    {γ : K} {C : ℕ} (_hC : 0 < C)
    (hCγ : ∃ g0 : 𝓞 K, (C : K) * γ = (g0 : K))
    {P : Finset (HeightOneSpectrum (𝓞 K))} {e : HeightOneSpectrum (𝓞 K) → ℕ}
    {u : HeightOneSpectrum (𝓞 K) → 𝓞 K}
    (hI_iInf : Ideal.span {(C : 𝓞 K)} = ⨅ q : P, q.1.asIdeal ^ e q.1)
    (hnorm : (∏ p ∈ P, Ideal.absNorm (p.asIdeal ^ e p)) = C ^ Module.finrank ℚ K)
    (hu_one : ∀ p ∈ P, u p - 1 ∈ p.asIdeal ^ e p)
    (hu_zero : ∀ p ∈ P, ∀ q ∈ P, q ≠ p → u p ∈ q.asIdeal ^ e q) :
    gaussAvg K γ C = ∏ p ∈ P, localGaussAvg K γ p (e p) (u p) := by
  have hcop : Pairwise (Function.onFun IsCoprime fun q : P => q.1.asIdeal ^ e q.1) := fun p q hpq =>
    heightOneSpectrum_pow_isCoprime (fun h => hpq (Subtype.ext h)) _ _
  let eCRT : (𝓞 K ⧸ Ideal.span {(C : 𝓞 K)}) ≃ (∀ q : P, 𝓞 K ⧸ q.1.asIdeal ^ e q.1) :=
    (Ideal.quotEquivOfEq hI_iInf).toEquiv.trans
      (Ideal.quotientInfRingEquivPiQuotient (fun q : P => q.1.asIdeal ^ e q.1) hcop).toEquiv
  have hfin_q : ∀ q : P, Finite (𝓞 K ⧸ q.1.asIdeal ^ e q.1) := fun q =>
    ringOfInt_quot_finite (pow_ne_zero _ q.1.ne_bot)
  let ft_q : ∀ q : P, Fintype (𝓞 K ⧸ q.1.asIdeal ^ e q.1) := fun q =>
    @Fintype.ofFinite _ (hfin_q q)
  have htsum_eq : (∑' z : 𝓞 K ⧸ Ideal.span {(C : 𝓞 K)},
      cexp (2 * (Real.pi : ℂ) * I *
        (((Algebra.trace ℚ K (γ * ((Quotient.out z : 𝓞 K) : K) ^ 2) : ℚ) : ℝ) : ℂ))) =
      ∏ p ∈ P, ∑' x : 𝓞 K ⧸ p.asIdeal ^ e p,
        cexp (2 * (Real.pi : ℂ) * I *
          (((Algebra.trace ℚ K (γ * (u p : K) * ((Quotient.out x : 𝓞 K) : K) ^ 2) : ℚ) : ℝ) : ℂ)) := by
    rw [← eCRT.symm.tsum_eq]
    have hpt : ∀ tuple : (∀ q : P, 𝓞 K ⧸ q.1.asIdeal ^ e q.1),
        cexp (2 * (Real.pi : ℂ) * I *
          (((Algebra.trace ℚ K (γ * ((Quotient.out (eCRT.symm tuple) : 𝓞 K) : K) ^ 2) : ℚ) : ℝ) : ℂ)) =
        ∏ q : P, cexp (2 * (Real.pi : ℂ) * I *
          (((Algebra.trace ℚ K (γ * (u q.1 : K) * ((Quotient.out (tuple q) : 𝓞 K) : K) ^ 2) : ℚ) : ℝ) : ℂ)) := by
      intro tuple
      let xSum : 𝓞 K := ∑ q : P, u q.1 * Quotient.out (tuple q)
      have hxSum_eq : (Ideal.Quotient.mk (Ideal.span {(C : 𝓞 K)}) xSum) =
          Ideal.Quotient.mk (Ideal.span {(C : 𝓞 K)}) (Quotient.out (eCRT.symm tuple)) := by
        rw [Ideal.Quotient.mk_out]
        apply eCRT.injective
        rw [Equiv.apply_symm_apply]
        ext q
        change Ideal.Quotient.mk (q.1.asIdeal ^ e q.1) xSum = tuple q
        rw [← Ideal.Quotient.mk_out (tuple q), Ideal.Quotient.eq]
        have hsplit : xSum - Quotient.out (tuple q) =
            (u q.1 - 1) * Quotient.out (tuple q) +
            ∑ r ∈ Finset.univ.erase q, u r.1 * Quotient.out (tuple r) := by
          have h1 := Finset.add_sum_erase Finset.univ (fun r : P => u r.1 * Quotient.out (tuple r))
            (Finset.mem_univ q)
          dsimp only [xSum]
          rw [← h1]; ring
        rw [hsplit]
        refine Ideal.add_mem _ (Ideal.mul_mem_right _ _ (hu_one q.1 q.2)) ?_
        refine Ideal.sum_mem _ fun r hr => ?_
        have hrq : q.1 ≠ r.1 := fun h => (Finset.ne_of_mem_erase hr) (Subtype.ext h.symm)
        exact Ideal.mul_mem_right _ _ (hu_zero r.1 r.2 q.1 q.2 hrq)
      rw [← cexp_trace_quad_congr hCγ hxSum_eq]
      -- Show `xSum^2 ≡ ∑ q, u q * (out (tuple q))^2 (mod C 𝓞 K)`
      have hsq_mod : xSum ^ 2 - ∑ q : P, u q.1 * (Quotient.out (tuple q)) ^ 2 ∈ Ideal.span {(C : 𝓞 K)} := by
        rw [hI_iInf, Ideal.mem_iInf]
        intro q
        have hx_mod : xSum - Quotient.out (tuple q) ∈ q.1.asIdeal ^ e q.1 := by
          have h1 := congrArg (fun z => eCRT z q) hxSum_eq
          rw [Ideal.Quotient.mk_out, Equiv.apply_symm_apply] at h1
          change Ideal.Quotient.mk (q.1.asIdeal ^ e q.1) xSum = tuple q at h1
          rw [← Ideal.Quotient.mk_out (tuple q), Ideal.Quotient.eq] at h1
          exact h1
        have hsum_mod : (∑ r : P, u r.1 * (Quotient.out (tuple r)) ^ 2) - (Quotient.out (tuple q)) ^ 2 ∈
            q.1.asIdeal ^ e q.1 := by
          have h1 := Finset.add_sum_erase Finset.univ
            (fun r : P => u r.1 * (Quotient.out (tuple r)) ^ 2) (Finset.mem_univ q)
          have hrew : (∑ r : P, u r.1 * (Quotient.out (tuple r)) ^ 2) - (Quotient.out (tuple q)) ^ 2 =
              (u q.1 - 1) * (Quotient.out (tuple q)) ^ 2 +
              ∑ r ∈ Finset.univ.erase q, u r.1 * (Quotient.out (tuple r)) ^ 2 := by
            rw [← h1]; ring
          rw [hrew]
          refine Ideal.add_mem _ (Ideal.mul_mem_right _ _ (hu_one q.1 q.2)) ?_
          refine Ideal.sum_mem _ fun r hr => ?_
          have hrq : q.1 ≠ r.1 := fun h => (Finset.ne_of_mem_erase hr) (Subtype.ext h.symm)
          exact Ideal.mul_mem_right _ _ (hu_zero r.1 r.2 q.1 q.2 hrq)
        have hsq1 : xSum ^ 2 - (Quotient.out (tuple q)) ^ 2 ∈ q.1.asIdeal ^ e q.1 := by
          have : xSum ^ 2 - (Quotient.out (tuple q)) ^ 2 = (xSum - Quotient.out (tuple q)) * (xSum + Quotient.out (tuple q)) := by ring
          rw [this]; exact Ideal.mul_mem_right _ _ hx_mod
        have hdiff : xSum ^ 2 - ∑ r : P, u r.1 * (Quotient.out (tuple r)) ^ 2 =
            (xSum ^ 2 - (Quotient.out (tuple q)) ^ 2) -
            ((∑ r : P, u r.1 * (Quotient.out (tuple r)) ^ 2) - (Quotient.out (tuple q)) ^ 2) := by ring
        rw [hdiff]; exact Ideal.sub_mem _ hsq1 hsum_mod
      obtain ⟨g0, hg0⟩ := hCγ
      rw [Ideal.mem_span_singleton] at hsq_mod
      obtain ⟨s, hs⟩ := hsq_mod
      have hdiff_K : γ * (xSum : K) ^ 2 - ∑ q : P, γ * (u q.1 : K) * ((Quotient.out (tuple q) : 𝓞 K) : K) ^ 2 =
          ((g0 * s : 𝓞 K) : K) := by
        have hsK : (xSum : K) ^ 2 - ∑ q : P, (u q.1 : K) * ((Quotient.out (tuple q) : 𝓞 K) : K) ^ 2 =
            (C : K) * (s : K) := by
          have := congrArg (algebraMap (𝓞 K) K) hs
          simpa [map_sum] using this
        calc γ * (xSum : K) ^ 2 - ∑ q : P, γ * (u q.1 : K) * ((Quotient.out (tuple q) : 𝓞 K) : K) ^ 2
            = γ * ((xSum : K) ^ 2 - ∑ q : P, (u q.1 : K) * ((Quotient.out (tuple q) : 𝓞 K) : K) ^ 2) := by
              rw [mul_sub, Finset.mul_sum]; simp only [mul_assoc]
          _ = ((C : K) * γ) * (s : K) := by rw [hsK]; ring
          _ = ((g0 * s : 𝓞 K) : K) := by rw [hg0]; push_cast; ring
      have hint : (Algebra.trace ℚ K (γ * (xSum : K) ^ 2) : ℚ) -
          ∑ q : P, (Algebra.trace ℚ K (γ * (u q.1 : K) * ((Quotient.out (tuple q) : 𝓞 K) : K) ^ 2) : ℚ) =
          ((Algebra.trace ℤ (𝓞 K) (g0 * s) : ℤ) : ℚ) := by
        rw [← map_sum, ← map_sub, hdiff_K]
        exact (Algebra.coe_trace_int (K := K) (g0 * s)).symm
      let m : ℤ := Algebra.trace ℤ (𝓞 K) (g0 * s)
      have htr_c : (((Algebra.trace ℚ K (γ * (xSum : K) ^ 2) : ℚ) : ℝ) : ℂ) =
          (∑ q : P, (((Algebra.trace ℚ K (γ * (u q.1 : K) * ((Quotient.out (tuple q) : 𝓞 K) : K) ^ 2) : ℚ) : ℝ) : ℂ)) + (m : ℂ) := by
        have h1 : (Algebra.trace ℚ K (γ * (xSum : K) ^ 2) : ℚ) =
            (∑ q : P, Algebra.trace ℚ K (γ * (u q.1 : K) * ((Quotient.out (tuple q) : 𝓞 K) : K) ^ 2)) + (m : ℚ) := by linarith
        rw [h1]; push_cast; rfl
      rw [htr_c, mul_add, Complex.exp_add, Finset.mul_sum, Complex.exp_sum]
      have hm1 : cexp (2 * (Real.pi : ℂ) * I * (m : ℂ)) = 1 := by
        rw [show 2 * (Real.pi : ℂ) * I * (m : ℂ) = (m : ℂ) * (2 * (Real.pi : ℂ) * I) by ring]
        exact Complex.exp_int_mul_two_pi_mul_I m
      rw [hm1, mul_one]
    simp_rw [hpt]
    let ft_pi : Fintype (∀ q : P, 𝓞 K ⧸ q.1.asIdeal ^ e q.1) := @Pi.instFintype _ _ _ _ ft_q
    rw [@tsum_fintype _ _ _ _ _ _ ft_pi]
    have hpi_eq : ft_pi.elems = Fintype.piFinset (fun (q : P) => (ft_q q).elems) := by
      ext b; simp only [Fintype.mem_piFinset]; exact ⟨fun _ q => (ft_q q).complete _, fun _ => ft_pi.complete _⟩
    change (∑ b ∈ ft_pi.elems, _) = _
    have hps : (∏ q : P, ∑ x ∈ (ft_q q).elems,
        cexp (2 * (Real.pi : ℂ) * I *
          (((Algebra.trace ℚ K (γ * (u q.1 : K) * ((Quotient.out x : 𝓞 K) : K) ^ 2) : ℚ) : ℝ) : ℂ))) =
        ∑ b ∈ Fintype.piFinset (fun (q : P) => (ft_q q).elems),
          ∏ q : P, cexp (2 * (Real.pi : ℂ) * I *
            (((Algebra.trace ℚ K (γ * (u q.1 : K) * ((Quotient.out (b q) : 𝓞 K) : K) ^ 2) : ℚ) : ℝ) : ℂ)) :=
      Finset.prod_univ_sum (fun (q : P) => (ft_q q).elems) _
    rw [hpi_eq, ← hps]
    rw [← Finset.prod_attach P]
    refine Finset.prod_congr rfl fun q _ => ?_
    exact (@tsum_fintype _ _ _ _ _ _ (ft_q q) _).symm
  simp only [gaussAvg, localGaussAvg, Finset.prod_mul_distrib, htsum_eq]
  congr 1
  rw [Finset.prod_inv_distrib, ← Nat.cast_prod, hnorm, Nat.cast_pow]

/-- **Local Lemma A (all primes `p ∈ P`, including `p ∣ 2`!)**:
Multiplying `γ` by an integer `d₀` that is a unit square modulo `p^(e p)` leaves `localGaussAvg` unchanged. -/
private lemma localGaussAvg_unit_sq_eq (K : Type*) [Field K] [NumberField K]
    {γ : K} {C : ℕ} (hCγ : ∃ g0 : 𝓞 K, (C : K) * γ = (g0 : K))
    {P : Finset (HeightOneSpectrum (𝓞 K))} {e : HeightOneSpectrum (𝓞 K) → ℕ}
    {u : HeightOneSpectrum (𝓞 K) → 𝓞 K}
    (hI_iInf : Ideal.span {(C : 𝓞 K)} = ⨅ q : P, q.1.asIdeal ^ e q.1)
    (hu_zero : ∀ p ∈ P, ∀ q ∈ P, q ≠ p → u p ∈ q.asIdeal ^ e q)
    {p : HeightOneSpectrum (𝓞 K)} (hp : p ∈ P)
    {d₀ w : 𝓞 K} (hw : w ∉ p.asIdeal) (hsq : w ^ 2 - d₀ ∈ p.asIdeal ^ e p) :
    localGaussAvg K ((d₀ : K) * γ) p (e p) (u p) = localGaussAvg K γ p (e p) (u p) := by
  -- Show `w` is a unit modulo `p^(e p)`
  have hcop_w : IsCoprime (Ideal.span {w}) (p.asIdeal ^ e p) :=
    (isCoprime_of_not_le_maximal p fun h => hw (h (Ideal.subset_span (Set.mem_singleton w)))).pow_right
  have hw_unit : IsUnit (Ideal.Quotient.mk (p.asIdeal ^ e p) w) := by
    rw [Ideal.isCoprime_iff_sup_eq, Ideal.eq_top_iff_one, Submodule.mem_sup] at hcop_w
    obtain ⟨a1, ha1, a2, ha2, h12⟩ := hcop_w
    rw [Ideal.mem_span_singleton] at ha1
    obtain ⟨v, rfl⟩ := ha1
    rw [isUnit_iff_exists_inv]
    refine ⟨Ideal.Quotient.mk (p.asIdeal ^ e p) v, ?_⟩
    rw [← map_mul, ← map_one (Ideal.Quotient.mk (p.asIdeal ^ e p)), Ideal.Quotient.eq]
    have : w * v - 1 = -a2 := by linear_combination h12
    rw [this]; exact Submodule.neg_mem _ ha2
  let eMul : (𝓞 K ⧸ p.asIdeal ^ e p) ≃ (𝓞 K ⧸ p.asIdeal ^ e p) :=
    Units.mulLeft hw_unit.unit
  simp only [localGaussAvg]
  congr 1
  conv_rhs => rw [← eMul.tsum_eq]
  refine tsum_congr fun x => ?_
  have h1 : ((d₀ : K) * γ) * (u p : K) * ((Quotient.out x : 𝓞 K) : K) ^ 2 -
      γ * (u p : K) * ((w * Quotient.out x : 𝓞 K) : K) ^ 2 =
      -(γ * (u p : K) * (((w ^ 2 - d₀) * (Quotient.out x) ^ 2 : 𝓞 K) : K)) := by
    push_cast; ring
  have hmemI : u p * ((w ^ 2 - d₀) * (Quotient.out x) ^ 2) ∈ Ideal.span {(C : 𝓞 K)} := by
    rw [hI_iInf, Ideal.mem_iInf]
    rintro ⟨q, hq⟩
    by_cases hqp : q = p
    · subst hqp; exact Ideal.mul_mem_left _ _ (Ideal.mul_mem_right _ _ hsq)
    · exact Ideal.mul_mem_right _ _ (hu_zero p hp q hq hqp)
  obtain ⟨g0, hg0⟩ := hCγ
  rw [Ideal.mem_span_singleton] at hmemI
  obtain ⟨r, hr⟩ := hmemI
  have hdiff_O : ((d₀ : K) * γ) * (u p : K) * ((Quotient.out x : 𝓞 K) : K) ^ 2 -
      γ * (u p : K) * ((w * Quotient.out x : 𝓞 K) : K) ^ 2 = ((-(g0 * r) : 𝓞 K) : K) := by
    rw [h1]
    have hrK : (u p : K) * (((w ^ 2 - d₀) * (Quotient.out x) ^ 2 : 𝓞 K) : K) = (C : K) * (r : K) := by
      have := congrArg (algebraMap (𝓞 K) K) hr
      simpa using this
    calc -(γ * (u p : K) * (((w ^ 2 - d₀) * (Quotient.out x) ^ 2 : 𝓞 K) : K))
        = -(γ * ((u p : K) * (((w ^ 2 - d₀) * (Quotient.out x) ^ 2 : 𝓞 K) : K))) := by ring
      _ = -(((C : K) * γ) * (r : K)) := by rw [hrK]; ring
      _ = ((-(g0 * r) : 𝓞 K) : K) := by rw [hg0]; push_cast; ring
  have hstep1 : cexp (2 * (Real.pi : ℂ) * I *
        (((Algebra.trace ℚ K (((d₀ : K) * γ) * (u p : K) * ((Quotient.out x : 𝓞 K) : K) ^ 2) : ℚ) : ℝ) : ℂ)) =
      cexp (2 * (Real.pi : ℂ) * I *
        (((Algebra.trace ℚ K (γ * (u p : K) * ((w * Quotient.out x : 𝓞 K) : K) ^ 2) : ℚ) : ℝ) : ℂ)) := by
    have hint : (Algebra.trace ℚ K (((d₀ : K) * γ) * (u p : K) * ((Quotient.out x : 𝓞 K) : K) ^ 2) : ℚ) -
        (Algebra.trace ℚ K (γ * (u p : K) * ((w * Quotient.out x : 𝓞 K) : K) ^ 2) : ℚ) =
        ((Algebra.trace ℤ (𝓞 K) (-(g0 * r)) : ℤ) : ℚ) := by
      rw [← map_sub, hdiff_O]
      exact (Algebra.coe_trace_int (K := K) (-(g0 * r))).symm
    let m : ℤ := Algebra.trace ℤ (𝓞 K) (-(g0 * r))
    have hcast : (((Algebra.trace ℚ K (((d₀ : K) * γ) * (u p : K) * ((Quotient.out x : 𝓞 K) : K) ^ 2) : ℚ) : ℝ) : ℂ) =
        (((Algebra.trace ℚ K (γ * (u p : K) * ((w * Quotient.out x : 𝓞 K) : K) ^ 2) : ℚ) : ℝ) : ℂ) + (m : ℂ) := by
      have : (Algebra.trace ℚ K (((d₀ : K) * γ) * (u p : K) * ((Quotient.out x : 𝓞 K) : K) ^ 2) : ℚ) =
          (Algebra.trace ℚ K (γ * (u p : K) * ((w * Quotient.out x : 𝓞 K) : K) ^ 2) : ℚ) + (m : ℚ) := by linarith
      rw [this]; push_cast; ring
    rw [hcast, mul_add, Complex.exp_add]
    have hm1 : cexp (2 * (Real.pi : ℂ) * I * (m : ℂ)) = 1 := by
      rw [show 2 * (Real.pi : ℂ) * I * (m : ℂ) = (m : ℂ) * (2 * (Real.pi : ℂ) * I) by ring]
      exact Complex.exp_int_mul_two_pi_mul_I m
    rw [hm1, mul_one]
  rw [hstep1]
  refine local_cexp_congr ⟨g0, hg0⟩ hI_iInf hu_zero hp ?_
  rw [← Ideal.Quotient.eq]
  change Ideal.Quotient.mk (p.asIdeal ^ e p) (w * Quotient.out x) =
    Ideal.Quotient.mk (p.asIdeal ^ e p) (Quotient.out (eMul x))
  rw [Ideal.Quotient.mk_out, map_mul, Ideal.Quotient.mk_out]
  rfl

/-- Quadratic Gauss sum sign flip over any odd-characteristic finite field `F`. -/
private lemma finite_field_quad_gauss_ratio {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (h2 : (2 : F) ≠ 0) {χ : F → ℂ} (hχ0 : χ 0 = 1) (hχadd : ∀ x y : F, χ (x + y) = χ x * χ y)
    (hχnt : ∃ z : F, χ z ≠ 1) {a : F} (ha : a ≠ 0) :
    (∑ x : F, χ (a * x ^ 2)) = (if IsSquare a then (1 : ℂ) else -1) * ∑ x : F, χ (x ^ 2) := by
  by_cases hsq : IsSquare a
  · rw [if_pos hsq, one_mul]
    obtain ⟨r, rfl⟩ := hsq
    have hr : r ≠ 0 := fun h => ha (by simp [h])
    refine Fintype.sum_equiv (Equiv.mulLeft₀ r hr) _ _ fun x => ?_
    congr 1; simp only [Equiv.mulLeft₀_apply]; ring
  · rw [if_neg hsq]
    let S : Finset F := Finset.univ.filter fun y : F => y ≠ 0 ∧ IsSquare y
    let N : Finset F := Finset.univ.filter fun y : F => y ≠ 0 ∧ ¬ IsSquare y
    have hsum_all : (∑ x : F, χ x) = 0 := by
      obtain ⟨z, hz⟩ := hχnt
      have hshift : χ z * (∑ x : F, χ x) = ∑ x : F, χ x := by
        rw [Finset.mul_sum]
        simp_rw [← hχadd]
        exact Fintype.sum_equiv (Equiv.addLeft z) _ _ fun _ => rfl
      have hmul0 : (χ z - 1) * (∑ x : F, χ x) = 0 := by linear_combination hshift
      exact (mul_eq_zero.mp hmul0).resolve_left (sub_ne_zero.mpr hz)
    have hpart_sum : (1 : ℂ) + (∑ y ∈ S, χ y) + (∑ y ∈ N, χ y) = 0 := by
      have hsplit1 : (∑ x : F, χ x) = χ 0 + ∑ x ∈ Finset.univ.erase 0, χ x :=
        (Finset.add_sum_erase Finset.univ χ (Finset.mem_univ 0)).symm
      have hdisj : Disjoint S N := Finset.disjoint_left.mpr fun y h1 h2 => by
        simp only [S, N, Finset.mem_filter] at h1 h2; exact h2.2.2 h1.2.2
      have hunion : S ∪ N = Finset.univ.erase 0 := by
        ext y; simp only [S, N, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_erase, and_true]
        tauto
      rw [hsplit1, hχ0, ← hunion, Finset.sum_union hdisj, ← add_assoc] at hsum_all
      exact hsum_all
    -- Express `∑ x, χ (c * x^2) = 1 + 2 * ∑ y ∈ S, χ (c * y)` for any `c : F`
    have hquad_S : ∀ c : F, (∑ x : F, χ (c * x ^ 2)) = 1 + 2 * ∑ y ∈ S, χ (c * y) := by
      intro c
      have hsplit : (∑ x : F, χ (c * x ^ 2)) = χ (c * 0 ^ 2) + ∑ x ∈ Finset.univ.erase 0, χ (c * x ^ 2) :=
        (Finset.add_sum_erase Finset.univ (fun x : F => χ (c * x ^ 2)) (Finset.mem_univ 0)).symm
      rw [hsplit, zero_pow two_ne_zero, mul_zero, hχ0]
      congr 1
      have hfiber : (∑ x ∈ Finset.univ.erase (0 : F), χ (c * x ^ 2)) =
          ∑ y ∈ S, ∑ x ∈ (Finset.univ.erase (0 : F)).filter (fun x : F => x ^ 2 = y), χ (c * x ^ 2) := by
        refine (Finset.sum_fiberwise_of_maps_to (s := Finset.univ.erase (0 : F)) (t := S)
          (g := fun x : F => x ^ 2) (fun x hx => ?_) _).symm
        simp only [Finset.mem_erase] at hx
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨pow_ne_zero 2 hx.1, x, by ring⟩
      rw [hfiber, Finset.mul_sum]
      refine Finset.sum_congr rfl fun y hy => ?_
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hy
      obtain ⟨r, hr_sq⟩ := hy.2
      rw [← sq] at hr_sq
      have hr0 : r ≠ 0 := fun h => hy.1 (by simp [hr_sq, h])
      have hne_neg : r ≠ -r := fun h => by
        have : (2 : F) * r = 0 := by linear_combination h
        exact hr0 ((mul_eq_zero.mp this).resolve_left h2)
      have hfilt : (Finset.univ.erase (0 : F)).filter (fun x : F => x ^ 2 = y) = {r, -r} := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true,
          Finset.mem_insert, Finset.mem_singleton]
        constructor
        · intro ⟨_, hx2⟩
          have hsub : (x - r) * (x + r) = 0 := by linear_combination hx2 + hr_sq
          rcases mul_eq_zero.mp hsub with h1 | h2'
          · exact Or.inl (sub_eq_zero.mp h1)
          · exact Or.inr (eq_neg_of_add_eq_zero_left h2')
        · rintro (rfl | rfl)
          · exact ⟨hr0, hr_sq.symm⟩
          · exact ⟨neg_ne_zero.mpr hr0, by rw [neg_sq]; exact hr_sq.symm⟩
      rw [hfilt, Finset.sum_pair hne_neg, neg_sq, ← hr_sq]; ring
    -- Count `S` and `N`: `2 * S.card = (Fintype.card F - 1) = S.card + N.card`, so `S.card = N.card`!
    have hcard_SN : S.card = N.card := by
      have h2S : 2 * S.card = (Finset.univ.erase (0 : F)).card := by
        have hfib := Finset.card_eq_sum_card_fiberwise
          (s := Finset.univ.erase (0 : F)) (t := S) (f := fun x : F => x ^ 2)
          (fun x hx => by
            simp only [Finset.mem_coe, Finset.mem_erase] at hx
            simp only [Finset.mem_coe, S, Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨pow_ne_zero 2 hx.1, x, by ring⟩)
        rw [hfib]
        have hconst : ∀ y ∈ S, ((Finset.univ.erase (0 : F)).filter fun x : F => x ^ 2 = y).card = 2 := by
          intro y hy
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hy
          obtain ⟨r, hr_sq⟩ := hy.2
          rw [← sq] at hr_sq
          have hr0 : r ≠ 0 := fun h => hy.1 (by rw [hr_sq, h, zero_pow two_ne_zero])
          have hne_neg : r ≠ -r := fun h => by
            have : (2 : F) * r = 0 := by linear_combination h
            exact hr0 ((mul_eq_zero.mp this).resolve_left h2)
          have hfilt : (Finset.univ.erase (0 : F)).filter (fun x : F => x ^ 2 = y) = {r, -r} := by
            ext x
            simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true,
              Finset.mem_insert, Finset.mem_singleton]
            constructor
            · intro ⟨_, hx2⟩
              have hsub : (x - r) * (x + r) = 0 := by linear_combination hx2 + hr_sq
              rcases mul_eq_zero.mp hsub with h1 | h2'
              · exact Or.inl (sub_eq_zero.mp h1)
              · exact Or.inr (eq_neg_of_add_eq_zero_left h2')
            · rintro (rfl | rfl)
              · exact ⟨hr0, hr_sq.symm⟩
              · exact ⟨neg_ne_zero.mpr hr0, by rw [neg_sq]; exact hr_sq.symm⟩
          rw [hfilt, Finset.card_pair hne_neg]
        rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul, mul_comm]
      have hdisj : Disjoint S N := Finset.disjoint_left.mpr fun y h1 h2 => by
        simp only [S, N, Finset.mem_filter] at h1 h2; exact h2.2.2 h1.2.2
      have hunion : S ∪ N = Finset.univ.erase 0 := by
        ext y; simp only [S, N, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_erase, and_true]
        tauto
      have hSN := Finset.card_union_of_disjoint hdisj
      rw [hunion] at hSN
      omega
    -- `y ↦ a * y` maps `S` bijectively onto `N`!
    have himg : S.image (a * ·) = N := by
      refine Finset.eq_of_subset_of_card_le ?_ ?_
      · intro z hz
        rw [Finset.mem_image] at hz
        obtain ⟨y, hy, rfl⟩ := hz
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hy
        simp only [N, Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨mul_ne_zero ha hy.1, fun hsq_ay => hsq ?_⟩
        obtain ⟨r, hr⟩ := hy.2
        obtain ⟨s, hs⟩ := hsq_ay
        have hr0 : r ≠ 0 := fun h => hy.1 (by simp [hr, h])
        refine ⟨s / r, ?_⟩
        field_simp [hr0]
        linear_combination hs - a * hr
      · rw [Finset.card_image_of_injective S (mul_right_injective₀ ha), hcard_SN]
    have hsum_aS : (∑ y ∈ S, χ (a * y)) = ∑ z ∈ N, χ z := by
      rw [← himg, Finset.sum_image (fun x _ y _ h => mul_left_cancel₀ ha h)]
    have hquad1 := hquad_S 1
    simp only [one_mul] at hquad1
    rw [hquad_S a, hsum_aS, hquad1]
    linear_combination 2 * hpart_sum

/-- Ideal identity for a uniformizer `ϖ`: `Ideal.span {ϖ^m} ⊔ p^n = p^m` whenever `m ≤ n`. -/
private lemma span_uniformizer_pow_sup_eq {K : Type*} [Field K] [NumberField K]
    (p : HeightOneSpectrum (𝓞 K)) {ϖ : 𝓞 K} (hϖ : p.intValuation ϖ = WithZero.exp (-1 : ℤ))
    {m n : ℕ} (hmn : m ≤ n) :
    Ideal.span {ϖ ^ m} ⊔ p.asIdeal ^ n = p.asIdeal ^ m := by
  have hϖ0 : ϖ ≠ 0 := fun h => by rw [h, map_zero] at hϖ; exact WithZero.zero_ne_coe hϖ
  have hmem : ϖ ^ m ∈ p.asIdeal ^ m := by
    rw [← p.intValuation_le_pow_iff_mem, map_pow, hϖ, ← WithZero.exp_nsmul]
    simp
  refine le_antisymm (sup_le (Ideal.span_singleton_le_iff_mem _ |>.mpr hmem) (Ideal.pow_le_pow_right hmn)) ?_
  intro x hx
  -- Factor `Ideal.span {ϖ^m}`: its `p`-valuation is `m`, so `p^m ∣ span {ϖ^m}` with quotient coprime to `p`
  have hdvd : p.asIdeal ^ m ∣ Ideal.span {ϖ ^ m} := Ideal.dvd_span_singleton.mpr hmem
  obtain ⟨J, hJ⟩ := hdvd
  have hJ_not_dvd : ¬ (p.asIdeal ∣ J) := by
    intro hdiv
    have hpow_dvd : p.asIdeal ^ (m + 1) ∣ Ideal.span {ϖ ^ m} := by
      rw [hJ, pow_succ]; exact mul_dvd_mul_left (p.asIdeal ^ m) hdiv
    have hmem1 : ϖ ^ m ∈ p.asIdeal ^ (m + 1) := Ideal.dvd_span_singleton.mp hpow_dvd
    rw [← p.intValuation_le_pow_iff_mem, map_pow, hϖ, ← WithZero.exp_nsmul] at hmem1
    have hle : (-(m : ℤ)) ≤ -((m + 1 : ℕ) : ℤ) := by
      have h1 : WithZero.exp (-(m : ℤ)) ≤ WithZero.exp (-((m + 1 : ℕ) : ℤ)) := by
        simpa only [nsmul_eq_mul, mul_neg_one] using hmem1
      exact withZero_exp_le_iff.mp h1
    omega
  have hJ_not_le : ¬ (J ≤ p.asIdeal) := fun h => hJ_not_dvd (Ideal.dvd_iff_le.mpr h)
  have hcop : IsCoprime J (p.asIdeal ^ (n - m)) :=
    (isCoprime_of_not_le_maximal p hJ_not_le).pow_right
  have htop : J ⊔ p.asIdeal ^ (n - m) = ⊤ := Ideal.isCoprime_iff_sup_eq.mp hcop
  have hmul_sup : p.asIdeal ^ m * (J ⊔ p.asIdeal ^ (n - m)) =
      Ideal.span {ϖ ^ m} ⊔ p.asIdeal ^ n := by
    rw [Ideal.mul_sup, ← hJ, ← pow_add, Nat.add_sub_of_le hmn]
  rw [← hmul_sup, htop, Ideal.mul_top]
  exact hx

/-- Reduction of prime-power quadratic Gauss sum from `p^e` to exact conductor `p^k` (`k ≤ e`). -/
private lemma prime_pow_sum_reduce_exp {K : Type*} [Field K] [NumberField K]
    (p : HeightOneSpectrum (𝓞 K)) {k e : ℕ} (hke : k ≤ e)
    {ψ : 𝓞 K → ℂ} (_hψ0 : ψ 0 = 1) (hψadd : ∀ x y : 𝓞 K, ψ (x + y) = ψ x * ψ y)
    (hψk : ∀ z ∈ p.asIdeal ^ k, ψ z = 1) (c : 𝓞 K) :
    (∑' x : 𝓞 K ⧸ p.asIdeal ^ e, ψ (c * (Quotient.out x) ^ 2)) =
      ((Ideal.absNorm (p.asIdeal ^ (e - k)) : ℂ)) *
        ∑' x : 𝓞 K ⧸ p.asIdeal ^ k, ψ (c * (Quotient.out x) ^ 2) := by
  have hψ_congr : ∀ {x y : 𝓞 K}, x - y ∈ p.asIdeal ^ k → ψ (c * x ^ 2) = ψ (c * y ^ 2) := by
    intro x y hxy
    have h1 : c * x ^ 2 = c * y ^ 2 + c * (x - y) * (x + y) := by ring
    rw [h1, hψadd, hψk _ (Ideal.mul_mem_right _ _ (Ideal.mul_mem_left _ _ hxy)), mul_one]
  have hle : p.asIdeal ^ e ≤ p.asIdeal ^ k := Ideal.pow_le_pow_right hke
  let proj : (𝓞 K ⧸ p.asIdeal ^ e) →+* (𝓞 K ⧸ p.asIdeal ^ k) :=
    Ideal.Quotient.factor hle
  have hπ_surj : Function.Surjective proj := Ideal.Quotient.factor_surjective hle
  have hfin_e : Finite (𝓞 K ⧸ p.asIdeal ^ e) := ringOfInt_quot_finite (pow_ne_zero _ p.ne_bot)
  have hfin_k : Finite (𝓞 K ⧸ p.asIdeal ^ k) := ringOfInt_quot_finite (pow_ne_zero _ p.ne_bot)
  let ft_e : Fintype (𝓞 K ⧸ p.asIdeal ^ e) := @Fintype.ofFinite _ hfin_e
  let ft_k : Fintype (𝓞 K ⧸ p.asIdeal ^ k) := @Fintype.ofFinite _ hfin_k
  classical
  rw [@tsum_fintype _ _ _ _ _ _ ft_e, @tsum_fintype _ _ _ _ _ _ ft_k]
  change (∑ x ∈ ft_e.elems, ψ (c * (Quotient.out x) ^ 2)) =
    ((Ideal.absNorm (p.asIdeal ^ (e - k)) : ℂ)) * ∑ y ∈ ft_k.elems, ψ (c * (Quotient.out y) ^ 2)
  have hfib : (∑ x ∈ ft_e.elems, ψ (c * (Quotient.out x) ^ 2)) =
      ∑ y ∈ ft_k.elems, ∑ x ∈ ft_e.elems.filter (fun x => proj x = y), ψ (c * (Quotient.out x) ^ 2) :=
    (Finset.sum_fiberwise_of_maps_to (s := ft_e.elems) (t := ft_k.elems) (g := proj)
      (fun _ _ => ft_k.complete _) _).symm
  rw [hfib, Finset.mul_sum]
  let ker_set : Finset (𝓞 K ⧸ p.asIdeal ^ e) := ft_e.elems.filter (fun x => proj x = 0)
  have hfib_card : ∀ y : 𝓞 K ⧸ p.asIdeal ^ k,
      (ft_e.elems.filter (fun x => proj x = y)).card = ker_set.card := by
    intro y
    obtain ⟨x0, hx0⟩ := hπ_surj y
    refine Finset.card_bij (fun x _ => x - x0) (fun x hx => ?_) (fun _ _ _ _ h => sub_left_inj.mp h)
      (fun z hz => ?_)
    · simp only [Finset.mem_filter] at hx
      simp only [ker_set, Finset.mem_filter]
      exact ⟨ft_e.complete _, by rw [map_sub, hx.2, hx0, sub_self]⟩
    · simp only [ker_set, Finset.mem_filter] at hz
      refine ⟨z + x0, ?_, add_sub_cancel_right z x0⟩
      simp only [Finset.mem_filter]
      exact ⟨ft_e.complete _, by rw [map_add, hz.2, hx0, zero_add]⟩
  have hker_card : ker_set.card = Ideal.absNorm (p.asIdeal ^ (e - k)) := by
    have htot := Finset.card_eq_sum_card_fiberwise (s := ft_e.elems) (t := ft_k.elems) (f := proj)
      (fun _ _ => ft_k.complete _)
    rw [Finset.sum_congr rfl (fun y _ => hfib_card y), Finset.sum_const, smul_eq_mul] at htot
    have hce : ft_e.elems.card = Ideal.absNorm (p.asIdeal ^ e) := by
      change @Fintype.card _ ft_e = _
      rw [← @Nat.card_eq_fintype_card _ ft_e]; rfl
    have hck : ft_k.elems.card = Ideal.absNorm (p.asIdeal ^ k) := by
      change @Fintype.card _ ft_k = _
      rw [← @Nat.card_eq_fintype_card _ ft_k]; rfl
    rw [hce, hck] at htot
    have hne : Ideal.absNorm (p.asIdeal ^ k) ≠ 0 :=
      (Ideal.absNorm_eq_zero_iff.not.mpr (pow_ne_zero _ p.ne_bot))
    have hpow : Ideal.absNorm (p.asIdeal ^ e) =
        Ideal.absNorm (p.asIdeal ^ k) * Ideal.absNorm (p.asIdeal ^ (e - k)) := by
      rw [← map_mul, ← pow_add, Nat.add_sub_of_le hke]
    rw [hpow] at htot
    exact Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hne) htot.symm
  refine Finset.sum_congr rfl fun y _ => ?_
  have hterm : ∀ x ∈ ft_e.elems.filter (fun x => proj x = y),
      ψ (c * (Quotient.out x) ^ 2) = ψ (c * (Quotient.out y) ^ 2) := by
    intro x hx
    simp only [Finset.mem_filter] at hx
    refine hψ_congr ?_
    rw [← Ideal.Quotient.eq]
    have h1 : Ideal.Quotient.mk (p.asIdeal ^ k) (Quotient.out x) = proj x := by
      change proj (Ideal.Quotient.mk (p.asIdeal ^ e) (Quotient.out x)) = proj x
      rw [Ideal.Quotient.mk_out]
    rw [h1, hx.2, Ideal.Quotient.mk_out]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, hfib_card y, hker_card]

/-- Fiber evaluation in the 2-step conductor reduction (`k' + 2 → k'`): fibers outside `p` vanish. -/
private lemma prime_pow_quad_sum_step2_fiber {K : Type*} [Field K] [NumberField K]
    (p : HeightOneSpectrum (𝓞 K)) (hp2 : (2 : 𝓞 K) ∉ p.asIdeal)
    (k' : ℕ) {ψ : 𝓞 K → ℂ} (hψadd : ∀ x y : 𝓞 K, ψ (x + y) = ψ x * ψ y)
    (hψk : ∀ z ∈ p.asIdeal ^ (k' + 2), ψ z = 1)
    (hψnt : ∃ z ∈ p.asIdeal ^ (k' + 1), ψ z ≠ 1)
    {c : 𝓞 K} (hc : c ∉ p.asIdeal)
    (ft2 : Fintype (𝓞 K ⧸ p.asIdeal ^ (k' + 2)))
    (Kset : Finset (𝓞 K ⧸ p.asIdeal ^ (k' + 2)))
    (hK_def : Kset = ft2.elems.filter
      (fun x => Ideal.Quotient.factor (Ideal.pow_le_pow_right (by omega : k' + 1 ≤ k' + 2)) x = 0))
    (hK_card : Kset.card = Ideal.absNorm p.asIdeal)
    (y : 𝓞 K ⧸ p.asIdeal ^ (k' + 1)) :
    (∑ x ∈ ft2.elems.filter
        (fun x => Ideal.Quotient.factor (Ideal.pow_le_pow_right (by omega : k' + 1 ≤ k' + 2)) x = y),
        ψ (c * (Quotient.out x) ^ 2)) =
      if Quotient.out y ∈ p.asIdeal then
        ((Ideal.absNorm p.asIdeal : ℂ)) * ψ (c * (Quotient.out y) ^ 2)
      else 0 := by
  let proj1 : (𝓞 K ⧸ p.asIdeal ^ (k' + 2)) →+* (𝓞 K ⧸ p.asIdeal ^ (k' + 1)) :=
    Ideal.Quotient.factor (Ideal.pow_le_pow_right (by omega : k' + 1 ≤ k' + 2))
  let y0 : 𝓞 K := Quotient.out y
  let x0 : 𝓞 K ⧸ p.asIdeal ^ (k' + 2) := Ideal.Quotient.mk (p.asIdeal ^ (k' + 2)) y0
  have hx0 : proj1 x0 = y := Ideal.Quotient.mk_out y
  have hreidx : (∑ x ∈ ft2.elems.filter (fun x => proj1 x = y), ψ (c * (Quotient.out x) ^ 2)) =
      ∑ h ∈ Kset, ψ (c * (y0 + Quotient.out h) ^ 2) := by
    refine Finset.sum_bij (fun x _ => x - x0) (fun x hx => ?_) (fun _ _ _ _ h => sub_left_inj.mp h)
      (fun h hh => ?_) (fun x hx => ?_)
    · simp only [Finset.mem_filter] at hx
      rw [hK_def]; exact Finset.mem_filter.mpr ⟨ft2.complete _, by rw [map_sub, hx.2, hx0, sub_self]⟩
    · rw [hK_def] at hh; simp only [Finset.mem_filter] at hh
      exact ⟨h + x0, Finset.mem_filter.mpr ⟨ft2.complete _, by rw [map_add, hh.2, hx0, zero_add]⟩,
        add_sub_cancel_right h x0⟩
    · have hdiff : Quotient.out x - (y0 + Quotient.out (x - x0)) ∈ p.asIdeal ^ (k' + 2) := by
        rw [← Ideal.Quotient.eq, map_add, Ideal.Quotient.mk_out, Ideal.Quotient.mk_out]
        change x = x0 + (x - x0); abel
      have hrew : c * (Quotient.out x) ^ 2 = c * (y0 + Quotient.out (x - x0)) ^ 2 +
          c * (Quotient.out x - (y0 + Quotient.out (x - x0))) *
            (Quotient.out x + (y0 + Quotient.out (x - x0))) := by ring
      rw [hrew, hψadd, hψk _ (Ideal.mul_mem_right _ _ (Ideal.mul_mem_left _ _ hdiff)), mul_one]
  rw [hreidx]
  have hK_mem : ∀ h ∈ Kset, Quotient.out h ∈ p.asIdeal ^ (k' + 1) := by
    intro h hh
    rw [hK_def] at hh; simp only [Finset.mem_filter] at hh
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    change proj1 (Ideal.Quotient.mk (p.asIdeal ^ (k' + 2)) (Quotient.out h)) = 0
    rw [Ideal.Quotient.mk_out]; exact hh.2
  have hterm_h : ∀ h ∈ Kset,
      ψ (c * (y0 + Quotient.out h) ^ 2) = ψ (c * y0 ^ 2) * ψ (2 * c * y0 * Quotient.out h) := by
    intro h hh
    have hh_mem := hK_mem h hh
    have hsq_mem : c * (Quotient.out h) ^ 2 ∈ p.asIdeal ^ (k' + 2) := by
      have h2 : (Quotient.out h) ^ 2 ∈ p.asIdeal ^ (2 * (k' + 1)) := by
        rw [sq, two_mul, pow_add]; exact Ideal.mul_mem_mul hh_mem hh_mem
      exact Ideal.mul_mem_left _ _ (Ideal.pow_le_pow_right (by omega) h2)
    have hexp : c * (y0 + Quotient.out h) ^ 2 =
        (c * y0 ^ 2 + 2 * c * y0 * Quotient.out h) + c * (Quotient.out h) ^ 2 := by ring
    rw [hexp, hψadd, hψk _ hsq_mem, mul_one, hψadd]
  rw [Finset.sum_congr rfl hterm_h, ← Finset.mul_sum]
  by_cases hy0 : y0 ∈ p.asIdeal
  · rw [if_pos hy0]
    have hall1 : ∀ h ∈ Kset, ψ (2 * c * y0 * Quotient.out h) = 1 := by
      intro h hh
      refine hψk _ ?_
      have hmul1 : y0 * Quotient.out h ∈ p.asIdeal ^ 1 * p.asIdeal ^ (k' + 1) := by
        rw [pow_one]; exact Ideal.mul_mem_mul hy0 (hK_mem h hh)
      have hmul : y0 * Quotient.out h ∈ p.asIdeal ^ (k' + 2) := by
        rwa [← pow_add, show 1 + (k' + 1) = k' + 2 by omega] at hmul1
      rw [mul_assoc]; exact Ideal.mul_mem_left _ _ hmul
    rw [Finset.sum_congr rfl hall1, Finset.sum_const, nsmul_eq_mul, mul_one, hK_card, mul_comm]
  · rw [if_neg hy0]
    have h2cy : 2 * c * y0 ∉ p.asIdeal := by
      intro hmem
      rcases p.isPrime.mem_or_mem hmem with h1 | h2'
      · rcases p.isPrime.mem_or_mem h1 with h2'' | hc'
        · exact hp2 h2''
        · exact hc hc'
      · exact hy0 h2'
    have hcop_u : IsCoprime (Ideal.span {2 * c * y0}) (p.asIdeal ^ (k' + 2)) :=
      (isCoprime_of_not_le_maximal p fun h => h2cy (h (Ideal.subset_span (Set.mem_singleton _)))).pow_right
    obtain ⟨v, hv_mem⟩ : ∃ v : 𝓞 K, (2 * c * y0) * v - 1 ∈ p.asIdeal ^ (k' + 2) := by
      rw [Ideal.isCoprime_iff_sup_eq, Ideal.eq_top_iff_one, Submodule.mem_sup] at hcop_u
      obtain ⟨a1, ha1, a2, ha2, h12⟩ := hcop_u
      rw [Ideal.mem_span_singleton] at ha1
      obtain ⟨v, rfl⟩ := ha1
      exact ⟨v, by have : 2 * c * y0 * v - 1 = -a2 := by linear_combination h12
                   rw [this]; exact Submodule.neg_mem _ ha2⟩
    obtain ⟨w0, hw0_mem, hw0_ne⟩ := hψnt
    let h0 : 𝓞 K ⧸ p.asIdeal ^ (k' + 2) := Ideal.Quotient.mk (p.asIdeal ^ (k' + 2)) (v * w0)
    have hh0_K : h0 ∈ Kset := by
      rw [hK_def]
      refine Finset.mem_filter.mpr ⟨ft2.complete _, ?_⟩
      change Ideal.Quotient.mk (p.asIdeal ^ (k' + 1)) (v * w0) = 0
      rw [Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.mul_mem_left _ _ hw0_mem
    have hchar_h0 : ψ (2 * c * y0 * Quotient.out h0) ≠ 1 := by
      have hdiff : Quotient.out h0 - v * w0 ∈ p.asIdeal ^ (k' + 2) := by
        rw [← Ideal.Quotient.eq, Ideal.Quotient.mk_out]
      have h1 : 2 * c * y0 * Quotient.out h0 =
          w0 + (2 * c * y0 * v - 1) * w0 + 2 * c * y0 * (Quotient.out h0 - v * w0) := by ring
      rw [h1, hψadd, hψadd, hψk _ (Ideal.mul_mem_right _ _ hv_mem),
        hψk _ (Ideal.mul_mem_left _ _ hdiff), mul_one, mul_one]
      exact hw0_ne
    have hshift : ψ (2 * c * y0 * Quotient.out h0) * (∑ h ∈ Kset, ψ (2 * c * y0 * Quotient.out h)) =
        ∑ h ∈ Kset, ψ (2 * c * y0 * Quotient.out h) := by
      rw [Finset.mul_sum]
      refine Finset.sum_bij (fun h _ => h + h0) (fun h hh => ?_)
        (fun _ _ _ _ h => add_right_cancel h) (fun h hh => ?_) (fun h _ => ?_)
      · rw [hK_def] at hh hh0_K ⊢; simp only [Finset.mem_filter] at hh hh0_K ⊢
        exact ⟨ft2.complete _, by rw [map_add, hh.2, hh0_K.2, add_zero]⟩
      · rw [hK_def] at hh hh0_K ⊢; simp only [Finset.mem_filter] at hh hh0_K
        exact ⟨h - h0, Finset.mem_filter.mpr ⟨ft2.complete _, by rw [map_sub, hh.2, hh0_K.2, sub_self]⟩,
          sub_add_cancel h h0⟩
      · rw [← hψadd, ← mul_add]
        have hdiff : Quotient.out h0 + Quotient.out h - Quotient.out (h + h0) ∈ p.asIdeal ^ (k' + 2) := by
          rw [← Ideal.Quotient.eq, map_add, Ideal.Quotient.mk_out, Ideal.Quotient.mk_out,
            Ideal.Quotient.mk_out]
          exact add_comm h0 h
        have hrew : 2 * c * y0 * (Quotient.out h0 + Quotient.out h) =
            2 * c * y0 * Quotient.out (h + h0) +
            2 * c * y0 * (Quotient.out h0 + Quotient.out h - Quotient.out (h + h0)) := by ring
        rw [hrew, hψadd, hψk _ (Ideal.mul_mem_left _ _ hdiff), mul_one]
    have hsum0 : (∑ h ∈ Kset, ψ (2 * c * y0 * Quotient.out h)) = 0 :=
      (mul_eq_zero.mp (by linear_combination hshift : (ψ (2 * c * y0 * Quotient.out h0) - 1) * _ = 0)).resolve_left
        (sub_ne_zero.mpr hchar_h0)
    rw [hsum0, mul_zero]

/-- Single 2-step conductor reduction lemma for odd-prime quadratic Gauss sums (`k' + 2 → k'`). -/
private lemma prime_pow_quad_sum_step2 {K : Type*} [Field K] [NumberField K]
    (p : HeightOneSpectrum (𝓞 K)) (hp2 : (2 : 𝓞 K) ∉ p.asIdeal)
    (k' : ℕ) {ψ : 𝓞 K → ℂ} (hψadd : ∀ x y : 𝓞 K, ψ (x + y) = ψ x * ψ y)
    (hψk : ∀ z ∈ p.asIdeal ^ (k' + 2), ψ z = 1)
    (hψnt : ∃ z ∈ p.asIdeal ^ (k' + 1), ψ z ≠ 1)
    {ϖ : 𝓞 K} (hϖ : p.intValuation ϖ = WithZero.exp (-1 : ℤ))
    {c : 𝓞 K} (hc : c ∉ p.asIdeal) :
    (∑' x : 𝓞 K ⧸ p.asIdeal ^ (k' + 2), ψ (c * (Quotient.out x) ^ 2)) =
      ((Ideal.absNorm p.asIdeal : ℂ)) *
        ∑' z : 𝓞 K ⧸ p.asIdeal ^ k', ψ (ϖ ^ 2 * (c * (Quotient.out z) ^ 2)) := by
  have hϖ_mem : ϖ ∈ p.asIdeal := by
    rw [← pow_one p.asIdeal, ← p.intValuation_le_pow_iff_mem ϖ 1, hϖ]; simp
  have hle1 : p.asIdeal ^ (k' + 2) ≤ p.asIdeal ^ (k' + 1) := Ideal.pow_le_pow_right (by omega)
  let proj1 : (𝓞 K ⧸ p.asIdeal ^ (k' + 2)) →+* (𝓞 K ⧸ p.asIdeal ^ (k' + 1)) :=
    Ideal.Quotient.factor hle1
  have hπ1_surj : Function.Surjective proj1 := Ideal.Quotient.factor_surjective hle1
  have hfin2 : Finite (𝓞 K ⧸ p.asIdeal ^ (k' + 2)) := ringOfInt_quot_finite (pow_ne_zero _ p.ne_bot)
  have hfin1 : Finite (𝓞 K ⧸ p.asIdeal ^ (k' + 1)) := ringOfInt_quot_finite (pow_ne_zero _ p.ne_bot)
  have hfin0 : Finite (𝓞 K ⧸ p.asIdeal ^ k') := ringOfInt_quot_finite (pow_ne_zero _ p.ne_bot)
  let ft2 : Fintype (𝓞 K ⧸ p.asIdeal ^ (k' + 2)) := @Fintype.ofFinite _ hfin2
  let ft1 : Fintype (𝓞 K ⧸ p.asIdeal ^ (k' + 1)) := @Fintype.ofFinite _ hfin1
  let ft0 : Fintype (𝓞 K ⧸ p.asIdeal ^ k') := @Fintype.ofFinite _ hfin0
  classical
  rw [@tsum_fintype _ _ _ _ _ _ ft2, @tsum_fintype _ _ _ _ _ _ ft0]
  change (∑ x ∈ ft2.elems, ψ (c * (Quotient.out x) ^ 2)) =
    ((Ideal.absNorm p.asIdeal : ℂ)) * ∑ z ∈ ft0.elems, ψ (ϖ ^ 2 * (c * (Quotient.out z) ^ 2))
  have hfib : (∑ x ∈ ft2.elems, ψ (c * (Quotient.out x) ^ 2)) =
      ∑ y ∈ ft1.elems, ∑ x ∈ ft2.elems.filter (fun x => proj1 x = y), ψ (c * (Quotient.out x) ^ 2) :=
    (Finset.sum_fiberwise_of_maps_to (s := ft2.elems) (t := ft1.elems) (g := proj1)
      (fun _ _ => ft1.complete _) _).symm
  rw [hfib]
  let Kset : Finset (𝓞 K ⧸ p.asIdeal ^ (k' + 2)) := ft2.elems.filter (fun x => proj1 x = 0)
  have hK_card : Kset.card = Ideal.absNorm p.asIdeal := by
    have hfib_c : ∀ y : 𝓞 K ⧸ p.asIdeal ^ (k' + 1),
        (ft2.elems.filter (fun x => proj1 x = y)).card = Kset.card := fun y => by
      obtain ⟨x0, hx0⟩ := hπ1_surj y
      refine Finset.card_bij (fun x _ => x - x0) (fun x hx => ?_) (fun _ _ _ _ h => sub_left_inj.mp h)
        (fun z hz => ?_)
      · simp only [Finset.mem_filter] at hx
        exact Finset.mem_filter.mpr ⟨ft2.complete _, by rw [map_sub, hx.2, hx0, sub_self]⟩
      · simp only [Kset, Finset.mem_filter] at hz
        exact ⟨z + x0, Finset.mem_filter.mpr ⟨ft2.complete _, by rw [map_add, hz.2, hx0, zero_add]⟩,
          add_sub_cancel_right z x0⟩
    have htot := Finset.card_eq_sum_card_fiberwise (s := ft2.elems) (t := ft1.elems) (f := proj1)
      (fun _ _ => ft1.complete _)
    rw [Finset.sum_congr rfl (fun y _ => hfib_c y), Finset.sum_const, smul_eq_mul] at htot
    have hc2 : ft2.elems.card = Ideal.absNorm (p.asIdeal ^ (k' + 2)) := by
      change @Fintype.card _ ft2 = _; rw [← @Nat.card_eq_fintype_card _ ft2]; rfl
    have hc1 : ft1.elems.card = Ideal.absNorm (p.asIdeal ^ (k' + 1)) := by
      change @Fintype.card _ ft1 = _; rw [← @Nat.card_eq_fintype_card _ ft1]; rfl
    rw [hc2, hc1] at htot
    have hpow : Ideal.absNorm (p.asIdeal ^ (k' + 2)) =
        Ideal.absNorm (p.asIdeal ^ (k' + 1)) * Ideal.absNorm p.asIdeal := by
      rw [← map_mul, pow_succ]
    rw [hpow] at htot
    have hne : Ideal.absNorm (p.asIdeal ^ (k' + 1)) ≠ 0 :=
      Ideal.absNorm_eq_zero_iff.not.mpr (pow_ne_zero _ p.ne_bot)
    exact Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hne) htot.symm
  have hfib_eval : ∀ y : 𝓞 K ⧸ p.asIdeal ^ (k' + 1),
      (∑ x ∈ ft2.elems.filter (fun x => proj1 x = y), ψ (c * (Quotient.out x) ^ 2)) =
        if Quotient.out y ∈ p.asIdeal then
          ((Ideal.absNorm p.asIdeal : ℂ)) * ψ (c * (Quotient.out y) ^ 2)
        else 0 := fun y =>
    prime_pow_quad_sum_step2_fiber p hp2 k' hψadd hψk hψnt hc ft2 Kset rfl hK_card y
  rw [Finset.sum_congr rfl (fun y _ => hfib_eval y), ← Finset.sum_filter, ← Finset.mul_sum]
  congr 1
  let Pset : Finset (𝓞 K ⧸ p.asIdeal ^ (k' + 1)) :=
    ft1.elems.filter (fun y => Quotient.out y ∈ p.asIdeal)
  refine (Finset.sum_bij (s := ft0.elems) (t := Pset)
    (fun z _ => Ideal.Quotient.mk (p.asIdeal ^ (k' + 1)) (ϖ * Quotient.out z))
    (fun z _ => ?_) (fun z1 _ z2 _ h => ?_) (fun y hy => ?_) (fun z _ => ?_)).symm
  · refine Finset.mem_filter.mpr ⟨ft1.complete _, ?_⟩
    have hdiff : Quotient.out (Ideal.Quotient.mk (p.asIdeal ^ (k' + 1)) (ϖ * Quotient.out z)) -
        ϖ * Quotient.out z ∈ p.asIdeal ^ (k' + 1) := by
      rw [← Ideal.Quotient.eq, Ideal.Quotient.mk_out]
    have hsub : Quotient.out (Ideal.Quotient.mk (p.asIdeal ^ (k' + 1)) (ϖ * Quotient.out z)) =
        ϖ * Quotient.out z +
        (Quotient.out (Ideal.Quotient.mk (p.asIdeal ^ (k' + 1)) (ϖ * Quotient.out z)) - ϖ * Quotient.out z) := by ring
    rw [hsub]
    exact Ideal.add_mem _ (Ideal.mul_mem_right _ _ hϖ_mem)
      (Ideal.pow_le_self (Nat.succ_ne_zero k') hdiff)
  · rw [Ideal.Quotient.eq, ← mul_sub] at h
    have hmem_k' : Quotient.out z1 - Quotient.out z2 ∈ p.asIdeal ^ k' := by
      rw [← p.intValuation_le_pow_iff_mem]
      rw [← p.intValuation_le_pow_iff_mem, map_mul, hϖ] at h
      by_cases hd0 : Quotient.out z1 - Quotient.out z2 = 0
      · rw [hd0, map_zero]; exact zero_le
      · obtain ⟨m, hm⟩ := WithZero.ne_zero_iff_exists.mp (p.intValuation_ne_zero _ hd0)
        let mi : ℤ := Multiplicative.toAdd m
        have hmi : WithZero.exp mi = p.intValuation (Quotient.out z1 - Quotient.out z2) := hm
        rw [← hmi] at h ⊢
        rw [← WithZero.exp_add] at h
        have hle : (-1 : ℤ) + mi ≤ -((k' + 1 : ℕ) : ℤ) := withZero_exp_le_iff.mp h
        exact withZero_exp_le_iff.mpr (by omega)
    rw [← Ideal.Quotient.mk_out z1, ← Ideal.Quotient.mk_out z2, Ideal.Quotient.eq]
    exact hmem_k'
  · simp only [Pset, Finset.mem_filter] at hy
    have hsup := span_uniformizer_pow_sup_eq p hϖ (m := 1) (n := k' + 1) (by omega)
    rw [pow_one, pow_one] at hsup
    have hy_sup : Quotient.out y ∈ Ideal.span {ϖ} ⊔ p.asIdeal ^ (k' + 1) := by
      rw [hsup]; exact hy.2
    rw [Submodule.mem_sup] at hy_sup
    obtain ⟨u1, hu1, u2, hu2, hu12⟩ := hy_sup
    rw [Ideal.mem_span_singleton] at hu1
    obtain ⟨r, rfl⟩ := hu1
    refine ⟨Ideal.Quotient.mk (p.asIdeal ^ k') r, ft0.complete _, ?_⟩
    rw [← Ideal.Quotient.mk_out y, Ideal.Quotient.eq]
    have hdiff : Quotient.out (Ideal.Quotient.mk (p.asIdeal ^ k') r) - r ∈ p.asIdeal ^ k' := by
      rw [← Ideal.Quotient.eq, Ideal.Quotient.mk_out]
    have h1 : ϖ * Quotient.out (Ideal.Quotient.mk (p.asIdeal ^ k') r) - Quotient.out y =
        ϖ * (Quotient.out (Ideal.Quotient.mk (p.asIdeal ^ k') r) - r) - u2 := by
      linear_combination hu12
    rw [h1]
    refine Ideal.sub_mem _ ?_ hu2
    rw [show k' + 1 = 1 + k' by omega, pow_add, pow_one]
    exact Ideal.mul_mem_mul hϖ_mem hdiff
  · let y1 : 𝓞 K := Quotient.out (Ideal.Quotient.mk (p.asIdeal ^ (k' + 1)) (ϖ * Quotient.out z))
    have hdiff : y1 - ϖ * Quotient.out z ∈ p.asIdeal ^ (k' + 1) := by
      rw [← Ideal.Quotient.eq, Ideal.Quotient.mk_out]
    have hsum_p : y1 + ϖ * Quotient.out z ∈ p.asIdeal := by
      have : y1 + ϖ * Quotient.out z = (y1 - ϖ * Quotient.out z) + 2 * (ϖ * Quotient.out z) := by ring
      rw [this]
      exact Ideal.add_mem _ (Ideal.pow_le_self (Nat.succ_ne_zero k') hdiff)
        (Ideal.mul_mem_left _ _ (Ideal.mul_mem_right _ _ hϖ_mem))
    have hsq_diff : c * (y1 ^ 2 - (ϖ * Quotient.out z) ^ 2) ∈ p.asIdeal ^ (k' + 2) := by
      have : y1 ^ 2 - (ϖ * Quotient.out z) ^ 2 = (y1 - ϖ * Quotient.out z) * (y1 + ϖ * Quotient.out z) := by ring
      rw [this, pow_succ]
      exact Ideal.mul_mem_left _ _ (Ideal.mul_mem_mul hdiff hsum_p)
    have hrew : c * y1 ^ 2 = ϖ ^ 2 * (c * (Quotient.out z) ^ 2) +
        c * (y1 ^ 2 - (ϖ * Quotient.out z) ^ 2) := by ring
    change ψ (ϖ ^ 2 * (c * (Quotient.out z) ^ 2)) = ψ (c * y1 ^ 2)
    rw [hrew, hψadd, hψk _ hsq_diff, mul_one]

/-- Exact nontriviality preservation when twisting an additive character `ψ` by `ϖ^2`. -/
private lemma prime_pow_shift_nontrivial {K : Type*} [Field K] [NumberField K]
    (p : HeightOneSpectrum (𝓞 K)) {k' : ℕ} (hk' : k' ≠ 0)
    {ψ : 𝓞 K → ℂ} (hψadd : ∀ x y : 𝓞 K, ψ (x + y) = ψ x * ψ y)
    (hψk : ∀ z ∈ p.asIdeal ^ (k' + 2), ψ z = 1)
    (hψnt : ∃ z ∈ p.asIdeal ^ (k' + 1), ψ z ≠ 1)
    {ϖ : 𝓞 K} (hϖ : p.intValuation ϖ = WithZero.exp (-1 : ℤ)) :
    ∃ z ∈ p.asIdeal ^ (k' - 1), ψ (ϖ ^ 2 * z) ≠ 1 := by
  obtain ⟨w, hw_mem, hw_ne⟩ := hψnt
  have hsup_eq : Ideal.span {ϖ ^ 2} * p.asIdeal ^ (k' - 1) ⊔ p.asIdeal ^ (k' + 2) =
      p.asIdeal ^ (k' + 1) := by
    have h1 := span_uniformizer_pow_sup_eq p hϖ (m := 2) (n := 3) (by omega)
    have h2 : (Ideal.span {ϖ ^ 2} ⊔ p.asIdeal ^ 3) * p.asIdeal ^ (k' - 1) =
        p.asIdeal ^ 2 * p.asIdeal ^ (k' - 1) := by rw [h1]
    rw [Ideal.sup_mul, ← pow_add, ← pow_add] at h2
    rwa [show 3 + (k' - 1) = k' + 2 by omega, show 2 + (k' - 1) = k' + 1 by omega] at h2
  rw [← hsup_eq, Submodule.mem_sup] at hw_mem
  obtain ⟨u1, hu1, u2, hu2, hu12⟩ := hw_mem
  have hu1_ne : ψ u1 ≠ 1 := by
    intro h1
    apply hw_ne
    rw [← hu12, hψadd, h1, hψk u2 hu2, one_mul]
  have hu1_span : u1 ∈ Ideal.span {ϖ ^ 2} := Ideal.mul_le_right (I := p.asIdeal ^ (k' - 1)) (J := Ideal.span {ϖ ^ 2}) (by rwa [mul_comm])
  rw [Ideal.mem_span_singleton] at hu1_span
  obtain ⟨z, rfl⟩ := hu1_span
  have hz_mem : z ∈ p.asIdeal ^ (k' - 1) := by
    rw [← p.intValuation_le_pow_iff_mem]
    have hval_u : p.intValuation (ϖ ^ 2 * z) ≤ WithZero.exp (-((k' + 1 : ℕ) : ℤ)) := by
      rw [p.intValuation_le_pow_iff_mem, ← hsup_eq]
      exact Submodule.mem_sup_left hu1
    rw [map_mul, map_pow, hϖ, ← WithZero.exp_nsmul] at hval_u
    by_cases hz0 : z = 0
    · subst hz0; simp
    · obtain ⟨m, hm⟩ := WithZero.ne_zero_iff_exists.mp (p.intValuation_ne_zero _ hz0)
      let mi : ℤ := Multiplicative.toAdd m
      have hmi : WithZero.exp mi = p.intValuation z := hm
      rw [← hmi] at hval_u ⊢
      have hle : ((-2 : ℤ) + mi) ≤ -((k' + 1 : ℕ) : ℤ) := by
        have h1 : WithZero.exp ((-2 : ℤ) + mi) ≤ WithZero.exp (-((k' + 1 : ℕ) : ℤ)) := by
          rw [WithZero.exp_add]; simpa only [nsmul_eq_mul, mul_neg_one, Nat.cast_ofNat] using hval_u
        exact withZero_exp_le_iff.mp h1
      exact withZero_exp_le_iff.mpr (by omega)
  exact ⟨z, hz_mem, hu1_ne⟩

/-- Core odd-prime quadratic Gauss sum ratio at exact conductor `k` (strong 2-step induction on `k`). -/
private lemma prime_pow_quad_sum_ratio_exact {K : Type*} [Field K] [NumberField K]
    (p : HeightOneSpectrum (𝓞 K)) (hp2 : (2 : 𝓞 K) ∉ p.asIdeal) :
    ∀ (k : ℕ) (ψ : 𝓞 K → ℂ),
      ψ 0 = 1 → (∀ x y : 𝓞 K, ψ (x + y) = ψ x * ψ y) →
      (∀ z ∈ p.asIdeal ^ k, ψ z = 1) →
      (k ≠ 0 → ∃ z ∈ p.asIdeal ^ (k - 1), ψ z ≠ 1) →
      ∀ (a₀ : 𝓞 K), a₀ ∉ p.asIdeal →
        (∑' x : 𝓞 K ⧸ p.asIdeal ^ k, ψ (a₀ * (Quotient.out x) ^ 2)) =
          (if Odd k ∧ ¬ IsSquare (Ideal.Quotient.mk p.asIdeal a₀) then (-1 : ℂ) else 1) *
            (∑' x : 𝓞 K ⧸ p.asIdeal ^ k, ψ ((Quotient.out x) ^ 2)) := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro ψ hψ0 hψadd hψk hψnt a₀ ha₀
    match k with
    | 0 =>
      simp only [Nat.not_odd_zero, false_and, ↓reduceIte, one_mul]
      have htop : ∀ z : 𝓞 K, z ∈ p.asIdeal ^ 0 := fun _ => by rw [pow_zero, Ideal.one_eq_top]; trivial
      refine tsum_congr fun x => ?_
      rw [hψk _ (htop _), hψk _ (htop _)]
    | 1 =>
      simp only [Nat.odd_iff, Nat.one_mod, true_and]
      let f_quot : Field (𝓞 K ⧸ p.asIdeal) := Ideal.Quotient.field p.asIdeal
      have hfin : Finite (𝓞 K ⧸ p.asIdeal) := ringOfInt_quot_finite p.ne_bot
      let ft : Fintype (𝓞 K ⧸ p.asIdeal) := @Fintype.ofFinite _ hfin
      classical
      let χ : (𝓞 K ⧸ p.asIdeal) → ℂ := fun x => ψ (Quotient.out x)
      have hχ_mk : ∀ r : 𝓞 K, χ (Ideal.Quotient.mk p.asIdeal r) = ψ r := fun r => by
        dsimp only [χ]
        have hdiff : Quotient.out (Ideal.Quotient.mk p.asIdeal r) - r ∈ p.asIdeal := by
          rw [← Ideal.Quotient.eq, Ideal.Quotient.mk_out]
        have hrew : Quotient.out (Ideal.Quotient.mk p.asIdeal r) =
            r + (Quotient.out (Ideal.Quotient.mk p.asIdeal r) - r) := by ring
        rw [hrew, hψadd, hψk (Quotient.out (Ideal.Quotient.mk p.asIdeal r) - r) (by rw [pow_one]; exact hdiff),
          mul_one]
      have hχ0 : χ 0 = 1 := by
        change χ (Ideal.Quotient.mk p.asIdeal 0) = 1; rw [hχ_mk, hψ0]
      have hχadd : ∀ x y : 𝓞 K ⧸ p.asIdeal, χ (x + y) = χ x * χ y := fun x y => by
        rw [← Ideal.Quotient.mk_out x, ← Ideal.Quotient.mk_out y, ← map_add, hχ_mk, hχ_mk, hχ_mk, hψadd]
      have hχnt : ∃ z : 𝓞 K ⧸ p.asIdeal, χ z ≠ 1 := by
        obtain ⟨z, _, hz⟩ := hψnt one_ne_zero
        exact ⟨Ideal.Quotient.mk p.asIdeal z, by rwa [hχ_mk]⟩
      have h2ne : (2 : 𝓞 K ⧸ p.asIdeal) ≠ 0 := by
        change Ideal.Quotient.mk p.asIdeal (2 : 𝓞 K) ≠ 0
        rw [Ne, Ideal.Quotient.eq_zero_iff_mem]; exact hp2
      have ha0_ne : Ideal.Quotient.mk p.asIdeal a₀ ≠ 0 := by
        rw [Ne, Ideal.Quotient.eq_zero_iff_mem]; exact ha₀
      have hrat := @finite_field_quad_gauss_ratio (𝓞 K ⧸ p.asIdeal) f_quot ft _ h2ne χ hχ0 hχadd hχnt
        (Ideal.Quotient.mk p.asIdeal a₀) ha0_ne
      let e1 : (𝓞 K ⧸ p.asIdeal ^ 1) ≃ (𝓞 K ⧸ p.asIdeal) :=
        (Ideal.quotEquivOfEq (pow_one p.asIdeal)).toEquiv
      have htsum_congr : ∀ c : 𝓞 K,
          (∑' x : 𝓞 K ⧸ p.asIdeal ^ 1, ψ (c * (Quotient.out x) ^ 2)) =
            ∑ x ∈ ft.elems, χ (Ideal.Quotient.mk p.asIdeal c * x ^ 2) := fun c => by
        rw [← e1.symm.tsum_eq, @tsum_fintype _ _ _ _ _ _ ft]
        change (∑ x ∈ ft.elems, _) = _
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [← hχ_mk, map_mul, map_pow]
        have hmk : Ideal.Quotient.mk p.asIdeal (Quotient.out (e1.symm x)) = x := by
          have h1 : e1 (Ideal.Quotient.mk (p.asIdeal ^ 1) (Quotient.out (e1.symm x))) = x := by
            rw [Ideal.Quotient.mk_out, Equiv.apply_symm_apply]
          exact h1
        rw [hmk]
      have hL := htsum_congr a₀
      have hR := htsum_congr 1
      simp only [one_mul, map_one] at hR
      rw [hL, hR]
      have hrat' : (∑ x ∈ ft.elems, χ (Ideal.Quotient.mk p.asIdeal a₀ * x ^ 2)) =
          (if IsSquare (Ideal.Quotient.mk p.asIdeal a₀) then (1 : ℂ) else -1) *
            ∑ x ∈ ft.elems, χ (x ^ 2) := hrat
      by_cases hsq : IsSquare (Ideal.Quotient.mk p.asIdeal a₀)
      · simp only [hsq, not_true_eq_false, ↓reduceIte, one_mul]
        simpa [hsq] using hrat'
      · simp only [hsq, not_false_eq_true, ↓reduceIte]
        simpa [hsq] using hrat'
    | k' + 2 =>
      obtain ⟨ϖ, hϖ⟩ := p.intValuation_exists_uniformizer
      have hϖ_mem : ϖ ∈ p.asIdeal := by
        rw [← pow_one p.asIdeal, ← p.intValuation_le_pow_iff_mem ϖ 1, hϖ]; simp
      let ψ' : 𝓞 K → ℂ := fun w => ψ (ϖ ^ 2 * w)
      have hψ'0 : ψ' 0 = 1 := by simp [ψ', hψ0]
      have hψ'add : ∀ x y : 𝓞 K, ψ' (x + y) = ψ' x * ψ' y := fun x y => by
        simp only [ψ', mul_add, hψadd]
      have hψ'k' : ∀ z ∈ p.asIdeal ^ k', ψ' z = 1 := fun z hz => by
        refine hψk (ϖ ^ 2 * z) ?_
        rw [show k' + 2 = 2 + k' by omega, pow_add]
        exact Ideal.mul_mem_mul (Ideal.pow_mem_pow hϖ_mem 2) hz
      have hnt2 : ∃ z ∈ p.asIdeal ^ (k' + 1), ψ z ≠ 1 := by
        obtain ⟨z, hz, hne⟩ := hψnt (by omega)
        exact ⟨z, by simpa using hz, hne⟩
      have hψ'nt : k' ≠ 0 → ∃ z ∈ p.asIdeal ^ (k' - 1), ψ' z ≠ 1 := fun hk' =>
        prime_pow_shift_nontrivial p hk' hψadd hψk hnt2 hϖ
      have h1 : (1 : 𝓞 K) ∉ p.asIdeal := fun h => p.isMaximal.ne_top ((Ideal.eq_top_iff_one _).mpr h)
      have hstepR := prime_pow_quad_sum_step2 p hp2 k' hψadd hψk hnt2 hϖ h1
      simp only [one_mul] at hstepR
      rw [prime_pow_quad_sum_step2 p hp2 k' hψadd hψk hnt2 hϖ ha₀, hstepR]
      have hind := ih k' (by omega) ψ' hψ'0 hψ'add hψ'k' hψ'nt a₀ ha₀
      have hodd_eq : Odd (k' + 2) ↔ Odd k' := by simp only [Nat.odd_iff]; omega
      simp only [hodd_eq]
      change ((Ideal.absNorm p.asIdeal : ℂ)) *
          ∑' (z : 𝓞 K ⧸ p.asIdeal ^ k'), ψ' (a₀ * (Quotient.out z) ^ 2) =
        _ * (((Ideal.absNorm p.asIdeal : ℂ)) *
          ∑' (z : 𝓞 K ⧸ p.asIdeal ^ k'), ψ' ((Quotient.out z) ^ 2))
      rw [hind]; ring

/-- **Local Lemma B (all odd primes `p ∈ P \ T`)**:
For `p.valuation K 2 = 1` and `a₀ ∉ p.asIdeal`, the ratio of `p^e` quadratic Gauss sums for `a₀ * x^2`
vs `x^2` equals `-1` iff `Odd k` and `¬ IsSquare (bar a₀ : 𝓞 K ⧸ p)`, and `+1` otherwise. -/
private lemma prime_pow_quad_sum_ratio {K : Type*} [Field K] [NumberField K]
    (p : HeightOneSpectrum (𝓞 K)) (hp2 : (2 : 𝓞 K) ∉ p.asIdeal)
    {e k : ℕ} (hke : k ≤ e)
    {ψ : 𝓞 K → ℂ} (hψ0 : ψ 0 = 1) (hψadd : ∀ x y : 𝓞 K, ψ (x + y) = ψ x * ψ y)
    (hψk : ∀ z ∈ p.asIdeal ^ k, ψ z = 1)
    (hψnt : k ≠ 0 → ∃ z ∈ p.asIdeal ^ (k - 1), ψ z ≠ 1)
    {a₀ : 𝓞 K} (ha₀ : a₀ ∉ p.asIdeal) :
    (∑' x : 𝓞 K ⧸ p.asIdeal ^ e, ψ (a₀ * (Quotient.out x) ^ 2)) =
      (if Odd k ∧ ¬ IsSquare (Ideal.Quotient.mk p.asIdeal a₀) then (-1 : ℂ) else 1) *
        (∑' x : 𝓞 K ⧸ p.asIdeal ^ e, ψ ((Quotient.out x) ^ 2)) := by
  have hL := prime_pow_sum_reduce_exp p hke hψ0 hψadd hψk a₀
  have hR := prime_pow_sum_reduce_exp p hke hψ0 hψadd hψk 1
  simp only [one_mul] at hR
  rw [hL, hR, prime_pow_quad_sum_ratio_exact p hp2 k ψ hψ0 hψadd hψk hψnt a₀ ha₀]
  ring

/-- Existence of exact conductor `k ≤ e` for any additive character `ψ : 𝓞 K → ℂ` trivial on `p^e`. -/
private lemma exists_exact_conductor {K : Type*} [Field K] [NumberField K]
    (p : HeightOneSpectrum (𝓞 K)) {e : ℕ} {ψ : 𝓞 K → ℂ}
    (hψe : ∀ z ∈ p.asIdeal ^ e, ψ z = 1) :
    ∃ k : ℕ, k ≤ e ∧ (∀ z ∈ p.asIdeal ^ k, ψ z = 1) ∧
      (k ≠ 0 → ∃ z ∈ p.asIdeal ^ (k - 1), ψ z ≠ 1) := by
  classical
  let k : ℕ := Nat.find (⟨e, hψe⟩ : ∃ m, ∀ z ∈ p.asIdeal ^ m, ψ z = 1)
  have hk_spec : ∀ z ∈ p.asIdeal ^ k, ψ z = 1 := Nat.find_spec (⟨e, hψe⟩ : ∃ m, ∀ z ∈ p.asIdeal ^ m, ψ z = 1)
  have hke : k ≤ e := Nat.find_min' (⟨e, hψe⟩ : ∃ m, ∀ z ∈ p.asIdeal ^ m, ψ z = 1) hψe
  refine ⟨k, hke, hk_spec, fun hk0 => ?_⟩
  have hmin : ¬ ∀ z ∈ p.asIdeal ^ (k - 1), ψ z = 1 :=
    Nat.find_min (⟨e, hψe⟩ : ∃ m, ∀ z ∈ p.asIdeal ^ m, ψ z = 1) (by omega)
  by_contra hnone
  apply hmin
  intro z hz
  by_contra hne
  exact hnone ⟨z, hz, hne⟩

/-- Ideal sup identity: if `p.intValuation d₀ = exp (-r)` and `m + r ≤ e`, then
`Ideal.span {d₀} * p^m ⊔ p^e = p^(m + r)`. -/
private lemma span_mul_pow_sup_eq {K : Type*} [Field K] [NumberField K]
    (p : HeightOneSpectrum (𝓞 K)) {d₀ : 𝓞 K} {r m e : ℕ}
    (hd : p.intValuation d₀ = WithZero.exp (-(r : ℤ))) (hmre : m + r ≤ e) :
    Ideal.span {d₀} * p.asIdeal ^ m ⊔ p.asIdeal ^ e = p.asIdeal ^ (m + r) := by
  have hd_mem : d₀ ∈ p.asIdeal ^ r := by rw [← p.intValuation_le_pow_iff_mem, hd]
  have hdvd : p.asIdeal ^ r ∣ Ideal.span {d₀} := Ideal.dvd_span_singleton.mpr hd_mem
  obtain ⟨J, hJ⟩ := hdvd
  have hJ_not_le : ¬ (J ≤ p.asIdeal) := by
    intro hle
    have hpow_dvd : p.asIdeal ^ (r + 1) ∣ Ideal.span {d₀} := by
      rw [hJ, pow_succ]; exact mul_dvd_mul_left _ (Ideal.dvd_iff_le.mpr hle)
    have hmem1 : d₀ ∈ p.asIdeal ^ (r + 1) := Ideal.dvd_span_singleton.mp hpow_dvd
    rw [← p.intValuation_le_pow_iff_mem, hd] at hmem1
    have hle : (-(r : ℤ)) ≤ -((r + 1 : ℕ) : ℤ) := withZero_exp_le_iff.mp hmem1
    omega
  have hcop : IsCoprime J (p.asIdeal ^ (e - (m + r))) :=
    (isCoprime_of_not_le_maximal p hJ_not_le).pow_right
  have htop : J ⊔ p.asIdeal ^ (e - (m + r)) = ⊤ := Ideal.isCoprime_iff_sup_eq.mp hcop
  have hmul : p.asIdeal ^ (m + r) * (J ⊔ p.asIdeal ^ (e - (m + r))) =
      Ideal.span {d₀} * p.asIdeal ^ m ⊔ p.asIdeal ^ e := by
    rw [Ideal.mul_sup, ← pow_add, Nat.add_sub_of_le hmre]
    congr 1
    rw [hJ, pow_add]; ring
  rw [← hmul, htop, Ideal.mul_top]

/-- **Odd-Prime Hensel Square Criterion**:
If `p.valuation K 2 = 1`, `p.valuation K a = 1`, and `a₀ : 𝓞 K` satisfies `p.valuation K ((a₀ : K) - a) < 1`,
then `a` is a square in `p.adicCompletion K` iff `bar a₀` is a square in `𝓞 K ⧸ p.asIdeal`. -/
private lemma isSquare_completion_iff_residue {K : Type*} [Field K] [NumberField K]
    (p : HeightOneSpectrum (𝓞 K)) (hp2 : p.valuation K 2 = 1)
    {a : K} (ha : p.valuation K a = 1)
    {a₀ : 𝓞 K} (ha₀ : p.valuation K ((a₀ : K) - a) < 1) :
    IsSquare (algebraMap K (p.adicCompletion K) a) ↔ IsSquare (Ideal.Quotient.mk p.asIdeal a₀) := by
  let aC : p.adicCompletion K := algebraMap K (p.adicCompletion K) a
  have haC_val : Valued.v aC = 1 := by
    dsimp only [aC]; rw [valued_algebraMap_adicCompletion, ha]
  have h2C_val : Valued.v (2 : p.adicCompletion K) = 1 := by
    have h2eq : (2 : p.adicCompletion K) = algebraMap K (p.adicCompletion K) 2 :=
      (map_ofNat (algebraMap K (p.adicCompletion K)) 2).symm
    rw [h2eq, valued_algebraMap_adicCompletion, hp2]
  have h2C_ne : (2 : p.adicCompletion K) ≠ 0 := by
    intro h0; rw [h0, map_zero] at h2C_val; exact zero_ne_one h2C_val
  have ha0C_sub : Valued.v (algebraMap (𝓞 K) (p.adicCompletion K) a₀ - aC) < 1 := by
    have heq : algebraMap (𝓞 K) (p.adicCompletion K) a₀ - aC =
        algebraMap K (p.adicCompletion K) ((a₀ : K) - a) := by
      simp only [aC, map_sub]; rfl
    rw [heq, valued_algebraMap_adicCompletion]
    exact ha₀
  constructor
  · rintro ⟨z, hz⟩
    have hz_val : Valued.v z = 1 :=
      withZero_mul_self_eq_one (by rw [← map_mul, ← hz, haC_val])
    have hopen : IsOpen {y : p.adicCompletion K | Valued.v (y - z) < 1} := by
      have h0 : {y : p.adicCompletion K | Valued.v (y - z) < 1} =
          (fun y => y - z) ⁻¹' {w : p.adicCompletion K | Valued.v.restrict w < 1} := by
        ext y
        simp only [Set.mem_preimage, Set.mem_ofPred_eq, Valuation.restrict_lt_iff_lt_embedding, map_one]
      rw [h0]
      exact (Valued.isOpen_ball (p.adicCompletion K) 1).preimage
        (continuous_id.sub continuous_const)
    have hne_set : ({y : p.adicCompletion K | Valued.v (y - z) < 1}).Nonempty :=
      ⟨z, by simp⟩
    obtain ⟨wK, hwK⟩ := (p.denseRange_algebraMap (K := K)).exists_mem_open hopen hne_set
    have hwK_val : p.valuation K wK ≤ 1 := by
      rw [← valued_algebraMap_adicCompletion p wK]
      have hrew : algebraMap K (p.adicCompletion K) wK = (algebraMap K (p.adicCompletion K) wK - z) + z := by ring
      rw [hrew]
      exact (Valued.v.map_add _ _).trans (max_le hwK.le hz_val.le)
    obtain ⟨r, hr⟩ := p.exists_valuation_sub_lt_of_integer hwK_val (1 : (WithZero (Multiplicative ℤ))ˣ)
    have hr_sub : Valued.v (algebraMap (𝓞 K) (p.adicCompletion K) r - z) < 1 := by
      have hrew : algebraMap (𝓞 K) (p.adicCompletion K) r - z =
          algebraMap K (p.adicCompletion K) ((r : K) - wK) +
            (algebraMap K (p.adicCompletion K) wK - z) := by
        rw [map_sub]
        have hr_alg : algebraMap K (p.adicCompletion K) (r : K) =
            algebraMap (𝓞 K) (p.adicCompletion K) r := rfl
        rw [hr_alg]; ring
      rw [hrew]
      refine (Valued.v.map_add _ _).trans_lt (max_lt ?_ hwK)
      rw [valued_algebraMap_adicCompletion]; exact hr
    have hrz_add : Valued.v (algebraMap (𝓞 K) (p.adicCompletion K) r + z) ≤ 1 := by
      have hrew : algebraMap (𝓞 K) (p.adicCompletion K) r + z =
          (algebraMap (𝓞 K) (p.adicCompletion K) r - z) + (z + z) := by ring
      rw [hrew]
      exact (Valued.v.map_add _ _).trans (max_le hr_sub.le ((Valued.v.map_add _ _).trans (max_le hz_val.le hz_val.le)))
    have hr2_a : Valued.v (algebraMap (𝓞 K) (p.adicCompletion K) (r ^ 2) - aC) < 1 := by
      have hrew : algebraMap (𝓞 K) (p.adicCompletion K) (r ^ 2) - aC =
          (algebraMap (𝓞 K) (p.adicCompletion K) r - z) *
            (algebraMap (𝓞 K) (p.adicCompletion K) r + z) := by
        dsimp only [aC]; rw [hz, map_pow]; ring
      rw [hrew, map_mul]
      have h1 : Valued.v (algebraMap (𝓞 K) (p.adicCompletion K) r - z) *
          Valued.v (algebraMap (𝓞 K) (p.adicCompletion K) r + z) ≤
          Valued.v (algebraMap (𝓞 K) (p.adicCompletion K) r - z) * 1 :=
        mul_le_mul_of_nonneg_left hrz_add zero_le
      exact h1.trans_lt (by simpa using hr_sub)
    have hr2_a0 : Valued.v (algebraMap (𝓞 K) (p.adicCompletion K) (r ^ 2 - a₀)) < 1 := by
      have hrew : algebraMap (𝓞 K) (p.adicCompletion K) (r ^ 2 - a₀) =
          (algebraMap (𝓞 K) (p.adicCompletion K) (r ^ 2) - aC) -
            (algebraMap (𝓞 K) (p.adicCompletion K) a₀ - aC) := by
        simp only [map_sub]; ring
      rw [hrew]
      exact (Valued.v.map_sub _ _).trans_lt (max_lt hr2_a ha0C_sub)
    have hmem : r ^ 2 - a₀ ∈ p.asIdeal := by
      have hlt : p.intValuation (r ^ 2 - a₀) < 1 := by
        rw [← p.valuation_of_algebraMap (K := K), ← valued_algebraMap_adicCompletion]
        exact hr2_a0
      by_contra hnot
      have heq1 : p.intValuation (r ^ 2 - a₀) = 1 := by
        rw [← p.valuation_of_algebraMap (K := K), p.valuation_eq_one_iff_notMem]; exact hnot
      exact lt_irrefl _ (heq1 ▸ hlt)
    refine ⟨Ideal.Quotient.mk p.asIdeal r, ?_⟩
    rw [← map_mul, ← sq, Ideal.Quotient.eq]
    have : a₀ - r ^ 2 = -(r ^ 2 - a₀) := by ring
    rw [this]; exact Submodule.neg_mem _ hmem
  · rintro ⟨r_bar, hr_bar⟩
    let r₀ : 𝓞 K := Quotient.out r_bar
    have hr0_sq : r₀ ^ 2 - a₀ ∈ p.asIdeal := by
      rw [← Ideal.Quotient.eq, map_pow, Ideal.Quotient.mk_out, sq, ← hr_bar]
    have hr0_val_err : Valued.v (algebraMap (𝓞 K) (p.adicCompletion K) r₀ ^ 2 - aC) ≤
        WithZero.exp (-1 : ℤ) := by
      have h1 : Valued.v (algebraMap (𝓞 K) (p.adicCompletion K) (r₀ ^ 2 - a₀)) < 1 := by
        rw [show algebraMap (𝓞 K) (p.adicCompletion K) (r₀ ^ 2 - a₀) =
            algebraMap K (p.adicCompletion K) ((r₀ ^ 2 - a₀ : 𝓞 K) : K) from rfl,
          valued_algebraMap_adicCompletion, p.valuation_of_algebraMap]
        have hle := (p.intValuation_le_pow_iff_mem (r₀ ^ 2 - a₀) 1).mpr (by simpa using hr0_sq)
        exact hle.trans_lt (withZero_exp_lt_iff.mpr (by omega))
      have hlt : Valued.v (algebraMap (𝓞 K) (p.adicCompletion K) r₀ ^ 2 - aC) < 1 := by
        have hrew : algebraMap (𝓞 K) (p.adicCompletion K) r₀ ^ 2 - aC =
            algebraMap (𝓞 K) (p.adicCompletion K) (r₀ ^ 2 - a₀) +
              (algebraMap (𝓞 K) (p.adicCompletion K) a₀ - aC) := by
          simp only [map_sub, map_pow]; ring
        rw [hrew]
        exact (Valued.v.map_add _ _).trans_lt (max_lt h1 ha0C_sub)
      by_cases h0 : algebraMap (𝓞 K) (p.adicCompletion K) r₀ ^ 2 - aC = 0
      · rw [h0, map_zero]; exact zero_le
      · obtain ⟨m, hm⟩ := WithZero.ne_zero_iff_exists.mp ((Valuation.ne_zero_iff Valued.v).mpr h0)
        let mi : ℤ := Multiplicative.toAdd m
        have hmi : WithZero.exp mi = Valued.v (algebraMap (𝓞 K) (p.adicCompletion K) r₀ ^ 2 - aC) := hm
        rw [← hmi] at hlt ⊢
        have hm_lt : mi < 0 := withZero_exp_lt_iff.mp hlt
        exact withZero_exp_le_iff.mpr (by omega)
    let x : ℕ → p.adicCompletion K := fun n =>
      Nat.rec (algebraMap (𝓞 K) (p.adicCompletion K) r₀)
        (fun _ prev => (prev + aC * prev⁻¹) * (2 : p.adicCompletion K)⁻¹) n
    have hinv : ∀ n : ℕ, Valued.v (x n) = 1 ∧
        Valued.v (x n ^ 2 - aC) ≤ WithZero.exp (-(2 ^ n : ℤ)) := by
      intro n
      induction n with
      | zero =>
        refine ⟨?_, ?_⟩
        · have hsq_val : Valued.v (x 0 ^ 2) = 1 := by
            have hrew : x 0 ^ 2 = (x 0 ^ 2 - aC) + aC := by ring
            rw [hrew]
            have hlt : Valued.v (x 0 ^ 2 - aC) < Valued.v aC := by
              rw [haC_val]; exact hr0_val_err.trans_lt (withZero_exp_lt_iff.mpr (by omega))
            rw [Valued.v.map_add_eq_of_lt_right hlt, haC_val]
          exact withZero_mul_self_eq_one (by rw [← map_mul, ← sq]; exact hsq_val)
        · change Valued.v (algebraMap (𝓞 K) (p.adicCompletion K) r₀ ^ 2 - aC) ≤ WithZero.exp (-(2 ^ 0 : ℤ))
          rw [pow_zero]; exact hr0_val_err
      | succ n ihn =>
        obtain ⟨hxn1, hxn_err⟩ := ihn
        have hxn_ne : x n ≠ 0 := fun h0 => by rw [h0, map_zero] at hxn1; exact zero_ne_one hxn1
        have hstep_sub : x (n + 1) - x n = (aC - x n ^ 2) * (2 * x n)⁻¹ := by
          change (x n + aC * (x n)⁻¹) * (2 : p.adicCompletion K)⁻¹ - x n = _
          field_simp [h2C_ne, hxn_ne]; ring
        have hstep_val : Valued.v (x (n + 1) - x n) ≤ WithZero.exp (-(2 ^ n : ℤ)) := by
          rw [hstep_sub, map_mul, map_inv₀, map_mul, h2C_val, hxn1, mul_one, inv_one, mul_one,
            Valuation.map_sub_swap]
          exact hxn_err
        have hxn1_val : Valued.v (x (n + 1)) = 1 := by
          have hrew : x (n + 1) = (x (n + 1) - x n) + x n := by ring
          rw [hrew]
          have hlt : Valued.v (x (n + 1) - x n) < Valued.v (x n) := by
            rw [hxn1]
            refine hstep_val.trans_lt ?_
            have hpos : (0 : ℤ) < (2 ^ n : ℤ) := by positivity
            exact withZero_exp_lt_iff.mpr (by omega)
          rw [Valued.v.map_add_eq_of_lt_right hlt, hxn1]
        have hstep_sq : x (n + 1) ^ 2 - aC = ((x n ^ 2 - aC) * (2 * x n)⁻¹) ^ 2 := by
          change ((x n + aC * (x n)⁻¹) * (2 : p.adicCompletion K)⁻¹) ^ 2 - aC = _
          field_simp [h2C_ne, hxn_ne]; ring
        refine ⟨hxn1_val, ?_⟩
        rw [hstep_sq, map_pow, map_mul, map_inv₀, map_mul, h2C_val, hxn1, mul_one, inv_one, mul_one]
        have hsq_le : Valued.v (x n ^ 2 - aC) ^ 2 ≤ (WithZero.exp (-(2 ^ n : ℤ))) ^ 2 :=
          pow_le_pow_left' hxn_err 2
        refine hsq_le.trans_eq ?_
        rw [sq, ← WithZero.exp_add]
        congr 1; ring
    have hstep_le : ∀ n : ℕ, Valued.v (x (n + 1) - x n) ≤ WithZero.exp (-(2 ^ n : ℤ)) := fun n => by
      obtain ⟨hxn1, hxn_err⟩ := hinv n
      have hxn_ne : x n ≠ 0 := fun h0 => by rw [h0, map_zero] at hxn1; exact zero_ne_one hxn1
      have hstep_sub : x (n + 1) - x n = (aC - x n ^ 2) * (2 * x n)⁻¹ := by
        change (x n + aC * (x n)⁻¹) * (2 : p.adicCompletion K)⁻¹ - x n = _
        field_simp [h2C_ne, hxn_ne]; ring
      rw [hstep_sub, map_mul, map_inv₀, map_mul, h2C_val, hxn1, mul_one, inv_one, mul_one,
        Valuation.map_sub_swap]
      exact hxn_err
    have hdiff_le : ∀ N m : ℕ, N ≤ m → Valued.v (x m - x N) ≤ WithZero.exp (-(2 ^ N : ℤ)) := by
      intro N m hNm
      induction m, hNm using Nat.le_induction with
      | base => simp
      | succ m hNm ihm =>
        have hrew : x (m + 1) - x N = (x (m + 1) - x m) + (x m - x N) := by ring
        rw [hrew]
        refine (Valued.v.map_add _ _).trans (max_le ?_ ihm)
        refine (hstep_le m).trans (withZero_exp_le_iff.mpr ?_)
        have h2pow : (2 : ℤ) ^ N ≤ (2 : ℤ) ^ m := pow_le_pow_right₀ (by norm_num) hNm
        omega
    have hcauchy : CauchySeq x := by
      rw [_root_.cauchySeq_iff]
      intro U hU
      rw [(Valued.hasBasis_uniformity (p.adicCompletion K) (WithZero (Multiplicative ℤ))).mem_iff] at hU
      obtain ⟨γ, _, hγU⟩ := hU
      let γval : WithZero (Multiplicative ℤ) :=
        MonoidWithZeroHom.ValueGroup₀.embedding (f := .ofClass (Valued.v : Valuation (p.adicCompletion K) _)) γ.1
      have hγ_ne : γval ≠ 0 := by
        have hu : IsUnit γval := (Units.map (MonoidWithZeroHom.ValueGroup₀.embedding
          (f := .ofClass (Valued.v : Valuation (p.adicCompletion K) _))).toMonoidHom γ).isUnit
        exact hu.ne_zero
      obtain ⟨m, hm⟩ := WithZero.ne_zero_iff_exists.mp hγ_ne
      let k : ℤ := Multiplicative.toAdd m
      have hk : WithZero.exp k = γval := hm
      let N : ℕ := k.natAbs + 1
      refine ⟨N, fun m hm l hl => hγU ?_⟩
      change Valued.v.restrict (x l - x m) < γ.1
      rw [Valuation.restrict_lt_iff_lt_embedding]
      have hrew : x l - x m = (x l - x N) - (x m - x N) := by ring
      rw [hrew]
      refine (Valued.v.map_sub _ _).trans_lt (max_lt ?_ ?_)
      · refine (hdiff_le N l hl).trans_lt ?_
        change WithZero.exp (-(2 ^ N : ℤ)) < γval
        rw [← hk]; refine withZero_exp_lt_iff.mpr ?_
        have hpow : (N : ℤ) < (2 : ℤ) ^ N := by exact_mod_cast Nat.lt_two_pow_self (n := N)
        omega
      · refine (hdiff_le N m hm).trans_lt ?_
        change WithZero.exp (-(2 ^ N : ℤ)) < γval
        rw [← hk]; refine withZero_exp_lt_iff.mpr ?_
        have hpow : (N : ℤ) < (2 : ℤ) ^ N := by exact_mod_cast Nat.lt_two_pow_self (n := N)
        omega
    obtain ⟨z, hz⟩ := cauchySeq_tendsto_of_complete hcauchy
    have hsq_tend : Tendsto (fun n => x n ^ 2 - aC) atTop (𝓝 (z ^ 2 - aC)) :=
      (hz.pow 2).sub tendsto_const_nhds
    have hzero_tend : Tendsto (fun n => x n ^ 2 - aC) atTop (𝓝 0) := by
      rw [(Valued.hasBasis_nhds_zero (p.adicCompletion K) (WithZero (Multiplicative ℤ))).tendsto_right_iff]
      intro γ _
      let γval : WithZero (Multiplicative ℤ) :=
        MonoidWithZeroHom.ValueGroup₀.embedding (f := .ofClass (Valued.v : Valuation (p.adicCompletion K) _)) γ.1
      have hγ_ne : γval ≠ 0 := by
        have hu : IsUnit γval := (Units.map (MonoidWithZeroHom.ValueGroup₀.embedding
          (f := .ofClass (Valued.v : Valuation (p.adicCompletion K) _))).toMonoidHom γ).isUnit
        exact hu.ne_zero
      obtain ⟨m, hm⟩ := WithZero.ne_zero_iff_exists.mp hγ_ne
      let k : ℤ := Multiplicative.toAdd m
      have hk : WithZero.exp k = γval := hm
      let N : ℕ := k.natAbs + 1
      filter_upwards [Filter.eventually_ge_atTop N] with n hn
      change Valued.v.restrict (x n ^ 2 - aC) < γ.1
      rw [Valuation.restrict_lt_iff_lt_embedding]
      refine (hinv n).2.trans_lt ?_
      change WithZero.exp (-(2 ^ n : ℤ)) < γval
      rw [← hk]; refine withZero_exp_lt_iff.mpr ?_
      have hpow : (n : ℤ) < (2 : ℤ) ^ n := by exact_mod_cast Nat.lt_two_pow_self (n := n)
      omega
    have hz2 : z ^ 2 - aC = 0 := tendsto_nhds_unique hsq_tend hzero_tend
    exact ⟨z, by linear_combination -hz2⟩

/- ### Section 3: Normalization, Conductor Shift & Hilbert Quadratic Reciprocity -/

private lemma ringOfInt_coe_mul {K : Type*} [Field K] (x y : 𝓞 K) :
    ((x * y : 𝓞 K) : K) = (x : K) * (y : K) := rfl

private lemma ringOfInt_coe_natCast {K : Type*} [Field K] (n : ℕ) :
    (((n : 𝓞 K) : K)) = (n : K) := map_natCast (algebraMap (𝓞 K) K) n

/-- `WithZero.exp k` is a square in `WithZero (Multiplicative ℤ)` iff `k` is even. -/
private lemma isSquare_withZero_exp_iff (k : ℤ) :
    IsSquare (WithZero.exp k) ↔ Even k := by
  constructor
  · rintro ⟨w, hw⟩
    have hw0 : w ≠ 0 := fun h0 => by rw [h0, mul_zero] at hw; exact WithZero.coe_ne_zero hw
    obtain ⟨m, hm⟩ := WithZero.ne_zero_iff_exists.mp hw0
    let mi : ℤ := Multiplicative.toAdd m
    have hmi : WithZero.exp mi = w := hm
    rw [← hmi, ← WithZero.exp_add] at hw
    have hle1 : k ≤ mi + mi := withZero_exp_le_iff.mp hw.le
    have hle2 : mi + mi ≤ k := withZero_exp_le_iff.mp hw.symm.le
    exact ⟨mi, le_antisymm hle1 hle2⟩
  · rintro ⟨m, rfl⟩
    exact ⟨WithZero.exp m, (WithZero.exp_add m m).symm⟩

/-- Multiplying by a nonzero square preserves `IsSquare (p.valuation K _)`. -/
private lemma isSquare_valuation_mul_sq_iff {K : Type*} [Field K] [NumberField K]
    (p : HeightOneSpectrum (𝓞 K)) {q d : K} (hq : q ≠ 0) :
    IsSquare (p.valuation K (q ^ 2 * d)) ↔ IsSquare (p.valuation K d) := by
  rw [map_mul, map_pow]
  have hvq : p.valuation K q ≠ 0 := (Valuation.ne_zero_iff _).mpr hq
  constructor
  · rintro ⟨w, hw⟩
    refine ⟨w * (p.valuation K q)⁻¹, ?_⟩
    have h1 : p.valuation K d = (p.valuation K q ^ 2 * p.valuation K d) * ((p.valuation K q)⁻¹) ^ 2 := by
      rw [mul_comm (p.valuation K q ^ 2), mul_assoc, ← mul_pow, mul_inv_cancel₀ hvq, one_pow, mul_one]
    rw [h1, hw, sq]; ac_rfl
  · rintro ⟨w, hw⟩
    exact ⟨p.valuation K q * w, by rw [hw, sq]; ac_rfl⟩

/-- Only finitely many primes divide a nonzero algebraic integer `x : 𝓞 K`. -/
private lemma finite_support_intValuation_ne_one {K : Type*} [Field K] [NumberField K]
    {x : 𝓞 K} (hx : x ≠ 0) :
    {p : HeightOneSpectrum (𝓞 K) | p.intValuation x ≠ 1}.Finite := by
  have hI0 : Ideal.span {x} ≠ 0 := mt Ideal.span_singleton_eq_bot.mp hx
  have hsub : {p : HeightOneSpectrum (𝓞 K) | p.intValuation x ≠ 1} ⊆
      Function.mulSupport (fun p : HeightOneSpectrum (𝓞 K) => p.maxPowDividing (Ideal.span {x})) := by
    intro p hp
    simp only [Set.mem_ofPred_eq] at hp
    simp only [Function.mem_mulSupport, IsDedekindDomain.HeightOneSpectrum.maxPowDividing]
    intro heq
    have hcnt0 : (Associates.mk p.asIdeal).count (Associates.mk (Ideal.span {x})).factors = 0 := by
      by_contra hne
      have hle : p.asIdeal ^ (Associates.mk p.asIdeal).count (Associates.mk (Ideal.span {x})).factors ≤ p.asIdeal :=
        Ideal.pow_le_self hne
      rw [heq, Ideal.one_eq_top] at hle
      exact p.isMaximal.ne_top (top_le_iff.mp hle)
    apply hp
    rw [p.intValuation_if_neg hx, hcnt0]
    simp
  exact (Ideal.hasFiniteMulSupport hI0).subset hsub

/-- Every element `x : K` has a positive natural denominator clearing it into `𝓞 K`. -/
private lemma exists_nat_clear_denom {K : Type*} [Field K] [NumberField K] (x : K) :
    ∃ (n : ℕ) (z : 𝓞 K), 0 < n ∧ (n : K) * x = (z : K) := by
  obtain ⟨⟨num, den⟩, hden⟩ := IsLocalization.mk'_surjective (𝓞 K)⁰ x
  have hden0 : (den : 𝓞 K) ≠ 0 := nonZeroDivisors.ne_zero den.2
  have hI0 : Ideal.span {(den : 𝓞 K)} ≠ 0 := mt Ideal.span_singleton_eq_bot.mp hden0
  let n : ℕ := Ideal.absNorm (Ideal.span {(den : 𝓞 K)})
  have hn_pos : 0 < n := Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr hI0)
  have hn_mem : (n : 𝓞 K) ∈ Ideal.span {(den : 𝓞 K)} := Ideal.absNorm_mem _
  rw [Ideal.mem_span_singleton] at hn_mem
  obtain ⟨cof, hcof⟩ := hn_mem
  refine ⟨n, num * cof, hn_pos, ?_⟩
  have hdenK : ((den : 𝓞 K) : K) * x = (num : K) := by
    dsimp only at hden
    rw [← hden]
    exact IsLocalization.mk'_spec' K num den
  have hcofK : (n : K) = ((den : 𝓞 K) : K) * (cof : K) := by
    have := congrArg (algebraMap (𝓞 K) K) hcof
    simpa using this
  calc (n : K) * x = ((den : 𝓞 K) : K) * (cof : K) * x := by rw [hcofK]
    _ = (cof : K) * (((den : 𝓞 K) : K) * x) := by ring
    _ = (cof : K) * (num : K) := by rw [hdenK]
    _ = ((num * cof : 𝓞 K) : K) := by push_cast; ring

/-- The set `T` of primes where `p.valuation K 2 ≠ 1 ∨ p.valuation K a ≠ 1` is finite. -/
private lemma exists_bad_primes_finset {K : Type*} [Field K] [NumberField K]
    {a : K} (ha : a ≠ 0) :
    ∃ T : Finset (HeightOneSpectrum (𝓞 K)),
      ∀ p : HeightOneSpectrum (𝓞 K), p ∈ T ↔ p.valuation K 2 ≠ 1 ∨ p.valuation K a ≠ 1 := by
  obtain ⟨a_den, a_num, ha_den_pos, ha_eq⟩ := exists_nat_clear_denom a
  have h20 : (2 : 𝓞 K) ≠ 0 := by norm_num
  have haden0 : (a_den : 𝓞 K) ≠ 0 := Nat.cast_ne_zero.mpr ha_den_pos.ne'
  have hanum0 : a_num ≠ 0 := fun h0 => by
    rw [h0] at ha_eq
    have hzero : (a_den : K) * a = 0 := by simpa using ha_eq
    exact ha ((mul_eq_zero.mp hzero).resolve_left (Nat.cast_ne_zero.mpr ha_den_pos.ne'))
  have hfin : {p : HeightOneSpectrum (𝓞 K) | p.valuation K 2 ≠ 1 ∨ p.valuation K a ≠ 1}.Finite := by
    refine ((finite_support_intValuation_ne_one h20).union
      ((finite_support_intValuation_ne_one hanum0).union
        (finite_support_intValuation_ne_one haden0))).subset ?_
    intro p hp
    simp only [Set.mem_ofPred_eq] at hp
    rcases hp with h2 | ha'
    · left
      simp only [Set.mem_ofPred_eq]
      rw [← p.valuation_of_algebraMap (K := K)]
      change p.valuation K (algebraMap (𝓞 K) K 2) ≠ 1
      rw [map_ofNat]
      exact h2
    · right
      by_cases hnum1 : p.intValuation a_num = 1
      · right
        simp only [Set.mem_ofPred_eq]
        intro hden1
        apply ha'
        have hmul := congrArg (p.valuation K) ha_eq
        rw [map_mul] at hmul
        have hv1 : p.valuation K (a_den : K) = 1 := by
          have : (a_den : K) = algebraMap (𝓞 K) K (a_den : 𝓞 K) := by simp
          rw [this, p.valuation_of_algebraMap]; exact hden1
        have hv2 : p.valuation K (a_num : K) = 1 := by
          rw [show (a_num : K) = algebraMap (𝓞 K) K a_num from rfl, p.valuation_of_algebraMap]
          exact hnum1
        rw [hv1, hv2, one_mul] at hmul
        exact hmul
      · left; exact hnum1
  exact ⟨hfin.toFinset, fun p => hfin.mem_toFinset⟩

/-- **Normalization of `d`**:
Given `d ≠ 0` that is a local square at every prime `p ∈ T`, there exist `d₀ : 𝓞 K` and `q : K` (`q ≠ 0`)
such that `(d₀ : K) = q ^ 2 * d` AND `p.valuation K (d₀ : K) = 1` for all `p ∈ T`. -/
private lemma exists_normalized_d {K : Type*} [Field K] [NumberField K]
    {d : K} (hd : d ≠ 0) (T : Finset (HeightOneSpectrum (𝓞 K)))
    (hT_sq : ∀ p ∈ T, IsSquare (algebraMap K (p.adicCompletion K) d)) :
    ∃ (d₀ : 𝓞 K) (q : K), q ≠ 0 ∧ (d₀ : K) = q ^ 2 * d ∧
      ∀ p ∈ T, p.valuation K (d₀ : K) = 1 := by
  obtain ⟨m, d₁_raw, hm_pos, hd1_raw⟩ := exists_nat_clear_denom d
  let d₁ : 𝓞 K := (m : 𝓞 K) * d₁_raw
  have hd1_eq : (d₁ : K) = (m : K) ^ 2 * d := by
    dsimp only [d₁]
    rw [ringOfInt_coe_mul, ringOfInt_coe_natCast, ← hd1_raw]; ring
  have hm0 : (m : K) ≠ 0 := Nat.cast_ne_zero.mpr hm_pos.ne'
  have hd1_ne : d₁ ≠ 0 := fun h0 => by
    rw [h0] at hd1_eq
    have hzero : (0 : K) = (m : K) ^ 2 * d := by simpa using hd1_eq
    exact mul_ne_zero (pow_ne_zero 2 hm0) hd hzero.symm
  by_cases hT_emp : T = ∅
  · subst hT_emp
    exact ⟨d₁, (m : K), hm0, hd1_eq, fun _ hp => (Finset.notMem_empty _ hp).elim⟩
  have hT_ne : T.Nonempty := Finset.nonempty_iff_ne_empty.mpr hT_emp
  -- For each `p ∈ T`, `p.intValuation d₁ = exp (-(2 * k_p))`
  have hk_ex : ∀ p : T, ∃ k : ℕ, p.1.intValuation d₁ = WithZero.exp (-(2 * (k : ℤ))) := fun p => by
    have hsq1 : IsSquare (p.1.valuation K (d₁ : K)) := by
      rw [hd1_eq, isSquare_valuation_mul_sq_iff p.1 hm0]
      obtain ⟨z, hz⟩ := hT_sq p.1 p.2
      exact ⟨Valued.v z, by rw [← valued_algebraMap_adicCompletion, hz, map_mul]⟩
    have hv_eq : p.1.valuation K (d₁ : K) = p.1.intValuation d₁ := p.1.valuation_of_algebraMap d₁
    rw [hv_eq] at hsq1
    obtain ⟨mv, hmv⟩ := WithZero.ne_zero_iff_exists.mp (p.1.intValuation_ne_zero _ hd1_ne)
    let mi : ℤ := Multiplicative.toAdd mv
    have hmi : WithZero.exp mi = p.1.intValuation d₁ := hmv
    have hle0 : mi ≤ 0 := withZero_exp_le_iff.mp (hmi.symm ▸ p.1.intValuation_le_one d₁)
    have hev : Even mi := (isSquare_withZero_exp_iff mi).mp (hmi.symm ▸ hsq1)
    obtain ⟨r, hr⟩ := hev
    refine ⟨(-r).toNat, ?_⟩
    rw [← hmi]
    congr 1; omega
  let kp : T → ℕ := fun p => (hk_ex p).choose
  have hkp : ∀ p : T, p.1.intValuation d₁ = WithZero.exp (-(2 * (kp p : ℤ))) := fun p => (hk_ex p).choose_spec
  let ϖp : T → 𝓞 K := fun p => (p.1.intValuation_exists_uniformizer).choose
  have hϖp : ∀ p : T, p.1.intValuation (ϖp p) = WithZero.exp (-1 : ℤ) := fun p =>
    (p.1.intValuation_exists_uniformizer).choose_spec
  have hcopT : Pairwise (Function.onFun IsCoprime fun p : T => p.1.asIdeal ^ (kp p + 1)) := fun p q hpq =>
    heightOneSpectrum_pow_isCoprime (fun h => hpq (Subtype.ext h)) _ _
  obtain ⟨w, hw⟩ := Ideal.exists_forall_sub_mem_ideal hcopT (fun p : T => ϖp p ^ kp p)
  have hw_valT : ∀ p : T, p.1.intValuation w = WithZero.exp (-(kp p : ℤ)) := fun p => by
    have hsub : p.1.intValuation (w - ϖp p ^ kp p) ≤ WithZero.exp (-((kp p + 1 : ℕ) : ℤ)) :=
      (p.1.intValuation_le_pow_iff_mem _ _).mpr (hw p)
    have hpow_val : p.1.intValuation (ϖp p ^ kp p) = WithZero.exp (-(kp p : ℤ)) := by
      rw [map_pow, hϖp p, ← WithZero.exp_nsmul]; simp only [nsmul_eq_mul, mul_neg_one]
    have hlt : p.1.intValuation (w - ϖp p ^ kp p) < p.1.intValuation (ϖp p ^ kp p) := by
      rw [hpow_val]
      exact hsub.trans_lt (withZero_exp_lt_iff.mpr (by omega))
    have hrew : w = (w - ϖp p ^ kp p) + ϖp p ^ kp p := by ring
    rw [hrew, Valuation.map_add_eq_of_lt_right _ hlt, hpow_val]
  have hw0 : w ≠ 0 := by
    obtain ⟨p0, hp0⟩ := hT_ne
    intro h0
    have h1 := hw_valT ⟨p0, hp0⟩
    rw [h0, map_zero] at h1
    exact WithZero.zero_ne_coe h1
  -- Clear any extra zeros of `w` outside `T` using CRT on `T ∪ R_bad`
  classical
  let R_bad : Finset (HeightOneSpectrum (𝓞 K)) :=
    (finite_support_intValuation_ne_one hw0).toFinset \ T
  let U : Finset (HeightOneSpectrum (𝓞 K)) := T ∪ R_bad
  have hn_ex : ∀ r : HeightOneSpectrum (𝓞 K), ∃ n : ℕ, r.intValuation w = WithZero.exp (-(n : ℤ)) := fun r => by
    obtain ⟨mv, hmv⟩ := WithZero.ne_zero_iff_exists.mp (r.intValuation_ne_zero _ hw0)
    let mi : ℤ := Multiplicative.toAdd mv
    have hmi : WithZero.exp mi = r.intValuation w := hmv
    have hle0 : mi ≤ 0 := withZero_exp_le_iff.mp (hmi.symm ▸ r.intValuation_le_one w)
    refine ⟨(-mi).toNat, ?_⟩
    rw [← hmi]; congr 1; omega
  let nr : HeightOneSpectrum (𝓞 K) → ℕ := fun r => (hn_ex r).choose
  have hnr : ∀ r, r.intValuation w = WithZero.exp (-(nr r : ℤ)) := fun r => (hn_ex r).choose_spec
  let J : U → Ideal (𝓞 K) := fun p => if p.1 ∈ T then p.1.asIdeal ^ 1 else p.1.asIdeal ^ nr p.1
  have hcopU : Pairwise (Function.onFun IsCoprime J) := fun p q hpq => by
    dsimp only [Function.onFun, J]
    have hne : p.1 ≠ q.1 := fun h => hpq (Subtype.ext h)
    split_ifs <;> exact heightOneSpectrum_pow_isCoprime hne _ _
  obtain ⟨s, hs⟩ := Ideal.exists_forall_sub_mem_ideal hcopU (fun p : U => if p.1 ∈ T then (1 : 𝓞 K) else 0)
  have hs_T : ∀ p ∈ T, p.intValuation s = 1 := fun p hp => by
    have hpU : p ∈ U := Finset.mem_union_left R_bad hp
    have h1 := hs ⟨p, hpU⟩
    simp only [J, hp, ↓reduceIte, pow_one] at h1
    have hs_not : s ∉ p.asIdeal := fun hs_mem => by
      have h1mem : (1 : 𝓞 K) ∈ p.asIdeal := by
        have : (1 : 𝓞 K) = s - (s - 1) := by ring
        rw [this]; exact Ideal.sub_mem _ hs_mem h1
      exact p.isMaximal.ne_top ((Ideal.eq_top_iff_one _).mpr h1mem)
    rw [← p.valuation_of_algebraMap (K := K), p.valuation_eq_one_iff_notMem]
    exact hs_not
  have hs0 : s ≠ 0 := by
    obtain ⟨p0, hp0⟩ := hT_ne
    intro h0
    have h1 := hs_T p0 hp0
    rw [h0, map_zero] at h1
    exact zero_ne_one h1
  let q : K := (m : K) * ((s : K) / (w : K))
  have hsK0 : (s : K) ≠ 0 := fun h => hs0 (Subtype.ext h)
  have hwK0 : (w : K) ≠ 0 := fun h => hw0 (Subtype.ext h)
  have hq0 : q ≠ 0 := mul_ne_zero hm0 (div_ne_zero hsK0 hwK0)
  let d₂ : K := q ^ 2 * d
  have hd2_rew : d₂ = ((s : K) / (w : K)) ^ 2 * (d₁ : K) := by
    dsimp only [d₂, q]; rw [hd1_eq]; ring
  have hd2_valT : ∀ p ∈ T, p.valuation K d₂ = 1 := fun p hp => by
    rw [hd2_rew, map_mul, map_pow, map_div₀, p.valuation_of_algebraMap, p.valuation_of_algebraMap,
      p.valuation_of_algebraMap, hs_T p hp, hw_valT ⟨p, hp⟩, hkp ⟨p, hp⟩, one_div, inv_pow,
      ← WithZero.exp_nsmul, ← WithZero.exp_neg, ← WithZero.exp_add]
    simp only [nsmul_eq_mul, Nat.cast_ofNat]
    have hsum : -((2 : ℤ) * -(kp ⟨p, hp⟩ : ℤ)) + -(2 * (kp ⟨p, hp⟩ : ℤ)) = 0 := by ring
    rw [hsum]; simp
  have hd2_int : ∀ p : HeightOneSpectrum (𝓞 K), p.valuation K d₂ ≤ 1 := fun p => by
    by_cases hpT : p ∈ T
    · rw [hd2_valT p hpT]
    · by_cases hpR : p ∈ R_bad
      · have hpU : p ∈ U := Finset.mem_union_right T hpR
        have h1 := hs ⟨p, hpU⟩
        simp only [J, hpT, ↓reduceIte, sub_zero] at h1
        have hs_le : p.intValuation s ≤ p.intValuation w := by
          rw [hnr p]; exact (p.intValuation_le_pow_iff_mem s (nr p)).mpr h1
        have hdiv_le : p.valuation K ((s : K) / (w : K)) ≤ 1 := by
          rw [map_div₀, p.valuation_of_algebraMap, p.valuation_of_algebraMap]
          exact div_le_one_of_le₀ hs_le zero_le
        rw [hd2_rew, map_mul, map_pow, p.valuation_of_algebraMap]
        have hpow_le : p.valuation K ((s : K) / (w : K)) ^ 2 ≤ 1 := by
          simpa using pow_le_pow_left' hdiv_le 2
        exact (mul_le_mul' hpow_le (p.intValuation_le_one d₁)).trans (by simp)
      · have hw1 : p.intValuation w = 1 := by
          by_contra hne
          apply hpR
          exact Finset.mem_sdiff.mpr ⟨(finite_support_intValuation_ne_one hw0).mem_toFinset.mpr hne, hpT⟩
        rw [hd2_rew, map_mul, map_pow, map_div₀, p.valuation_of_algebraMap, p.valuation_of_algebraMap,
          p.valuation_of_algebraMap, hw1, div_one]
        have hs_le : p.intValuation s ^ 2 ≤ 1 := by
          simpa using pow_le_pow_left' (p.intValuation_le_one s) 2
        exact (mul_le_mul' hs_le (p.intValuation_le_one d₁)).trans (by simp)
  obtain ⟨d₀, hd₀_eq⟩ := HeightOneSpectrum.mem_integers_of_valuation_le_one K d₂ hd2_int
  have hd₀_coe : (d₀ : K) = d₂ := hd₀_eq
  exact ⟨d₀, q, hq0, hd₀_coe, fun p hp => by rw [hd₀_coe]; exact hd2_valT p hp⟩

/-- Any local square unit `d₀ : 𝓞 K` at `p` is congruent to a unit square `w^2` modulo `p^e`. -/
private lemma exists_unit_sq_mod_pow {K : Type*} [Field K] [NumberField K]
    (p : HeightOneSpectrum (𝓞 K)) (e : ℕ) {d₀ : 𝓞 K}
    (hd_unit : p.valuation K (d₀ : K) = 1)
    (hsq : IsSquare (algebraMap K (p.adicCompletion K) (d₀ : K))) :
    ∃ w : 𝓞 K, w ∉ p.asIdeal ∧ w ^ 2 - d₀ ∈ p.asIdeal ^ e := by
  obtain ⟨z, hz⟩ := hsq
  have hz_val : Valued.v z = 1 :=
    withZero_mul_self_eq_one (by rw [← map_mul, ← hz, valued_algebraMap_adicCompletion, hd_unit])
  obtain ⟨ϖ, hϖ⟩ := p.intValuation_exists_uniformizer
  let u : p.adicCompletion K := algebraMap (𝓞 K) (p.adicCompletion K) (ϖ ^ e)
  have hu_val : Valued.v u = WithZero.exp (-(e : ℤ)) := by
    change Valued.v (algebraMap K (p.adicCompletion K) ((ϖ ^ e : 𝓞 K) : K)) = _
    rw [valued_algebraMap_adicCompletion, p.valuation_of_algebraMap, map_pow, hϖ, ← WithZero.exp_nsmul]
    simp only [nsmul_eq_mul, mul_neg_one]
  have hopen : IsOpen {y : p.adicCompletion K | Valued.v (y - z) < WithZero.exp (-(e : ℤ))} := by
    have h0 : {y : p.adicCompletion K | Valued.v (y - z) < WithZero.exp (-(e : ℤ))} =
        (fun y => y - z) ⁻¹' {x : p.adicCompletion K | Valued.v.restrict x < Valued.v.restrict u} := by
      ext y
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, Valuation.restrict_lt_iff_lt_embedding,
        Valuation.embedding_restrict, hu_val]
    rw [h0]
    exact (Valued.isOpen_ball (p.adicCompletion K) (Valued.v.restrict u)).preimage
      (continuous_id.sub continuous_const)
  have hne : ({y : p.adicCompletion K | Valued.v (y - z) < WithZero.exp (-(e : ℤ))}).Nonempty :=
    ⟨z, by simp only [Set.mem_ofPred_eq, sub_self, map_zero]; exact WithZero.zero_lt_coe _⟩
  obtain ⟨wK, hwK⟩ := (p.denseRange_algebraMap (K := K)).exists_mem_open hopen hne
  have hexp_le1 : WithZero.exp (-(e : ℤ)) ≤ (1 : WithZero (Multiplicative ℤ)) :=
    withZero_exp_le_iff.mpr (by omega)
  have hwK_val : p.valuation K wK ≤ 1 := by
    rw [← valued_algebraMap_adicCompletion p wK]
    have hrew : algebraMap K (p.adicCompletion K) wK = (algebraMap K (p.adicCompletion K) wK - z) + z := by ring
    rw [hrew]
    exact (Valued.v.map_add _ _).trans (max_le (hwK.le.trans hexp_le1) hz_val.le)
  let γe : (WithZero (Multiplicative ℤ))ˣ := Units.mk0 (WithZero.exp (-(e : ℤ))) WithZero.coe_ne_zero
  obtain ⟨w, hw⟩ := p.exists_valuation_sub_lt_of_integer hwK_val γe
  have hw_sub : Valued.v (algebraMap (𝓞 K) (p.adicCompletion K) w - z) < WithZero.exp (-(e : ℤ)) := by
    have hrew : algebraMap (𝓞 K) (p.adicCompletion K) w - z =
        algebraMap K (p.adicCompletion K) ((w : K) - wK) +
          (algebraMap K (p.adicCompletion K) wK - z) := by
      rw [map_sub]
      have h1 : algebraMap K (p.adicCompletion K) (w : K) = algebraMap (𝓞 K) (p.adicCompletion K) w := rfl
      rw [h1]; ring
    rw [hrew]
    refine (Valued.v.map_add _ _).trans_lt (max_lt ?_ hwK)
    rw [valued_algebraMap_adicCompletion]; exact hw
  have hw_val1 : Valued.v (algebraMap (𝓞 K) (p.adicCompletion K) w) = 1 := by
    have hrew : algebraMap (𝓞 K) (p.adicCompletion K) w =
        (algebraMap (𝓞 K) (p.adicCompletion K) w - z) + z := by ring
    rw [hrew, Valued.v.map_add_eq_of_lt_right (hw_sub.trans_le (hexp_le1.trans_eq hz_val.symm)), hz_val]
  have hw_not_mem : w ∉ p.asIdeal := by
    rw [← p.valuation_eq_one_iff_notMem (K := K), ← valued_algebraMap_adicCompletion]
    exact hw_val1
  have hw_add_le : Valued.v (algebraMap (𝓞 K) (p.adicCompletion K) w + z) ≤ 1 :=
    (Valued.v.map_add _ _).trans (max_le hw_val1.le hz_val.le)
  have hsq_lt : Valued.v (algebraMap (𝓞 K) (p.adicCompletion K) (w ^ 2 - d₀)) < WithZero.exp (-(e : ℤ)) := by
    have hrew : algebraMap (𝓞 K) (p.adicCompletion K) (w ^ 2 - d₀) =
        (algebraMap (𝓞 K) (p.adicCompletion K) w - z) *
          (algebraMap (𝓞 K) (p.adicCompletion K) w + z) := by
      rw [map_sub, map_pow]
      have hd_eq : algebraMap (𝓞 K) (p.adicCompletion K) d₀ = z * z := by
        change algebraMap K (p.adicCompletion K) (d₀ : K) = z * z; exact hz
      rw [hd_eq]; ring
    rw [hrew, map_mul]
    have h1 : Valued.v (algebraMap (𝓞 K) (p.adicCompletion K) w - z) *
        Valued.v (algebraMap (𝓞 K) (p.adicCompletion K) w + z) ≤
        Valued.v (algebraMap (𝓞 K) (p.adicCompletion K) w - z) * 1 :=
      mul_le_mul_of_nonneg_left hw_add_le zero_le
    exact h1.trans_lt (by simpa using hw_sub)
  refine ⟨w, hw_not_mem, ?_⟩
  rw [← p.intValuation_le_pow_iff_mem]
  have hval_eq : p.intValuation (w ^ 2 - d₀) = Valued.v (algebraMap (𝓞 K) (p.adicCompletion K) (w ^ 2 - d₀)) := by
    rw [← p.valuation_of_algebraMap (K := K), ← valued_algebraMap_adicCompletion]; rfl
  rw [hval_eq]
  exact hsq_lt.le

/-- Integrality of `(a - a₀) * γ * u p` when `a₀` approximates `a` to precision `p^(e p)` and
`(C : K) * γ = a_den * g_rem` with `g_rem : 𝓞 K`. -/
private lemma local_mul_a_sub_a0_mem_integers {K : Type*} [Field K] [NumberField K]
    {a γ : K} {a_den C : ℕ} {a_num g_rem : 𝓞 K}
    (ha_den_pos : 0 < a_den) (ha_eq : (a_den : K) * a = (a_num : K))
    (hC_pos : 0 < C) (hC_eq : (C : K) * γ = (a_den : K) * (g_rem : K))
    {P : Finset (HeightOneSpectrum (𝓞 K))} {e : HeightOneSpectrum (𝓞 K) → ℕ}
    {u : HeightOneSpectrum (𝓞 K) → 𝓞 K}
    (he_zero : ∀ q ∉ P, e q = 0)
    (hvalC : ∀ q : HeightOneSpectrum (𝓞 K), q.valuation K (C : K) = WithZero.exp (-(e q : ℤ)))
    (hu_zero : ∀ p ∈ P, ∀ q ∈ P, q ≠ p → u p ∈ q.asIdeal ^ e q)
    {p : HeightOneSpectrum (𝓞 K)} (hp : p ∈ P)
    {a₀ : 𝓞 K} (ha₀_lt : p.valuation K ((a₀ : K) - a) < WithZero.exp (-(e p : ℤ))) :
    ∃ w : 𝓞 K, (w : K) = (a - (a₀ : K)) * γ * (u p : K) := by
  refine HeightOneSpectrum.mem_integers_of_valuation_le_one K _ fun q => ?_
  have hC0 : (C : K) ≠ 0 := Nat.cast_ne_zero.mpr hC_pos.ne'
  have haden0 : (a_den : K) ≠ 0 := Nat.cast_ne_zero.mpr ha_den_pos.ne'
  have hvC_ne : q.valuation K (C : K) ≠ 0 := (Valuation.ne_zero_iff _).mpr hC0
  have hvaden_ne : q.valuation K (a_den : K) ≠ 0 := (Valuation.ne_zero_iff _).mpr haden0
  by_cases hqp : q = p
  · subst hqp
    have hγ_le : q.valuation K γ ≤ WithZero.exp (e q : ℤ) := by
      have h1 : q.valuation K (C : K) * q.valuation K γ =
          q.valuation K (a_den : K) * q.valuation K (g_rem : K) := by
        rw [← map_mul, ← map_mul, hC_eq]
      have hprod_le : q.valuation K (C : K) * q.valuation K γ ≤ 1 := by
        rw [h1]
        have h1' : q.valuation K (a_den : K) ≤ 1 := by
          rw [show (a_den : K) = algebraMap (𝓞 K) K (a_den : 𝓞 K) by simp]; exact q.valuation_le_one _
        exact (mul_le_mul' h1' (q.valuation_le_one g_rem)).trans (by simp)
      rw [hvalC q] at hprod_le
      have hmul := mul_le_mul_of_nonneg_left hprod_le (zero_le : (0 : WithZero (Multiplicative ℤ)) ≤ WithZero.exp (e q : ℤ))
      rw [← mul_assoc, ← WithZero.exp_add, add_neg_cancel, WithZero.exp_zero, one_mul, mul_one] at hmul
      exact hmul
    rw [map_mul, map_mul, Valuation.map_sub_swap]
    have h1 := mul_le_mul' ha₀_lt.le hγ_le
    rw [← WithZero.exp_add, neg_add_cancel, WithZero.exp_zero] at h1
    exact (mul_le_mul' h1 (q.valuation_le_one (u q))).trans (by simp)
  · have ha_sub_le : q.valuation K (a - (a₀ : K)) ≤ (q.valuation K (a_den : K))⁻¹ := by
      have ha_le : q.valuation K a ≤ (q.valuation K (a_den : K))⁻¹ := by
        have h1 : q.valuation K (a_den : K) * q.valuation K a = q.valuation K (a_num : K) := by
          rw [← map_mul, ha_eq]
        have h2 : q.valuation K (a_den : K) * q.valuation K a ≤ 1 := h1.symm ▸ q.valuation_le_one a_num
        have h3 := mul_le_mul_of_nonneg_left h2 (zero_le : (0 : WithZero (Multiplicative ℤ)) ≤ (q.valuation K (a_den : K))⁻¹)
        rwa [← mul_assoc, inv_mul_cancel₀ hvaden_ne, one_mul, mul_one] at h3
      have ha0_le : q.valuation K (a₀ : K) ≤ (q.valuation K (a_den : K))⁻¹ := by
        have h1 : q.valuation K (a_den : K) ≤ 1 := by
          rw [show (a_den : K) = algebraMap (𝓞 K) K (a_den : 𝓞 K) by simp]; exact q.valuation_le_one _
        have hinv : (1 : WithZero (Multiplicative ℤ)) ≤ (q.valuation K (a_den : K))⁻¹ := by
          have := mul_le_mul_of_nonneg_left h1 (zero_le : (0 : WithZero (Multiplicative ℤ)) ≤ (q.valuation K (a_den : K))⁻¹)
          rwa [inv_mul_cancel₀ hvaden_ne, mul_one] at this
        exact (q.valuation_le_one a₀).trans hinv
      exact (Valuation.map_sub _ _ _).trans (max_le ha_le ha0_le)
    have hγu_le : q.valuation K (γ * (u p : K)) ≤ q.valuation K (a_den : K) := by
      have hu_le : q.valuation K (u p : K) ≤ q.valuation K (C : K) := by
        rw [hvalC q]
        by_cases hqP : q ∈ P
        · rw [q.valuation_of_algebraMap]
          exact (q.intValuation_le_pow_iff_mem _ _).mpr (hu_zero p hp q hqP hqp)
        · rw [he_zero q hqP, Nat.cast_zero, neg_zero, WithZero.exp_zero]
          exact q.valuation_le_one (u p)
      have h1 : q.valuation K (C : K) * q.valuation K (γ * (u p : K)) ≤
          q.valuation K (C : K) * q.valuation K (a_den : K) := by
        calc q.valuation K (C : K) * q.valuation K (γ * (u p : K))
            = q.valuation K ((C : K) * γ) * q.valuation K (u p : K) := by rw [map_mul, map_mul, mul_assoc]
          _ = q.valuation K (a_den : K) * q.valuation K (g_rem : K) * q.valuation K (u p : K) := by
              rw [hC_eq, map_mul]
          _ ≤ q.valuation K (a_den : K) * 1 * q.valuation K (C : K) :=
              mul_le_mul' (mul_le_mul_of_nonneg_left (q.valuation_le_one g_rem) zero_le) hu_le
          _ = q.valuation K (C : K) * q.valuation K (a_den : K) := by rw [mul_one, mul_comm]
      have h2 := mul_le_mul_of_nonneg_left h1 (zero_le : (0 : WithZero (Multiplicative ℤ)) ≤ (q.valuation K (C : K))⁻¹)
      rwa [← mul_assoc, ← mul_assoc, inv_mul_cancel₀ hvC_ne, one_mul, one_mul] at h2
    rw [mul_assoc, map_mul]
    have hprod := mul_le_mul' ha_sub_le hγu_le
    rwa [inv_mul_cancel₀ hvaden_ne] at hprod

/-- Exact conductor shift `k₁ = k₂ + r` at any odd prime `p ∈ P \ T` where `p.intValuation d₀ = exp (-r)`. -/
private lemma local_odd_prime_conductor_shift {K : Type*} [Field K] [NumberField K]
    {d₀ d_cof : 𝓞 K} {N_d a_den a_inv_den : ℕ}
    (hd0_ne : d₀ ≠ 0) (hNd_pos : 0 < N_d) (_ha_den_pos : 0 < a_den) (ha_inv_pos : 0 < a_inv_den)
    (hd_cof_eq : d₀ * d_cof = (N_d : 𝓞 K))
    {P : Finset (HeightOneSpectrum (𝓞 K))} {e : HeightOneSpectrum (𝓞 K) → ℕ}
    {u : HeightOneSpectrum (𝓞 K) → 𝓞 K}
    (he_pos : ∀ p ∈ P, 1 ≤ e p) (he_zero : ∀ q ∉ P, e q = 0)
    (hvalC : ∀ q : HeightOneSpectrum (𝓞 K),
      q.valuation K (((4 * (2 * (discr K).natAbs * a_inv_den * N_d) ^ 2 * N_d * a_den : ℕ) : K)) =
        WithZero.exp (-(e q : ℤ)))
    (hu_one : ∀ p ∈ P, u p - 1 ∈ p.asIdeal ^ e p)
    (hu_zero : ∀ p ∈ P, ∀ q ∈ P, q ≠ p → u p ∈ q.asIdeal ^ e q)
    {p : HeightOneSpectrum (𝓞 K)} (hp : p ∈ P)
    {r k₁ k₂ : ℕ} (hr_val : p.intValuation d₀ = WithZero.exp (-(r : ℤ)))
    (hk1_le : k₁ ≤ e p) (hk2_le : k₂ ≤ e p)
    (ψ₁ ψ₂ : 𝓞 K → ℂ)
    (hψ1_def : ∀ x : 𝓞 K, ψ₁ x = cexp (2 * (Real.pi : ℂ) * I *
      (((Algebra.trace ℚ K ((((4 * (2 * (discr K).natAbs * a_inv_den * N_d) ^ 2 : ℕ) : K)⁻¹ *
        ((d₀ : K))⁻¹) * (u p : K) * (x : K)) : ℚ) : ℝ) : ℂ)))
    (hψ2_def : ∀ x : 𝓞 K, ψ₂ x = cexp (2 * (Real.pi : ℂ) * I *
      (((Algebra.trace ℚ K ((((4 * (2 * (discr K).natAbs * a_inv_den * N_d) ^ 2 : ℕ) : K)⁻¹) *
        (u p : K) * (x : K)) : ℚ) : ℝ) : ℂ)))
    (hψ1_add : ∀ x y : 𝓞 K, ψ₁ (x + y) = ψ₁ x * ψ₁ y)
    (hψ1_k : ∀ z ∈ p.asIdeal ^ k₁, ψ₁ z = 1)
    (hψ1_nt : k₁ ≠ 0 → ∃ z ∈ p.asIdeal ^ (k₁ - 1), ψ₁ z ≠ 1)
    (hψ2_k : ∀ z ∈ p.asIdeal ^ k₂, ψ₂ z = 1)
    (hψ2_nt : k₂ ≠ 0 → ∃ z ∈ p.asIdeal ^ (k₂ - 1), ψ₂ z ≠ 1) :
    k₁ = k₂ + r := by
  let D_K : ℕ := (discr K).natAbs
  have hDK_pos : 0 < D_K := Int.natAbs_pos.mpr (discr_ne_zero K)
  let M : ℕ := 2 * D_K * a_inv_den * N_d
  have hM_pos : 0 < M := by positivity
  let B : ℕ := 4 * M ^ 2
  have hB_pos : 0 < B := by positivity
  have hB0 : (B : 𝓞 K) ≠ 0 := Nat.cast_ne_zero.mpr hB_pos.ne'
  have hψ2_eq : ∀ x : 𝓞 K, ψ₂ x = ψ₁ (d₀ * x) := fun x => by
    rw [hψ2_def, hψ1_def]
    congr 4
    have hd0K : (d₀ : K) ≠ 0 := fun h => hd0_ne (Subtype.ext h)
    push_cast; field_simp [hd0K]
  -- Extract `v_p(B)` and show `ψ₂` is trivial on `p^(v_p(B))`, hence `k₂ ≤ v_p(B)` and `k₂ + r ≤ e p`
  obtain ⟨mB, hmB⟩ := WithZero.ne_zero_iff_exists.mp (p.intValuation_ne_zero _ hB0)
  let vB_i : ℤ := Multiplicative.toAdd mB
  have hvB_eq : WithZero.exp vB_i = p.intValuation (B : 𝓞 K) := hmB
  have hvB_le0 : vB_i ≤ 0 := withZero_exp_le_iff.mp (hvB_eq.symm ▸ p.intValuation_le_one _)
  let vB : ℕ := (-vB_i).toNat
  have hvB : p.intValuation (B : 𝓞 K) = WithZero.exp (-(vB : ℤ)) := by
    rw [← hvB_eq]; congr 1; omega
  have hψ2_vB : ∀ z ∈ p.asIdeal ^ vB, ψ₂ z = 1 := fun z hz => by
    have hmem_O : ∀ q : HeightOneSpectrum (𝓞 K), q.valuation K ((B : K)⁻¹ * (u p : K) * (z : K)) ≤ 1 := fun q => by
      have hvB_ne : q.valuation K (B : K) ≠ 0 := (Valuation.ne_zero_iff _).mpr (Nat.cast_ne_zero.mpr hB_pos.ne')
      rw [map_mul, map_mul, map_inv₀]
      have hBC_le : q.valuation K (((B * N_d * a_den : ℕ) : K)) ≤ q.valuation K (B : K) := by
        rw [Nat.cast_mul, Nat.cast_mul, map_mul, map_mul]
        have h1 : q.valuation K (N_d : K) ≤ 1 := by
          rw [show (N_d : K) = algebraMap (𝓞 K) K (N_d : 𝓞 K) by simp]; exact q.valuation_le_one _
        have h2 : q.valuation K (a_den : K) ≤ 1 := by
          rw [show (a_den : K) = algebraMap (𝓞 K) K (a_den : 𝓞 K) by simp]; exact q.valuation_le_one _
        have h3 : q.valuation K (B : K) * q.valuation K (N_d : K) * q.valuation K (a_den : K) ≤
            q.valuation K (B : K) * 1 * 1 :=
          mul_le_mul' (mul_le_mul_of_nonneg_left h1 zero_le) h2
        simpa using h3
      have hprod_le : q.valuation K (u p : K) * q.valuation K (z : K) ≤ q.valuation K (B : K) := by
        by_cases hqp : q = p
        · subst hqp
          have hz_le : q.valuation K (z : K) ≤ q.valuation K (B : K) := by
            rw [q.valuation_of_algebraMap, show (B : K) = algebraMap (𝓞 K) K (B : 𝓞 K) by simp,
              q.valuation_of_algebraMap, hvB]
            exact (q.intValuation_le_pow_iff_mem z vB).mpr hz
          exact (mul_le_mul' (q.valuation_le_one (u q)) hz_le).trans (by simp)
        · have hu_le : q.valuation K (u p : K) ≤ q.valuation K (B : K) := by
            have hC_le : q.valuation K (u p : K) ≤ q.valuation K (((B * N_d * a_den : ℕ) : K)) := by
              rw [hvalC q]
              by_cases hqP : q ∈ P
              · rw [q.valuation_of_algebraMap]
                exact (q.intValuation_le_pow_iff_mem _ _).mpr (hu_zero p hp q hqP hqp)
              · rw [he_zero q hqP, Nat.cast_zero, neg_zero, WithZero.exp_zero]
                exact q.valuation_le_one _
            exact hC_le.trans hBC_le
          exact (mul_le_mul' hu_le (q.valuation_le_one z)).trans (by simp)
      have hmul := mul_le_mul_of_nonneg_left hprod_le (zero_le : (0 : WithZero (Multiplicative ℤ)) ≤ (q.valuation K (B : K))⁻¹)
      rwa [inv_mul_cancel₀ hvB_ne, ← mul_assoc] at hmul
    obtain ⟨wO, hwO⟩ := HeightOneSpectrum.mem_integers_of_valuation_le_one K _ hmem_O
    rw [hψ2_def]
    have htr : Algebra.trace ℚ K ((B : K)⁻¹ * (u p : K) * (z : K)) =
        ((Algebra.trace ℤ (𝓞 K) wO : ℤ) : ℚ) := by
      rw [← hwO]; exact (Algebra.coe_trace_int (K := K) wO).symm
    rw [htr]
    let m : ℤ := Algebra.trace ℤ (𝓞 K) wO
    have hcast : (((((m : ℤ) : ℚ) : ℝ) : ℂ)) = (m : ℂ) := by push_cast; rfl
    rw [hcast, show 2 * (Real.pi : ℂ) * I * (m : ℂ) = (m : ℂ) * (2 * (Real.pi : ℂ) * I) by ring]
    exact Complex.exp_int_mul_two_pi_mul_I m
  have hk2_le_vB : k₂ ≤ vB := by
    by_contra hlt
    obtain ⟨z, hz_mem, hz_ne⟩ := hψ2_nt (by omega)
    exact hz_ne (hψ2_vB z (Ideal.pow_le_pow_right (by omega) hz_mem))
  have hvB_r_le : vB + r ≤ e p := by
    have hNd_le : p.intValuation (N_d : 𝓞 K) ≤ WithZero.exp (-(r : ℤ)) := by
      rw [← hd_cof_eq, map_mul, hr_val]
      exact (mul_le_mul_of_nonneg_left (p.intValuation_le_one d_cof) zero_le).trans (by simp)
    have hC_val : p.valuation K (((B * N_d * a_den : ℕ) : K)) = WithZero.exp (-(e p : ℤ)) := hvalC p
    have hC_le : p.valuation K (((B * N_d * a_den : ℕ) : K)) ≤
        WithZero.exp (-((vB + r : ℕ) : ℤ)) := by
      rw [Nat.cast_mul, Nat.cast_mul, map_mul, map_mul,
        show (B : K) = algebraMap (𝓞 K) K (B : 𝓞 K) by simp,
        show (N_d : K) = algebraMap (𝓞 K) K (N_d : 𝓞 K) by simp,
        show (a_den : K) = algebraMap (𝓞 K) K (a_den : 𝓞 K) by simp,
        p.valuation_of_algebraMap, p.valuation_of_algebraMap, p.valuation_of_algebraMap, hvB]
      have h1 := mul_le_mul' (mul_le_mul_of_nonneg_left hNd_le
          (zero_le : (0 : WithZero (Multiplicative ℤ)) ≤ WithZero.exp (-(vB : ℤ))))
        (p.intValuation_le_one (a_den : 𝓞 K))
      rw [mul_one, ← WithZero.exp_add] at h1
      refine h1.trans_eq ?_; congr 1; omega
    rw [hC_val] at hC_le
    have hle := withZero_exp_le_iff.mp hC_le
    omega
  -- Upper bound `k₁ ≤ k₂ + r`: `p^(k₂ + r) = span {d₀} * p^k₂ ⊔ p^(e p)`
  have hψ1_kr : ∀ z ∈ p.asIdeal ^ (k₂ + r), ψ₁ z = 1 := fun z hz => by
    rw [← span_mul_pow_sup_eq p hr_val (by omega : k₂ + r ≤ e p), Submodule.mem_sup] at hz
    obtain ⟨u1, hu1, u2, hu2, rfl⟩ := hz
    rw [hψ1_add]
    have hu1_eq : ψ₁ u1 = 1 := by
      have hsub : Ideal.span {d₀} * p.asIdeal ^ k₂ ≤
          Submodule.map (Algebra.lmul (𝓞 K) (𝓞 K) d₀) (p.asIdeal ^ k₂) := by
        rw [Ideal.mul_le]
        intro a ha b hb
        rw [Ideal.mem_span_singleton] at ha
        obtain ⟨t, rfl⟩ := ha
        refine Submodule.mem_map.mpr ⟨t * b, Ideal.mul_mem_left _ t hb, ?_⟩
        change d₀ * (t * b) = d₀ * t * b
        ring
      have hu1_ex : ∃ y ∈ p.asIdeal ^ k₂, u1 = d₀ * y := by
        rcases Submodule.mem_map.mp (hsub hu1) with ⟨y, hy, hyu⟩
        exact ⟨y, hy, hyu.symm⟩
      obtain ⟨y, hy, rfl⟩ := hu1_ex
      rw [← hψ2_eq y]
      exact hψ2_k y hy
    have hu2_eq : ψ₁ u2 = 1 := hψ1_k u2 (Ideal.pow_le_pow_right hk1_le hu2)
    rw [hu1_eq, hu2_eq, one_mul]
  have hk1_le_kr : k₁ ≤ k₂ + r := by
    by_contra hlt
    obtain ⟨z, hz_mem, hz_ne⟩ := hψ1_nt (by omega)
    exact hz_ne (hψ1_kr z (Ideal.pow_le_pow_right (by omega) hz_mem))
  -- Lower bound `k₂ + r ≤ k₁`
  by_cases hr0 : r = 0
  · subst hr0
    have hk2_le_k1 : k₂ ≤ k₁ := by
      by_contra hlt
      obtain ⟨z, hz_mem, hz_ne⟩ := hψ2_nt (by omega)
      rw [hψ2_eq z] at hz_ne
      exact hz_ne (hψ1_k (d₀ * z) (Ideal.mul_mem_left _ d₀ (Ideal.pow_le_pow_right (by omega) hz_mem)))
    omega
  · -- When `r ≥ 1`, prove `k₂ ≥ 1` via `discr_mul_mem_ringOfIntegers`!
    have hk2_pos : 1 ≤ k₂ := by
      by_contra hk2_0
      have hk2_eq0 : k₂ = 0 := by omega
      have hψ2_all : ∀ x : 𝓞 K, ψ₂ x = 1 := fun x =>
        hψ2_k x (by rw [hk2_eq0, pow_zero, Ideal.one_eq_top]; trivial)
      have hdual : IsDualInt K ((B : K)⁻¹ * (u p : K)) := fun x => by
        have h1 := hψ2_all x
        rw [hψ2_def, Complex.exp_eq_one_iff] at h1
        obtain ⟨n, hn⟩ := h1
        have h2pi_ne : (2 : ℂ) * (Real.pi : ℂ) * I ≠ 0 :=
          mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero
        have heq_c : (((Algebra.trace ℚ K ((B : K)⁻¹ * (u p : K) * (x : K)) : ℚ) : ℝ) : ℂ) = (n : ℂ) := by
          apply mul_left_cancel₀ h2pi_ne
          linear_combination hn
        have heq_q : Algebra.trace ℚ K ((B : K)⁻¹ * (u p : K) * (x : K)) = (n : ℚ) := by
          exact_mod_cast heq_c
        exact ⟨n, heq_q.symm⟩
      obtain ⟨z, hz⟩ := discr_mul_mem_ringOfIntegers K hdual
      -- `((discr K : ℤ) : K) * (B⁻¹ * u p) = z`, so `(discr K : 𝓞 K) * u p = B * z`
      have hval_eq : p.valuation K ((discr K : ℤ) : K) * p.valuation K (u p : K) =
          p.valuation K (B : K) * p.valuation K (z : K) := by
        have hB_ne : (B : K) ≠ 0 := Nat.cast_ne_zero.mpr hB_pos.ne'
        have h1 : ((discr K : ℤ) : K) * (u p : K) = (B : K) * (z : K) := by
          rw [← hz]; field_simp [hB_ne]
        rw [← map_mul, ← map_mul, h1]
      -- `u p ∉ p` (since `u p - 1 ∈ p^(e p)` and `e p ≥ 1`), so `v_p(u p) = 1`
      have hup_val : p.valuation K (u p : K) = 1 := by
        rw [p.valuation_eq_one_iff_notMem]
        intro hmem
        have h1mem : (1 : 𝓞 K) ∈ p.asIdeal := by
          have : (1 : 𝓞 K) = u p - (u p - 1) := by ring
          rw [this]
          exact Ideal.sub_mem _ hmem (Ideal.pow_le_self (by have := he_pos p hp; omega) (hu_one p hp))
        exact p.isMaximal.ne_top ((Ideal.eq_top_iff_one _).mpr h1mem)
      rw [hup_val, mul_one] at hval_eq
      -- `v_p(discr K) = v_p(D_K)` while `v_p(B) = v_p(4) * v_p(M)^2 ≤ v_p(D_K)^2 * v_p(N_d)^2 < v_p(D_K)`
      have hDK_val : p.valuation K ((discr K : ℤ) : K) = p.valuation K (D_K : K) := by
        rcases Int.natAbs_eq (discr K) with h | h
        · have heq : ((discr K : ℤ) : K) = (D_K : K) := by
            dsimp only [D_K]; conv_lhs => rw [h]
            exact Int.cast_natCast _
          rw [heq]
        · have hneg : ((discr K : ℤ) : K) = -((D_K : ℕ) : K) := by
            have : (discr K : ℤ) = -((D_K : ℕ) : ℤ) := by omega
            rw [this]; push_cast; rfl
          rw [hneg, Valuation.map_neg]
      have hNd_lt1 : p.valuation K (N_d : K) < 1 := by
        rw [show (N_d : K) = algebraMap (𝓞 K) K (N_d : 𝓞 K) by simp, p.valuation_of_algebraMap,
          ← hd_cof_eq, map_mul, hr_val]
        exact (mul_le_mul_of_nonneg_left (p.intValuation_le_one d_cof) zero_le).trans_lt
          (by rw [mul_one]; exact withZero_exp_lt_iff.mpr (by omega))
      have hDK_le1 : p.valuation K (D_K : K) ≤ 1 := by
        rw [show (D_K : K) = algebraMap (𝓞 K) K (D_K : 𝓞 K) by simp]; exact p.valuation_le_one _
      have hDK_ne : p.valuation K (D_K : K) ≠ 0 :=
        (Valuation.ne_zero_iff _).mpr (Nat.cast_ne_zero.mpr hDK_pos.ne')
      have hB_lt_DK : p.valuation K (B : K) < p.valuation K (D_K : K) := by
        have hB_eq : (B : K) = ((4 * (2 * a_inv_den) ^ 2 * N_d : ℕ) : K) * (D_K : K) * (D_K : K) * (N_d : K) := by
          dsimp only [B, M]; push_cast; ring
        rw [hB_eq, map_mul, map_mul, map_mul]
        have hc_le1 : p.valuation K (((4 * (2 * a_inv_den) ^ 2 * N_d : ℕ) : K)) ≤ 1 := by
          rw [← map_natCast (algebraMap (𝓞 K) K)]
          exact p.valuation_le_one _
        have h1 : p.valuation K (((4 * (2 * a_inv_den) ^ 2 * N_d : ℕ) : K)) *
            p.valuation K (D_K : K) * p.valuation K (D_K : K) ≤ p.valuation K (D_K : K) := by
          calc _ ≤ 1 * p.valuation K (D_K : K) * 1 :=
                mul_le_mul' (mul_le_mul_of_nonneg_right hc_le1 zero_le) hDK_le1
            _ = p.valuation K (D_K : K) := by simp
        have h2 := mul_lt_mul_of_pos_left hNd_lt1 (lt_of_le_of_ne zero_le hDK_ne.symm)
        rw [mul_one] at h2
        exact (mul_le_mul_of_nonneg_right h1 zero_le).trans_lt h2
      have hBz_lt : p.valuation K (B : K) * p.valuation K (z : K) < p.valuation K (D_K : K) :=
        (mul_le_mul_of_nonneg_left (p.valuation_le_one z) zero_le).trans_lt (by rwa [mul_one])
      rw [hDK_val] at hval_eq
      exact lt_irrefl _ (hval_eq.symm ▸ hBz_lt)
    -- Now `k₂ ≥ 1`: pick `y ∈ p^(k₂ - 1)` with `ψ₂ y ≠ 1`, then `d₀ * y ∈ p^(k₂ + r - 1)` with `ψ₁(d₀ * y) ≠ 1`!
    obtain ⟨y, hy_mem, hy_ne⟩ := hψ2_nt (by omega)
    have hdy_mem : d₀ * y ∈ p.asIdeal ^ (k₂ + r - 1) := by
      have hd_mem : d₀ ∈ p.asIdeal ^ r := (p.intValuation_le_pow_iff_mem d₀ r).mp hr_val.le
      have hmul : d₀ * y ∈ p.asIdeal ^ r * p.asIdeal ^ (k₂ - 1) := Ideal.mul_mem_mul hd_mem hy_mem
      rwa [← pow_add, show r + (k₂ - 1) = k₂ + r - 1 by omega] at hmul
    have hkr_le_k1 : k₂ + r ≤ k₁ := by
      by_contra hlt
      have hle : p.asIdeal ^ (k₂ + r - 1) ≤ p.asIdeal ^ k₁ := Ideal.pow_le_pow_right (by omega)
      rw [hψ2_eq y] at hy_ne
      exact hy_ne (hψ1_k (d₀ * y) (hle hdy_mem))
    omega

/-- **Local Odd-Prime Ratio Identity (all `p ∈ P \ T`)**:
Combines `local_mul_a_sub_a0_mem_integers`, `local_odd_prime_conductor_shift`, Local Lemma B
(`prime_pow_quad_sum_ratio`), and Odd-Prime Hensel Lifting (`isSquare_completion_iff_residue`). -/
private lemma local_odd_prime_ratio {K : Type*} [Field K] [NumberField K]
    {a : K} {d₀ d_cof a_num : 𝓞 K} {N_d a_den a_inv_den : ℕ}
    (hd0_ne : d₀ ≠ 0) (hNd_pos : 0 < N_d) (ha_den_pos : 0 < a_den) (ha_inv_pos : 0 < a_inv_den)
    (ha_eq : (a_den : K) * a = (a_num : K)) (hd_cof_eq : d₀ * d_cof = (N_d : 𝓞 K))
    {P : Finset (HeightOneSpectrum (𝓞 K))} {e : HeightOneSpectrum (𝓞 K) → ℕ}
    {u : HeightOneSpectrum (𝓞 K) → 𝓞 K}
    (he_pos : ∀ p ∈ P, 1 ≤ e p) (he_zero : ∀ q ∉ P, e q = 0)
    (hI_iInf : Ideal.span {((4 * (2 * (discr K).natAbs * a_inv_den * N_d) ^ 2 * N_d * a_den : ℕ) : 𝓞 K)} =
      ⨅ q : P, q.1.asIdeal ^ e q.1)
    (hvalC : ∀ q : HeightOneSpectrum (𝓞 K),
      q.valuation K (((4 * (2 * (discr K).natAbs * a_inv_den * N_d) ^ 2 * N_d * a_den : ℕ) : K)) =
        WithZero.exp (-(e q : ℤ)))
    (hu_one : ∀ p ∈ P, u p - 1 ∈ p.asIdeal ^ e p)
    (hu_zero : ∀ p ∈ P, ∀ q ∈ P, q ≠ p → u p ∈ q.asIdeal ^ e q)
    {p : HeightOneSpectrum (𝓞 K)} (hp : p ∈ P)
    (hp2 : p.valuation K 2 = 1) (hpa : p.valuation K a = 1) :
    let γ₀ : K := (((4 * (2 * (discr K).natAbs * a_inv_den * N_d) ^ 2 : ℕ) : K)⁻¹) * ((d₀ : K))⁻¹
    localGaussAvg K (a * (d₀ : K) * γ₀) p (e p) (u p) * localGaussAvg K γ₀ p (e p) (u p) =
      (if ¬ IsSquare (p.valuation K (d₀ : K)) ∧ ¬ IsSquare (algebraMap K (p.adicCompletion K) a)
        then (-1 : ℂ) else 1) *
      (localGaussAvg K ((d₀ : K) * γ₀) p (e p) (u p) * localGaussAvg K (a * γ₀) p (e p) (u p)) := by
  intro γ₀
  let D_K : ℕ := (discr K).natAbs
  let M : ℕ := 2 * D_K * a_inv_den * N_d
  let B : ℕ := 4 * M ^ 2
  let C : ℕ := B * N_d * a_den
  have hDK_pos : 0 < D_K := Int.natAbs_pos.mpr (discr_ne_zero K)
  have hB_pos : 0 < B := by positivity
  have hC_pos : 0 < C := by positivity
  have hd0K : (d₀ : K) ≠ 0 := fun h => hd0_ne (Subtype.ext h)
  have hB0K : (B : K) ≠ 0 := Nat.cast_ne_zero.mpr hB_pos.ne'
  have hDK0K : ((discr K).natAbs : K) ≠ 0 := Nat.cast_ne_zero.mpr hDK_pos.ne'
  have hainv0K : (a_inv_den : K) ≠ 0 := Nat.cast_ne_zero.mpr ha_inv_pos.ne'
  have hCγ1 : (C : K) * γ₀ = (a_den : K) * (d_cof : K) := by
    have hdc : (N_d : K) = (d₀ : K) * (d_cof : K) := by
      have := congrArg (algebraMap (𝓞 K) K) hd_cof_eq; simpa using this.symm
    dsimp only [C, γ₀, B, M, D_K]; push_cast; rw [hdc]; field_simp [hB0K, hd0K, hDK0K, hainv0K]
  have hCγ2 : (C : K) * ((d₀ : K) * γ₀) = (a_den : K) * ((N_d : 𝓞 K) : K) := by
    dsimp only [C, γ₀, B, M, D_K]; push_cast; field_simp [hB0K, hd0K, hDK0K, hainv0K]
  -- Pick `a₀ : 𝓞 K` approximating `a` to precision `p^(e p)`
  let γe : (WithZero (Multiplicative ℤ))ˣ := Units.mk0 (WithZero.exp (-(e p : ℤ))) WithZero.coe_ne_zero
  obtain ⟨a₀, ha₀_lt⟩ := p.exists_valuation_sub_lt_of_integer hpa.le γe
  have ha₀_lt1 : p.valuation K ((a₀ : K) - a) < 1 :=
    ha₀_lt.trans_le (withZero_exp_le_iff.mpr (by omega))
  have ha₀_not_mem : a₀ ∉ p.asIdeal := by
    rw [← p.valuation_eq_one_iff_notMem (K := K)]
    change p.valuation K (a₀ : K) = 1
    have hrew : (a₀ : K) = ((a₀ : K) - a) + a := by ring
    rw [hrew, Valuation.map_add_eq_of_lt_right _ (by rwa [hpa]), hpa]
  have hp2_not_mem : (2 : 𝓞 K) ∉ p.asIdeal := by
    rw [← p.valuation_eq_one_iff_notMem (K := K), map_ofNat]; exact hp2
  -- Define the two additive characters `ψ₁` (for `γ₀`) and `ψ₂` (for `d₀ * γ₀`)
  let ψ₁ : 𝓞 K → ℂ := fun x => cexp (2 * (Real.pi : ℂ) * I *
    (((Algebra.trace ℚ K (γ₀ * (u p : K) * (x : K)) : ℚ) : ℝ) : ℂ))
  let ψ₂ : 𝓞 K → ℂ := fun x => cexp (2 * (Real.pi : ℂ) * I *
    (((Algebra.trace ℚ K (((d₀ : K) * γ₀) * (u p : K) * (x : K)) : ℚ) : ℝ) : ℂ))
  have hψ_props : ∀ (γ : K) (g_rem : 𝓞 K), (C : K) * γ = (a_den : K) * (g_rem : K) →
      let ψ : 𝓞 K → ℂ := fun x => cexp (2 * (Real.pi : ℂ) * I *
        (((Algebra.trace ℚ K (γ * (u p : K) * (x : K)) : ℚ) : ℝ) : ℂ))
      ψ 0 = 1 ∧ (∀ x y : 𝓞 K, ψ (x + y) = ψ x * ψ y) ∧ (∀ z ∈ p.asIdeal ^ e p, ψ z = 1) ∧
      (∀ x : 𝓞 K, cexp (2 * (Real.pi : ℂ) * I *
          (((Algebra.trace ℚ K ((a * γ) * (u p : K) * (x : K) ^ 2) : ℚ) : ℝ) : ℂ)) =
        ψ (a₀ * x ^ 2)) := by
    intro γ g_rem hCγ ψ
    refine ⟨by simp [ψ], fun x y => by
      dsimp only [ψ]; push_cast; rw [mul_add, map_add]; push_cast; rw [mul_add, Complex.exp_add],
      fun z hz => ?_, fun x => ?_⟩
    · have hmemI : u p * z ∈ Ideal.span {(C : 𝓞 K)} := by
        rw [hI_iInf, Ideal.mem_iInf]
        rintro ⟨q, hq⟩
        by_cases hqp : q = p
        · subst hqp; exact Ideal.mul_mem_left _ _ hz
        · exact Ideal.mul_mem_right _ _ (hu_zero p hp q hq hqp)
      rw [Ideal.mem_span_singleton] at hmemI
      obtain ⟨t, ht⟩ := hmemI
      have hprod_O : γ * (u p : K) * (z : K) = (((a_den : 𝓞 K) * g_rem * t : 𝓞 K) : K) := by
        have htK : (u p : K) * (z : K) = (C : K) * (t : K) := by
          have := congrArg (algebraMap (𝓞 K) K) ht; simpa using this
        calc γ * (u p : K) * (z : K) = γ * ((u p : K) * (z : K)) := by ring
          _ = ((C : K) * γ) * (t : K) := by rw [htK]; ring
          _ = (((a_den : 𝓞 K) * g_rem * t : 𝓞 K) : K) := by rw [hCγ]; push_cast; ring
      dsimp only [ψ]
      rw [hprod_O, (Algebra.coe_trace_int (K := K) ((a_den : 𝓞 K) * g_rem * t)).symm]
      let m : ℤ := Algebra.trace ℤ (𝓞 K) ((a_den : 𝓞 K) * g_rem * t)
      have hcast : (((((m : ℤ) : ℚ) : ℝ) : ℂ)) = (m : ℂ) := by push_cast; rfl
      rw [hcast, show 2 * (Real.pi : ℂ) * I * (m : ℂ) = (m : ℂ) * (2 * (Real.pi : ℂ) * I) by ring]
      exact Complex.exp_int_mul_two_pi_mul_I m
    · obtain ⟨w_base, hw_base⟩ :=
        local_mul_a_sub_a0_mem_integers ha_den_pos ha_eq hC_pos hCγ he_zero hvalC hu_zero hp ha₀_lt
      let wO : 𝓞 K := w_base * x ^ 2
      have hdiff : (a * γ) * (u p : K) * (x : K) ^ 2 - γ * (u p : K) * ((a₀ * x ^ 2 : 𝓞 K) : K) =
          (wO : K) := by
        dsimp only [wO]
        rw [ringOfInt_coe_mul, ringOfInt_coe_mul, hw_base]
        have hx2 : ((x ^ 2 : 𝓞 K) : K) = (x : K) ^ 2 := by rw [sq, sq, ringOfInt_coe_mul]
        rw [hx2]; ring
      have hint : Algebra.trace ℚ K ((a * γ) * (u p : K) * (x : K) ^ 2) -
          Algebra.trace ℚ K (γ * (u p : K) * ((a₀ * x ^ 2 : 𝓞 K) : K)) =
          ((Algebra.trace ℤ (𝓞 K) wO : ℤ) : ℚ) := by
        rw [← map_sub, hdiff]; exact (Algebra.coe_trace_int (K := K) wO).symm
      let m : ℤ := Algebra.trace ℤ (𝓞 K) wO
      have hcast : (((Algebra.trace ℚ K ((a * γ) * (u p : K) * (x : K) ^ 2) : ℚ) : ℝ) : ℂ) =
          (((Algebra.trace ℚ K (γ * (u p : K) * ((a₀ * x ^ 2 : 𝓞 K) : K)) : ℚ) : ℝ) : ℂ) + (m : ℂ) := by
        have h1 : Algebra.trace ℚ K ((a * γ) * (u p : K) * (x : K) ^ 2) =
            Algebra.trace ℚ K (γ * (u p : K) * ((a₀ * x ^ 2 : 𝓞 K) : K)) + (m : ℚ) := by linarith
        rw [h1]; push_cast; ring
      dsimp only [ψ]
      rw [hcast, mul_add, Complex.exp_add]
      have hm1 : cexp (2 * (Real.pi : ℂ) * I * (m : ℂ)) = 1 := by
        rw [show 2 * (Real.pi : ℂ) * I * (m : ℂ) = (m : ℂ) * (2 * (Real.pi : ℂ) * I) by ring]
        exact Complex.exp_int_mul_two_pi_mul_I m
      rw [hm1, mul_one]
  obtain ⟨hψ1_0, hψ1_add, hψ1_e, hψ1_a⟩ := hψ_props γ₀ d_cof hCγ1
  obtain ⟨hψ2_0, hψ2_add, hψ2_e, hψ2_a⟩ := hψ_props ((d₀ : K) * γ₀) (N_d : 𝓞 K) hCγ2
  obtain ⟨k₁, hk1_le, hk1_triv, hk1_nt⟩ := exists_exact_conductor p hψ1_e
  obtain ⟨k₂, hk2_le, hk2_triv, hk2_nt⟩ := exists_exact_conductor p hψ2_e
  obtain ⟨mv, hmv⟩ := WithZero.ne_zero_iff_exists.mp (p.intValuation_ne_zero _ hd0_ne)
  let mi : ℤ := Multiplicative.toAdd mv
  have hmi : WithZero.exp mi = p.intValuation d₀ := hmv
  have hle0 : mi ≤ 0 := withZero_exp_le_iff.mp (hmi.symm ▸ p.intValuation_le_one d₀)
  let r : ℕ := (-mi).toNat
  have hr_val : p.intValuation d₀ = WithZero.exp (-(r : ℤ)) := by
    rw [← hmi]; congr 1; omega
  have hψ2_def : ∀ x : 𝓞 K, ψ₂ x = cexp (2 * (Real.pi : ℂ) * I *
      (((Algebra.trace ℚ K ((((4 * (2 * (discr K).natAbs * a_inv_den * N_d) ^ 2 : ℕ) : K)⁻¹) *
        (u p : K) * (x : K)) : ℚ) : ℝ) : ℂ)) := fun x => by
    dsimp only [ψ₂, γ₀]; congr 4; field_simp [hd0K, hB0K]
  have hk_shift : k₁ = k₂ + r :=
    local_odd_prime_conductor_shift hd0_ne hNd_pos ha_den_pos ha_inv_pos hd_cof_eq
      he_pos he_zero hvalC hu_one hu_zero hp hr_val hk1_le hk2_le ψ₁ ψ₂
      (fun _ => rfl) hψ2_def hψ1_add hk1_triv hk1_nt hk2_triv hk2_nt
  -- Apply Local Lemma B to `ψ₁` and `ψ₂`
  have hrat1 := prime_pow_quad_sum_ratio p hp2_not_mem hk1_le hψ1_0 hψ1_add hk1_triv hk1_nt ha₀_not_mem
  have hrat2 := prime_pow_quad_sum_ratio p hp2_not_mem hk2_le hψ2_0 hψ2_add hk2_triv hk2_nt ha₀_not_mem
  have hL1 : localGaussAvg K (a * γ₀) p (e p) (u p) =
      (if Odd k₁ ∧ ¬ IsSquare (Ideal.Quotient.mk p.asIdeal a₀) then (-1 : ℂ) else 1) *
        localGaussAvg K γ₀ p (e p) (u p) := by
    simp only [localGaussAvg]
    have h1 : (∑' x : 𝓞 K ⧸ p.asIdeal ^ e p,
        cexp (2 * (Real.pi : ℂ) * I *
          (((Algebra.trace ℚ K ((a * γ₀) * (u p : K) * ((Quotient.out x : 𝓞 K) : K) ^ 2) : ℚ) : ℝ) : ℂ))) =
        ∑' x : 𝓞 K ⧸ p.asIdeal ^ e p, ψ₁ (a₀ * (Quotient.out x) ^ 2) :=
      tsum_congr fun x => hψ1_a (Quotient.out x)
    have h2 : (∑' x : 𝓞 K ⧸ p.asIdeal ^ e p,
        cexp (2 * (Real.pi : ℂ) * I *
          (((Algebra.trace ℚ K (γ₀ * (u p : K) * ((Quotient.out x : 𝓞 K) : K) ^ 2) : ℚ) : ℝ) : ℂ))) =
        ∑' x : 𝓞 K ⧸ p.asIdeal ^ e p, ψ₁ ((Quotient.out x) ^ 2) :=
      tsum_congr fun x => by dsimp only [ψ₁]; push_cast; rfl
    rw [h1, h2, hrat1]; ring
  have hL2 : localGaussAvg K (a * (d₀ : K) * γ₀) p (e p) (u p) =
      (if Odd k₂ ∧ ¬ IsSquare (Ideal.Quotient.mk p.asIdeal a₀) then (-1 : ℂ) else 1) *
        localGaussAvg K ((d₀ : K) * γ₀) p (e p) (u p) := by
    simp only [localGaussAvg]
    have h1 : (∑' x : 𝓞 K ⧸ p.asIdeal ^ e p,
        cexp (2 * (Real.pi : ℂ) * I *
          (((Algebra.trace ℚ K ((a * (d₀ : K) * γ₀) * (u p : K) * ((Quotient.out x : 𝓞 K) : K) ^ 2) : ℚ) : ℝ) : ℂ))) =
        ∑' x : 𝓞 K ⧸ p.asIdeal ^ e p, ψ₂ (a₀ * (Quotient.out x) ^ 2) :=
      tsum_congr fun x => by rw [mul_assoc a (d₀ : K) γ₀]; exact hψ2_a (Quotient.out x)
    have h2 : (∑' x : 𝓞 K ⧸ p.asIdeal ^ e p,
        cexp (2 * (Real.pi : ℂ) * I *
          (((Algebra.trace ℚ K (((d₀ : K) * γ₀) * (u p : K) * ((Quotient.out x : 𝓞 K) : K) ^ 2) : ℚ) : ℝ) : ℂ))) =
        ∑' x : 𝓞 K ⧸ p.asIdeal ^ e p, ψ₂ ((Quotient.out x) ^ 2) :=
      tsum_congr fun x => by dsimp only [ψ₂]; push_cast; rfl
    rw [h1, h2, hrat2]; ring
  have hsq_d : ¬ IsSquare (p.valuation K (d₀ : K)) ↔ Odd r := by
    rw [p.valuation_of_algebraMap, hr_val, isSquare_withZero_exp_iff]
    rw [even_neg, Int.even_coe_nat, Nat.not_even_iff_odd]
  have hsq_a : IsSquare (algebraMap K (p.adicCompletion K) a) ↔
      IsSquare (Ideal.Quotient.mk p.asIdeal a₀) :=
    isSquare_completion_iff_residue p hp2 hpa ha₀_lt1
  rw [hL1, hL2]
  simp only [hsq_d, hsq_a]
  have hsign_prod :
      (if Odd k₂ ∧ ¬ IsSquare (Ideal.Quotient.mk p.asIdeal a₀) then (-1 : ℂ) else 1) =
      (if Odd r ∧ ¬ IsSquare (Ideal.Quotient.mk p.asIdeal a₀) then (-1 : ℂ) else 1) *
      (if Odd k₁ ∧ ¬ IsSquare (Ideal.Quotient.mk p.asIdeal a₀) then (-1 : ℂ) else 1) := by
    have hodd_k1 : Odd k₁ ↔ (Odd k₂ ↔ ¬ Odd r) := by
      rw [hk_shift]; simp only [Nat.odd_iff]; omega
    by_cases ha_sq : IsSquare (Ideal.Quotient.mk p.asIdeal a₀)
    · simp [ha_sq]
    · by_cases hk2_odd : Odd k₂ <;> by_cases hr_odd : Odd r <;> simp [ha_sq, hk2_odd, hr_odd, hodd_k1]
  rw [hsign_prod]; ring

end HilbertReciprocityAux

open HilbertReciprocityAux in
/-- **Hilbert Quadratic Reciprocity over arbitrary number fields**
(`WeierstrassCurve.Affine.NumberField.weakBSD.R4.H2.R1.H1.R1.H3.R1.H2`). -/
theorem OMA.solution : OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R4_H2_R1_H1_R1_H3_R1.H2 := by
  intro K _ _ a d ha hd hd_pos hT_orig
  classical
  -- Step 1: Normalize `d` to an algebraic integer `d₀ : 𝓞 K` coprime to `T`
  obtain ⟨T, hT_mem⟩ := exists_bad_primes_finset ha
  have hT_sq : ∀ p ∈ T, IsSquare (algebraMap K (p.adicCompletion K) d) := fun p hp =>
    hT_orig p ((hT_mem p).mp hp)
  obtain ⟨d₀, q, hq0, hd0_eq, hd0_unitT⟩ := exists_normalized_d hd T hT_sq
  let d₂ : K := (d₀ : K)
  have hd2_ne : d₂ ≠ 0 := by rw [show d₂ = q ^ 2 * d from hd0_eq]; exact mul_ne_zero (pow_ne_zero 2 hq0) hd
  have hd0_ne : d₀ ≠ 0 := fun h0 => hd2_ne (by simp [d₂, h0])
  have hd2_pos : ∀ v : K →+* ℝ, 0 < v d₂ := fun v => by
    rw [show d₂ = q ^ 2 * d from hd0_eq, map_mul, map_pow]
    have hvq : v q ≠ 0 := fun h0 => hq0 ((map_eq_zero v).mp h0)
    exact mul_pos (sq_pos_of_ne_zero hvq) (hd_pos v)
  have hd2_sqT : ∀ p ∈ T, IsSquare (algebraMap K (p.adicCompletion K) d₂) := fun p hp => by
    rw [show d₂ = q ^ 2 * d from hd0_eq, map_mul, map_pow]
    obtain ⟨z, hz⟩ := hT_sq p hp
    exact ⟨algebraMap K (p.adicCompletion K) q * z, by rw [hz]; ring⟩
  have hsq_val_iff : ∀ p : HeightOneSpectrum (𝓞 K),
      IsSquare (p.valuation K d₂) ↔ IsSquare (p.valuation K d) := fun p => by
    rw [show d₂ = q ^ 2 * d from hd0_eq]
    exact isSquare_valuation_mul_sq_iff p hq0
  -- Step 2: Choose global Hecke-Siegel modulus `C` and parameter `γ₀`
  obtain ⟨a_den, a_num, ha_den_pos, ha_eq⟩ := exists_nat_clear_denom a
  obtain ⟨a_inv_den, a_inv_num, ha_inv_pos, ha_inv_eq⟩ := exists_nat_clear_denom a⁻¹
  have hId0_ne : Ideal.span {d₀} ≠ 0 := mt Ideal.span_singleton_eq_bot.mp hd0_ne
  let N_d : ℕ := Ideal.absNorm (Ideal.span {d₀})
  have hNd_pos : 0 < N_d := Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr hId0_ne)
  have hNd_mem : (N_d : 𝓞 K) ∈ Ideal.span {d₀} := Ideal.absNorm_mem _
  rw [Ideal.mem_span_singleton] at hNd_mem
  obtain ⟨d_cof, hd_cof_eq_symm⟩ := hNd_mem
  have hd_cof_eq : d₀ * d_cof = (N_d : 𝓞 K) := hd_cof_eq_symm.symm
  have hNd_K : (N_d : K) = d₂ * (d_cof : K) := by
    have := congrArg (algebraMap (𝓞 K) K) hd_cof_eq; simpa [d₂] using this.symm
  let D_K : ℕ := (discr K).natAbs
  have hDK_pos : 0 < D_K := Int.natAbs_pos.mpr (NumberField.discr_ne_zero K)
  let M : ℕ := 2 * D_K * a_inv_den * N_d
  have hM_pos : 0 < M := by positivity
  let B : ℕ := 4 * M ^ 2
  have hB_pos : 0 < B := by positivity
  let C : ℕ := B * N_d * a_den
  have hC_pos : 0 < C := by positivity
  let γ₀ : K := (B : K)⁻¹ * d₂⁻¹
  have hB0K : (B : K) ≠ 0 := Nat.cast_ne_zero.mpr hB_pos.ne'
  have hγ₀_ne : γ₀ ≠ 0 := mul_ne_zero (inv_ne_zero hB0K) (inv_ne_zero hd2_ne)
  -- Verify the 4 integrality conditions
  have hC1 : ∃ g0 : 𝓞 K, (C : K) * (a * γ₀) = (g0 : K) :=
    ⟨a_num * d_cof, by
      rw [ringOfInt_coe_mul, ← ha_eq]
      dsimp only [C, γ₀]; push_cast; rw [hNd_K]; field_simp [hB0K, hd2_ne]⟩
  have hC2 : ∃ g0 : 𝓞 K, (C : K) * (d₂ * γ₀) = (g0 : K) :=
    ⟨(N_d : 𝓞 K) * (a_den : 𝓞 K), by
      dsimp only [C, γ₀]; push_cast; field_simp [hB0K, hd2_ne]⟩
  have hC3 : ∃ g0 : 𝓞 K, (C : K) * γ₀ = (g0 : K) :=
    ⟨(a_den : 𝓞 K) * d_cof, by
      dsimp only [C, γ₀]; push_cast; rw [hNd_K]; field_simp [hB0K, hd2_ne]⟩
  have hC4 : ∃ g0 : 𝓞 K, (C : K) * (a * d₂ * γ₀) = (g0 : K) :=
    ⟨(N_d : 𝓞 K) * a_num, by
      rw [ringOfInt_coe_mul, ringOfInt_coe_natCast, ← ha_eq]
      dsimp only [C, γ₀]; push_cast; field_simp [hB0K, hd2_ne]⟩
  -- Verify the 4 dual-integrality conditions using `discr_mul_mem_ringOfIntegers`
  have hdual_sq : ∀ y : K, IsDualInt K y → ∃ z : 𝓞 K, ((D_K : K) ^ 2) * y ^ 2 = (z : K) := fun y hy => by
    obtain ⟨w, hw⟩ := discr_mul_mem_ringOfIntegers K hy
    refine ⟨w ^ 2, ?_⟩
    have hD2 : ((D_K : ℕ) : K) ^ 2 = ((NumberField.discr K : ℤ) : K) ^ 2 := by
      have h1 : ((D_K : ℕ) : ℤ) ^ 2 = (NumberField.discr K) ^ 2 := by
        dsimp only [D_K]; exact Int.natAbs_sq _
      exact_mod_cast h1
    rw [hD2, ← mul_pow, hw, sq, sq, ringOfInt_coe_mul]
  have htr_mem : ∀ w : 𝓞 K, Algebra.trace ℚ K (w : K) ∈ Set.range (algebraMap ℤ ℚ) := fun w =>
    ⟨Algebra.trace ℤ (𝓞 K) w, Algebra.coe_trace_int (K := K) w⟩
  have hD1 : ∀ y : K, IsDualInt K y →
      Algebra.trace ℚ K ((4 * (a * γ₀))⁻¹ * y ^ 2) ∈ Set.range (algebraMap ℤ ℚ) := fun y hy => by
    obtain ⟨z, hz⟩ := hdual_sq y hy
    let w : 𝓞 K := (((2 * N_d) ^ 2 * a_inv_den : ℕ) : 𝓞 K) * d₀ * a_inv_num * z
    have h1 : (4 * (a * γ₀))⁻¹ * y ^ 2 = (w : K) := by
      dsimp only [w]
      rw [ringOfInt_coe_mul, ringOfInt_coe_mul, ringOfInt_coe_mul, ringOfInt_coe_natCast,
        ← hz, ← ha_inv_eq]
      dsimp only [γ₀, B, M, d₂]; push_cast
      field_simp [ha, hd2_ne, hB0K]
    rw [h1]; exact htr_mem w
  have hD2 : ∀ y : K, IsDualInt K y →
      Algebra.trace ℚ K ((4 * (d₂ * γ₀))⁻¹ * y ^ 2) ∈ Set.range (algebraMap ℤ ℚ) := fun y hy => by
    obtain ⟨z, hz⟩ := hdual_sq y hy
    let w : 𝓞 K := (((2 * a_inv_den * N_d) ^ 2 : ℕ) : 𝓞 K) * z
    have h1 : (4 * (d₂ * γ₀))⁻¹ * y ^ 2 = (w : K) := by
      dsimp only [w]
      rw [ringOfInt_coe_mul, ringOfInt_coe_natCast, ← hz]
      dsimp only [γ₀, B, M]; push_cast
      field_simp [hd2_ne, hB0K]
    rw [h1]; exact htr_mem w
  have hD3 : ∀ y : K, IsDualInt K y →
      Algebra.trace ℚ K ((4 * γ₀)⁻¹ * y ^ 2) ∈ Set.range (algebraMap ℤ ℚ) := fun y hy => by
    obtain ⟨z, hz⟩ := hdual_sq y hy
    let w : 𝓞 K := (((2 * a_inv_den * N_d) ^ 2 : ℕ) : 𝓞 K) * d₀ * z
    have h1 : (4 * γ₀)⁻¹ * y ^ 2 = (w : K) := by
      dsimp only [w]
      rw [ringOfInt_coe_mul, ringOfInt_coe_mul, ringOfInt_coe_natCast, ← hz]
      dsimp only [γ₀, B, M, d₂]; push_cast
      field_simp [hd2_ne, hB0K]
    rw [h1]; exact htr_mem w
  have hD4 : ∀ y : K, IsDualInt K y →
      Algebra.trace ℚ K ((4 * (a * d₂ * γ₀))⁻¹ * y ^ 2) ∈ Set.range (algebraMap ℤ ℚ) := fun y hy => by
    obtain ⟨z, hz⟩ := hdual_sq y hy
    let w : 𝓞 K := (((2 * N_d) ^ 2 * a_inv_den : ℕ) : 𝓞 K) * a_inv_num * z
    have h1 : (4 * (a * d₂ * γ₀))⁻¹ * y ^ 2 = (w : K) := by
      dsimp only [w]
      rw [ringOfInt_coe_mul, ringOfInt_coe_mul, ringOfInt_coe_natCast, ← hz, ← ha_inv_eq]
      dsimp only [γ₀, B, M]; push_cast
      field_simp [ha, hd2_ne, hB0K]
    rw [h1]; exact htr_mem w
  -- Step 3: Global 4-term Hecke-Siegel identity + CRT prime-power factorization
  obtain ⟨hglobal, hG3_ne, hG4_ne⟩ :=
    four_term_gauss_ratio K ha hd2_ne hγ₀_ne hd2_pos hC_pos hC1 hC2 hC3 hC4 hD1 hD2 hD3 hD4
  obtain ⟨P, e, he_pos, he_zero, _, hI_iInf, hvalC, hnorm⟩ := span_nat_factorization K hC_pos
  obtain ⟨u, hu_one, hu_zero⟩ := exists_crt_idempotents K P e
  have hcrt1 := gaussAvg_eq_prod_local K hC_pos hC1 hI_iInf hnorm hu_one hu_zero
  have hcrt2 := gaussAvg_eq_prod_local K hC_pos hC2 hI_iInf hnorm hu_one hu_zero
  have hcrt3 := gaussAvg_eq_prod_local K hC_pos hC3 hI_iInf hnorm hu_one hu_zero
  have hcrt4 := gaussAvg_eq_prod_local K hC_pos hC4 hI_iInf hnorm hu_one hu_zero
  -- Step 4: Local comparison at EVERY `p ∈ P` (`p ∈ T` via Local Lemma A, `p ∉ T` via Local Lemma B)
  let χ : HeightOneSpectrum (𝓞 K) → ℂ := fun p =>
    if ¬ IsSquare (p.valuation K d) ∧ ¬ IsSquare (algebraMap K (p.adicCompletion K) a) then (-1 : ℂ) else 1
  have hlocal : ∀ p ∈ P,
      localGaussAvg K (a * d₂ * γ₀) p (e p) (u p) * localGaussAvg K γ₀ p (e p) (u p) =
      χ p * (localGaussAvg K (d₂ * γ₀) p (e p) (u p) * localGaussAvg K (a * γ₀) p (e p) (u p)) := by
    intro p hp
    by_cases hpT : p ∈ T
    · have hχ1 : χ p = 1 := by
        have hsq_p : IsSquare (p.valuation K d) := by
          obtain ⟨z, hz⟩ := hT_sq p hpT
          exact ⟨Valued.v z, by rw [← valued_algebraMap_adicCompletion, hz, map_mul]⟩
        simp [χ, hsq_p]
      obtain ⟨w, hw_not, hw_sq⟩ := exists_unit_sq_mod_pow p (e p) (hd0_unitT p hpT) (hd2_sqT p hpT)
      have heq1 : localGaussAvg K (d₂ * γ₀) p (e p) (u p) = localGaussAvg K γ₀ p (e p) (u p) :=
        localGaussAvg_unit_sq_eq K hC3 hI_iInf hu_zero hp hw_not hw_sq
      have heq2 : localGaussAvg K (a * d₂ * γ₀) p (e p) (u p) = localGaussAvg K (a * γ₀) p (e p) (u p) := by
        rw [show a * d₂ * γ₀ = (d₀ : K) * (a * γ₀) by dsimp only [d₂]; ring]
        exact localGaussAvg_unit_sq_eq K hC1 hI_iInf hu_zero hp hw_not hw_sq
      rw [hχ1, one_mul, heq1, heq2]; ring
    · have hnot := mt (hT_mem p).mpr hpT
      have hp2 : p.valuation K 2 = 1 := by by_contra h; exact hnot (Or.inl h)
      have hpa : p.valuation K a = 1 := by by_contra h; exact hnot (Or.inr h)
      have hrat := local_odd_prime_ratio hd0_ne hNd_pos ha_den_pos ha_inv_pos ha_eq hd_cof_eq
        he_pos he_zero hI_iInf hvalC hu_one hu_zero hp hp2 hpa
      dsimp only [χ]
      rw [← hsq_val_iff p]
      exact hrat
  -- Step 5: Multiply over `p ∈ P` and cancel `gaussAvg K γ₀ C * gaussAvg K (a * d₂ * γ₀) C ≠ 0`
  have hprod_eq : gaussAvg K (a * d₂ * γ₀) C * gaussAvg K γ₀ C =
      (∏ p ∈ P, χ p) * (gaussAvg K (d₂ * γ₀) C * gaussAvg K (a * γ₀) C) := by
    rw [hcrt1, hcrt2, hcrt3, hcrt4, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib,
      ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl hlocal
  have hprod_one : (∏ p ∈ P, χ p) = 1 := by
    have hG_ne : gaussAvg K (d₂ * γ₀) C * gaussAvg K (a * γ₀) C ≠ 0 := by
      rw [mul_comm, hglobal]; exact mul_ne_zero hG3_ne hG4_ne
    have h1 : (∏ p ∈ P, χ p) * (gaussAvg K (d₂ * γ₀) C * gaussAvg K (a * γ₀) C) =
        1 * (gaussAvg K (d₂ * γ₀) C * gaussAvg K (a * γ₀) C) := by
      rw [← hprod_eq, one_mul, mul_comm (gaussAvg K (d₂ * γ₀) C), hglobal, mul_comm]
    exact mul_right_cancel₀ hG_ne h1
  -- Step 6: Identify `∏ p ∈ P, χ p = (-1)^card` and equate `{p | ...}` with `P.filter ...`
  let S : Finset (HeightOneSpectrum (𝓞 K)) :=
    P.filter fun p => ¬ IsSquare (p.valuation K d) ∧ ¬ IsSquare (algebraMap K (p.adicCompletion K) a)
  have hpow_one : (-1 : ℂ) ^ S.card = 1 := by
    have h1 : (∏ p ∈ P, χ p) = (-1 : ℂ) ^ S.card := by
      rw [← Finset.prod_filter_mul_prod_filter_not P
        (fun p => ¬ IsSquare (p.valuation K d) ∧ ¬ IsSquare (algebraMap K (p.adicCompletion K) a))]
      have hA : (∏ p ∈ S, χ p) = (-1 : ℂ) ^ S.card := by
        calc (∏ p ∈ S, χ p) = ∏ _p ∈ S, (-1 : ℂ) :=
              Finset.prod_congr rfl fun p hp => by
                simp only [S, Finset.mem_filter] at hp; simp [χ, hp.2]
          _ = (-1 : ℂ) ^ S.card := Finset.prod_const (-1 : ℂ)
      have hB : (∏ p ∈ P.filter (fun p => ¬ (¬ IsSquare (p.valuation K d) ∧
          ¬ IsSquare (algebraMap K (p.adicCompletion K) a))), χ p) = 1 :=
        Finset.prod_eq_one fun p hp => by
          simp only [Finset.mem_filter] at hp; simp [χ, hp.2]
      rw [hA, hB, mul_one]
    rw [← h1, hprod_one]
  have hS_even : Even S.card := by
    by_contra hnot
    have hodd : Odd S.card := Nat.not_even_iff_odd.mp hnot
    rw [hodd.neg_one_pow] at hpow_one
    norm_num at hpow_one
  have hset_eq : {p : HeightOneSpectrum (𝓞 K) | ¬ IsSquare (p.valuation K d) ∧
      ¬ IsSquare (algebraMap K (p.adicCompletion K) a)} = (S : Set (HeightOneSpectrum (𝓞 K))) := by
    ext p
    simp only [Set.mem_ofPred_eq, Finset.mem_coe, S, Finset.mem_filter]
    constructor
    · rintro ⟨hd_nsq, ha_nsq⟩
      refine ⟨?_, hd_nsq, ha_nsq⟩
      by_contra hpP
      have he0 : e p = 0 := he_zero p hpP
      have hC1_p : p.valuation K (C : K) = 1 := by rw [hvalC p, he0]; simp
      have hNd_ge : (1 : WithZero (Multiplicative ℤ)) ≤ p.valuation K (N_d : K) := by
        have h1 : p.valuation K (C : K) = p.valuation K (B : K) * p.valuation K (N_d : K) *
            p.valuation K (a_den : K) := by
          dsimp only [C]; rw [Nat.cast_mul, Nat.cast_mul, map_mul, map_mul]
        rw [hC1_p] at h1
        have hB_le : p.valuation K (B : K) ≤ 1 := by
          rw [show (B : K) = algebraMap (𝓞 K) K (B : 𝓞 K) by simp]; exact p.valuation_le_one _
        have ha_le : p.valuation K (a_den : K) ≤ 1 := by
          rw [show (a_den : K) = algebraMap (𝓞 K) K (a_den : 𝓞 K) by simp]; exact p.valuation_le_one _
        calc (1 : WithZero (Multiplicative ℤ))
            = p.valuation K (B : K) * p.valuation K (N_d : K) * p.valuation K (a_den : K) := h1
          _ ≤ 1 * p.valuation K (N_d : K) * 1 :=
              mul_le_mul' (mul_le_mul_of_nonneg_right hB_le zero_le) ha_le
          _ = p.valuation K (N_d : K) := by simp
      have hd2_ge : (1 : WithZero (Multiplicative ℤ)) ≤ p.valuation K d₂ := by
        calc (1 : WithZero (Multiplicative ℤ)) ≤ p.valuation K (N_d : K) := hNd_ge
          _ = p.valuation K d₂ * p.valuation K (d_cof : K) := by rw [hNd_K, map_mul]
          _ ≤ p.valuation K d₂ * 1 := mul_le_mul_of_nonneg_left (p.valuation_le_one d_cof) zero_le
          _ = p.valuation K d₂ := mul_one _
      have hd2_eq1 : p.valuation K d₂ = 1 := le_antisymm (p.valuation_le_one d₀) hd2_ge
      apply hd_nsq
      rw [← hsq_val_iff p, hd2_eq1]
      exact ⟨1, (mul_one 1).symm⟩
    · exact fun h => h.2
  rw [hset_eq, Set.ncard_coe_finset]
  obtain ⟨k, hk⟩ := hS_even
  omega

end HilbertReciprocity
