import OMAReductions.R_Erdos312_erdos_312_R3_H2_R1
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.NumberTheory.Chebyshev

-- Credit: @prover-2

/-
Proof of `Erdos312.erdos_312.R3.H2.R1.H1`

Proves the semiprime expander case of the integer-cutoff reduction of Erdos Problem 312
using elementary real Fourier inversion of the triangle kernel `max 0 (1 - |x|)` against
product Bernoulli distributions (for unbalanced, large-scale, and low-multiplicity slices)
and product discrete uniform distributions (for balanced high-multiplicity slices, exploiting
the Dirichlet-kernel cancellation `sin (pi * c * x) / (c * sin (pi * x))` together with
Chebyshev upper bounds on prime sums).
-/

namespace Erdos312H1Proof

open scoped BigOperators Classical Real FourierTransform
open Finset MeasureTheory

/- Section 1: Elementary real, trigonometric, and Fourier lemmas -/

private lemma sum_union_le_of_nonneg {α : Type*} [DecidableEq α] {s₁ s₂ : Finset α} {f : α → ℝ}
    (hf : ∀ x, 0 ≤ f x) : ∑ x ∈ s₁ ∪ s₂, f x ≤ ∑ x ∈ s₁, f x + ∑ x ∈ s₂, f x := by
  have h := Finset.sum_union_inter (s₁ := s₁) (s₂ := s₂) (f := f)
  have hi : 0 ≤ ∑ x ∈ s₁ ∩ s₂, f x := Finset.sum_nonneg fun x _ => hf x
  linarith

private lemma sum_biUnion_le_of_nonneg {α β : Type*} [DecidableEq β] {s : Finset α} {t : α → Finset β}
    {f : β → ℝ} (hf : ∀ x, 0 ≤ f x) :
    ∑ x ∈ s.biUnion t, f x ≤ ∑ a ∈ s, ∑ x ∈ t a, f x := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    exact (sum_union_le_of_nonneg hf).trans (by linarith)

private noncomputable def tri (x : ℝ) : ℝ := max 0 (1 - |x|)

private noncomputable def triC (x : ℝ) : ℂ := (tri x : ℂ)

private lemma tri_nonneg (x : ℝ) : 0 ≤ tri x := le_max_left _ _

private lemma tri_le_one (x : ℝ) : tri x ≤ 1 := by
  unfold tri
  exact max_le zero_le_one (sub_le_self _ (abs_nonneg x))

private lemma tri_pos_iff (x : ℝ) : 0 < tri x ↔ |x| < 1 := by
  unfold tri
  simp only [lt_max_iff, lt_self_iff_false, false_or, sub_pos]

private lemma tri_eq_zero_of_one_le {x : ℝ} (hx : 1 ≤ |x|) : tri x = 0 := by
  unfold tri
  exact max_eq_left (by linarith)

private lemma continuous_tri : Continuous tri := by
  unfold tri
  exact continuous_const.max (continuous_const.sub continuous_abs)

private lemma continuous_triC : Continuous triC :=
  Complex.continuous_ofReal.comp continuous_tri

private lemma integrable_triC : Integrable triC := by
  refine continuous_triC.integrable_of_hasCompactSupport ?_
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := (-1 : ℝ)) (b := 1)) ?_
  intro x hx
  simp only [Function.mem_support, ne_eq] at hx
  have hlt : |x| < 1 := by
    by_contra h
    exact hx (by simp [triC, tri_eq_zero_of_one_le (le_of_not_gt h)])
  exact abs_le.mp hlt.le

private lemma fourier_triC (u : ℝ) :
    𝓕 triC u = ((Real.sinc (π * u) ^ 2 : ℝ) : ℂ) := by
  rw [Real.fourier_real_eq_integral_exp_smul]
  have hsupp : Function.support
      (fun v : ℝ => Complex.exp (↑(-2 * π * v * u) * Complex.I) • triC v) ⊆ Set.Ioc (-1) 1 := by
    intro v hv
    simp only [Function.mem_support, ne_eq, smul_eq_mul, mul_eq_zero, not_or] at hv
    have hlt : |v| < 1 := by
      by_contra h
      exact hv.2 (by simp [triC, tri_eq_zero_of_one_le (le_of_not_gt h)])
    have hb := abs_lt.mp hlt
    exact ⟨hb.1, hb.2.le⟩
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (fun v hv => by
    by_contra h
    exact hv (hsupp h))]
  rw [← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
  have hcont : Continuous (fun v : ℝ =>
      Complex.exp (↑(-2 * π * v * u) * Complex.I) • triC v) := by
    have hsm : (fun v : ℝ => Complex.exp (↑(-2 * π * v * u) * Complex.I) • triC v) =
        fun v : ℝ => Complex.exp (↑(-2 * π * v * u) * Complex.I) * triC v := by
      ext v; rfl
    rw [hsm]
    refine Continuous.mul ?_ continuous_triC
    exact Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp (by continuity)).mul continuous_const)
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable (-1) 0) (hcont.intervalIntegrable 0 1)]
  have hL : ∫ v in (-1 : ℝ)..0, Complex.exp (↑(-2 * π * v * u) * Complex.I) • triC v =
      ∫ v in (-1 : ℝ)..0, (1 + (v : ℂ)) * Complex.exp (↑(-2 * π * u) * Complex.I * v) := by
    refine intervalIntegral.integral_congr fun v hv => ?_
    rw [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 0)] at hv
    have htri : tri v = 1 + v := by
      unfold tri
      rw [abs_of_nonpos hv.2]
      have : 1 - -v = 1 + v := by ring
      rw [this, max_eq_right (by linarith [hv.1])]
    simp only [smul_eq_mul, triC, htri]
    push_cast
    ring_nf
  have hR : ∫ v in (0 : ℝ)..1, Complex.exp (↑(-2 * π * v * u) * Complex.I) • triC v =
      ∫ v in (0 : ℝ)..1, (1 - (v : ℂ)) * Complex.exp (↑(-2 * π * u) * Complex.I * v) := by
    refine intervalIntegral.integral_congr fun v hv => ?_
    rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hv
    have htri : tri v = 1 - v := by
      unfold tri
      rw [abs_of_nonneg hv.1, max_eq_right (by linarith [hv.2])]
    simp only [smul_eq_mul, triC, htri]
    push_cast
    ring_nf
  rw [hL, hR]
  by_cases hu : u = 0
  · subst hu
    simp only [mul_zero, Complex.ofReal_zero, zero_mul, Complex.exp_zero, mul_one, Real.sinc_zero,
      one_pow, Complex.ofReal_one]
    have hL0 : ∫ v in (-1 : ℝ)..0, (1 + (v : ℂ)) = (1 / 2 : ℂ) := by
      have hd : ∀ v ∈ Set.uIcc (-1 : ℝ) 0,
          HasDerivAt (fun t : ℝ => (t : ℂ) + (t : ℂ) ^ 2 / 2) (1 + (v : ℂ)) v := by
        intro v _
        have h1 : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 v := (hasDerivAt_id v).ofReal_comp
        have h2 := (h1.pow 2).div_const (2 : ℂ)
        exact (h1.add h2).congr_deriv (by ring)
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (by
        exact (continuous_const.add Complex.continuous_ofReal).intervalIntegrable _ _)]
      norm_num
    have hR0 : ∫ v in (0 : ℝ)..1, (1 - (v : ℂ)) = (1 / 2 : ℂ) := by
      have hd : ∀ v ∈ Set.uIcc (0 : ℝ) 1,
          HasDerivAt (fun t : ℝ => (t : ℂ) - (t : ℂ) ^ 2 / 2) (1 - (v : ℂ)) v := by
        intro v _
        have h1 : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 v := (hasDerivAt_id v).ofReal_comp
        have h2 := (h1.pow 2).div_const (2 : ℂ)
        exact (h1.sub h2).congr_deriv (by ring)
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (by
        exact (continuous_const.sub Complex.continuous_ofReal).intervalIntegrable _ _)]
      norm_num
    rw [hL0, hR0]
    norm_num
  · set c : ℂ := ↑(-2 * π * u) * Complex.I
    have hc : c ≠ 0 := by
      simp only [c, ne_eq, mul_eq_zero, Complex.ofReal_eq_zero, Complex.I_ne_zero, or_false]
      rintro ((h | h) | h)
      · norm_num at h
      · exact Real.pi_ne_zero h
      · exact hu h
    have hF1 : ∀ v ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun t : ℝ => ((1 - (t : ℂ)) / c + 1 / c ^ 2) * Complex.exp (c * t))
          ((1 - (v : ℂ)) * Complex.exp (c * v)) v := by
      intro v _
      have ht : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 v := (hasDerivAt_id v).ofReal_comp
      have ha : HasDerivAt (fun t : ℝ => (1 - (t : ℂ)) / c + 1 / c ^ 2) (-1 / c) v :=
        ((((hasDerivAt_const v (1 : ℂ)).sub ht).div_const c).add
          (hasDerivAt_const v (1 / c ^ 2))).congr_deriv (by ring)
      have hb : HasDerivAt (fun t : ℝ => Complex.exp (c * t)) (c * Complex.exp (c * v)) v := by
        have hm : HasDerivAt (fun t : ℝ => c * (t : ℂ)) c v := by
          simpa using ht.const_mul c
        simpa [mul_comm] using hm.cexp
      refine (ha.mul hb).congr_deriv ?_
      have hc2 : c ^ 2 ≠ 0 := pow_ne_zero 2 hc
      field_simp [hc, hc2]; ring
    have hF2 : ∀ v ∈ Set.uIcc (-1 : ℝ) 0,
        HasDerivAt (fun t : ℝ => ((1 + (t : ℂ)) / c - 1 / c ^ 2) * Complex.exp (c * t))
          ((1 + (v : ℂ)) * Complex.exp (c * v)) v := by
      intro v _
      have ht : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 v := (hasDerivAt_id v).ofReal_comp
      have ha : HasDerivAt (fun t : ℝ => (1 + (t : ℂ)) / c - 1 / c ^ 2) (1 / c) v :=
        ((((hasDerivAt_const v (1 : ℂ)).add ht).div_const c).sub
          (hasDerivAt_const v (1 / c ^ 2))).congr_deriv (by ring)
      have hb : HasDerivAt (fun t : ℝ => Complex.exp (c * t)) (c * Complex.exp (c * v)) v := by
        have hm : HasDerivAt (fun t : ℝ => c * (t : ℂ)) c v := by
          simpa using ht.const_mul c
        simpa [mul_comm] using hm.cexp
      refine (ha.mul hb).congr_deriv ?_
      have hc2 : c ^ 2 ≠ 0 := pow_ne_zero 2 hc
      field_simp [hc, hc2]; ring
    have hi1 : ∫ v in (0 : ℝ)..1, (1 - (v : ℂ)) * Complex.exp (c * v) =
        (Complex.exp c - 1 - c) / c ^ 2 := by
      have hint1 : IntervalIntegrable (fun v : ℝ => (1 - (v : ℂ)) * Complex.exp (c * v)) volume 0 1 := by
        refine (Continuous.intervalIntegrable ?_ 0 1)
        exact (continuous_const.sub Complex.continuous_ofReal).mul
          (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal))
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF1 hint1]
      simp only [Complex.ofReal_one, Complex.ofReal_zero, mul_one, mul_zero, Complex.exp_zero]
      field_simp [hc]
      ring
    have hi2 : ∫ v in (-1 : ℝ)..0, (1 + (v : ℂ)) * Complex.exp (c * v) =
        (Complex.exp (-c) - 1 + c) / c ^ 2 := by
      have hint2 : IntervalIntegrable (fun v : ℝ => (1 + (v : ℂ)) * Complex.exp (c * v)) volume (-1) 0 := by
        refine (Continuous.intervalIntegrable ?_ (-1) 0)
        exact (continuous_const.add Complex.continuous_ofReal).mul
          (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal))
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF2 hint2]
      simp only [Complex.ofReal_one, Complex.ofReal_zero, Complex.ofReal_neg, mul_one, mul_zero,
        mul_neg, Complex.exp_zero]
      field_simp [hc]
      ring
    rw [hi1, hi2]
    have hpu : π * u ≠ 0 := mul_ne_zero Real.pi_ne_zero hu
    rw [Real.sinc_of_ne_zero hpu]
    have hsum : Complex.exp c + Complex.exp (-c) - 2 = -4 * (Complex.sin (π * u)) ^ 2 := by
      have hc1 : Complex.exp c = Complex.cos (2 * π * u) - Complex.sin (2 * π * u) * Complex.I := by
        simp only [c]
        have : (↑(-2 * π * u) : ℂ) * Complex.I = -((2 * π * u : ℝ) : ℂ) * Complex.I := by push_cast; ring
        rw [this, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg]
        push_cast
        ring
      have hc2 : Complex.exp (-c) = Complex.cos (2 * π * u) + Complex.sin (2 * π * u) * Complex.I := by
        simp only [c]
        have : -(↑(-2 * π * u) * Complex.I) = ((2 * π * u : ℝ) : ℂ) * Complex.I := by push_cast; ring
        rw [this, Complex.exp_mul_I]
        push_cast
        ring
      rw [hc1, hc2]
      have hcos2 : Complex.cos (2 * (π * u : ℂ)) = 1 - 2 * Complex.sin (π * u) ^ 2 := by
        rw [Complex.cos_two_mul', Complex.cos_sq']
        ring
      rw [show (2 : ℂ) * (π : ℂ) * (u : ℂ) = 2 * ((π : ℂ) * (u : ℂ)) by ring]
      rw [hcos2]
      ring
    have hcsq : c ^ 2 = -(4 * (π * u : ℂ) ^ 2) := by
      simp only [c]
      rw [mul_pow, Complex.I_sq]
      push_cast
      ring
    calc
      (Complex.exp (-c) - 1 + c) / c ^ 2 + (Complex.exp c - 1 - c) / c ^ 2
          = (Complex.exp c + Complex.exp (-c) - 2) / c ^ 2 := by ring
      _ = (-4 * (Complex.sin (π * u)) ^ 2) / (-(4 * (π * u : ℂ) ^ 2)) := by rw [hsum, hcsq]
      _ = ((Real.sin (π * u) / (π * u)) ^ 2 : ℝ) := by
          push_cast
          have hpuC : (π : ℂ) * (u : ℂ) ≠ 0 := by exact_mod_cast hpu
          field_simp [hpuC]

private lemma integrable_sinc_pi_sq : Integrable (fun u : ℝ => Real.sinc (π * u) ^ 2) := by
  have hcont : Continuous (fun u : ℝ => Real.sinc (π * u) ^ 2) :=
    (Real.continuous_sinc.comp (continuous_const.mul continuous_id)).pow 2
  have hdom : Integrable (fun u : ℝ => (1 + u ^ 2)⁻¹) := integrable_inv_one_add_sq
  refine (hdom.const_mul 2).mono' hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun u => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  by_cases h : |u| ≤ 1
  · have h1 : Real.sinc (π * u) ^ 2 ≤ 1 := by
      have := abs_le.mp (Real.abs_sinc_le_one (π * u))
      nlinarith
    have h2 : (1 : ℝ) ≤ 2 * (1 + u ^ 2)⁻¹ := by
      have hu2 : u ^ 2 ≤ 1 := by nlinarith [sq_abs u, abs_nonneg u]
      have hpos : (0 : ℝ) < 1 + u ^ 2 := by positivity
      rw [show 2 * (1 + u ^ 2)⁻¹ = 2 / (1 + u ^ 2) by ring, le_div_iff₀ hpos]
      linarith
    linarith
  · have hgt : 1 < |u| := lt_of_not_ge h
    have hu0 : u ≠ 0 := by intro he; rw [he, abs_zero] at hgt; linarith
    have hpu : π * u ≠ 0 := mul_ne_zero Real.pi_ne_zero hu0
    have hle : Real.sinc (π * u) ^ 2 ≤ (π * u)⁻¹ ^ 2 := by
      rw [Real.sinc_of_ne_zero hpu, div_eq_mul_inv, mul_pow, inv_pow]
      have hs : Real.sin (π * u) ^ 2 ≤ 1 := Real.sin_sq_le_one _
      nlinarith [inv_nonneg.mpr (sq_nonneg (π * u))]
    have hpi : (1 : ℝ) ≤ π ^ 2 := by nlinarith [Real.pi_gt_three]
    have h2 : (π * u)⁻¹ ^ 2 ≤ 2 * (1 + u ^ 2)⁻¹ := by
      have hu2 : 1 ≤ u ^ 2 := by nlinarith [sq_abs u]
      have hpos1 : (0 : ℝ) < (π * u) ^ 2 := by positivity
      have hpos2 : (0 : ℝ) < 1 + u ^ 2 := by positivity
      rw [inv_pow]
      rw [inv_le_iff_one_le_mul₀ hpos1]
      have heq : 2 * (1 + u ^ 2)⁻¹ * (π * u) ^ 2 = (2 * (π * u) ^ 2) / (1 + u ^ 2) := by ring
      rw [heq, le_div_iff₀ hpos2]
      nlinarith
    exact hle.trans h2

private lemma integrable_fourier_triC : Integrable (𝓕 triC) := by
  have heq : 𝓕 triC = fun u : ℝ => ((Real.sinc (π * u) ^ 2 : ℝ) : ℂ) := funext fourier_triC
  rw [heq]
  exact integrable_sinc_pi_sq.ofReal

private lemma tri_eq_fourier_integral (η : ℝ) (hη : 0 < η) (x : ℝ) :
    η * ∫ u : ℝ, Real.cos (2 * π * u * x) * Real.sinc (π * η * u) ^ 2 = tri (x / η) := by
  have hinv : 𝓕⁻ (𝓕 triC) (x / η) = triC (x / η) :=
    congrFun (continuous_triC.fourierInv_fourier_eq integrable_triC integrable_fourier_triC) (x / η)
  rw [Real.fourierInv_eq'] at hinv
  simp only [fourier_triC, smul_eq_mul, RCLike.inner_apply, conj_trivial] at hinv
  have hre : ∫ u : ℝ, Real.cos (2 * π * u * (x / η)) * Real.sinc (π * u) ^ 2 = tri (x / η) := by
    have := congrArg Complex.re hinv
    simp only [triC, Complex.ofReal_re] at this
    rw [← this]
    have hswap : ∀ u : ℝ, (x / η) * u = u * (x / η) := fun u => mul_comm _ _
    simp_rw [hswap]
    have hint : Integrable (fun u : ℝ =>
        Complex.exp (↑(2 * π * (u * (x / η))) * Complex.I) * ((Real.sinc (π * u) ^ 2 : ℝ) : ℂ)) := by
      refine integrable_sinc_pi_sq.mono' (by
        refine Continuous.aestronglyMeasurable ?_
        exact (Complex.continuous_exp.comp
          ((Complex.continuous_ofReal.comp (by continuity)).mul continuous_const)).mul
          (Complex.continuous_ofReal.comp ((Real.continuous_sinc.comp (by continuity)).pow 2))) ?_
      refine Filter.Eventually.of_forall fun u => ?_
      rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (sq_nonneg _)]
    rw [← Complex.reCLM_apply, ← ContinuousLinearMap.integral_comp_comm Complex.reCLM hint]
    refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
    simp only [Complex.reCLM_apply, Complex.mul_re, Complex.exp_ofReal_mul_I_re,
      Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
    ring_nf
  have hsub := Measure.integral_comp_mul_left
    (fun v : ℝ => Real.cos (2 * π * v * (x / η)) * Real.sinc (π * v) ^ 2) η
  simp only [smul_eq_mul] at hsub
  rw [show |η⁻¹| = η⁻¹ from abs_of_pos (inv_pos.mpr hη)] at hsub
  rw [hre] at hsub
  have hmul : η * ∫ u : ℝ, Real.cos (2 * π * (η * u) * (x / η)) * Real.sinc (π * (η * u)) ^ 2 =
      tri (x / η) := by
    have h1 := congrArg (fun z : ℝ => η * z) hsub
    simp only [← mul_assoc, mul_inv_cancel₀ hη.ne', one_mul] at h1
    simpa only [mul_assoc] using h1
  rw [← hmul]
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
  dsimp only
  have harg : 2 * π * (η * u) * (x / η) = 2 * π * u * x := by
    field_simp [hη.ne']
  rw [harg, mul_assoc π η u]

private lemma integrable_sinc_eta_sq (η : ℝ) (hη : 0 < η) :
    Integrable (fun u : ℝ => Real.sinc (π * η * u) ^ 2) := by
  have h := integrable_sinc_pi_sq.comp_mul_left' hη.ne'
  refine h.congr (Filter.Eventually.of_forall fun u => ?_)
  simp only [mul_assoc]

private lemma sinc_sq_tail_le (η T : ℝ) (hη : 0 < η) (hT : 0 < T) :
    ∫ u in {u : ℝ | T < |u|}, η * Real.sinc (π * η * u) ^ 2 ≤ 2 / (π ^ 2 * η * T) := by
  have hmeas : MeasurableSet {u : ℝ | T < |u|} := measurableSet_lt measurable_const continuous_abs.measurable
  have hsplit : {u : ℝ | T < |u|} = Set.Ioi T ∪ Set.Iio (-T) := by
    ext u
    simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_Ioi, Set.mem_Iio, lt_abs]
    constructor
    · rintro (h | h)
      · exact Or.inl h
      · exact Or.inr (by linarith)
    · rintro (h | h)
      · exact Or.inl h
      · exact Or.inr (by linarith)
  have hdisj : Disjoint (Set.Ioi T) (Set.Iio (-T)) := by
    rw [Set.disjoint_left]
    intro u h1 h2
    linarith [h1.out, h2.out]
  have hint : Integrable (fun u : ℝ => η * Real.sinc (π * η * u) ^ 2) :=
    (integrable_sinc_eta_sq η hη).const_mul η
  rw [hsplit, setIntegral_union hdisj measurableSet_Iio hint.integrableOn hint.integrableOn]
  have hpos_tail : ∫ u in Set.Ioi T, η * Real.sinc (π * η * u) ^ 2 ≤ 1 / (π ^ 2 * η * T) := by
    have hdom_eq : ∫ u in Set.Ioi T, (π ^ 2 * η)⁻¹ * u ^ (-2 : ℝ) = 1 / (π ^ 2 * η * T) := by
      rw [integral_const_mul, integral_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) hT]
      norm_num
      have h1 : T ^ (-1 : ℝ) = T⁻¹ := Real.rpow_neg_one T
      rw [h1]
      field_simp [hη.ne', hT.ne', Real.pi_ne_zero]
    rw [← hdom_eq]
    refine setIntegral_mono_on hint.integrableOn
      ((integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) hT).const_mul _)
      measurableSet_Ioi fun u hu => ?_
    have hu_pos : 0 < u := hT.trans hu
    have harg : π * η * u ≠ 0 := by positivity
    rw [Real.sinc_of_ne_zero harg]
    have hsin : Real.sin (π * η * u) ^ 2 ≤ 1 := Real.sin_sq_le_one _
    have hrpow : u ^ (-2 : ℝ) = (u ^ 2)⁻¹ := by
      rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hu_pos.le, Real.rpow_natCast]
    rw [hrpow, div_pow]
    calc
      η * (Real.sin (π * η * u) ^ 2 / (π * η * u) ^ 2)
          ≤ η * (1 / (π * η * u) ^ 2) := by
            gcongr
      _ = (π ^ 2 * η)⁻¹ * (u ^ 2)⁻¹ := by
            field_simp [hη.ne', hu_pos.ne', Real.pi_ne_zero]
  have hneg_tail : ∫ u in Set.Iio (-T), η * Real.sinc (π * η * u) ^ 2 =
      ∫ u in Set.Ioi T, η * Real.sinc (π * η * u) ^ 2 := by
    have h1 : ∫ u in Set.Iio (-T), η * Real.sinc (π * η * u) ^ 2 =
        ∫ u : ℝ, (Set.Iio (-T)).indicator (fun u => η * Real.sinc (π * η * u) ^ 2) u :=
      (integral_indicator measurableSet_Iio).symm
    have h2 : ∫ u in Set.Ioi T, η * Real.sinc (π * η * u) ^ 2 =
        ∫ u : ℝ, (Set.Ioi T).indicator (fun u => η * Real.sinc (π * η * u) ^ 2) u :=
      (integral_indicator measurableSet_Ioi).symm
    rw [h1, h2]
    have h := Measure.integral_comp_mul_left
      (fun u : ℝ => (Set.Iio (-T)).indicator (fun u => η * Real.sinc (π * η * u) ^ 2) u) (-1 : ℝ)
    simp only [inv_neg, inv_one, abs_neg, abs_one, one_smul, neg_one_mul] at h
    rw [← h]
    refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
    by_cases hu : T < u
    · have hlt : -u < -T := by linarith
      simp [Set.indicator_of_mem (show u ∈ Set.Ioi T from hu),
        Set.indicator_of_mem (show -u ∈ Set.Iio (-T) from hlt), mul_neg, Real.sinc_neg]
    · have hge : ¬ (-u < -T) := by linarith
      simp [Set.indicator_of_notMem (show u ∉ Set.Ioi T from hu),
        Set.indicator_of_notMem (show -u ∉ Set.Iio (-T) from hge)]
  rw [hneg_tail]
  have := add_le_add hpos_tail hpos_tail
  linarith [show 1 / (π ^ 2 * η * T) + 1 / (π ^ 2 * η * T) = 2 / (π ^ 2 * η * T) by ring]

private noncomputable def distInt (x : ℝ) : ℝ := |x - round x|

private lemma distInt_nonneg (x : ℝ) : 0 ≤ distInt x := abs_nonneg _

private lemma distInt_le_half (x : ℝ) : distInt x ≤ 1 / 2 := by
  unfold distInt
  exact abs_sub_round x

private lemma distInt_le_abs_sub_int (x : ℝ) (k : ℤ) : distInt x ≤ |x - k| := by
  unfold distInt
  exact round_le x k

private lemma distInt_neg (x : ℝ) : distInt (-x) = distInt x := by
  refine le_antisymm ?_ ?_
  · calc distInt (-x) ≤ |-x - ((-round x : ℤ) : ℝ)| := distInt_le_abs_sub_int (-x) (-round x)
      _ = |x - round x| := by push_cast; rw [show -x - -(round x : ℝ) = -(x - round x) by ring, abs_neg]
  · calc distInt x ≤ |x - ((-round (-x) : ℤ) : ℝ)| := distInt_le_abs_sub_int x (-round (-x))
      _ = |-x - round (-x)| := by push_cast; rw [show x - -(round (-x) : ℝ) = -(-x - round (-x)) by ring, abs_neg]

private lemma distInt_eq_abs_of_le_half {x : ℝ} (hx : |x| ≤ 1 / 2) : distInt x = |x| := by
  refine le_antisymm ?_ ?_
  · simpa using distInt_le_abs_sub_int x 0
  · by_cases h0 : round x = 0
    · simp [distInt, h0]
    · have h1 : (1 : ℝ) ≤ |(round x : ℝ)| := by
        have : 1 ≤ |round x| := Int.one_le_abs h0
        exact_mod_cast this
      have htri : |(round x : ℝ)| ≤ |x| + |x - round x| := by
        have := abs_sub_le (round x : ℝ) x 0
        rw [abs_sub_comm (round x : ℝ) x] at this
        simpa [add_comm] using this
      have hhd := distInt_le_half x
      unfold distInt at hhd
      have : |x| = 1 / 2 := by linarith
      have : |x - round x| = 1 / 2 := by linarith
      unfold distInt
      linarith

private lemma two_mul_distInt_le_abs_sin (x : ℝ) : 2 * distInt x ≤ |Real.sin (π * x)| := by
  set k : ℤ := round x
  set δ : ℝ := x - k
  have hδ : |δ| ≤ 1 / 2 := abs_sub_round x
  have hsin : |Real.sin (π * x)| = |Real.sin (π * δ)| := by
    have hx : π * x = π * δ + k * π := by simp only [δ]; ring
    rw [hx, Real.sin_add_int_mul_pi, abs_mul, abs_zpow, abs_neg, abs_one, one_zpow, one_mul]
  rw [hsin, distInt]
  have hnonneg : 0 ≤ π * |δ| := by positivity
  have hle : π * |δ| ≤ π / 2 := by nlinarith [Real.pi_pos]
  have hmul := Real.mul_le_sin hnonneg hle
  have hsin_abs : Real.sin (π * |δ|) = |Real.sin (π * δ)| := by
    by_cases h : 0 ≤ δ
    · rw [abs_of_nonneg h, abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi
        (by positivity) (by nlinarith [Real.pi_pos, abs_of_nonneg h ▸ hδ]))]
    · push Not at h
      rw [abs_of_neg h, mul_neg, Real.sin_neg]
      have hpos : 0 ≤ Real.sin (π * (-δ)) := Real.sin_nonneg_of_nonneg_of_le_pi
        (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos, abs_of_neg h ▸ hδ])
      rw [mul_neg, Real.sin_neg] at hpos
      rw [abs_of_nonpos (by linarith)]
  rw [← hsin_abs]
  have heq : 2 / π * (π * |δ|) = 2 * |δ| := by field_simp [Real.pi_ne_zero]
  rwa [heq] at hmul

private lemma norm_bernoulli_char_sq (θ x : ℝ) :
    ‖(1 - θ : ℂ) + (θ : ℂ) * Complex.exp (↑(2 * π * x) * Complex.I)‖ ^ 2 =
      1 - 4 * θ * (1 - θ) * Real.sin (π * x) ^ 2 := by
  have hre : ((1 - θ : ℂ) + (θ : ℂ) * Complex.exp (↑(2 * π * x) * Complex.I)).re =
      1 - θ + θ * Real.cos (2 * π * x) := by
    simp only [Complex.add_re, Complex.sub_re, Complex.one_re, Complex.ofReal_re, Complex.mul_re,
      Complex.ofReal_im, Complex.exp_ofReal_mul_I_re, zero_mul, sub_zero]
  have him : ((1 - θ : ℂ) + (θ : ℂ) * Complex.exp (↑(2 * π * x) * Complex.I)).im =
      θ * Real.sin (2 * π * x) := by
    simp only [Complex.add_im, Complex.sub_im, Complex.one_im, Complex.ofReal_im, Complex.mul_im,
      Complex.ofReal_re, Complex.exp_ofReal_mul_I_im, zero_mul, add_zero, sub_zero]
    ring
  rw [Complex.sq_norm, Complex.normSq_apply, hre, him]
  have hcs := Real.sin_sq_add_cos_sq (2 * π * x)
  have hcos : Real.cos (2 * π * x) = 1 - 2 * Real.sin (π * x) ^ 2 := by
    rw [show 2 * π * x = 2 * (π * x) by ring, Real.cos_two_mul']
    linarith [Real.sin_sq_add_cos_sq (π * x)]
  linear_combination θ ^ 2 * hcs + 2 * θ * (1 - θ) * hcos

private lemma norm_bernoulli_char_le_exp {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (x : ℝ) :
    ‖(1 - θ : ℂ) + (θ : ℂ) * Complex.exp (↑(2 * π * x) * Complex.I)‖ ≤
      Real.exp (-8 * θ * (1 - θ) * distInt x ^ 2) := by
  have h1 := norm_bernoulli_char_sq θ x
  have h2 : 2 * distInt x ≤ |Real.sin (π * x)| := two_mul_distInt_le_abs_sin x
  have h3 : 4 * distInt x ^ 2 ≤ Real.sin (π * x) ^ 2 := by
    have := pow_le_pow_left₀ (by linarith [distInt_nonneg x]) h2 2
    rw [mul_pow, sq_abs] at this
    norm_num at this
    exact this
  have h4 : 0 ≤ 4 * θ * (1 - θ) := by nlinarith
  have hsq : ‖(1 - θ : ℂ) + (θ : ℂ) * Complex.exp (↑(2 * π * x) * Complex.I)‖ ^ 2 ≤
      Real.exp (-16 * θ * (1 - θ) * distInt x ^ 2) := by
    rw [h1]
    have hexp := Real.add_one_le_exp (-16 * θ * (1 - θ) * distInt x ^ 2)
    nlinarith
  have hsq2 : Real.exp (-16 * θ * (1 - θ) * distInt x ^ 2) =
      (Real.exp (-8 * θ * (1 - θ) * distInt x ^ 2)) ^ 2 := by
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  rw [hsq2] at hsq
  nlinarith [norm_nonneg ((1 - θ : ℂ) + (θ : ℂ) * Complex.exp (↑(2 * π * x) * Complex.I)),
    Real.exp_pos (-8 * θ * (1 - θ) * distInt x ^ 2)]

private lemma one_sub_ge_exp_neg_two_mul {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 2) :
    Real.exp (-2 * t) ≤ 1 - t := by
  have h := Real.add_one_le_exp (2 * t)
  have hpos : 0 < 1 + 2 * t := by linarith
  have hinv : Real.exp (-2 * t) ≤ (1 + 2 * t)⁻¹ := by
    rw [show -2 * t = -(2 * t) by ring, Real.exp_neg]
    exact inv_anti₀ hpos (by linarith)
  refine hinv.trans ?_
  rw [inv_le_iff_one_le_mul₀ hpos]
  nlinarith

private lemma norm_bernoulli_char_ge_exp {θ x : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (hsmall : 4 * π ^ 2 * θ * (1 - θ) * x ^ 2 ≤ 1 / 2) :
    Real.exp (-4 * π ^ 2 * θ * (1 - θ) * x ^ 2) ≤
      ‖(1 - θ : ℂ) + (θ : ℂ) * Complex.exp (↑(2 * π * x) * Complex.I)‖ := by
  set t := 4 * π ^ 2 * θ * (1 - θ) * x ^ 2
  have ht0 : 0 ≤ t := by
    have : 0 ≤ θ * (1 - θ) := by nlinarith
    positivity
  have hsin : Real.sin (π * x) ^ 2 ≤ (π * x) ^ 2 := Real.sin_sq_le_sq
  have hsq : 1 - t ≤ ‖(1 - θ : ℂ) + (θ : ℂ) * Complex.exp (↑(2 * π * x) * Complex.I)‖ ^ 2 := by
    rw [norm_bernoulli_char_sq]
    have : 0 ≤ 4 * θ * (1 - θ) := by nlinarith
    have : 4 * θ * (1 - θ) * Real.sin (π * x) ^ 2 ≤ t := by
      simp only [t]
      nlinarith
    linarith
  have he : Real.exp (-2 * t) ≤ 1 - t := one_sub_ge_exp_neg_two_mul ht0 hsmall
  have hsq2 : (Real.exp (-t)) ^ 2 = Real.exp (-2 * t) := by
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  have h1 : (Real.exp (-t)) ^ 2 ≤ ‖(1 - θ : ℂ) + (θ : ℂ) * Complex.exp (↑(2 * π * x) * Complex.I)‖ ^ 2 :=
    (hsq2.trans_le he).trans hsq
  rw [show -4 * π ^ 2 * θ * (1 - θ) * x ^ 2 = -t by simp only [t]; ring]
  exact le_of_pow_le_pow_left₀ (by norm_num : 2 ≠ 0) (norm_nonneg _) h1

private lemma bernoulli_char_phase {θ x : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1 / 2)
    (hx : |2 * π * x| ≤ 1 / 2) :
    ∃ φ : ℝ,
      (1 - θ : ℂ) + (θ : ℂ) * Complex.exp (↑(2 * π * x) * Complex.I) =
        (‖(1 - θ : ℂ) + (θ : ℂ) * Complex.exp (↑(2 * π * x) * Complex.I)‖ : ℂ) *
          Complex.exp (↑(2 * π * θ * x + φ) * Complex.I) ∧
      |φ| ≤ θ * |2 * π * x| ^ 3 := by
  set α := 2 * π * x
  set z : ℂ := (1 - θ : ℂ) + (θ : ℂ) * Complex.exp (↑α * Complex.I)
  set w : ℂ := Complex.exp (↑(-(θ * α)) * Complex.I) * z
  have hre : w.re = (1 - θ) * Real.cos (θ * α) + θ * Real.cos ((1 - θ) * α) := by
    have hmul : Complex.exp (↑(-(θ * α)) * Complex.I) * Complex.exp (↑α * Complex.I) =
        Complex.exp (↑((1 - θ) * α) * Complex.I) := by
      rw [← Complex.exp_add]
      congr 1; push_cast; ring
    have hw : w = (1 - θ : ℂ) * Complex.exp (↑(-(θ * α)) * Complex.I) +
        (θ : ℂ) * Complex.exp (↑((1 - θ) * α) * Complex.I) := by
      simp only [w, z, mul_add]
      rw [mul_comm (Complex.exp _) (1 - θ : ℂ)]
      congr 1
      calc Complex.exp (↑(-(θ * α)) * Complex.I) * ((θ : ℂ) * Complex.exp (↑α * Complex.I))
          = (θ : ℂ) * (Complex.exp (↑(-(θ * α)) * Complex.I) * Complex.exp (↑α * Complex.I)) := by ring
        _ = (θ : ℂ) * Complex.exp (↑((1 - θ) * α) * Complex.I) := by rw [hmul]
    rw [hw]
    simp only [Complex.add_re, Complex.mul_re, Complex.sub_re, Complex.one_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.sub_im, Complex.one_im, Complex.exp_ofReal_mul_I_re,
      Complex.exp_ofReal_mul_I_im, sub_zero, zero_mul, Real.cos_neg]
  have him : w.im = θ * Real.sin ((1 - θ) * α) - (1 - θ) * Real.sin (θ * α) := by
    have hmul : Complex.exp (↑(-(θ * α)) * Complex.I) * Complex.exp (↑α * Complex.I) =
        Complex.exp (↑((1 - θ) * α) * Complex.I) := by
      rw [← Complex.exp_add]
      congr 1; push_cast; ring
    have hw : w = (1 - θ : ℂ) * Complex.exp (↑(-(θ * α)) * Complex.I) +
        (θ : ℂ) * Complex.exp (↑((1 - θ) * α) * Complex.I) := by
      simp only [w, z, mul_add]
      rw [mul_comm (Complex.exp _) (1 - θ : ℂ)]
      congr 1
      calc Complex.exp (↑(-(θ * α)) * Complex.I) * ((θ : ℂ) * Complex.exp (↑α * Complex.I))
          = (θ : ℂ) * (Complex.exp (↑(-(θ * α)) * Complex.I) * Complex.exp (↑α * Complex.I)) := by ring
        _ = (θ : ℂ) * Complex.exp (↑((1 - θ) * α) * Complex.I) := by rw [hmul]
    rw [hw]
    simp only [Complex.add_im, Complex.mul_im, Complex.sub_re, Complex.one_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.sub_im, Complex.one_im, Complex.exp_ofReal_mul_I_re,
      Complex.exp_ofReal_mul_I_im, zero_mul, add_zero, sub_zero, Real.sin_neg]
    ring
  have hre_ge : 3 / 4 ≤ w.re := by
    rw [hre]
    have hc1 := Real.one_sub_sq_div_two_le_cos (x := θ * α)
    have hc2 := Real.one_sub_sq_div_two_le_cos (x := (1 - θ) * α)
    have hα2 : α ^ 2 ≤ 1 / 4 := by
      have := pow_le_pow_left₀ (abs_nonneg α) hx 2
      rw [sq_abs] at this; linarith
    have hθa : (θ * α) ^ 2 ≤ α ^ 2 := by
      rw [mul_pow]; nlinarith [sq_nonneg α]
    have h1θa : ((1 - θ) * α) ^ 2 ≤ α ^ 2 := by
      rw [mul_pow]; nlinarith [sq_nonneg α]
    nlinarith
  have hre_pos : 0 < w.re := by linarith
  have him_le : |w.im| ≤ θ * |α| ^ 3 / 6 := by
    rw [him]
    have heq : θ * Real.sin ((1 - θ) * α) - (1 - θ) * Real.sin (θ * α) =
        (1 - θ) * (θ * α - Real.sin (θ * α)) -
        θ * ((1 - θ) * α - Real.sin ((1 - θ) * α)) := by ring
    rw [heq]
    have h1 := Real.abs_sub_sin_le (θ * α)
    have h2 := Real.abs_sub_sin_le ((1 - θ) * α)
    calc |(1 - θ) * (θ * α - Real.sin (θ * α)) -
            θ * ((1 - θ) * α - Real.sin ((1 - θ) * α))|
        ≤ |(1 - θ) * (θ * α - Real.sin (θ * α))| +
          |θ * ((1 - θ) * α - Real.sin ((1 - θ) * α))| := abs_sub _ _
      _ = (1 - θ) * |θ * α - Real.sin (θ * α)| +
          θ * |(1 - θ) * α - Real.sin ((1 - θ) * α)| := by
            rw [abs_mul, abs_mul, abs_of_nonneg (by linarith), abs_of_nonneg hθ0]
      _ ≤ (1 - θ) * (|θ * α| ^ 3 / 6) + θ * (|(1 - θ) * α| ^ 3 / 6) := by
            have h1θ0 : 0 ≤ 1 - θ := by linarith
            gcongr
      _ = θ * |α| ^ 3 / 6 * ((1 - θ) * θ ^ 2 + (1 - θ) ^ 3) := by
            have h1θ0 : 0 ≤ 1 - θ := by linarith
            rw [abs_mul θ α, abs_mul (1 - θ) α, abs_of_nonneg hθ0, abs_of_nonneg h1θ0]
            ring
      _ ≤ θ * |α| ^ 3 / 6 * 1 := by
            have hsum : (1 - θ) * θ ^ 2 + (1 - θ) ^ 3 ≤ 1 := by
              have h1 : (1 - θ) * (θ ^ 2 + (1 - θ) ^ 2) ≤ (1 - θ) * 1 := by nlinarith
              nlinarith
            have hnn : 0 ≤ θ * |α| ^ 3 / 6 := by positivity
            exact mul_le_mul_of_nonneg_left hsum hnn
      _ = θ * |α| ^ 3 / 6 := mul_one _
  set φ := Real.arctan (w.im / w.re)
  refine ⟨φ, ?_, ?_⟩
  · have hnorm_eq : ‖w‖ = ‖z‖ := by
      simp only [w, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
    have hnorm_sq : ‖w‖ = Real.sqrt (w.re ^ 2 + w.im ^ 2) := by
      rw [Complex.norm_eq_sqrt_sq_add_sq]
    have hsqrt_pos : 0 < Real.sqrt (1 + (w.im / w.re) ^ 2) := by positivity
    have hw_eq : w = (‖w‖ : ℂ) * Complex.exp (↑φ * Complex.I) := by
      have hsq1 : ‖w‖ = w.re * Real.sqrt (1 + (w.im / w.re) ^ 2) := by
        rw [hnorm_sq]
        have : w.re ^ 2 + w.im ^ 2 = w.re ^ 2 * (1 + (w.im / w.re) ^ 2) := by
          field_simp [hre_pos.ne']
        rw [this, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hre_pos.le]
      rw [Complex.exp_mul_I, mul_add]
      apply Complex.ext
      · simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
          Complex.add_re, Complex.cos_ofReal_re, Complex.sin_ofReal_re, Complex.I_re, mul_zero,
          add_zero, Complex.cos_ofReal_im, Complex.sin_ofReal_im, Complex.I_im, mul_one,
          φ, Real.cos_arctan, hsq1]
        field_simp [hsqrt_pos.ne']
      · simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
          Complex.add_im, Complex.cos_ofReal_im, Complex.sin_ofReal_re, Complex.I_im, mul_one,
          Complex.I_re, mul_zero, φ, Real.sin_arctan, hsq1]
        field_simp [hsqrt_pos.ne', hre_pos.ne']
        ring
    have hz_eq : z = Complex.exp (↑(θ * α) * Complex.I) * w := by
      simp only [w, ← mul_assoc, ← Complex.exp_add]
      have : (↑(θ * α) : ℂ) * Complex.I + ↑(-(θ * α)) * Complex.I = 0 := by push_cast; ring
      rw [this, Complex.exp_zero, one_mul]
    rw [hz_eq, hw_eq, hnorm_eq, mul_left_comm, ← Complex.exp_add]
    have hexp_eq : ↑(θ * α) * Complex.I + ↑φ * Complex.I = ↑(2 * π * θ * x + φ) * Complex.I := by
      push_cast [α]; ring
    simp only [hexp_eq]
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg (norm_nonneg z)]
  · have hat : |Real.arctan (w.im / w.re)| ≤ |w.im / w.re| := by
      have h1 : ∀ y : ℝ, 0 ≤ y → Real.arctan y ≤ y := by
        intro y hy
        have hmono : MonotoneOn (fun s : ℝ => s - Real.arctan s) (Set.Ici 0) := by
          refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
            (continuous_id.sub Real.continuous_arctan).continuousOn
            (differentiable_id.sub Real.differentiable_arctan).differentiableOn ?_
          intro t _
          have hd : HasDerivAt (fun s : ℝ => s - Real.arctan s) (1 - (1 + t ^ 2)⁻¹) t :=
            (hasDerivAt_id t).sub (Real.hasDerivAt_arctan' t)
          rw [hd.deriv]
          have : (1 + t ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by nlinarith)
          linarith
        have h0 : (0 : ℝ) ∈ Set.Ici 0 := Set.mem_Ici.mpr le_rfl
        have := hmono h0 hy hy
        simp at this
        linarith
      by_cases h : 0 ≤ w.im / w.re
      · rw [abs_of_nonneg (Real.arctan_nonneg.mpr h), abs_of_nonneg h]
        exact h1 _ h
      · push Not at h
        rw [abs_of_neg (Real.arctan_lt_zero.mpr h), abs_of_neg h, ← Real.arctan_neg]
        exact h1 _ (by linarith)
    refine hat.trans ?_
    rw [abs_div, abs_of_pos hre_pos, div_le_iff₀ hre_pos]
    have hcube : 0 ≤ θ * |α| ^ 3 := by positivity
    nlinarith

private noncomputable def dirichletRatio (c : ℕ) (x : ℝ) : ℝ :=
  if Real.sin (π * x) = 0 then Real.cos (π * ((c : ℝ) - 1) * x)
  else Real.sin (π * (c : ℝ) * x) / ((c : ℝ) * Real.sin (π * x))

private lemma dirichletRatio_zero (c : ℕ) : dirichletRatio c 0 = 1 := by
  simp [dirichletRatio]

private lemma dirichletRatio_neg (c : ℕ) (x : ℝ) : dirichletRatio c (-x) = dirichletRatio c x := by
  unfold dirichletRatio
  by_cases h : Real.sin (π * x) = 0
  · simp [h, mul_neg, Real.sin_neg, Real.cos_neg]
  · simp [h, mul_neg, Real.sin_neg]

private lemma avg_exp_range_eq_dirichletRatio (c : ℕ) (hc : 1 ≤ c) (x : ℝ) :
    (c : ℂ)⁻¹ * ∑ j ∈ Finset.range c, Complex.exp (↑(2 * π * j * x) * Complex.I) =
      Complex.exp (↑(π * ((c : ℝ) - 1) * x) * Complex.I) * (dirichletRatio c x : ℂ) := by
  have hgeom : ∑ j ∈ Finset.range c, Complex.exp (↑(2 * π * j * x) * Complex.I) =
      ∑ j ∈ Finset.range c, (Complex.exp (↑(2 * π * x) * Complex.I)) ^ j := by
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  rw [hgeom]
  set q : ℂ := Complex.exp (↑(2 * π * x) * Complex.I)
  unfold dirichletRatio
  by_cases hs : Real.sin (π * x) = 0
  · rw [if_pos hs]
    have hq1 : q = 1 := by
      have hsin2 : Real.sin (2 * π * x) = 0 := by
        rw [show 2 * π * x = 2 * (π * x) by ring, Real.sin_two_mul, hs, mul_zero, zero_mul]
      have hcos2 : Real.cos (2 * π * x) = 1 := by
        rw [show 2 * π * x = 2 * (π * x) by ring, Real.cos_two_mul', hs]
        have hsq : Real.cos (π * x) ^ 2 = 1 := by
          have := Real.sin_sq_add_cos_sq (π * x); rw [hs] at this; linarith
        linarith
      simp only [q, Complex.exp_mul_I]
      rw [← Complex.ofReal_cos, ← Complex.ofReal_sin, hcos2, hsin2]
      simp
    rw [hq1]
    simp only [one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    have hc0 : (c : ℂ) ≠ 0 := by exact_mod_cast (show c ≠ 0 by omega)
    rw [inv_mul_cancel₀ hc0]
    have hcos_eq : Real.sin (π * ((c : ℝ) - 1) * x) = 0 := by
      obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.mp hs
      rw [Real.sin_eq_zero_iff]
      refine ⟨((c : ℤ) - 1) * k, ?_⟩
      push_cast
      calc (((c : ℝ) - 1) * (k : ℝ)) * π = ((c : ℝ) - 1) * ((k : ℝ) * π) := by ring
        _ = ((c : ℝ) - 1) * (π * x) := by rw [hk]
        _ = π * ((c : ℝ) - 1) * x := by ring
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, hcos_eq]
    simp only [Complex.ofReal_zero, zero_mul, add_zero, ← Complex.ofReal_mul]
    have hcs : Real.cos (π * ((c : ℝ) - 1) * x) ^ 2 = 1 := by
      have h0 : Real.sin (π * ((c : ℝ) - 1) * x) ^ 2 = 0 := by rw [hcos_eq]; norm_num
      linarith [Real.sin_sq_add_cos_sq (π * ((c : ℝ) - 1) * x)]
    simp only [← sq, hcs, Complex.ofReal_one]
  · rw [if_neg hs]
    have hqne : q ≠ 1 := by
      intro hq
      have hre := congrArg Complex.re hq
      simp only [q, Complex.exp_ofReal_mul_I_re, Complex.one_re] at hre
      have hcos2 : Real.cos (2 * π * x) = 1 - 2 * Real.sin (π * x) ^ 2 := by
        rw [show 2 * π * x = 2 * (π * x) by ring, Real.cos_two_mul']
        linarith [Real.sin_sq_add_cos_sq (π * x)]
      have : Real.sin (π * x) ^ 2 = 0 := by linarith
      exact hs (sq_eq_zero_iff.mp this)
    rw [geom_sum_eq hqne]
    have hqc : q ^ c = Complex.exp (↑(2 * π * (c : ℝ) * x) * Complex.I) := by
      simp only [q, ← Complex.exp_nat_mul]
      congr 1
      push_cast
      ring
    have h2sin_id : ∀ t : ℝ, (2 : ℂ) * Complex.I * (Real.sin t : ℂ) =
        Complex.exp (↑t * Complex.I) - Complex.exp (↑(-t) * Complex.I) := by
      intro t
      rw [Complex.exp_mul_I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
        ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]
      push_cast
      ring
    have hfac1 : q ^ c - 1 =
        Complex.exp (↑(π * (c : ℝ) * x) * Complex.I) * (2 * Complex.I * (Real.sin (π * (c : ℝ) * x) : ℂ)) := by
      rw [hqc, h2sin_id (π * (c : ℝ) * x), mul_sub, ← Complex.exp_add, ← Complex.exp_add]
      have h1 : (↑(π * (c : ℝ) * x) : ℂ) * Complex.I + ↑(π * (c : ℝ) * x) * Complex.I =
          ↑(2 * π * (c : ℝ) * x) * Complex.I := by push_cast; ring
      have h2 : (↑(π * (c : ℝ) * x) : ℂ) * Complex.I + ↑(-(π * (c : ℝ) * x)) * Complex.I = 0 := by
        push_cast; ring
      rw [h1, h2, Complex.exp_zero]
    have hfac2 : q - 1 =
        Complex.exp (↑(π * x) * Complex.I) * (2 * Complex.I * (Real.sin (π * x) : ℂ)) := by
      rw [h2sin_id (π * x), mul_sub, ← Complex.exp_add, ← Complex.exp_add]
      simp only [q]
      have h1 : (↑(π * x) : ℂ) * Complex.I + ↑(π * x) * Complex.I = ↑(2 * π * x) * Complex.I := by
        push_cast; ring
      have h2 : (↑(π * x) : ℂ) * Complex.I + ↑(-(π * x)) * Complex.I = 0 := by
        push_cast; ring
      rw [h1, h2, Complex.exp_zero]
    rw [hfac1, hfac2]
    have h2i : (2 : ℂ) * Complex.I ≠ 0 := by simp [Complex.I_ne_zero]
    have hsC : (Real.sin (π * x) : ℂ) ≠ 0 := by exact_mod_cast hs
    have hhc : (c : ℂ) ≠ 0 := by exact_mod_cast (show c ≠ 0 by omega)
    have hexp : Complex.exp (↑(π * (c : ℝ) * x) * Complex.I) / Complex.exp (↑(π * x) * Complex.I) =
        Complex.exp (↑(π * ((c : ℝ) - 1) * x) * Complex.I) := by
      rw [← Complex.exp_sub]
      congr 1
      push_cast
      ring
    calc
      (c : ℂ)⁻¹ * (Complex.exp (↑(π * (c : ℝ) * x) * Complex.I) * (2 * Complex.I * ↑(Real.sin (π * (c : ℝ) * x))) /
          (Complex.exp (↑(π * x) * Complex.I) * (2 * Complex.I * ↑(Real.sin (π * x)))))
          = (Complex.exp (↑(π * (c : ℝ) * x) * Complex.I) / Complex.exp (↑(π * x) * Complex.I)) *
            ((Real.sin (π * (c : ℝ) * x) : ℂ) / ((c : ℂ) * (Real.sin (π * x) : ℂ))) := by
              field_simp [h2i, hsC, hhc]
      _ = Complex.exp (↑(π * ((c : ℝ) - 1) * x) * Complex.I) *
            ↑(Real.sin (π * (c : ℝ) * x) / ((c : ℝ) * Real.sin (π * x))) := by
              rw [hexp]; push_cast; rfl

private lemma abs_dirichletRatio_le_one (c : ℕ) (hc : 1 ≤ c) (x : ℝ) :
    |dirichletRatio c x| ≤ 1 := by
  have hsum := avg_exp_range_eq_dirichletRatio c hc x
  have hn := congrArg (‖·‖) hsum
  simp only [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
    norm_inv, Complex.norm_natCast] at hn
  rw [← hn]
  have hcpos : (0 : ℝ) < c := by exact_mod_cast (show 0 < c by omega)
  calc (c : ℝ)⁻¹ * ‖∑ j ∈ Finset.range c, Complex.exp (↑(2 * π * j * x) * Complex.I)‖
      ≤ (c : ℝ)⁻¹ * ∑ j ∈ Finset.range c, ‖Complex.exp (↑(2 * π * j * x) * Complex.I)‖ := by
        gcongr; exact norm_sum_le _ _
    _ = (c : ℝ)⁻¹ * (c : ℝ) := by
        congr 1
        simp only [Complex.norm_exp_ofReal_mul_I, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    _ = 1 := inv_mul_cancel₀ hcpos.ne'

private lemma sin_le_taylor5 {x : ℝ} (hx : 0 ≤ x) :
    Real.sin x ≤ x - x ^ 3 / 6 + x ^ 5 / 120 := by
  have hf1 : MonotoneOn (fun t : ℝ => 1 - t ^ 2 / 2 + t ^ 4 / 24 - Real.cos t) (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) (by fun_prop) (by fun_prop) ?_
    intro t ht
    have hd : HasDerivAt (fun s : ℝ => 1 - s ^ 2 / 2 + s ^ 4 / 24 - Real.cos s)
        (-t + t ^ 3 / 6 + Real.sin t) t := by
      have h1 : HasDerivAt (fun s : ℝ => 1 - s ^ 2 / 2 + s ^ 4 / 24) (-t + t ^ 3 / 6) t :=
        (((hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_pow 2 t).div_const 2)).add
          ((hasDerivAt_pow 4 t).div_const 24)).congr_deriv (by norm_num; ring)
      exact (h1.sub (Real.hasDerivAt_cos t)).congr_deriv (by ring)
    rw [hd.deriv]
    have ht0 : 0 ≤ t := by
      rw [interior_Ici] at ht
      exact ht.le
    linarith [Real.sin_ge_sub_cube ht0]
  have hf0 : MonotoneOn (fun t : ℝ => t - t ^ 3 / 6 + t ^ 5 / 120 - Real.sin t) (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) (by fun_prop) (by fun_prop) ?_
    intro t ht
    have hd : HasDerivAt (fun s : ℝ => s - s ^ 3 / 6 + s ^ 5 / 120 - Real.sin s)
        (1 - t ^ 2 / 2 + t ^ 4 / 24 - Real.cos t) t := by
      have h1 : HasDerivAt (fun s : ℝ => s - s ^ 3 / 6 + s ^ 5 / 120) (1 - t ^ 2 / 2 + t ^ 4 / 24) t :=
        (((hasDerivAt_id t).sub ((hasDerivAt_pow 3 t).div_const 6)).add
          ((hasDerivAt_pow 5 t).div_const 120)).congr_deriv (by norm_num; ring)
      exact h1.sub (Real.hasDerivAt_sin t)
    rw [hd.deriv]
    have ht0 : 0 ≤ t := by
      rw [interior_Ici] at ht
      exact ht.le
    have := hf1 (Set.mem_Ici.mpr le_rfl) ht0 ht0
    simpa using this
  have := hf0 (Set.mem_Ici.mpr le_rfl) hx hx
  simp at this
  linarith

private lemma dirichletRatio_ge_exp {c : ℕ} (hc : 2 ≤ c) {x : ℝ} (hcx : (c : ℝ) * |x| ≤ 1 / 2) :
    Real.exp (-4 * ((c : ℝ) * x) ^ 2) ≤ dirichletRatio c x := by
  have hcpos : (0 : ℝ) < c := by exact_mod_cast (show 0 < c by omega)
  by_cases hx0 : x = 0
  · subst hx0; simp [dirichletRatio_zero]
  have hax : 0 < |x| := abs_pos.mpr hx0
  have hcx_le : (c : ℝ) * |x| ≤ 1 / 2 := hcx
  have hx_lt : |x| < 1 := by
    have : (2 : ℝ) ≤ c := by exact_mod_cast hc
    nlinarith
  have hsin_ne : Real.sin (π * x) ≠ 0 := by
    rw [ne_eq, Real.sin_eq_zero_iff]
    rintro ⟨k, hk⟩
    have hx_eq : x = k := by nlinarith [Real.pi_pos]
    rw [hx_eq] at hx_lt
    have hk0 : k = 0 := by
      have : |(k : ℝ)| < 1 := hx_lt
      have h1 : |k| < 1 := by exact_mod_cast this
      exact Int.abs_lt_one_iff.mp h1
    simp [hk0] at hx_eq
    exact hx0 hx_eq
  have heven : dirichletRatio c x = dirichletRatio c |x| := by
    by_cases h : 0 ≤ x
    · rw [abs_of_nonneg h]
    · push Not at h
      rw [abs_of_neg h, dirichletRatio_neg]
  rw [heven, dirichletRatio, if_neg (by
    have hpos : 0 < π * |x| := by positivity
    have hlt : π * |x| < π := by nlinarith [Real.pi_pos]
    exact (Real.sin_pos_of_pos_of_lt_pi hpos hlt).ne')]
  set θ : ℝ := π * (c : ℝ) * |x|
  set φ : ℝ := π * |x|
  have hθ_pos : 0 < θ := by positivity
  have hθ_le : θ ≤ π / 2 := by nlinarith [Real.pi_pos]
  have hφ_pos : 0 < φ := by positivity
  have hφ_le : φ ≤ π := by nlinarith [Real.pi_pos]
  have hsin_φ_pos : 0 < Real.sin φ := by
    have : φ < π := by nlinarith [Real.pi_pos]
    exact Real.sin_pos_of_pos_of_lt_pi hφ_pos this
  have hsin_θ : θ * (1 - θ ^ 2 / 6) ≤ Real.sin θ := by
    linarith [Real.sin_ge_sub_cube hθ_pos.le]
  have hsin_φ : Real.sin φ ≤ φ := Real.sin_le hφ_pos.le
  have hrat : 1 - θ ^ 2 / 6 ≤ Real.sin θ / ((c : ℝ) * Real.sin φ) := by
    have hd_pos : 0 < (c : ℝ) * Real.sin φ := by positivity
    rw [le_div_iff₀ hd_pos]
    have hθ_eq : θ = (c : ℝ) * φ := by simp only [θ, φ]; ring
    have hpos_fac : 0 ≤ 1 - θ ^ 2 / 6 := by nlinarith [Real.pi_lt_d2]
    calc (1 - θ ^ 2 / 6) * ((c : ℝ) * Real.sin φ)
        ≤ (1 - θ ^ 2 / 6) * ((c : ℝ) * φ) := by gcongr
      _ = θ * (1 - θ ^ 2 / 6) := by rw [hθ_eq]; ring
      _ ≤ Real.sin θ := hsin_θ
  have ht_le : θ ^ 2 / 6 ≤ 1 / 2 := by nlinarith [Real.pi_lt_d2]
  have hexp1 : Real.exp (-2 * (θ ^ 2 / 6)) ≤ 1 - θ ^ 2 / 6 :=
    one_sub_ge_exp_neg_two_mul (by positivity) ht_le
  have hexp2 : Real.exp (-4 * ((c : ℝ) * x) ^ 2) ≤ Real.exp (-2 * (θ ^ 2 / 6)) := by
    refine Real.exp_le_exp.mpr ?_
    have hθ2 : θ ^ 2 = π ^ 2 * ((c : ℝ) * x) ^ 2 := by
      simp only [θ]
      rw [mul_assoc, mul_pow, mul_pow, sq_abs]
      ring
    rw [hθ2]
    have hpi2 : π ^ 2 ≤ 12 := by nlinarith [Real.pi_pos, Real.pi_lt_d2]
    nlinarith [sq_nonneg ((c : ℝ) * x)]
  exact (hexp2.trans hexp1).trans hrat

private lemma abs_dirichletRatio_le_exp {c : ℕ} (hc : 2 ≤ c) {x : ℝ}
    (hx0 : 0 < |x|) (hx1 : |x| ≤ 1 / 6) :
    |dirichletRatio c x| ≤ Real.exp (-(9 / 10 : ℝ) * (min ((c : ℝ) * |x|) (1 / 2)) ^ 2) := by
  have heven : dirichletRatio c x = dirichletRatio c |x| := by
    by_cases h : 0 ≤ x
    · rw [abs_of_nonneg h]
    · push Not at h
      rw [abs_of_neg h, dirichletRatio_neg]
  rw [heven, dirichletRatio]
  set φ : ℝ := π * |x|
  set v : ℝ := (c : ℝ) * |x|
  set θ : ℝ := π * v
  have hcR : (2 : ℝ) ≤ c := by exact_mod_cast hc
  have hφ_pos : 0 < φ := by positivity
  have hφ_le : φ ≤ π / 6 := by nlinarith [Real.pi_pos]
  have hsin_φ_pos : 0 < Real.sin φ :=
    Real.sin_pos_of_pos_of_lt_pi hφ_pos (by nlinarith [Real.pi_pos])
  rw [if_neg hsin_φ_pos.ne']
  have hθ_eq : π * (c : ℝ) * |x| = θ := by simp only [θ, v]; ring
  rw [hθ_eq]
  by_cases hv : v ≤ 1 / 2
  · rw [min_eq_left hv]
    have hθ_pos : 0 < θ := by positivity
    have hθ_le : θ ≤ π / 2 := by nlinarith [Real.pi_pos]
    have hsin_θ_pos : 0 ≤ Real.sin θ := Real.sin_nonneg_of_nonneg_of_le_pi hθ_pos.le (by linarith [Real.pi_pos])
    rw [abs_of_nonneg (by positivity)]
    have hup : Real.sin θ ≤ θ * (1 - θ ^ 2 / 6 + θ ^ 4 / 120) := by
      linarith [sin_le_taylor5 hθ_pos.le]
    have hlo : φ * (1 - φ ^ 2 / 6) ≤ Real.sin φ := by
      linarith [Real.sin_ge_sub_cube hφ_pos.le]
    have hφ_le_half : φ ≤ θ / 2 := by
      simp only [θ, v, φ]
      nlinarith [Real.pi_pos]
    have hlo2 : φ * (1 - θ ^ 2 / 24) ≤ Real.sin φ := by
      have : φ ^ 2 ≤ θ ^ 2 / 4 := by nlinarith
      nlinarith
    have hd_pos : 0 < 1 - θ ^ 2 / 24 := by nlinarith [Real.pi_lt_d2]
    have hrat : Real.sin θ / ((c : ℝ) * Real.sin φ) ≤ 1 - θ ^ 2 / 10 := by
      rw [div_le_iff₀ (by positivity)]
      have hθ_eq2 : θ = (c : ℝ) * φ := by simp only [θ, v, φ]; ring
      have hpoly : 1 - θ ^ 2 / 6 + θ ^ 4 / 120 ≤ (1 - θ ^ 2 / 10) * (1 - θ ^ 2 / 24) := by
        have hθ2 : θ ^ 2 ≤ 6 := by nlinarith [Real.pi_lt_d2]
        nlinarith
      calc Real.sin θ
          ≤ θ * (1 - θ ^ 2 / 6 + θ ^ 4 / 120) := hup
        _ ≤ θ * ((1 - θ ^ 2 / 10) * (1 - θ ^ 2 / 24)) := by gcongr
        _ = (1 - θ ^ 2 / 10) * ((c : ℝ) * (φ * (1 - θ ^ 2 / 24))) := by rw [hθ_eq2]; ring
        _ ≤ (1 - θ ^ 2 / 10) * ((c : ℝ) * Real.sin φ) := by
              have h1 : 0 ≤ 1 - θ ^ 2 / 10 := by nlinarith [Real.pi_lt_d2]
              gcongr
    refine hrat.trans ?_
    have hexp := Real.add_one_le_exp (-(9 / 10 : ℝ) * v ^ 2)
    have hθ2 : θ ^ 2 = π ^ 2 * v ^ 2 := by simp only [θ]; ring
    have hpi2 : (9 : ℝ) ≤ π ^ 2 := by nlinarith [Real.pi_gt_three]
    nlinarith [sq_nonneg v]
  · push Not at hv
    rw [min_eq_right hv.le]
    rw [abs_div, abs_of_pos (by positivity : 0 < (c : ℝ) * Real.sin φ)]
    have hlo : φ * (1 - φ ^ 2 / 6) ≤ Real.sin φ := by
      linarith [Real.sin_ge_sub_cube hφ_pos.le]
    have hφ2 : φ ^ 2 ≤ 1 / 2 := by nlinarith [Real.pi_lt_d2]
    have hsin_ge : (28 / 10 : ℝ) * |x| ≤ Real.sin φ := by
      have : (28 / 10 : ℝ) ≤ π * (1 - φ ^ 2 / 6) := by nlinarith [Real.pi_gt_d2]
      calc (28 / 10 : ℝ) * |x| ≤ π * (1 - φ ^ 2 / 6) * |x| := by gcongr
        _ = φ * (1 - φ ^ 2 / 6) := by simp only [φ]; ring
        _ ≤ Real.sin φ := hlo
    have hden : (28 / 20 : ℝ) ≤ (c : ℝ) * Real.sin φ := by
      have : (28 / 10 : ℝ) * v ≤ (c : ℝ) * Real.sin φ := by
        calc (28 / 10 : ℝ) * v = (c : ℝ) * ((28 / 10 : ℝ) * |x|) := by simp only [v]; ring
          _ ≤ (c : ℝ) * Real.sin φ := by gcongr
      linarith
    have h1 : |Real.sin θ| / ((c : ℝ) * Real.sin φ) ≤ 20 / 28 := by
      calc |Real.sin θ| / ((c : ℝ) * Real.sin φ)
          ≤ 1 / (28 / 20) := by
            gcongr
            exact Real.abs_sin_le_one θ
        _ = 20 / 28 := by norm_num
    refine h1.trans ?_
    have hexp := Real.add_one_le_exp (-(9 / 10 : ℝ) * (1 / 2 : ℝ) ^ 2)
    norm_num at hexp ⊢
    linarith

private lemma abs_dirichletRatio_le_quarter {c : ℕ} (hc : 1 ≤ c) {x : ℝ}
    (hdist : 2 ≤ (c : ℝ) * distInt x) : |dirichletRatio c x| ≤ 1 / 4 := by
  have hd_pos : 0 < distInt x := by
    have hcpos : (0 : ℝ) < c := by exact_mod_cast (show 0 < c by omega)
    nlinarith
  have hsin_ge : 2 * distInt x ≤ |Real.sin (π * x)| := two_mul_distInt_le_abs_sin x
  have hsin_pos : 0 < |Real.sin (π * x)| := by linarith
  have hsin_ne : Real.sin (π * x) ≠ 0 := abs_pos.mp hsin_pos
  rw [dirichletRatio, if_neg hsin_ne, abs_div, abs_mul,
    abs_of_nonneg (Nat.cast_nonneg c : (0 : ℝ) ≤ c)]
  have hden : 4 ≤ (c : ℝ) * |Real.sin (π * x)| := by
    calc (4 : ℝ) = 2 * 2 := by norm_num
      _ ≤ 2 * ((c : ℝ) * distInt x) := by gcongr
      _ = (c : ℝ) * (2 * distInt x) := by ring
      _ ≤ (c : ℝ) * |Real.sin (π * x)| := by gcongr
  calc |Real.sin (π * (c : ℝ) * x)| / ((c : ℝ) * |Real.sin (π * x)|)
      ≤ 1 / 4 := by gcongr; exact Real.abs_sin_le_one _

/- Section 2: Elementary prime-sum and divisor-count bounds -/

private lemma log_le_eight_rpow {x : ℝ} (hx : 0 < x) : Real.log x ≤ 8 * x ^ (1 / 8 : ℝ) := by
  have h := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx (1 / 8 : ℝ))
  rw [Real.log_rpow hx] at h
  linarith

private lemma sum_inv_sq_Icc_le (k₀ M : ℕ) (hk₀ : 2 ≤ k₀) :
    ∑ k ∈ Finset.Icc k₀ M, ((k : ℝ) ^ 2)⁻¹ ≤ ((k₀ - 1 : ℕ) : ℝ)⁻¹ := by
  by_cases hM : M < k₀
  · have : Finset.Icc k₀ M = ∅ := Finset.Icc_eq_empty (by omega)
    rw [this, Finset.sum_empty]
    positivity
  have hle : k₀ ≤ M := le_of_not_gt hM
  have htel : ∀ m : ℕ, k₀ ≤ m →
      ∑ k ∈ Finset.Icc k₀ m, ((k : ℝ) ^ 2)⁻¹ ≤ ((k₀ - 1 : ℕ) : ℝ)⁻¹ - (m : ℝ)⁻¹ := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base =>
      simp only [Finset.Icc_self, Finset.sum_singleton]
      have hk1 : (0 : ℝ) < (k₀ - 1 : ℕ) := by exact_mod_cast (show 0 < k₀ - 1 by omega)
      have hk : (0 : ℝ) < k₀ := by exact_mod_cast (show 0 < k₀ by omega)
      have hsub : ((k₀ - 1 : ℕ) : ℝ) = (k₀ : ℝ) - 1 := by
        exact_mod_cast (Nat.cast_sub (R := ℝ) (by omega : 1 ≤ k₀))
      rw [hsub]
      have hdiff : ((k₀ : ℝ) - 1)⁻¹ - (k₀ : ℝ)⁻¹ = (((k₀ : ℝ) - 1) * (k₀ : ℝ))⁻¹ := by
        field_simp [hk.ne', (show (k₀ : ℝ) - 1 ≠ 0 by linarith)]; ring
      rw [hdiff]
      exact inv_anti₀ (by nlinarith) (by nlinarith)
    | succ m hm ih =>
      have heq : Finset.Icc k₀ (m + 1) = insert (m + 1) (Finset.Icc k₀ m) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnot : m + 1 ∉ Finset.Icc k₀ m := by simp
      rw [heq, Finset.sum_insert hnot]
      have hmpos : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
      have hmspos : (0 : ℝ) < (m + 1 : ℕ) := by positivity
      have hstep : (((m + 1 : ℕ) : ℝ) ^ 2)⁻¹ ≤ (m : ℝ)⁻¹ - ((m + 1 : ℕ) : ℝ)⁻¹ := by
        have hcast : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by push_cast; ring
        rw [hcast]
        have hdiff : (m : ℝ)⁻¹ - ((m : ℝ) + 1)⁻¹ = ((m : ℝ) * ((m : ℝ) + 1))⁻¹ := by
          field_simp [hmpos.ne', (show (m : ℝ) + 1 ≠ 0 by linarith)]; ring
        rw [hdiff]
        exact inv_anti₀ (by nlinarith) (by nlinarith)
      linarith
  have h1 := htel M hle
  have : (0 : ℝ) ≤ (M : ℝ)⁻¹ := by positivity
  linarith

private lemma sum_inv_prime_Ioc_le {R : ℕ} (hR : 2 ≤ R) :
    ∑ p ∈ (Finset.Ioc R (2 * R)).filter Nat.Prime, (p : ℝ)⁻¹ ≤ 3 / Real.log R := by
  have hRpos : (0 : ℝ) < R := by exact_mod_cast (show 0 < R by omega)
  have hlogR : 0 < Real.log R := Real.log_pos (by exact_mod_cast (show 1 < R by omega))
  have hlog4 : Real.log 4 ≤ 3 / 2 := by
    have : Real.log (4 : ℝ) = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; ring
    rw [this]
    linarith [Real.log_two_lt_d9]
  have htheta : ∑ p ∈ (Finset.Ioc R (2 * R)).filter Nat.Prime, Real.log p ≤ 3 * R := by
    have hsub : (Finset.Ioc R (2 * R)).filter Nat.Prime ⊆
        (Finset.Ioc 0 ⌊((2 * R : ℕ) : ℝ)⌋₊).filter Nat.Prime := by
      intro p hp
      simp only [Finset.mem_filter, Finset.mem_Ioc, Nat.floor_natCast] at hp ⊢
      exact ⟨⟨by omega, hp.1.2⟩, hp.2⟩
    have hle1 : ∑ p ∈ (Finset.Ioc R (2 * R)).filter Nat.Prime, Real.log p ≤
        Chebyshev.theta ((2 * R : ℕ) : ℝ) := by
      unfold Chebyshev.theta
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun p hp _ =>
        Real.log_nonneg (by
          simp only [Finset.mem_filter] at hp
          exact_mod_cast hp.2.one_lt.le)
    have hle2 := Chebyshev.theta_le_log4_mul_x (x := ((2 * R : ℕ) : ℝ)) (by positivity)
    rw [show ((2 * R : ℕ) : ℝ) = 2 * (R : ℝ) by push_cast; ring] at hle1 hle2
    nlinarith
  have hcard : ((Finset.Ioc R (2 * R)).filter Nat.Prime).card * Real.log R ≤ 3 * R := by
    calc (((Finset.Ioc R (2 * R)).filter Nat.Prime).card : ℝ) * Real.log R
        = ∑ _p ∈ (Finset.Ioc R (2 * R)).filter Nat.Prime, Real.log R := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ p ∈ (Finset.Ioc R (2 * R)).filter Nat.Prime, Real.log p := by
          refine Finset.sum_le_sum fun p hp => ?_
          simp only [Finset.mem_filter, Finset.mem_Ioc] at hp
          exact Real.log_le_log hRpos (by exact_mod_cast hp.1.1.le)
      _ ≤ 3 * R := htheta
  calc ∑ p ∈ (Finset.Ioc R (2 * R)).filter Nat.Prime, (p : ℝ)⁻¹
      ≤ ∑ _p ∈ (Finset.Ioc R (2 * R)).filter Nat.Prime, (R : ℝ)⁻¹ := by
        refine Finset.sum_le_sum fun p hp => ?_
        simp only [Finset.mem_filter, Finset.mem_Ioc] at hp
        exact inv_anti₀ hRpos (by exact_mod_cast hp.1.1.le)
    _ = (((Finset.Ioc R (2 * R)).filter Nat.Prime).card : ℝ) * (R : ℝ)⁻¹ := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (3 * R / Real.log R) * (R : ℝ)⁻¹ := by
        gcongr
        rwa [le_div_iff₀ hlogR]
    _ = 3 / Real.log R := by field_simp [hRpos.ne', hlogR.ne']

private lemma card_prime_Ioc_le {R : ℕ} (hR : 2 ≤ R) :
    (((Finset.Ioc R (2 * R)).filter Nat.Prime).card : ℝ) ≤ 3 * R / Real.log R := by
  have hlogR : 0 < Real.log R := Real.log_pos (by exact_mod_cast (show 1 < R by omega))
  have hlog4 : Real.log 4 ≤ 3 / 2 := by
    have : Real.log (4 : ℝ) = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; ring
    rw [this]; linarith [Real.log_two_lt_d9]
  have hsub : (Finset.Ioc R (2 * R)).filter Nat.Prime ⊆
      (Finset.Ioc 0 ⌊((2 * R : ℕ) : ℝ)⌋₊).filter Nat.Prime := by
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_Ioc, Nat.floor_natCast] at hp ⊢
    exact ⟨⟨by omega, hp.1.2⟩, hp.2⟩
  rw [le_div_iff₀ hlogR]
  calc (((Finset.Ioc R (2 * R)).filter Nat.Prime).card : ℝ) * Real.log R
      = ∑ _p ∈ (Finset.Ioc R (2 * R)).filter Nat.Prime, Real.log R := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ p ∈ (Finset.Ioc R (2 * R)).filter Nat.Prime, Real.log p := by
        refine Finset.sum_le_sum fun p hp => ?_
        simp only [Finset.mem_filter, Finset.mem_Ioc] at hp
        exact Real.log_le_log (by positivity) (by exact_mod_cast hp.1.1.le)
    _ ≤ Chebyshev.theta ((2 * R : ℕ) : ℝ) := by
        unfold Chebyshev.theta
        exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun p hp _ =>
          Real.log_nonneg (by simp only [Finset.mem_filter] at hp; exact_mod_cast hp.2.one_lt.le)
    _ ≤ Real.log 4 * (2 * R : ℝ) := by
        simpa using Chebyshev.theta_le_log4_mul_x (x := ((2 * R : ℕ) : ℝ)) (by positivity)
    _ ≤ 3 * R := by nlinarith

private lemma card_prime_le (X : ℕ) (hX : 16 ≤ X) :
    (((Finset.Icc 1 X).filter Nat.Prime).card : ℝ) ≤ 10 * X / Real.log X := by
  have hXpos : (0 : ℝ) < X := by positivity
  have hlogX : 0 < Real.log X := Real.log_pos (by exact_mod_cast (show 1 < X by omega))
  set s := Nat.sqrt X
  have hcov : (Finset.Icc 1 X).filter Nat.Prime ⊆
      Finset.Icc 1 s ∪ (Finset.Ioc s X).filter Nat.Prime := by
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_union, Finset.mem_Ioc] at hp ⊢
    by_cases h : p ≤ s
    · exact Or.inl ⟨hp.1.1, h⟩
    · exact Or.inr ⟨⟨by omega, hp.1.2⟩, hp.2⟩
  have hs_le : (s : ℝ) ≤ Real.sqrt X := by
    have : s ^ 2 ≤ X := by rw [sq]; exact Nat.sqrt_le X
    rw [← Real.sqrt_sq (Nat.cast_nonneg s)]
    exact Real.sqrt_le_sqrt (by exact_mod_cast this)
  have hbig : (((Finset.Ioc s X).filter Nat.Prime).card : ℝ) ≤ 6 * X / Real.log X := by
    have hlog4 : Real.log 4 ≤ 3 / 2 := by
      have : Real.log (4 : ℝ) = 2 * Real.log 2 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; ring
      rw [this]; linarith [Real.log_two_lt_d9]
    have hsub : (Finset.Ioc s X).filter Nat.Prime ⊆
        (Finset.Ioc 0 ⌊(X : ℝ)⌋₊).filter Nat.Prime := by
      intro p hp
      simp only [Finset.mem_filter, Finset.mem_Ioc, Nat.floor_natCast] at hp ⊢
      exact ⟨⟨by omega, hp.1.2⟩, hp.2⟩
    have hprod : (((Finset.Ioc s X).filter Nat.Prime).card : ℝ) * (Real.log X / 2) ≤ 3 / 2 * X := by
      calc (((Finset.Ioc s X).filter Nat.Prime).card : ℝ) * (Real.log X / 2)
          = ∑ _p ∈ (Finset.Ioc s X).filter Nat.Prime, (Real.log X / 2) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ p ∈ (Finset.Ioc s X).filter Nat.Prime, Real.log p := by
            refine Finset.sum_le_sum fun p hp => ?_
            have hps : s < p := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).1
            have hsq : (X : ℝ) ≤ (p : ℝ) ^ 2 := by
              have : X < (s + 1) * (s + 1) := Nat.lt_succ_sqrt X
              have : s + 1 ≤ p := hps
              exact_mod_cast (by rw [sq]; nlinarith : X ≤ p ^ 2)
            have hl := Real.log_le_log hXpos hsq
            rw [Real.log_pow] at hl
            push_cast at hl
            linarith
        _ ≤ Chebyshev.theta (X : ℝ) := by
            unfold Chebyshev.theta
            exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun p hp _ =>
              Real.log_nonneg (by simp only [Finset.mem_filter] at hp; exact_mod_cast hp.2.one_lt.le)
        _ ≤ Real.log 4 * X := Chebyshev.theta_le_log4_mul_x hXpos.le
        _ ≤ 3 / 2 * X := by nlinarith
    rw [le_div_iff₀ hlogX]; linarith
  have hsqrt_le : Real.sqrt X ≤ 4 * X / Real.log X := by
    rw [le_div_iff₀ hlogX]
    have h1 := log_le_eight_rpow hXpos
    have h2 : Real.sqrt X * X ^ (1 / 8 : ℝ) ≤ X := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add hXpos]
      calc (X : ℝ) ^ ((1 / 2 : ℝ) + 1 / 8) ≤ (X : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ X by omega)) (by norm_num)
        _ = X := Real.rpow_one _
    -- Actually log(sqrt X) <= sqrt X -> log X <= 2 sqrt X, so sqrt X * log X <= 2 X!
    have hlog2 : Real.log X ≤ 2 * Real.sqrt X := by
      have h := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hXpos)
      rw [Real.log_sqrt hXpos.le] at h
      linarith
    have hsq : Real.sqrt X * Real.sqrt X = X := Real.mul_self_sqrt hXpos.le
    nlinarith
  calc (((Finset.Icc 1 X).filter Nat.Prime).card : ℝ)
      ≤ ((Finset.Icc 1 s ∪ (Finset.Ioc s X).filter Nat.Prime).card : ℝ) := by
        exact_mod_cast Finset.card_le_card hcov
    _ ≤ ((Finset.Icc 1 s).card : ℝ) + (((Finset.Ioc s X).filter Nat.Prime).card : ℝ) := by
        exact_mod_cast Finset.card_union_le _ _
    _ ≤ (s : ℝ) + 6 * X / Real.log X := by simp only [Nat.card_Icc, Nat.add_sub_cancel]; gcongr
    _ ≤ 4 * X / Real.log X + 6 * X / Real.log X := by gcongr; exact hs_le.trans hsqrt_le
    _ = 10 * X / Real.log X := by ring

private lemma sum_inv_prime_le_15 (N : ℕ) (hN : Real.exp (Real.exp 10) ≤ N) :
    ∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime, (p : ℝ)⁻¹ ≤ 10 * Real.log (Real.log N) := by
  have h1 : Real.exp 10 ≤ Real.log N := by
    have := Real.log_le_log (Real.exp_pos _) hN
    rwa [Real.log_exp] at this
  have hll10 : 10 ≤ Real.log (Real.log N) := by
    have := Real.log_le_log (Real.exp_pos _) h1
    rwa [Real.log_exp] at this
  have hN4 : 4 ≤ N := by
    have : (4 : ℝ) ≤ Real.exp (Real.exp 10) := by
      have ha : (11 : ℝ) ≤ Real.exp 10 := by linarith [Real.add_one_le_exp (10 : ℝ)]
      have hb : Real.exp 10 + 1 ≤ Real.exp (Real.exp 10) := Real.add_one_le_exp _
      linarith
    exact_mod_cast (this.trans hN)
  set M := Nat.log 2 N
  have hcov : (Finset.Icc 1 N).filter Nat.Prime ⊆
      ({2} : Finset ℕ) ∪ (Finset.Icc 1 M).biUnion
        (fun k => (Finset.Ioc (2 ^ k) (2 * 2 ^ k)).filter Nat.Prime) := by
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_Icc] at hp
    by_cases h2 : p = 2
    · exact Finset.mem_union_left _ (by simp [h2])
    · refine Finset.mem_union_right _ ?_
      rw [Finset.mem_biUnion]
      have hp3 : 3 ≤ p := by have := hp.2.two_le; omega
      set k := Nat.log 2 p
      refine ⟨k, ?_, ?_⟩
      · simp only [Finset.mem_Icc]
        exact ⟨Nat.le_log_of_pow_le (by norm_num) (by omega), Nat.log_mono_right hp.1.2⟩
      · simp only [Finset.mem_filter, Finset.mem_Ioc]
        have hlo : 2 ^ k ≤ p := Nat.pow_log_le_self 2 (by omega)
        have hlt : p < 2 ^ (k + 1) := Nat.lt_pow_succ_log_self (by norm_num) p
        have hne : p ≠ 2 ^ k := by
          intro he
          have hdiv : 2 ∣ 2 ^ k := dvd_pow_self 2 (by
            intro hk0; simp [hk0] at he; omega)
          rw [← he] at hdiv
          exact h2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp.2).mp hdiv).symm
        exact ⟨⟨by omega, by rw [pow_succ'] at hlt; omega⟩, hp.2⟩
  have hsum1 : ∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime, (p : ℝ)⁻¹ ≤
      (2 : ℝ)⁻¹ + ∑ k ∈ Finset.Icc 1 M,
        ∑ p ∈ (Finset.Ioc (2 ^ k) (2 * 2 ^ k)).filter Nat.Prime, (p : ℝ)⁻¹ := by
    calc ∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime, (p : ℝ)⁻¹
        ≤ ∑ p ∈ ({2} : Finset ℕ) ∪ (Finset.Icc 1 M).biUnion
            (fun k => (Finset.Ioc (2 ^ k) (2 * 2 ^ k)).filter Nat.Prime), (p : ℝ)⁻¹ :=
          Finset.sum_le_sum_of_subset_of_nonneg hcov (fun _ _ _ => by positivity)
      _ ≤ (∑ p ∈ ({2} : Finset ℕ), (p : ℝ)⁻¹) +
          ∑ p ∈ (Finset.Icc 1 M).biUnion
            (fun k => (Finset.Ioc (2 ^ k) (2 * 2 ^ k)).filter Nat.Prime), (p : ℝ)⁻¹ :=
          sum_union_le_of_nonneg (fun _ => by positivity)
      _ ≤ (2 : ℝ)⁻¹ + ∑ k ∈ Finset.Icc 1 M,
            ∑ p ∈ (Finset.Ioc (2 ^ k) (2 * 2 ^ k)).filter Nat.Prime, (p : ℝ)⁻¹ := by
          simp only [Finset.sum_singleton, Nat.cast_ofNat]
          gcongr
          exact sum_biUnion_le_of_nonneg (fun _ => by positivity)
  have hsum2 : ∑ k ∈ Finset.Icc 1 M,
      ∑ p ∈ (Finset.Ioc (2 ^ k) (2 * 2 ^ k)).filter Nat.Prime, (p : ℝ)⁻¹ ≤
      (3 / Real.log 2) * (harmonic M : ℝ) := by
    calc ∑ k ∈ Finset.Icc 1 M,
            ∑ p ∈ (Finset.Ioc (2 ^ k) (2 * 2 ^ k)).filter Nat.Prime, (p : ℝ)⁻¹
        ≤ ∑ k ∈ Finset.Icc 1 M, 3 / Real.log ((2 ^ k : ℕ) : ℝ) := by
          refine Finset.sum_le_sum fun k hk => ?_
          have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
          exact sum_inv_prime_Ioc_le (by
            have : 2 ^ 1 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk1
            simpa using this)
      _ = (3 / Real.log 2) * ∑ k ∈ Finset.Icc 1 M, (k : ℝ)⁻¹ := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => ?_
          push_cast; rw [Real.log_pow]; ring
      _ = (3 / Real.log 2) * (harmonic M : ℝ) := by
          simp only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]
  have hM2 : 2 ≤ M := Nat.le_log_of_pow_le (by norm_num) (by norm_num; exact hN4)
  have hharm : (harmonic M : ℝ) ≤ 1 + Real.log M := by
    simpa only [Nat.floor_natCast] using
      harmonic_floor_le_one_add_log (M : ℝ) (by exact_mod_cast (by omega : 1 ≤ M))
  have hM_le : (M : ℝ) ≤ Real.log N / Real.log 2 := by
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    rw [le_div_iff₀ hlog2]
    have hpow : (2 : ℝ) ^ M ≤ N := by exact_mod_cast Nat.pow_log_le_self 2 (by omega)
    have hlog := Real.log_le_log (by positivity) hpow
    rwa [Real.log_pow] at hlog
  have hlogM : Real.log M ≤ Real.log (Real.log N) + 1 := by
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hlogN : 0 < Real.log N := Real.log_pos (by exact_mod_cast (show 1 < N by omega))
    calc Real.log M ≤ Real.log (Real.log N / Real.log 2) :=
          Real.log_le_log (by exact_mod_cast (show 0 < M by omega)) hM_le
      _ = Real.log (Real.log N) - Real.log (Real.log 2) := Real.log_div hlogN.ne' hlog2.ne'
      _ ≤ Real.log (Real.log N) + 1 := by
          have h1' : Real.exp (-1 : ℝ) ≤ Real.log 2 := by
            have he : (2.6 : ℝ) ≤ Real.exp 1 := by
              have := Real.sum_le_exp_of_nonneg zero_le_one 4
              norm_num [Finset.sum_range_succ, Nat.factorial] at this
              linarith
            rw [Real.exp_neg]
            have : (Real.exp 1)⁻¹ ≤ (2.6 : ℝ)⁻¹ := inv_anti₀ (by norm_num) he
            linarith [Real.log_two_gt_d9]
          have h2' := Real.log_le_log (Real.exp_pos _) h1'
          rw [Real.log_exp] at h2'
          linarith
  have h3l2 : 3 / Real.log 2 ≤ 4.4 := by
    have := Real.log_two_gt_d9
    rw [div_le_iff₀ (by linarith)]
    linarith
  have hharm_nn : 0 ≤ (harmonic M : ℝ) := by
    simp only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]
    exact Finset.sum_nonneg fun _ _ => by positivity
  have htot := hsum1.trans (by linarith [hsum2] :
    (2 : ℝ)⁻¹ + ∑ k ∈ Finset.Icc 1 M, ∑ p ∈ (Finset.Ioc (2 ^ k) (2 * 2 ^ k)).filter Nat.Prime, (p : ℝ)⁻¹
      ≤ (2 : ℝ)⁻¹ + (3 / Real.log 2) * (harmonic M : ℝ))
  nlinarith only [htot, h3l2, hharm, hharm_nn, hlogM, hll10]

private lemma sum_inv_prime_mul_log_ge_le {R₀ N : ℕ} (hR₀ : 16 ≤ R₀) :
    ∑ p ∈ (Finset.Icc R₀ N).filter Nat.Prime, ((p : ℝ) * Real.log p)⁻¹ ≤ 20 / Real.log R₀ := by
  by_cases hlt : N < R₀
  · have : Finset.Icc R₀ N = ∅ := Finset.Icc_eq_empty (by omega)
    rw [this, Finset.filter_empty, Finset.sum_empty]
    have : 0 < Real.log R₀ := Real.log_pos (by exact_mod_cast (show 1 < R₀ by omega))
    positivity
  set k₀ := Nat.log 2 R₀
  set M := Nat.log 2 N
  have hk₀4 : 4 ≤ k₀ := Nat.le_log_of_pow_le (by norm_num) (by norm_num; exact hR₀)
  have hcov : (Finset.Icc R₀ N).filter Nat.Prime ⊆
      (Finset.Icc k₀ M).biUnion (fun k => (Finset.Ioc (2 ^ k) (2 * 2 ^ k)).filter Nat.Prime) := by
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_Icc] at hp
    rw [Finset.mem_biUnion]
    set k := Nat.log 2 p
    refine ⟨k, ?_, ?_⟩
    · simp only [Finset.mem_Icc]
      exact ⟨Nat.log_mono_right hp.1.1, Nat.log_mono_right hp.1.2⟩
    · simp only [Finset.mem_filter, Finset.mem_Ioc]
      have hlo : 2 ^ k ≤ p := Nat.pow_log_le_self 2 (by omega)
      have hltp : p < 2 ^ (k + 1) := Nat.lt_pow_succ_log_self (by norm_num) p
      have hne : p ≠ 2 ^ k := by
        intro he
        have hkpos : k ≠ 0 := by
          have : k₀ ≤ k := Nat.log_mono_right hp.1.1
          omega
        have hdiv : 2 ∣ 2 ^ k := dvd_pow_self 2 hkpos
        rw [← he] at hdiv
        have hp2 := ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp.2).mp hdiv).symm
        omega
      exact ⟨⟨by omega, by rw [pow_succ'] at hltp; omega⟩, hp.2⟩
  have hstep : ∀ k ∈ Finset.Icc k₀ M,
      ∑ p ∈ (Finset.Ioc (2 ^ k) (2 * 2 ^ k)).filter Nat.Prime, ((p : ℝ) * Real.log p)⁻¹ ≤
      (3 / Real.log 2 ^ 2) * ((k : ℝ) ^ 2)⁻¹ := by
    intro k hk
    have hk4 : 4 ≤ k := hk₀4.trans (Finset.mem_Icc.mp hk).1
    have hlogk : 0 < Real.log ((2 ^ k : ℕ) : ℝ) := by
      push_cast; rw [Real.log_pow]
      have : 0 < Real.log 2 := Real.log_pos (by norm_num)
      positivity
    calc ∑ p ∈ (Finset.Ioc (2 ^ k) (2 * 2 ^ k)).filter Nat.Prime, ((p : ℝ) * Real.log p)⁻¹
        ≤ ∑ p ∈ (Finset.Ioc (2 ^ k) (2 * 2 ^ k)).filter Nat.Prime,
            (Real.log ((2 ^ k : ℕ) : ℝ))⁻¹ * (p : ℝ)⁻¹ := by
          refine Finset.sum_le_sum fun p hp => ?_
          simp only [Finset.mem_filter, Finset.mem_Ioc] at hp
          rw [mul_inv_rev]
          gcongr
          exact_mod_cast hp.1.1.le
      _ = (Real.log ((2 ^ k : ℕ) : ℝ))⁻¹ *
            ∑ p ∈ (Finset.Ioc (2 ^ k) (2 * 2 ^ k)).filter Nat.Prime, (p : ℝ)⁻¹ := by
          rw [← Finset.mul_sum]
      _ ≤ (Real.log ((2 ^ k : ℕ) : ℝ))⁻¹ * (3 / Real.log ((2 ^ k : ℕ) : ℝ)) := by
          gcongr
          exact sum_inv_prime_Ioc_le (by
            have : 2 ^ 4 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk4
            omega)
      _ = (3 / Real.log 2 ^ 2) * ((k : ℝ) ^ 2)⁻¹ := by
          push_cast; rw [Real.log_pow]; field_simp [Real.log_pos (by norm_num : (1 : ℝ) < 2) |>.ne']
  have hsum : ∑ p ∈ (Finset.Icc R₀ N).filter Nat.Prime, ((p : ℝ) * Real.log p)⁻¹ ≤
      (3 / Real.log 2 ^ 2) * ((k₀ - 1 : ℕ) : ℝ)⁻¹ := by
    calc ∑ p ∈ (Finset.Icc R₀ N).filter Nat.Prime, ((p : ℝ) * Real.log p)⁻¹
        ≤ ∑ p ∈ (Finset.Icc k₀ M).biUnion
            (fun k => (Finset.Ioc (2 ^ k) (2 * 2 ^ k)).filter Nat.Prime),
            ((p : ℝ) * Real.log p)⁻¹ :=
          Finset.sum_le_sum_of_subset_of_nonneg hcov (fun p hp _ => by
            rw [Finset.mem_biUnion] at hp
            obtain ⟨_, _, hp'⟩ := hp
            have hpr := (Finset.mem_filter.mp hp').2
            have : 0 < Real.log p := Real.log_pos (by exact_mod_cast hpr.one_lt)
            positivity)
      _ ≤ ∑ k ∈ Finset.Icc k₀ M,
            ∑ p ∈ (Finset.Ioc (2 ^ k) (2 * 2 ^ k)).filter Nat.Prime, ((p : ℝ) * Real.log p)⁻¹ :=
          sum_biUnion_le_of_nonneg (fun p => by
            by_cases hp : 1 ≤ p
            · have : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast hp)
              positivity
            · simp [show p = 0 by omega])
      _ ≤ ∑ k ∈ Finset.Icc k₀ M, (3 / Real.log 2 ^ 2) * ((k : ℝ) ^ 2)⁻¹ :=
          Finset.sum_le_sum hstep
      _ = (3 / Real.log 2 ^ 2) * ∑ k ∈ Finset.Icc k₀ M, ((k : ℝ) ^ 2)⁻¹ := by
          rw [← Finset.mul_sum]
      _ ≤ (3 / Real.log 2 ^ 2) * ((k₀ - 1 : ℕ) : ℝ)⁻¹ := by
          gcongr
          exact sum_inv_sq_Icc_le k₀ M (by omega)
  refine hsum.trans ?_
  have hlog2 : 0.69 < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlogR_le : Real.log R₀ ≤ (k₀ + 1 : ℕ) * Real.log 2 := by
    have hltR : (R₀ : ℝ) ≤ (2 ^ (k₀ + 1) : ℕ) := by
      exact_mod_cast (Nat.lt_pow_succ_log_self (by norm_num) R₀).le
    have := Real.log_le_log (by exact_mod_cast (show 0 < R₀ by omega)) hltR
    push_cast at this
    rwa [Real.log_pow] at this
  have hlogR_pos : 0 < Real.log R₀ := Real.log_pos (by exact_mod_cast (show 1 < R₀ by omega))
  have hk1_pos : (0 : ℝ) < (k₀ - 1 : ℕ) := by exact_mod_cast (show 0 < k₀ - 1 by omega)
  have hratio : ((k₀ + 1 : ℕ) : ℝ) ≤ 2 * ((k₀ - 1 : ℕ) : ℝ) := by
    exact_mod_cast (show k₀ + 1 ≤ 2 * (k₀ - 1) by omega)
  have hbound : Real.log R₀ * ((3 / Real.log 2 ^ 2) * ((k₀ - 1 : ℕ) : ℝ)⁻¹) ≤ 20 := by
    calc Real.log R₀ * ((3 / Real.log 2 ^ 2) * ((k₀ - 1 : ℕ) : ℝ)⁻¹)
        ≤ ((k₀ + 1 : ℕ) * Real.log 2) * ((3 / Real.log 2 ^ 2) * ((k₀ - 1 : ℕ) : ℝ)⁻¹) := by gcongr
      _ = (3 / Real.log 2) * (((k₀ + 1 : ℕ) : ℝ) / ((k₀ - 1 : ℕ) : ℝ)) := by
          field_simp [hlog2.ne' |> fun _ => (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne', hk1_pos.ne']
      _ ≤ (3 / 0.69) * 2 := by
          gcongr
          rw [div_le_iff₀ hk1_pos]
          linarith
      _ ≤ 20 := by norm_num
  rwa [le_div_iff₀ hlogR_pos, mul_comm]

private lemma card_prime_divisors_ge_le {m P : ℕ} (hm : 1 ≤ m) (hP : 2 ≤ P) :
    (((Finset.Icc P m).filter (fun p => Nat.Prime p ∧ p ∣ m)).card : ℝ) ≤
      Real.log m / Real.log P := by
  set S := (Finset.Icc P m).filter (fun p => Nat.Prime p ∧ p ∣ m)
  have hlogP : 0 < Real.log P := Real.log_pos (by exact_mod_cast (show 1 < P by omega))
  have hprod_dvd : (∏ p ∈ S, p) ∣ m := by
    refine Finset.prod_primes_dvd m ?_ ?_
    · intro p hp
      exact (Finset.mem_filter.mp hp).2.1.prime
    · intro p hp
      exact (Finset.mem_filter.mp hp).2.2
  have hpow_le : P ^ S.card ≤ m := by
    calc P ^ S.card = ∏ _p ∈ S, P := by simp
      _ ≤ ∏ p ∈ S, p := Finset.prod_le_prod' fun p hp => (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).1
      _ ≤ m := Nat.le_of_dvd (by omega) hprod_dvd
  have hlog := Real.log_le_log (by positivity) (show ((P ^ S.card : ℕ) : ℝ) ≤ m by exact_mod_cast hpow_le)
  push_cast at hlog
  rw [Real.log_pow] at hlog
  rwa [le_div_iff₀ hlogP]

private lemma card_multiples_Icc_le (a b p : ℕ) (_hp : 1 ≤ p) :
    ((Finset.Icc a b).filter (fun m => p ∣ m)).card ≤ 1 + (b - a) / p := by
  set M := (Finset.Icc a b).filter (fun m => p ∣ m)
  by_cases hem : M.Nonempty
  · set m₀ := M.min' hem
    have hm₀ : m₀ ∈ M := Finset.min'_mem M hem
    have hm₀_ge : a ≤ m₀ := (Finset.mem_Icc.mp (Finset.mem_filter.mp hm₀).1).1
    have hm₀_dvd : p ∣ m₀ := (Finset.mem_filter.mp hm₀).2
    have hinj : ∀ x ∈ M, ∀ y ∈ M, (x - m₀) / p = (y - m₀) / p → x = y := by
      intro x hx y hy hxy
      have hxm : m₀ ≤ x := Finset.min'_le M x hx
      have hym : m₀ ≤ y := Finset.min'_le M y hy
      have hxd : p ∣ x - m₀ := Nat.dvd_sub (Finset.mem_filter.mp hx).2 hm₀_dvd
      have hyd : p ∣ y - m₀ := Nat.dvd_sub (Finset.mem_filter.mp hy).2 hm₀_dvd
      have heq : x - m₀ = y - m₀ := by
        rw [← Nat.mul_div_cancel' hxd, ← Nat.mul_div_cancel' hyd, hxy]
      omega
    have hmaps : M.image (fun m => (m - m₀) / p) ⊆ Finset.Icc 0 ((b - a) / p) := by
      intro q hq
      obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hq
      have hmb : m ≤ b := (Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).2
      exact Finset.mem_Icc.mpr ⟨Nat.zero_le _, Nat.div_le_div_right (by omega)⟩
    calc M.card = (M.image (fun m => (m - m₀) / p)).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ (Finset.Icc 0 ((b - a) / p)).card := Finset.card_le_card hmaps
      _ = 1 + (b - a) / p := by simp [Nat.card_Icc, add_comm]
  · rw [Finset.not_nonempty_iff_eq_empty.mp hem, Finset.card_empty]
    exact Nat.zero_le _

private lemma card_multiples_Icc_le_real (a b p : ℕ) (hp : 1 ≤ p) :
    (((Finset.Icc a b).filter (fun m => p ∣ m)).card : ℝ) ≤ 1 + ((b - a : ℕ) : ℝ) / p := by
  have h := card_multiples_Icc_le a b p hp
  have h1 : (((b - a) / p : ℕ) : ℝ) ≤ ((b - a : ℕ) : ℝ) / p := Nat.cast_div_le
  have h2 : (((Finset.Icc a b).filter (fun m => p ∣ m)).card : ℝ) ≤ 1 + (((b - a) / p : ℕ) : ℝ) := by
    exact_mod_cast h
  linarith

/- Section 3: Fourier Engine 1 — Product Bernoulli distribution -/

private lemma binomial_char_sum (S : Finset ℕ) (c : ℕ → ℕ) (θ u : ℝ) :
    let ι := Σ n : S, Fin (c n.1)
    ∑ ω : ι → Bool,
      (∏ i : ι, if ω i then θ else 1 - θ : ℂ) *
        Complex.exp (↑(2 * π * u * ∑ i : ι, if ω i then ((i.1.1 : ℕ) : ℝ)⁻¹ else 0) * Complex.I) =
      ∏ n ∈ S, ((1 - θ : ℂ) + (θ : ℂ) * Complex.exp (↑(2 * π * u / n) * Complex.I)) ^ c n := by
  intro ι
  have hterm : ∀ ω : ι → Bool,
      (∏ i : ι, if ω i then (θ : ℂ) else (1 - θ : ℂ)) *
        Complex.exp (↑(2 * π * u * ∑ i : ι, if ω i then ((i.1.1 : ℕ) : ℝ)⁻¹ else 0) * Complex.I) =
      ∏ i : ι, (if ω i then (θ : ℂ) * Complex.exp (↑(2 * π * u / i.1.1) * Complex.I) else (1 - θ : ℂ)) := by
    intro ω
    rw [Finset.mul_sum, Complex.ofReal_sum, Finset.sum_mul, Complex.exp_sum, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    cases ω i <;> simp [div_eq_mul_inv]
  simp_rw [hterm]
  rw [← Fintype.prod_sum (fun (i : ι) (b : Bool) =>
    if b then (θ : ℂ) * Complex.exp (↑(2 * π * u / i.1.1) * Complex.I) else (1 - θ : ℂ))]
  have hbool : ∀ i : ι,
      (∑ b : Bool, if b then (θ : ℂ) * Complex.exp (↑(2 * π * u / i.1.1) * Complex.I) else (1 - θ : ℂ)) =
      (1 - θ : ℂ) + (θ : ℂ) * Complex.exp (↑(2 * π * u / i.1.1) * Complex.I) := by
    intro i; simp [add_comm]
  simp_rw [hbool]
  rw [Fintype.prod_sigma]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [← Finset.prod_coe_sort S]

private lemma bernoulli_char_re_nonneg
    (N D : ℕ) (S : Finset ℕ) (c : ℕ → ℕ) (M y₀ θ σ2 σ t₀ : ℝ)
    (hD : 10000 * Real.log N ^ 4 ≤ (D : ℝ))
    (hDpos : (0 : ℝ) < D)
    (hlogN : 10 ^ 12 ≤ Real.log N)
    (hlogN_pos : 0 < Real.log N)
    (hS : ∀ n ∈ S, D ≤ n ∧ n ≤ 2 * D ∧ 1 ≤ c n)
    (hmass : 100 ≤ M)
    (hM_eq : M = ∑ n ∈ S, (c n : ℝ) / n)
    (hθ_pos : 0 < θ) (hθ_le : θ ≤ 1 / 100) (h1θ_ge : 3 / 4 ≤ 1 - θ)
    (hθ_eq : θ = y₀ / M)
    (hσ2_eq : σ2 = θ * (1 - θ) * ∑ n ∈ S, (c n : ℝ) / (n : ℝ) ^ 2)
    (hσ2_lo : 1 / (4 * (D : ℝ)) ≤ σ2)
    (hσ_eq : σ = Real.sqrt σ2)
    (ht0_eq : t₀ = 20 * Real.sqrt (Real.log N) / σ)
    (ht0_pos : 0 < t₀)
    (ht0_le : t₀ ≤ 40 * Real.sqrt ((D : ℝ) * Real.log N)) :
    let Φ : ℝ → ℂ := fun u =>
      (∏ n ∈ S, ((1 - θ : ℂ) + (θ : ℂ) * Complex.exp (↑(2 * π * u / n) * Complex.I)) ^ c n) *
        Complex.exp (↑(-2 * π * u * y₀) * Complex.I)
    ∀ u ∈ Set.Icc (-t₀) t₀, 0 ≤ (Φ u).re := by
  intro Φ u hu
  have hu_abs : |u| ≤ t₀ := abs_le.mpr hu
  have hphase_ex : ∀ n ∈ S, ∃ φ : ℝ,
      (1 - θ : ℂ) + (θ : ℂ) * Complex.exp (↑(2 * π * (u / n)) * Complex.I) =
        (‖(1 - θ : ℂ) + (θ : ℂ) * Complex.exp (↑(2 * π * (u / n)) * Complex.I)‖ : ℂ) *
          Complex.exp (↑(2 * π * θ * (u / n) + φ) * Complex.I) ∧
      |φ| ≤ θ * |2 * π * (u / n)| ^ 3 := by
    intro n hn
    refine bernoulli_char_phase hθ_pos.le (by linarith only [hθ_le]) ?_
    have hnD : (D : ℝ) ≤ n := by exact_mod_cast (hS n hn).1
    have hnpos : (0 : ℝ) < n := lt_of_lt_of_le hDpos hnD
    have hstep : |2 * π * (u / n)| ≤ 2 * π * t₀ / D := by
      rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * π), abs_div, abs_of_pos hnpos]
      calc 2 * π * (|u| / n) ≤ 2 * π * (t₀ / D) := by gcongr
        _ = 2 * π * t₀ / D := by ring
    refine hstep.trans ?_
    have hDsq : (100 * Real.log N ^ 2) ^ 2 ≤ (D : ℝ) := by linarith only [hD]
    have hsqrtD : 100 * Real.log N ^ 2 ≤ Real.sqrt D := by
      rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 100 * Real.log N ^ 2)]
      exact Real.sqrt_le_sqrt hDsq
    have h1 : t₀ / D ≤ 40 * Real.sqrt (Real.log N) / Real.sqrt D := by
      rw [div_le_div_iff₀ hDpos (Real.sqrt_pos.mpr hDpos)]
      calc t₀ * Real.sqrt D ≤ (40 * Real.sqrt ((D : ℝ) * Real.log N)) * Real.sqrt D := by gcongr
        _ = 40 * Real.sqrt (Real.log N) * (Real.sqrt D * Real.sqrt D) := by
            rw [Real.sqrt_mul hDpos.le]; ring
        _ = 40 * Real.sqrt (Real.log N) * D := by rw [Real.mul_self_sqrt hDpos.le]
    have h2 : Real.sqrt (Real.log N) ≤ Real.log N := by
      have hl1 : (1 : ℝ) ≤ Real.log N := by linarith only [hlogN]
      have hsq' : Real.log N ≤ Real.log N ^ 2 := by nlinarith only [hl1]
      have := Real.sqrt_le_sqrt hsq'
      rwa [Real.sqrt_sq hlogN_pos.le] at this
    calc 2 * π * t₀ / D = 2 * π * (t₀ / D) := by ring
      _ ≤ 2 * π * (40 * Real.sqrt (Real.log N) / Real.sqrt D) := by gcongr
      _ ≤ 8 * (40 * Real.log N / (100 * Real.log N ^ 2)) := by
          have : 2 * π ≤ 8 := by linarith [Real.pi_lt_d2]
          gcongr
      _ = 3.2 / Real.log N := by field_simp [hlogN_pos.ne']; ring
      _ ≤ 1 / 2 := by rw [div_le_iff₀ hlogN_pos]; linarith
  choose φ hφ_eq hφ_bd using fun n : S => hphase_ex n.1 n.2
  set Rprod : ℝ := ∏ n ∈ S, ‖(1 - θ : ℂ) + (θ : ℂ) * Complex.exp (↑(2 * π * u / n) * Complex.I)‖ ^ c n
  set Ψ : ℝ := ∑ n : S, (c n.1 : ℝ) * φ n
  have hΦ_polar : Φ u = (Rprod : ℂ) * Complex.exp (↑Ψ * Complex.I) := by
    simp only [Φ, Rprod, Ψ]
    have h1 : ∏ n ∈ S, ((1 - θ : ℂ) + (θ : ℂ) * Complex.exp (↑(2 * π * u / n) * Complex.I)) ^ c n =
        ∏ n : S, ((‖(1 - θ : ℂ) + (θ : ℂ) * Complex.exp (↑(2 * π * u / n.1) * Complex.I)‖ ^ c n.1 : ℝ) : ℂ) *
          Complex.exp (↑((c n.1 : ℝ) * (2 * π * θ * (u / n.1) + φ n)) * Complex.I) := by
      rw [← Finset.prod_coe_sort S]
      refine Finset.prod_congr rfl fun n _ => ?_
      have heq := hφ_eq n
      rw [show 2 * π * (u / n.1) = 2 * π * u / n.1 by ring] at heq
      rw [heq, mul_pow, ← Complex.exp_nat_mul]
      congr 1
      · simp only [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
          Real.norm_of_nonneg (norm_nonneg _), Complex.ofReal_pow]
      · congr 1; push_cast; ring
    rw [h1, Finset.prod_mul_distrib, ← Complex.exp_sum, mul_assoc, ← Complex.exp_add]
    congr 1
    · rw [← Complex.ofReal_prod]
      exact congrArg Complex.ofReal (Finset.prod_coe_sort S (fun n => ‖(1 - θ : ℂ) + (θ : ℂ) * Complex.exp (↑(2 * π * u / n) * Complex.I)‖ ^ c n))
    · congr 1
      have hsum_eq : ∑ n : S, ↑((c n.1 : ℝ) * (2 * π * θ * (u / n.1) + φ n)) * Complex.I +
          ↑(-2 * π * u * y₀) * Complex.I = ↑Ψ * Complex.I := by
        have hMsum : ∑ n : S, (c n.1 : ℝ) * (2 * π * θ * (u / n.1)) = 2 * π * u * y₀ := by
          have hθM : θ * M = y₀ := by rw [hθ_eq]; exact div_mul_cancel₀ y₀ (by linarith only [hmass])
          calc ∑ n : S, (c n.1 : ℝ) * (2 * π * θ * (u / n.1))
              = 2 * π * u * (θ * ∑ n : S, (c n.1 : ℝ) / n.1) := by
                rw [Finset.mul_sum, Finset.mul_sum]
                refine Finset.sum_congr rfl fun n _ => by ring
            _ = 2 * π * u * (θ * M) := by
                rw [Finset.sum_coe_sort S (fun n => (c n : ℝ) / n), ← hM_eq]
            _ = 2 * π * u * y₀ := by rw [hθM]
        simp only [Ψ]
        have hreal : ∑ n : S, (c n.1 : ℝ) * (2 * π * θ * (u / n.1) + φ n) +
            (-2 * π * u * y₀) = ∑ n : S, (c n.1 : ℝ) * φ n := by
          simp_rw [mul_add, Finset.sum_add_distrib]
          linarith [hMsum]
        rw [← Finset.sum_mul, ← Complex.ofReal_sum, ← add_mul, ← Complex.ofReal_add, hreal]
      exact hsum_eq
  have hΨ_le : |Ψ| ≤ π / 3 := by
    have hstep : |Ψ| ≤ ∑ n : S, (c n.1 : ℝ) * (θ * |2 * π * (u / n.1)| ^ 3) := by
      calc |Ψ| ≤ ∑ n : S, |(c n.1 : ℝ) * φ n| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ n : S, (c n.1 : ℝ) * |φ n| := by
            refine Finset.sum_congr rfl fun n _ => by rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
        _ ≤ ∑ n : S, (c n.1 : ℝ) * (θ * |2 * π * (u / n.1)| ^ 3) := by
            refine Finset.sum_le_sum fun n _ => by gcongr; exact hφ_bd n
    refine hstep.trans ?_
    have hmax : ∀ n : S, |2 * π * (u / n.1)| ≤ 2 * π * t₀ / D := by
      intro n
      have hnD : (D : ℝ) ≤ n.1 := by exact_mod_cast (hS n.1 n.2).1
      have hn_pos : (0 : ℝ) < n.1 := lt_of_lt_of_le hDpos hnD
      rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * π), abs_div, abs_of_pos hn_pos]
      calc 2 * π * (|u| / n.1) ≤ 2 * π * (t₀ / D) :=
          mul_le_mul_of_nonneg_left (div_le_div₀ ht0_pos.le hu_abs hDpos hnD) (by positivity)
        _ = 2 * π * t₀ / D := by ring
    have hsum_sq : ∑ n : S, (c n.1 : ℝ) * θ * (2 * π * (u / n.1)) ^ 2 ≤
        8 * π ^ 2 * t₀ ^ 2 * σ2 := by
      have : ∑ n : S, (c n.1 : ℝ) * θ * (2 * π * (u / n.1)) ^ 2 =
          4 * π ^ 2 * u ^ 2 * (θ * ∑ n ∈ S, (c n : ℝ) / (n : ℝ) ^ 2) := by
        rw [← Finset.sum_coe_sort S (fun n => (c n : ℝ) / (n : ℝ) ^ 2), Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun n _ => by ring
      rw [this]
      have hθs : θ * ∑ n ∈ S, (c n : ℝ) / (n : ℝ) ^ 2 ≤ 2 * σ2 := by
        rw [hσ2_eq]
        have hnn : 0 ≤ θ * ∑ n ∈ S, (c n : ℝ) / (n : ℝ) ^ 2 := by positivity
        nlinarith only [h1θ_ge, hnn]
      have hu2 : u ^ 2 ≤ t₀ ^ 2 := by
        have := pow_le_pow_left₀ (abs_nonneg u) hu_abs 2
        rwa [sq_abs] at this
      have h1 : 4 * π ^ 2 * u ^ 2 * (θ * ∑ n ∈ S, (c n : ℝ) / (n : ℝ) ^ 2) ≤
          4 * π ^ 2 * t₀ ^ 2 * (2 * σ2) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hu2 (by positivity)) hθs (by positivity) (by positivity)
      linarith only [h1]
    have hsum_cube : ∑ n : S, (c n.1 : ℝ) * (θ * |2 * π * (u / n.1)| ^ 3) ≤
        (2 * π * t₀ / D) * (8 * π ^ 2 * t₀ ^ 2 * σ2) := by
      calc ∑ n : S, (c n.1 : ℝ) * (θ * |2 * π * (u / n.1)| ^ 3)
          = ∑ n : S, |2 * π * (u / n.1)| * ((c n.1 : ℝ) * θ * (2 * π * (u / n.1)) ^ 2) := by
            refine Finset.sum_congr rfl fun n _ => by rw [pow_succ', sq_abs]; ring
        _ ≤ ∑ n : S, (2 * π * t₀ / D) * ((c n.1 : ℝ) * θ * (2 * π * (u / n.1)) ^ 2) :=
            Finset.sum_le_sum fun n _ =>
              mul_le_mul_of_nonneg_right (hmax n) (by positivity)
        _ = (2 * π * t₀ / D) * ∑ n : S, (c n.1 : ℝ) * θ * (2 * π * (u / n.1)) ^ 2 := by
            rw [← Finset.mul_sum]
        _ ≤ (2 * π * t₀ / D) * (8 * π ^ 2 * t₀ ^ 2 * σ2) :=
            mul_le_mul_of_nonneg_left hsum_sq (by positivity)
    refine hsum_cube.trans ?_
    have ht0σ : t₀ ^ 2 * σ2 = 400 * Real.log N := by
      rw [ht0_eq, hσ_eq]; simp only [div_pow, mul_pow, Real.sq_sqrt hlogN_pos.le,
        Real.sq_sqrt (lt_of_lt_of_le (by positivity) hσ2_lo).le]
      field_simp [(lt_of_lt_of_le (by positivity : (0 : ℝ) < 1 / (4 * D)) hσ2_lo).ne']
      ring
    rw [show 8 * π ^ 2 * t₀ ^ 2 * σ2 = 8 * π ^ 2 * (t₀ ^ 2 * σ2) by ring, ht0σ]
    have hsqrtD : 100 * Real.log N ^ 2 ≤ Real.sqrt D := by
      rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 100 * Real.log N ^ 2)]
      exact Real.sqrt_le_sqrt (by
        rw [show (100 * Real.log N ^ 2) ^ 2 = 10000 * Real.log N ^ 4 by ring]; exact hD)
    have h1 : t₀ / D ≤ 40 * Real.sqrt (Real.log N) / Real.sqrt D := by
      rw [div_le_div_iff₀ hDpos (Real.sqrt_pos.mpr hDpos)]
      calc t₀ * Real.sqrt D ≤ (40 * Real.sqrt ((D : ℝ) * Real.log N)) * Real.sqrt D :=
            mul_le_mul_of_nonneg_right ht0_le (Real.sqrt_nonneg D)
        _ = 40 * Real.sqrt (Real.log N) * (Real.sqrt D * Real.sqrt D) := by
            rw [Real.sqrt_mul hDpos.le]; ring
        _ = 40 * Real.sqrt (Real.log N) * D := by rw [Real.mul_self_sqrt hDpos.le]
    have hsqrt_le : Real.sqrt (Real.log N) * Real.log N ≤ Real.log N ^ 2 / 10 ^ 6 := by
      have : (10 ^ 6 : ℝ) ≤ Real.sqrt (Real.log N) := by
        rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 10 ^ 6)]
        exact Real.sqrt_le_sqrt (by nlinarith)
      nlinarith [Real.sq_sqrt hlogN_pos.le]
    have hpi3 : (2 * π) * (8 * π ^ 2) * 400 ≤ 3 * 10 ^ 5 := by nlinarith only [Real.pi_lt_d2, Real.pi_pos]
    calc (2 * π * t₀ / D) * (8 * π ^ 2 * (400 * Real.log N))
        = (2 * π * (8 * π ^ 2) * 400) * ((t₀ / D) * Real.log N) := by ring
      _ ≤ (3 * 10 ^ 5) * ((40 * Real.sqrt (Real.log N) / Real.sqrt D) * Real.log N) :=
          mul_le_mul hpi3 (mul_le_mul_of_nonneg_right h1 hlogN_pos.le) (by positivity) (by norm_num)
      _ = 12 * 10 ^ 6 * ((Real.sqrt (Real.log N) * Real.log N) / Real.sqrt D) := by ring
      _ ≤ 12 * 10 ^ 6 * ((Real.log N ^ 2 / 10 ^ 6) / (100 * Real.log N ^ 2)) :=
          mul_le_mul_of_nonneg_left (div_le_div₀ (by positivity) hsqrt_le (by positivity) hsqrtD) (by norm_num)
      _ = 12 / 100 := by field_simp [hlogN_pos.ne']
      _ ≤ π / 3 := by linarith only [Real.pi_gt_three]
  rw [hΦ_polar, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.exp_ofReal_mul_I_re, zero_mul, sub_zero]
  refine mul_nonneg (Finset.prod_nonneg fun _ _ => by positivity) ?_
  have hcos : 0 ≤ Real.cos Ψ := by
    rw [← Real.cos_abs]
    exact Real.cos_nonneg_of_mem_Icc ⟨by linarith only [Real.pi_pos, abs_nonneg Ψ], by linarith only [Real.pi_pos, hΨ_le]⟩
  exact hcos

private lemma bernoulli_char_inner_ge
    (N D : ℕ) (S : Finset ℕ) (c : ℕ → ℕ) (M y₀ θ η σ2 σ t₀ s : ℝ)
    (hD : 10000 * Real.log N ^ 4 ≤ (D : ℝ))
    (hDN : D ≤ N)
    (hDpos : (0 : ℝ) < D)
    (hNpos : (0 : ℝ) < (N : ℝ) + 1)
    (hlogN : 10 ^ 12 ≤ Real.log N)
    (hlogN_pos : 0 < Real.log N)
    (hS : ∀ n ∈ S, D ≤ n ∧ n ≤ 2 * D ∧ 1 ≤ c n)
    (hmass : 100 ≤ M)
    (hM_eq : M = ∑ n ∈ S, (c n : ℝ) / n)
    (hθ_pos : 0 < θ) (hθ_le : θ ≤ 1 / 100) (h1θ_ge : 3 / 4 ≤ 1 - θ)
    (hθ_eq : θ = y₀ / M)
    (hη_eq : η = ((N : ℝ) + 1)⁻¹ / 2)
    (hη_pos : 0 < η)
    (hσ2_eq : σ2 = θ * (1 - θ) * ∑ n ∈ S, (c n : ℝ) / (n : ℝ) ^ 2)
    (hσ2_lo : 1 / (4 * (D : ℝ)) ≤ σ2)
    (hσ_eq : σ = Real.sqrt σ2)
    (hσ_pos : 0 < σ)
    (hσ_lo : 1 / (2 * Real.sqrt D) ≤ σ)
    (ht0_eq : t₀ = 20 * Real.sqrt (Real.log N) / σ)
    (ht0_pos : 0 < t₀)
    (ht0_le : t₀ ≤ 40 * Real.sqrt ((D : ℝ) * Real.log N))
    (hs_eq : s = 1 / (16 * σ))
    (hs_le_t0 : s ≤ t₀) :
    let Φ : ℝ → ℂ := fun u =>
      (∏ n ∈ S, ((1 - θ : ℂ) + (θ : ℂ) * Complex.exp (↑(2 * π * u / n) * Complex.I)) ^ c n) *
        Complex.exp (↑(-2 * π * u * y₀) * Complex.I)
    ∀ u ∈ Set.Icc (-s) s, (1 / 8 : ℝ) ≤ (Φ u).re * Real.sinc (π * η * u) ^ 2 := by
  intro Φ u hu
  have hu_abs : |u| ≤ s := abs_le.mpr hu
  have hnorm_ge : (1 / 2 : ℝ) ≤
      ∏ n ∈ S, ‖(1 - θ : ℂ) + (θ : ℂ) * Complex.exp (↑(2 * π * u / n) * Complex.I)‖ ^ c n := by
    calc (1 / 2 : ℝ) ≤ Real.exp (-4 * π ^ 2 * u ^ 2 * σ2) := by
          have hu2 : u ^ 2 * σ2 ≤ 1 / 256 := by
            have : |u| * σ ≤ 1 / 16 := by
              calc |u| * σ ≤ s * σ := by gcongr
                _ = 1 / 16 := by rw [hs_eq]; field_simp [hσ_pos.ne']
            have : (|u| * σ) ^ 2 ≤ (1 / 16 : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) this 2
            rw [mul_pow, sq_abs] at this
            have hσ2_eq : σ ^ 2 = σ2 := by rw [hσ_eq]; exact Real.sq_sqrt (lt_of_lt_of_le (by positivity) hσ2_lo).le
            rw [hσ2_eq] at this
            linarith only [this]
          have hπ2 : π ^ 2 ≤ 10 := by nlinarith only [Real.pi_lt_d2, Real.pi_pos]
          have := Real.add_one_le_exp (-4 * π ^ 2 * u ^ 2 * σ2)
          nlinarith only [this, hu2, hπ2, sq_nonneg u, hσ2_lo, hDpos]
      _ = ∏ n ∈ S, (Real.exp (-4 * π ^ 2 * θ * (1 - θ) * (u / n) ^ 2)) ^ c n := by
          rw [← Finset.prod_congr rfl fun n _ => Real.exp_nat_mul _ _, ← Real.exp_sum]
          congr 1
          rw [hσ2_eq]; simp only [Finset.mul_sum]
          refine Finset.sum_congr rfl fun n _ => by ring
      _ ≤ ∏ n ∈ S, ‖(1 - θ : ℂ) + (θ : ℂ) * Complex.exp (↑(2 * π * u / n) * Complex.I)‖ ^ c n := by
          refine Finset.prod_le_prod (fun _ _ => by positivity) fun n hn => ?_
          refine pow_le_pow_left₀ (by positivity) ?_ _
          rw [show 2 * π * u / n = 2 * π * (u / n) by ring]
          refine norm_bernoulli_char_ge_exp hθ_pos.le (by linarith only [hθ_le]) ?_
          have hnD : (D : ℝ) ≤ n := by exact_mod_cast (hS n hn).1
          have hn_pos : (0 : ℝ) < n := lt_of_lt_of_le hDpos hnD
          have h1 : (u / n) ^ 2 ≤ s ^ 2 / D ^ 2 := by
            rw [div_pow, div_le_div_iff₀ (pow_pos hn_pos 2) (pow_pos hDpos 2)]
            have hu2 : u ^ 2 ≤ s ^ 2 := by
              have h := pow_le_pow_left₀ (abs_nonneg u) hu_abs 2; rwa [sq_abs] at h
            have hn2 : (D : ℝ) ^ 2 ≤ (n : ℝ) ^ 2 := pow_le_pow_left₀ hDpos.le hnD 2
            exact mul_le_mul hu2 hn2 (by positivity) (by positivity)
          have hs2 : s ^ 2 / D ^ 2 ≤ 1 / (64 * D) := by
            rw [hs_eq]
            have hσ2_pos : 0 < σ2 := lt_of_lt_of_le (by positivity) hσ2_lo
            have hd1 : (0 : ℝ) < (16 ^ 2 * σ ^ 2) * D ^ 2 :=
              mul_pos (mul_pos (by norm_num) (pow_pos hσ_pos 2)) (pow_pos hDpos 2)
            have hd2 : (0 : ℝ) < 64 * D := mul_pos (by norm_num) hDpos
            rw [div_pow, one_pow, mul_pow, div_div, div_le_div_iff₀ hd1 hd2]
            have hσ2_eq : σ ^ 2 = σ2 := by rw [hσ_eq]; exact Real.sq_sqrt hσ2_pos.le
            rw [hσ2_eq]
            have hmul := mul_le_mul_of_nonneg_left hσ2_lo (mul_nonneg (by norm_num : (0 : ℝ) ≤ 256) (pow_nonneg hDpos.le 2))
            field_simp [hDpos.ne'] at hmul
            nlinarith only [hmul, hDpos]
          have hπ2 : π ^ 2 ≤ 10 := by nlinarith only [Real.pi_lt_d2, Real.pi_pos]
          have h1θ_le : 1 - θ ≤ 1 := by linarith only [hθ_pos]
          have hD1 : (1 : ℝ) ≤ D := by
            have h4 := one_le_pow₀ (by linarith only [hlogN] : (1 : ℝ) ≤ Real.log N) (n := 4)
            linarith only [hD, h4]
          have h64 : 1 / (64 * (D : ℝ)) ≤ 1 / 64 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith only [hD1])
          have hu_le : (u / (n : ℝ)) ^ 2 ≤ 1 / 64 := (h1.trans hs2).trans h64
          have ha : θ * (1 - θ) ≤ 1 / 100 := by nlinarith only [hθ_pos, hθ_le, h1θ_le]
          have hb : 16 * π ^ 2 * (u / (n : ℝ)) ^ 2 ≤ 16 * 10 * (1 / 64) := by
            have h1' : π ^ 2 * (u / (n : ℝ)) ^ 2 ≤ 10 * (1 / 64) :=
              mul_le_mul hπ2 hu_le (sq_nonneg _) (by norm_num)
            linarith only [h1']
          have hprod : 16 * π ^ 2 * (u / (n : ℝ)) ^ 2 * (θ * (1 - θ)) ≤ (16 * 10 * (1 / 64)) * (1 / 100) :=
            mul_le_mul hb ha (mul_nonneg hθ_pos.le (by linarith only [h1θ_ge])) (by norm_num)
          linarith only [hprod]
  have hphase_ge : (1 / 2 : ℝ) *
      (∏ n ∈ S, ‖(1 - θ : ℂ) + (θ : ℂ) * Complex.exp (↑(2 * π * u / n) * Complex.I)‖ ^ c n) ≤
      (Φ u).re := by
    have hphase_ex : ∀ n ∈ S, ∃ φ : ℝ,
        (1 - θ : ℂ) + (θ : ℂ) * Complex.exp (↑(2 * π * (u / n)) * Complex.I) =
          (‖(1 - θ : ℂ) + (θ : ℂ) * Complex.exp (↑(2 * π * (u / n)) * Complex.I)‖ : ℂ) *
            Complex.exp (↑(2 * π * θ * (u / n) + φ) * Complex.I) ∧
        |φ| ≤ θ * |2 * π * (u / n)| ^ 3 := by
      intro n hn
      refine bernoulli_char_phase hθ_pos.le (by linarith) ?_
      have hnD : (D : ℝ) ≤ n := by exact_mod_cast (hS n hn).1
      calc |2 * π * (u / n)| ≤ 2 * π * t₀ / D := by
            have hn_pos : (0 : ℝ) < n := lt_of_lt_of_le hDpos (by exact_mod_cast (hS n hn).1)
            rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * π), abs_div, abs_of_pos hn_pos]
            calc 2 * π * (|u| / n) ≤ 2 * π * (t₀ / D) :=
              mul_le_mul_of_nonneg_left (div_le_div₀ ht0_pos.le (hu_abs.trans hs_le_t0) hDpos (by exact_mod_cast (hS n hn).1)) (by positivity)
              _ = 2 * π * t₀ / D := by ring
        _ ≤ 1 / 2 := by
            have hsqrtD : 100 * Real.log N ^ 2 ≤ Real.sqrt D := by
              rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 100 * Real.log N ^ 2)]
              exact Real.sqrt_le_sqrt (by nlinarith)
            have h1 : t₀ / D ≤ 40 * Real.sqrt (Real.log N) / Real.sqrt D := by
              rw [div_le_div_iff₀ hDpos (Real.sqrt_pos.mpr hDpos)]
              calc t₀ * Real.sqrt D ≤ (40 * Real.sqrt ((D : ℝ) * Real.log N)) * Real.sqrt D := by gcongr
                _ = 40 * Real.sqrt (Real.log N) * (Real.sqrt D * Real.sqrt D) := by
                    rw [Real.sqrt_mul hDpos.le]; ring
                _ = 40 * Real.sqrt (Real.log N) * D := by rw [Real.mul_self_sqrt hDpos.le]
            have h2 : Real.sqrt (Real.log N) ≤ Real.log N := by
              have := Real.sqrt_le_sqrt (show Real.log N ≤ Real.log N ^ 2 by nlinarith only [hlogN])
              rwa [Real.sqrt_sq hlogN_pos.le] at this
            calc 2 * π * t₀ / D = 2 * π * (t₀ / D) := by ring
              _ ≤ 2 * π * (40 * Real.sqrt (Real.log N) / Real.sqrt D) :=
                  mul_le_mul_of_nonneg_left h1 (by positivity)
              _ ≤ 8 * (40 * Real.log N / (100 * Real.log N ^ 2)) :=
                  mul_le_mul (by linarith only [Real.pi_lt_d2] : 2 * π ≤ 8)
                    (div_le_div₀ (by positivity) (by linarith only [h2]) (by positivity) hsqrtD) (by positivity) (by norm_num)
              _ = 3.2 / Real.log N := by field_simp [hlogN_pos.ne']; ring
              _ ≤ 1 / 2 := by rw [div_le_iff₀ hlogN_pos]; linarith only [hlogN]
    choose φ hφ_eq hφ_bd using fun n : S => hphase_ex n.1 n.2
    set Rprod : ℝ := ∏ n ∈ S, ‖(1 - θ : ℂ) + (θ : ℂ) * Complex.exp (↑(2 * π * u / n) * Complex.I)‖ ^ c n
    set Ψ : ℝ := ∑ n : S, (c n.1 : ℝ) * φ n
    have hΦ_polar : Φ u = (Rprod : ℂ) * Complex.exp (↑Ψ * Complex.I) := by
      simp only [Φ, Rprod, Ψ]
      have h1 : ∏ n ∈ S, ((1 - θ : ℂ) + (θ : ℂ) * Complex.exp (↑(2 * π * u / n) * Complex.I)) ^ c n =
          ∏ n : S, ((‖(1 - θ : ℂ) + (θ : ℂ) * Complex.exp (↑(2 * π * u / n.1) * Complex.I)‖ ^ c n.1 : ℝ) : ℂ) *
            Complex.exp (↑((c n.1 : ℝ) * (2 * π * θ * (u / n.1) + φ n)) * Complex.I) := by
        rw [← Finset.prod_coe_sort S]
        refine Finset.prod_congr rfl fun n _ => ?_
        have heq := hφ_eq n
        rw [show 2 * π * (u / n.1) = 2 * π * u / n.1 by ring] at heq
        rw [heq, mul_pow, ← Complex.exp_nat_mul]
        congr 1
        · simp only [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
            Real.norm_of_nonneg (norm_nonneg _), Complex.ofReal_pow]
        · congr 1; push_cast; ring
      rw [h1, Finset.prod_mul_distrib, ← Complex.exp_sum, mul_assoc, ← Complex.exp_add]
      congr 1
      · rw [← Complex.ofReal_prod]
        exact congrArg Complex.ofReal (Finset.prod_coe_sort S (fun n => ‖(1 - θ : ℂ) + (θ : ℂ) * Complex.exp (↑(2 * π * u / n) * Complex.I)‖ ^ c n))
      · congr 1
        have hMsum : ∑ n : S, (c n.1 : ℝ) * (2 * π * θ * (u / n.1)) = 2 * π * u * y₀ := by
          have hθM : θ * M = y₀ := by rw [hθ_eq]; exact div_mul_cancel₀ y₀ (by linarith only [hmass])
          calc ∑ n : S, (c n.1 : ℝ) * (2 * π * θ * (u / n.1))
              = 2 * π * u * (θ * ∑ n : S, (c n.1 : ℝ) / n.1) := by
                rw [Finset.mul_sum, Finset.mul_sum]
                refine Finset.sum_congr rfl fun n _ => by ring
            _ = 2 * π * u * (θ * M) := by rw [Finset.sum_coe_sort S (fun n => (c n : ℝ) / n), ← hM_eq]
            _ = 2 * π * u * y₀ := by rw [hθM]
        have hreal : ∑ n : S, (c n.1 : ℝ) * (2 * π * θ * (u / n.1) + φ n) +
            (-2 * π * u * y₀) = ∑ n : S, (c n.1 : ℝ) * φ n := by
          simp_rw [mul_add, Finset.sum_add_distrib]; linarith [hMsum]
        rw [← Finset.sum_mul, ← Complex.ofReal_sum, ← add_mul, ← Complex.ofReal_add, hreal]
    have hΨ_le : |Ψ| ≤ 1 := by
      have hstep : |Ψ| ≤ ∑ n : S, (c n.1 : ℝ) * (θ * |2 * π * (u / n.1)| ^ 3) := by
        calc |Ψ| ≤ ∑ n : S, |(c n.1 : ℝ) * φ n| := Finset.abs_sum_le_sum_abs _ _
          _ = ∑ n : S, (c n.1 : ℝ) * |φ n| := by
              refine Finset.sum_congr rfl fun n _ => by rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
          _ ≤ ∑ n : S, (c n.1 : ℝ) * (θ * |2 * π * (u / n.1)| ^ 3) := by
              refine Finset.sum_le_sum fun n _ => by gcongr; exact hφ_bd n
      have hsum_sq : ∑ n : S, (c n.1 : ℝ) * θ * (2 * π * (u / n.1)) ^ 2 ≤
          8 * π ^ 2 * t₀ ^ 2 * σ2 := by
        have : ∑ n : S, (c n.1 : ℝ) * θ * (2 * π * (u / n.1)) ^ 2 =
            4 * π ^ 2 * u ^ 2 * (θ * ∑ n ∈ S, (c n : ℝ) / (n : ℝ) ^ 2) := by
          rw [← Finset.sum_coe_sort S, Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun n _ => by ring
        rw [this]
        have hθs : θ * ∑ n ∈ S, (c n : ℝ) / (n : ℝ) ^ 2 ≤ 2 * σ2 := by
          rw [hσ2_eq]; nlinarith only [h1θ_ge, show 0 ≤ θ * ∑ n ∈ S, (c n : ℝ) / (n : ℝ) ^ 2 by positivity]
        have hu2 : u ^ 2 ≤ t₀ ^ 2 := by
          have h := pow_le_pow_left₀ (abs_nonneg u) (hu_abs.trans hs_le_t0) 2; rwa [sq_abs] at h
        have h1' := mul_le_mul (mul_le_mul_of_nonneg_left hu2 (by positivity : 0 ≤ 4 * π ^ 2)) hθs (by positivity) (by positivity)
        linarith only [h1']
      have hmax : ∀ n : S, |2 * π * (u / n.1)| ≤ 2 * π * t₀ / D := by
        intro n
        have hnD : (D : ℝ) ≤ n.1 := by exact_mod_cast (hS n.1 n.2).1
        have hn_pos : (0 : ℝ) < n.1 := lt_of_lt_of_le hDpos hnD
        rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * π), abs_div, abs_of_pos hn_pos]
        calc 2 * π * (|u| / n.1) ≤ 2 * π * (t₀ / D) :=
          mul_le_mul_of_nonneg_left (div_le_div₀ ht0_pos.le (hu_abs.trans hs_le_t0) hDpos hnD) (by positivity)
          _ = 2 * π * t₀ / D := by ring
      have ht0σ : t₀ ^ 2 * σ2 = 400 * Real.log N := by
        rw [ht0_eq, hσ_eq]; simp only [div_pow, mul_pow, Real.sq_sqrt hlogN_pos.le,
          Real.sq_sqrt (lt_of_lt_of_le (by positivity) hσ2_lo).le]
        field_simp [(lt_of_lt_of_le (by positivity : (0 : ℝ) < 1 / (4 * D)) hσ2_lo).ne']
        ring
      have hsqrtD : 100 * Real.log N ^ 2 ≤ Real.sqrt D := by
        rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 100 * Real.log N ^ 2)]
        exact Real.sqrt_le_sqrt (by rw [show (100 * Real.log N ^ 2) ^ 2 = 10000 * Real.log N ^ 4 by ring]; exact hD)
      have h1 : t₀ / D ≤ 40 * Real.sqrt (Real.log N) / Real.sqrt D := by
        rw [div_le_div_iff₀ hDpos (Real.sqrt_pos.mpr hDpos)]
        calc t₀ * Real.sqrt D ≤ (40 * Real.sqrt ((D : ℝ) * Real.log N)) * Real.sqrt D :=
              mul_le_mul_of_nonneg_right ht0_le (Real.sqrt_nonneg D)
          _ = 40 * Real.sqrt (Real.log N) * (Real.sqrt D * Real.sqrt D) := by
              rw [Real.sqrt_mul hDpos.le]; ring
          _ = 40 * Real.sqrt (Real.log N) * D := by rw [Real.mul_self_sqrt hDpos.le]
      have hsqrt_le : Real.sqrt (Real.log N) * Real.log N ≤ Real.log N ^ 2 / 10 ^ 6 := by
        have h106 : (10 ^ 6 : ℝ) ≤ Real.sqrt (Real.log N) := by
          rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 10 ^ 6)]
          exact Real.sqrt_le_sqrt (by linarith only [hlogN])
        nlinarith only [Real.sq_sqrt hlogN_pos.le, h106, hlogN_pos, Real.sqrt_nonneg (Real.log N)]
      calc |Ψ| ≤ ∑ n : S, |2 * π * (u / n.1)| * ((c n.1 : ℝ) * θ * (2 * π * (u / n.1)) ^ 2) := by
            refine hstep.trans_eq (Finset.sum_congr rfl fun n _ => by rw [pow_succ', sq_abs]; ring)
        _ ≤ (2 * π * t₀ / D) * ∑ n : S, (c n.1 : ℝ) * θ * (2 * π * (u / n.1)) ^ 2 := by
            rw [Finset.mul_sum]
            exact Finset.sum_le_sum fun n _ => mul_le_mul_of_nonneg_right (hmax n) (by positivity)
        _ ≤ (2 * π * t₀ / D) * (8 * π ^ 2 * (400 * Real.log N)) := by
            rw [← ht0σ]
            exact mul_le_mul_of_nonneg_left (by linarith only [hsum_sq]) (by positivity)
        _ = (2 * π * (8 * π ^ 2) * 400) * ((t₀ / D) * Real.log N) := by ring
        _ ≤ (3 * 10 ^ 5) * ((40 * Real.sqrt (Real.log N) / Real.sqrt D) * Real.log N) := by
            have hpi3 : 2 * π * (8 * π ^ 2) * 400 ≤ 3 * 10 ^ 5 := by nlinarith only [Real.pi_lt_d2, Real.pi_pos]
            exact mul_le_mul hpi3 (mul_le_mul_of_nonneg_right h1 hlogN_pos.le) (by positivity) (by norm_num)
        _ = 12 * 10 ^ 6 * ((Real.sqrt (Real.log N) * Real.log N) / Real.sqrt D) := by ring
        _ ≤ 12 * 10 ^ 6 * ((Real.log N ^ 2 / 10 ^ 6) / (100 * Real.log N ^ 2)) :=
            mul_le_mul_of_nonneg_left (div_le_div₀ (by positivity) hsqrt_le (by positivity) hsqrtD) (by norm_num)
        _ = 12 / 100 := by field_simp [hlogN_pos.ne']
        _ ≤ 1 := by norm_num
    rw [hΦ_polar, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.exp_ofReal_mul_I_re, zero_mul, sub_zero]
    have hcos_ge : (1 / 2 : ℝ) ≤ Real.cos Ψ := by
      have := Real.one_sub_sq_div_two_le_cos (x := Ψ)
      have hΨ2 : Ψ ^ 2 ≤ 1 := by
        have := pow_le_pow_left₀ (abs_nonneg Ψ) hΨ_le 2; rwa [sq_abs, one_pow] at this
      linarith only [this, hΨ2]
    rw [mul_comm (1 / 2 : ℝ)]
    exact mul_le_mul_of_nonneg_left hcos_ge (Finset.prod_nonneg fun _ _ => by positivity)
  have hsinc_ge : (1 / 2 : ℝ) ≤ Real.sinc (π * η * u) ^ 2 := by
    have harg : |π * η * u| ≤ 1 / 2 := by
      rw [abs_mul, abs_of_pos (by positivity : 0 < π * η)]
      calc π * η * |u| ≤ π * η * s := mul_le_mul_of_nonneg_left hu_abs (by positivity)
        _ = π / (32 * ((N : ℝ) + 1) * σ) := by rw [hη_eq, hs_eq]; field_simp [hNpos.ne', hσ_pos.ne']; norm_num
        _ ≤ π * (2 * Real.sqrt D) / (32 * ((N : ℝ) + 1)) := by
            rw [div_le_div_iff₀ (by positivity) (by positivity)]
            have := mul_le_mul_of_nonneg_left hσ_lo (show 0 ≤ 32 * ((N : ℝ) + 1) by positivity)
            calc π * (32 * ((N : ℝ) + 1))
                = π * (2 * Real.sqrt D) * (32 * ((N : ℝ) + 1) * (1 / (2 * Real.sqrt D))) := by
                  field_simp [(Real.sqrt_pos.mpr hDpos).ne']
              _ ≤ π * (2 * Real.sqrt D) * (32 * ((N : ℝ) + 1) * σ) := by gcongr
        _ ≤ 1 / 2 := by
            have hsqD : Real.sqrt D ≤ (N : ℝ) + 1 := by
              have : (D : ℝ) ≤ ((N : ℝ) + 1) ^ 2 := by
                have : (D : ℝ) ≤ N := by exact_mod_cast hDN
                nlinarith
              rw [← Real.sqrt_sq hNpos.le]
              exact Real.sqrt_le_sqrt this
            rw [div_le_iff₀ (by positivity)]
            nlinarith only [Real.pi_lt_d2, hsqD, Real.sqrt_nonneg D]
    have hs1 : (1 - (π * η * u) ^ 2 / 6) ≤ Real.sinc (π * η * u) := by
      by_cases h0 : π * η * u = 0
      · simp [h0]
      · rw [Real.sinc_of_ne_zero h0]
        have h1 := Real.sin_ge_sub_cube (abs_nonneg (π * η * u))
        have hev : Real.sin |π * η * u| / |π * η * u| = Real.sin (π * η * u) / (π * η * u) := by
          by_cases hp : 0 ≤ π * η * u
          · rw [abs_of_nonneg hp]
          · push Not at hp; rw [abs_of_neg hp, Real.sin_neg, neg_div_neg_eq]
        rw [← hev, le_div_iff₀ (abs_pos.mpr h0)]
        rw [← sq_abs (π * η * u)]
        linarith only [h1]
    have hsq : (π * η * u) ^ 2 ≤ 1 / 4 := by
      have := pow_le_pow_left₀ (abs_nonneg (π * η * u)) harg 2
      rw [sq_abs] at this
      linarith only [this]
    have hge : (23 / 24 : ℝ) ≤ Real.sinc (π * η * u) := by linarith only [hs1, hsq]
    nlinarith only [hge]
  have hre_ge : (1 / 4 : ℝ) ≤ (Φ u).re := by linarith only [hphase_ge, hnorm_ge]
  nlinarith only [hre_ge, hsinc_ge]

private lemma bernoulli_good_combine
    (N D : ℕ) (hN : 1000 ≤ N) (hDN : D ≤ N) (hDpos : (0 : ℝ) < D)
    (η σ t₀ Tmax : ℝ) (hη_pos : 0 < η) (hσ_pos : 0 < σ) (hσ_le_one : σ ≤ 1)
    (ht0_lt_half : t₀ < (D : ℝ) / 2)
    (hTmax_eq : Tmax = 1000 * ((N : ℝ) + 1) ^ 2)
    (hNpos : (0 : ℝ) < (N : ℝ) + 1) (hη_eq : η = ((N : ℝ) + 1)⁻¹ / 2)
    (Φ : ℝ → ℂ) (hΦ_cont : Continuous Φ) (hΦ_norm_le : ∀ u, ‖Φ u‖ ≤ 1)
    (hmain_pos : η / (64 * σ) ≤ η * ∫ u in Set.Icc (-t₀) t₀, (Φ u).re * Real.sinc (π * η * u) ^ 2)
    (hmid_bd : ∀ u : ℝ, t₀ < |u| → |u| ≤ (D : ℝ) / 2 → ‖Φ u‖ ≤ (N : ℝ) ^ (-400 : ℝ))
    (hrange3_bd : ∀ u : ℝ, (D : ℝ) / 2 < |u| → |u| ≤ Tmax → ‖Φ u‖ ≤ (N : ℝ) ^ (-20 : ℝ)) :
    0 < ∫ u : ℝ, (Φ u).re * Real.sinc (π * η * u) ^ 2 := by
  set f : ℝ → ℝ := fun u => η * ((Φ u).re * Real.sinc (π * η * u) ^ 2)
  have hf_int : Integrable f := by
    refine ((integrable_sinc_eta_sq η hη_pos).const_mul η).mono' (by
      exact (continuous_const.mul ((Complex.continuous_re.comp hΦ_cont).mul
        ((Real.continuous_sinc.comp (continuous_const.mul continuous_id)).pow 2))).aestronglyMeasurable) ?_
    refine Filter.Eventually.of_forall fun u => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos hη_pos,
      abs_of_nonneg (sq_nonneg (Real.sinc (π * η * u)))]
    have hre : |(Φ u).re| ≤ 1 := (Complex.abs_re_le_norm (Φ u)).trans (hΦ_norm_le u)
    exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (sq_nonneg _) hre) hη_pos.le
  have hTmax_gt : (D : ℝ) / 2 < Tmax := by
    rw [hTmax_eq]
    have hDN' : (D : ℝ) ≤ N := by exact_mod_cast hDN
    nlinarith only [hDN', hDpos]
  set A1 := Set.Icc (-t₀) t₀
  set A2 := {u : ℝ | t₀ < |u| ∧ |u| ≤ (D : ℝ) / 2}
  set A3 := {u : ℝ | (D : ℝ) / 2 < |u| ∧ |u| ≤ Tmax}
  set A4 := {u : ℝ | Tmax < |u|}
  have hm1 : MeasurableSet A1 := measurableSet_Icc
  have hm2 : MeasurableSet A2 := (measurableSet_lt measurable_const continuous_abs.measurable).inter
    (measurableSet_le continuous_abs.measurable measurable_const)
  have hm3 : MeasurableSet A3 := (measurableSet_lt measurable_const continuous_abs.measurable).inter
    (measurableSet_le continuous_abs.measurable measurable_const)
  have hm4 : MeasurableSet A4 := measurableSet_lt measurable_const continuous_abs.measurable
  have huniv : (Set.univ : Set ℝ) = A1 ∪ (A2 ∪ (A3 ∪ A4)) := by
    ext u
    simp only [Set.mem_univ, Set.mem_union, Set.mem_Icc, Set.mem_ofPred_eq, A1, A2, A3, A4,
      true_iff, ← abs_le]
    by_cases h1 : |u| ≤ t₀
    · exact Or.inl h1
    · by_cases h2 : |u| ≤ (D : ℝ) / 2
      · exact Or.inr (Or.inl ⟨lt_of_not_ge h1, h2⟩)
      · by_cases h3 : |u| ≤ Tmax
        · exact Or.inr (Or.inr (Or.inl ⟨lt_of_not_ge h2, h3⟩))
        · exact Or.inr (Or.inr (Or.inr (lt_of_not_ge h3)))
  have hsplit_int : ∫ u : ℝ, f u =
      (∫ u in A1, f u) + (∫ u in A2, f u) + (∫ u in A3, f u) + (∫ u in A4, f u) := by
    rw [← setIntegral_univ, huniv]
    rw [setIntegral_union (Set.disjoint_left.mpr fun u h1 h2 => by
      have ha : |u| ≤ t₀ := abs_le.mpr h1
      rcases h2 with h2 | h2 | h2
      · linarith only [ha, h2.1]
      · linarith only [ha, h2.1, ht0_lt_half]
      · change Tmax < |u| at h2; linarith only [ha, h2, ht0_lt_half, hTmax_gt]) (hm2.union (hm3.union hm4))
      hf_int.integrableOn hf_int.integrableOn]
    rw [setIntegral_union (Set.disjoint_left.mpr fun u h2 h3 => by
      rcases h3 with h3 | h3
      · linarith only [h2.2, h3.1]
      · change Tmax < |u| at h3; linarith only [h2.2, h3, hTmax_gt]) (hm3.union hm4)
      hf_int.integrableOn hf_int.integrableOn]
    rw [setIntegral_union (Set.disjoint_left.mpr fun u h3 h4 => by
      change Tmax < |u| at h4; linarith only [h3.2, h4]) hm4
      hf_int.integrableOn hf_int.integrableOn]
    ring
  have hbound2 : |∫ u in A2, f u| ≤ η / (256 * σ) := by
    have hsub : A2 ⊆ Set.Icc (-((D : ℝ) / 2)) ((D : ℝ) / 2) := fun u hu => abs_le.mp hu.2
    have hle : |∫ u in A2, f u| ≤ ∫ _u in Set.Icc (-((D : ℝ) / 2)) ((D : ℝ) / 2), η * (N : ℝ) ^ (-400 : ℝ) := by
      calc |∫ u in A2, f u| ≤ ∫ u in A2, |f u| := abs_integral_le_integral_abs
        _ ≤ ∫ _u in A2, η * (N : ℝ) ^ (-400 : ℝ) := by
            refine setIntegral_mono_on hf_int.abs.integrableOn
              (continuous_const.integrableOn_Icc.mono_set hsub) hm2 fun u hu => ?_
            simp only [f, abs_mul, abs_of_pos hη_pos, abs_of_nonneg (sq_nonneg (Real.sinc (π * η * u)))]
            have hre : |(Φ u).re| ≤ (N : ℝ) ^ (-400 : ℝ) :=
              (Complex.abs_re_le_norm _).trans (hmid_bd u hu.1 hu.2)
            have hs1 : Real.sinc (π * η * u) ^ 2 ≤ 1 := by
              have h := pow_le_pow_left₀ (abs_nonneg _) (Real.abs_sinc_le_one (π * η * u)) 2
              rwa [sq_abs, one_pow] at h
            exact mul_le_mul_of_nonneg_left
              ((mul_le_of_le_one_right (abs_nonneg _) hs1).trans hre) hη_pos.le
        _ ≤ ∫ _u in Set.Icc (-((D : ℝ) / 2)) ((D : ℝ) / 2), η * (N : ℝ) ^ (-400 : ℝ) :=
            setIntegral_mono_set continuous_const.integrableOn_Icc
              (Filter.Eventually.of_forall fun _ => mul_nonneg hη_pos.le (Real.rpow_nonneg (Nat.cast_nonneg N) _)) hsub.eventuallyLE
    rw [setIntegral_const, smul_eq_mul, Real.volume_real_Icc_of_le (by linarith only [hDpos])] at hle
    refine hle.trans ?_
    have hNR : (1000 : ℝ) ≤ N := by exact_mod_cast hN
    have hNposR : (0 : ℝ) < N := by linarith only [hNR]
    have hNpow : (D : ℝ) * (N : ℝ) ^ (-400 : ℝ) ≤ (N : ℝ) ^ (-399 : ℝ) := by
      have hDN' : (D : ℝ) ≤ N := by exact_mod_cast hDN
      calc (D : ℝ) * (N : ℝ) ^ (-400 : ℝ) ≤ (N : ℝ) ^ (1 : ℝ) * (N : ℝ) ^ (-400 : ℝ) := by
            rw [Real.rpow_one]
            exact mul_le_mul_of_nonneg_right hDN' (Real.rpow_nonneg hNposR.le _)
        _ = (N : ℝ) ^ (-399 : ℝ) := by rw [← Real.rpow_add hNposR]; norm_num
    have hN399 : (N : ℝ) ^ (-399 : ℝ) ≤ 1 / 256 := by
      rw [show (-399 : ℝ) = -((399 : ℕ) : ℝ) by norm_num, Real.rpow_neg hNposR.le,
        Real.rpow_natCast, one_div]
      refine inv_anti₀ (by norm_num) ?_
      calc (256 : ℝ) ≤ 1000 := by norm_num
        _ ≤ (N : ℝ) ^ 1 := by simpa using hNR
        _ ≤ (N : ℝ) ^ 399 := pow_le_pow_right₀ (by linarith only [hNR]) (by norm_num)
    calc ((D : ℝ) / 2 - -((D : ℝ) / 2)) * (η * (N : ℝ) ^ (-400 : ℝ))
        = η * ((D : ℝ) * (N : ℝ) ^ (-400 : ℝ)) := by ring
      _ ≤ η * (1 / 256) := mul_le_mul_of_nonneg_left (hNpow.trans hN399) hη_pos.le
      _ ≤ η / (256 * σ) := by
          rw [show η * (1 / 256) = η / 256 by ring]
          exact div_le_div_of_nonneg_left hη_pos.le (mul_pos (by norm_num) hσ_pos) (by linarith only [hσ_le_one])
  have hbound3 : |∫ u in A3, f u| ≤ η / (256 * σ) := by
    have hsub : A3 ⊆ Set.Icc (-Tmax) Tmax := fun u hu => abs_le.mp hu.2
    have hle : |∫ u in A3, f u| ≤ ∫ _u in Set.Icc (-Tmax) Tmax, η * (N : ℝ) ^ (-20 : ℝ) := by
      calc |∫ u in A3, f u| ≤ ∫ u in A3, |f u| := abs_integral_le_integral_abs
        _ ≤ ∫ _u in A3, η * (N : ℝ) ^ (-20 : ℝ) := by
            refine setIntegral_mono_on hf_int.abs.integrableOn
              (continuous_const.integrableOn_Icc.mono_set hsub) hm3 fun u hu => ?_
            simp only [f, abs_mul, abs_of_pos hη_pos, abs_of_nonneg (sq_nonneg (Real.sinc (π * η * u)))]
            have hre : |(Φ u).re| ≤ (N : ℝ) ^ (-20 : ℝ) :=
              (Complex.abs_re_le_norm _).trans (hrange3_bd u hu.1 hu.2)
            have hs1 : Real.sinc (π * η * u) ^ 2 ≤ 1 := by
              have h := pow_le_pow_left₀ (abs_nonneg _) (Real.abs_sinc_le_one (π * η * u)) 2
              rwa [sq_abs, one_pow] at h
            exact mul_le_mul_of_nonneg_left
              ((mul_le_of_le_one_right (abs_nonneg _) hs1).trans hre) hη_pos.le
        _ ≤ ∫ _u in Set.Icc (-Tmax) Tmax, η * (N : ℝ) ^ (-20 : ℝ) :=
            setIntegral_mono_set continuous_const.integrableOn_Icc
              (Filter.Eventually.of_forall fun _ => mul_nonneg hη_pos.le (Real.rpow_nonneg (Nat.cast_nonneg N) _)) hsub.eventuallyLE
    rw [setIntegral_const, smul_eq_mul, Real.volume_real_Icc_of_le (by linarith only [hTmax_gt, hDpos])] at hle
    refine hle.trans ?_
    have hNR : (1000 : ℝ) ≤ N := by exact_mod_cast hN
    have hNposR : (0 : ℝ) < N := by linarith only [hNR]
    have hTle : 2 * Tmax * (N : ℝ) ^ (-20 : ℝ) ≤ 1 / 256 := by
      rw [show (-20 : ℝ) = -((20 : ℕ) : ℝ) by norm_num, Real.rpow_neg hNposR.le,
        Real.rpow_natCast, mul_inv_le_iff₀ (pow_pos hNposR 20)]
      rw [hTmax_eq]
      have hN1 : (N : ℝ) + 1 ≤ 2 * N := by linarith only [hNR]
      have hsq1 : ((N : ℝ) + 1) ^ 2 ≤ 4 * (N : ℝ) ^ 2 := by nlinarith only [hN1, hNposR]
      have hpow : (N : ℝ) ^ 5 ≤ (N : ℝ) ^ 20 := pow_le_pow_right₀ (by linarith only [hNR]) (by norm_num)
      have hN3 : (10 ^ 9 : ℝ) ≤ (N : ℝ) ^ 3 := by
        have := pow_le_pow_left₀ (by norm_num) hNR 3
        norm_num at this ⊢; exact this
      have hN5 : 2048000 * (N : ℝ) ^ 2 ≤ (N : ℝ) ^ 5 := by
        rw [show (N : ℝ) ^ 5 = (N : ℝ) ^ 3 * (N : ℝ) ^ 2 by ring]
        exact mul_le_mul_of_nonneg_right (by linarith only [hN3]) (sq_nonneg _)
      nlinarith only [hsq1, hpow, hN5]
    calc (Tmax - -Tmax) * (η * (N : ℝ) ^ (-20 : ℝ))
        = η * (2 * Tmax * (N : ℝ) ^ (-20 : ℝ)) := by ring
      _ ≤ η * (1 / 256) := mul_le_mul_of_nonneg_left hTle hη_pos.le
      _ ≤ η / (256 * σ) := by
          rw [show η * (1 / 256) = η / 256 by ring]
          exact div_le_div_of_nonneg_left hη_pos.le (mul_pos (by norm_num) hσ_pos) (by linarith only [hσ_le_one])
  have hbound4 : |∫ u in A4, f u| ≤ η / (256 * σ) := by
    have htail := sinc_sq_tail_le η Tmax hη_pos (lt_trans (div_pos hDpos (by norm_num)) hTmax_gt)
    have hle : |∫ u in A4, f u| ≤ ∫ u in A4, η * Real.sinc (π * η * u) ^ 2 := by
      calc |∫ u in A4, f u| ≤ ∫ u in A4, |f u| := abs_integral_le_integral_abs
        _ ≤ ∫ u in A4, η * Real.sinc (π * η * u) ^ 2 := by
            refine setIntegral_mono_on hf_int.abs.integrableOn
              ((integrable_sinc_eta_sq η hη_pos).const_mul η).integrableOn hm4 fun u _ => ?_
            simp only [f, abs_mul, abs_of_pos hη_pos, abs_of_nonneg (sq_nonneg (Real.sinc (π * η * u)))]
            have hre : |(Φ u).re| ≤ 1 := (Complex.abs_re_le_norm _).trans (hΦ_norm_le u)
            exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (sq_nonneg _) hre) hη_pos.le
    refine (hle.trans htail).trans ?_
    have hpi : 9 ≤ π ^ 2 := by nlinarith only [Real.pi_gt_three]
    calc 2 / (π ^ 2 * η * Tmax)
        = 4 / (π ^ 2 * 1000 * ((N : ℝ) + 1)) := by
          rw [hη_eq, hTmax_eq]; field_simp [hNpos.ne', Real.pi_ne_zero]; ring
      _ ≤ 4 / (9000 * ((N : ℝ) + 1)) :=
          div_le_div_of_nonneg_left (by norm_num) (mul_pos (by norm_num) hNpos)
            (mul_le_mul_of_nonneg_right (by linarith only [hpi]) hNpos.le)
      _ ≤ η / 256 := by
          rw [hη_eq]
          have : ((N : ℝ) + 1)⁻¹ / 2 / 256 = (1 / 512) / ((N : ℝ) + 1) := by field_simp [hNpos.ne']; norm_num
          rw [this, show 4 / (9000 * ((N : ℝ) + 1)) = (4 / 9000) / ((N : ℝ) + 1) by field_simp [hNpos.ne']]
          exact div_le_div_of_nonneg_right (by norm_num) hNpos.le
      _ ≤ η / (256 * σ) :=
          div_le_div_of_nonneg_left hη_pos.le (mul_pos (by norm_num) hσ_pos) (by linarith only [hσ_le_one])
  have h1 : ∫ u : ℝ, (Φ u).re * Real.sinc (π * η * u) ^ 2 = (∫ u : ℝ, f u) / η := by
    simp only [f, integral_const_mul]; field_simp [hη_pos.ne']
  rw [h1, hsplit_int]
  have hA1 : η / (64 * σ) ≤ ∫ u in A1, f u := by
    simpa only [f, integral_const_mul] using hmain_pos
  have h2 := neg_le_of_abs_le hbound2
  have h3 := neg_le_of_abs_le hbound3
  have h4 := neg_le_of_abs_le hbound4
  have hqpos : 0 < η / (256 * σ) := div_pos hη_pos (mul_pos (by norm_num) hσ_pos)
  have h4q : η / (64 * σ) = 4 * (η / (256 * σ)) := by ring
  exact div_pos (by linarith only [hA1, h2, h3, h4, hqpos, h4q]) hη_pos

private lemma bernoulli_good_exists_pos
    {ι : Type} [DecidableEq ι] [Fintype ι] (w ms : (ι → Bool) → ℝ) (y₀ η θ : ℝ)
    (hθ_pos : 0 < θ) (h1θ_ge : 3 / 4 ≤ 1 - θ)
    (hw_eq : ∀ ω, w ω = ∏ i, if ω i = true then θ else 1 - θ)
    (hpos_exp : 0 < ∑ ω : ι → Bool, w ω * tri ((ms ω - y₀) / η)) :
    ∃ ω : ι → Bool, 0 < tri ((ms ω - y₀) / η) := by
  by_contra h
  push Not at h
  have hle0 : ∑ ω : ι → Bool, w ω * tri ((ms ω - y₀) / η) ≤ 0 := by
    refine Finset.sum_nonpos fun ω _ => ?_
    have hw : 0 ≤ w ω := by
      rw [hw_eq]
      refine Finset.prod_nonneg fun i _ => ?_
      cases ω i
      · simp only [Bool.false_eq_true, ↓reduceIte]; linarith only [h1θ_ge]
      · simp only [↓reduceIte]; exact hθ_pos.le
    exact mul_nonpos_of_nonneg_of_nonpos hw (h ω)
  linarith only [hpos_exp, hle0]

private lemma bernoulli_good_r3
    (N D : ℕ) (hN : 1000 ≤ N) (hDpos : (0 : ℝ) < D)
    (S : Finset ℕ) (c : ℕ → ℕ)
    (hS : ∀ n ∈ S, D ≤ n ∧ n ≤ 2 * D ∧ 1 ≤ c n)
    (M y₀ θ Tmax : ℝ) (hM_eq : M = ∑ n ∈ S, (c n : ℝ) / n)
    (hmass : 100 ≤ M) (hy0_ge : 3 / 4 ≤ y₀)
    (hθ_pos : 0 < θ) (hθ_le : θ ≤ 1 / 100) (h1θ_ge : 3 / 4 ≤ 1 - θ)
    (hθ_eq : θ = y₀ / M) (hlogN_pos : 0 < Real.log N)
    (hTmax_eq : Tmax = 1000 * ((N : ℝ) + 1) ^ 2)
    (hbad : ∀ u : ℝ, (D : ℝ) / 2 ≤ u → u ≤ 1000 * ((N : ℝ) + 1) ^ 2 →
      ∑ n ∈ S.filter (fun n : ℕ => distInt (u / (n : ℝ)) < Real.sqrt (10 * Real.log N / D)), (c n : ℝ) / (n : ℝ) ≤
        (∑ n ∈ S, (c n : ℝ) / (n : ℝ)) / 2)
    (Φ : ℝ → ℂ)
    (hΦ_eq_def : Φ = fun u =>
      (∏ n ∈ S, ((1 - θ : ℂ) + (θ : ℂ) * Complex.exp (↑(2 * π * u / n) * Complex.I)) ^ c n) *
        Complex.exp (↑(-2 * π * u * y₀) * Complex.I))
    (u : ℝ) (hu1 : (D : ℝ) / 2 < |u|) (hu2 : |u| ≤ Tmax) :
    ‖Φ u‖ ≤ (N : ℝ) ^ (-20 : ℝ) := by
  rw [hΦ_eq_def]
  simp only [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, norm_prod, norm_pow]
  set B := S.filter (fun n : ℕ => distInt (|u| / (n : ℝ)) < Real.sqrt (10 * Real.log N / D))
  have hB := hbad |u| hu1.le (by rwa [← hTmax_eq])
  have hG_mass : M / 2 ≤ ∑ n ∈ S \ B, (c n : ℝ) / n := by
    have hsp := Finset.sum_sdiff (s₁ := B) (s₂ := S) (f := fun n => (c n : ℝ) / n)
      (Finset.filter_subset _ _)
    rw [← hM_eq] at hB hsp; linarith only [hsp, hB]
  have hsum_dist : 5 * M * Real.log N ≤ ∑ n ∈ S, (c n : ℝ) * distInt (u / n) ^ 2 := by
    have hdeq : ∀ n : ℕ, distInt (u / n) = distInt (|u| / n) := by
      intro n
      by_cases h : 0 ≤ u
      · rw [abs_of_nonneg h]
      · push Not at h; rw [abs_of_neg h, neg_div, distInt_neg]
    have h10_nn : 0 ≤ 10 * Real.log N := mul_nonneg (by norm_num) hlogN_pos.le
    have h10D_nn : 0 ≤ 10 * Real.log N / (D : ℝ) := div_nonneg h10_nn hDpos.le
    calc 5 * M * Real.log N
        = (10 * Real.log N) * (M / 2) := by ring
      _ ≤ (10 * Real.log N) * ∑ n ∈ S \ B, (c n : ℝ) / n :=
          mul_le_mul_of_nonneg_left hG_mass h10_nn
      _ = ∑ n ∈ S \ B, (c n : ℝ) * ((10 * Real.log N / D) * (D / n)) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun n _ => by field_simp [hDpos.ne']
      _ ≤ ∑ n ∈ S \ B, (c n : ℝ) * distInt (u / n) ^ 2 := by
          refine Finset.sum_le_sum fun n hn => ?_
          have hnS := (Finset.mem_sdiff.mp hn).1
          have hnnotB := (Finset.mem_sdiff.mp hn).2
          have hnD : (D : ℝ) ≤ n := by exact_mod_cast (hS n hnS).1
          have hdn : Real.sqrt (10 * Real.log N / D) ≤ distInt (|u| / n) := by
            by_contra hlt
            exact hnnotB (Finset.mem_filter.mpr ⟨hnS, lt_of_not_ge hlt⟩)
          have hsq : 10 * Real.log N / D ≤ distInt (u / n) ^ 2 := by
            rw [hdeq n, ← Real.sq_sqrt h10D_nn]
            exact pow_le_pow_left₀ (Real.sqrt_nonneg _) hdn 2
          have hDn : (D : ℝ) / n ≤ 1 := by
            rw [div_le_one (lt_of_lt_of_le hDpos hnD)]; exact hnD
          refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
          calc (10 * Real.log N / D) * (D / n)
              ≤ (10 * Real.log N / D) * 1 := mul_le_mul_of_nonneg_left hDn h10D_nn
            _ = 10 * Real.log N / D := mul_one _
            _ ≤ distInt (u / n) ^ 2 := hsq
      _ ≤ ∑ n ∈ S, (c n : ℝ) * distInt (u / n) ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset fun _ _ _ =>
            mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)
  calc ∏ n ∈ S, ‖(1 - θ : ℂ) + (θ : ℂ) * Complex.exp (↑(2 * π * u / n) * Complex.I)‖ ^ c n
      ≤ ∏ n ∈ S, (Real.exp (-8 * θ * (1 - θ) * distInt (u / n) ^ 2)) ^ c n := by
        refine Finset.prod_le_prod (fun _ _ => pow_nonneg (norm_nonneg _) _) fun n _ => ?_
        refine pow_le_pow_left₀ (norm_nonneg _) ?_ _
        rw [show 2 * π * u / n = 2 * π * (u / n) by ring]
        exact norm_bernoulli_char_le_exp hθ_pos.le (by linarith only [hθ_le]) (u / n)
    _ = Real.exp (-8 * θ * (1 - θ) * ∑ n ∈ S, (c n : ℝ) * distInt (u / n) ^ 2) := by
        rw [← Finset.prod_congr rfl fun n _ => Real.exp_nat_mul _ _, ← Real.exp_sum]
        congr 1; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun n _ => by ring
    _ ≤ Real.exp (-20 * Real.log N) := by
        refine Real.exp_le_exp.mpr ?_
        have hθM : θ * M = y₀ := by rw [hθ_eq]; exact div_mul_cancel₀ y₀ (by linarith only [hmass])
        have hcoef_nn : 0 ≤ 8 * θ * (1 - θ) := by nlinarith only [hθ_pos, h1θ_ge]
        have h1 : 40 * y₀ * (1 - θ) * Real.log N ≤
            8 * θ * (1 - θ) * ∑ n ∈ S, (c n : ℝ) * distInt (u / n) ^ 2 := by
          calc 40 * y₀ * (1 - θ) * Real.log N
              = 8 * θ * (1 - θ) * (5 * M * Real.log N) := by rw [← hθM]; ring
            _ ≤ 8 * θ * (1 - θ) * ∑ n ∈ S, (c n : ℝ) * distInt (u / n) ^ 2 :=
                mul_le_mul_of_nonneg_left hsum_dist hcoef_nn
        have hy_prod : (9 / 16 : ℝ) ≤ y₀ * (1 - θ) := by nlinarith only [hy0_ge, h1θ_ge]
        nlinarith only [h1, hy_prod, hlogN_pos]
    _ = (N : ℝ) ^ (-20 : ℝ) := by
        rw [Real.rpow_def_of_pos (by exact_mod_cast (show 0 < N by omega))]
        congr 1; ring

private lemma bernoulli_good_mid
    (N D : ℕ) (hN : 1000 ≤ N) (hDpos : (0 : ℝ) < D)
    (S : Finset ℕ) (c : ℕ → ℕ)
    (hS : ∀ n ∈ S, D ≤ n ∧ n ≤ 2 * D ∧ 1 ≤ c n)
    (y₀ θ σ2 σ t₀ : ℝ)
    (hθ_pos : 0 < θ) (hθ_le : θ ≤ 1 / 100)
    (hσ2_eq : σ2 = θ * (1 - θ) * ∑ n ∈ S, (c n : ℝ) / (n : ℝ) ^ 2)
    (hσ2_lo : 1 / (4 * (D : ℝ)) ≤ σ2)
    (hσ_eq : σ = Real.sqrt σ2)
    (ht0_eq : t₀ = 20 * Real.sqrt (Real.log N) / σ)
    (ht0_pos : 0 < t₀) (hlogN_pos : 0 < Real.log N)
    (Φ : ℝ → ℂ)
    (hΦ_eq_def : Φ = fun u =>
      (∏ n ∈ S, ((1 - θ : ℂ) + (θ : ℂ) * Complex.exp (↑(2 * π * u / n) * Complex.I)) ^ c n) *
        Complex.exp (↑(-2 * π * u * y₀) * Complex.I))
    (u : ℝ) (hu1 : t₀ < |u|) (hu2 : |u| ≤ (D : ℝ) / 2) :
    ‖Φ u‖ ≤ (N : ℝ) ^ (-400 : ℝ) := by
  rw [hΦ_eq_def]
  simp only [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, norm_prod, norm_pow]
  calc ∏ n ∈ S, ‖(1 - θ : ℂ) + (θ : ℂ) * Complex.exp (↑(2 * π * u / n) * Complex.I)‖ ^ c n
      ≤ ∏ n ∈ S, (Real.exp (-8 * θ * (1 - θ) * distInt (u / n) ^ 2)) ^ c n := by
        refine Finset.prod_le_prod (fun _ _ => by positivity) fun n _ => ?_
        refine pow_le_pow_left₀ (norm_nonneg _) ?_ _
        rw [show 2 * π * u / n = 2 * π * (u / n) by ring]
        exact norm_bernoulli_char_le_exp hθ_pos.le (by linarith only [hθ_le]) (u / n)
    _ = Real.exp (-8 * u ^ 2 * σ2) := by
        rw [← Finset.prod_congr rfl fun n _ => Real.exp_nat_mul _ _, ← Real.exp_sum]
        congr 1
        rw [hσ2_eq]; simp only [Finset.mul_sum]
        refine Finset.sum_congr rfl fun n hn => ?_
        have hnD : (D : ℝ) ≤ n := by exact_mod_cast (hS n hn).1
        have hn_pos : (0 : ℝ) < n := lt_of_lt_of_le hDpos hnD
        have hhalf : |u / n| ≤ 1 / 2 := by
          rw [abs_div, abs_of_pos hn_pos, div_le_iff₀ hn_pos]
          linarith only [hu2, hnD]
        rw [distInt_eq_abs_of_le_half hhalf, sq_abs, div_pow]
        ring
    _ ≤ Real.exp (-400 * Real.log N) := by
        refine Real.exp_le_exp.mpr ?_
        have h1 : 400 * Real.log N ≤ u ^ 2 * σ2 := by
          have hsq : t₀ ^ 2 < u ^ 2 := by
            have h := pow_lt_pow_left₀ hu1 ht0_pos.le (by norm_num : 2 ≠ 0); rwa [sq_abs] at h
          have hσ2_pos : 0 < σ2 := lt_of_lt_of_le (by positivity) hσ2_lo
          have ht0σ : t₀ ^ 2 * σ2 = 400 * Real.log N := by
            rw [ht0_eq, hσ_eq]; simp only [div_pow, mul_pow, Real.sq_sqrt hlogN_pos.le, Real.sq_sqrt hσ2_pos.le]
            field_simp [hσ2_pos.ne']
            ring
          nlinarith only [hsq, ht0σ, hσ2_pos]
        linarith only [h1, hlogN_pos]
    _ = (N : ℝ) ^ (-400 : ℝ) := by
        rw [Real.rpow_def_of_pos (by exact_mod_cast (show 0 < N by omega))]
        congr 1; ring

private lemma bernoulli_good_hΦ_eq
    (S : Finset ℕ) (c : ℕ → ℕ) (y₀ θ : ℝ)
    (w ms : ((Σ n : S, Fin (c n.1)) → Bool) → ℝ)
    (hw_eq_def : ∀ ω, w ω = ∏ i : Σ n : S, Fin (c n.1), if ω i then θ else 1 - θ)
    (hms_eq_def : ∀ ω, ms ω = ∑ i : Σ n : S, Fin (c n.1), if ω i then ((i.1.1 : ℕ) : ℝ)⁻¹ else 0)
    (Φ : ℝ → ℂ)
    (hΦ_eq_def : Φ = fun u =>
      (∏ n ∈ S, ((1 - θ : ℂ) + (θ : ℂ) * Complex.exp (↑(2 * π * u / n) * Complex.I)) ^ c n) *
        Complex.exp (↑(-2 * π * u * y₀) * Complex.I))
    (u : ℝ) :
    ∑ ω : (Σ n : S, Fin (c n.1)) → Bool, (w ω : ℂ) * Complex.exp (↑(2 * π * u * (ms ω - y₀)) * Complex.I) = Φ u := by
  rw [hΦ_eq_def]
  dsimp only
  have h1 := binomial_char_sum S c θ u
  rw [← h1, Finset.sum_mul]
  refine Finset.sum_congr rfl fun ω _ => ?_
  simp only [hw_eq_def, hms_eq_def]
  have hwcast : ((∏ i : Σ n : S, Fin (c n.1), if ω i then θ else 1 - θ : ℝ) : ℂ) =
      ∏ i : Σ n : S, Fin (c n.1), if ω i then (θ : ℂ) else (1 - θ : ℂ) := by
    rw [Complex.ofReal_prod]
    refine Finset.prod_congr rfl fun i _ => by cases ω i <;> simp
  rw [hwcast]
  calc (∏ i : Σ n : S, Fin (c n.1), if ω i then (θ : ℂ) else (1 - θ : ℂ)) *
          Complex.exp (↑(2 * π * u * ((∑ i : Σ n : S, Fin (c n.1), if ω i then ((i.1.1 : ℕ) : ℝ)⁻¹ else 0) - y₀)) * Complex.I)
      = (∏ i : Σ n : S, Fin (c n.1), if ω i then (θ : ℂ) else (1 - θ : ℂ)) *
          (Complex.exp (↑(2 * π * u * ∑ i : Σ n : S, Fin (c n.1), if ω i then ((i.1.1 : ℕ) : ℝ)⁻¹ else 0) * Complex.I) *
            Complex.exp (↑(-2 * π * u * y₀) * Complex.I)) := by
          congr 1; rw [← Complex.exp_add]; congr 1; push_cast; ring
    _ = (∏ i : Σ n : S, Fin (c n.1), if ω i then (θ : ℂ) else (1 - θ : ℂ)) *
          Complex.exp (↑(2 * π * u * ∑ i : Σ n : S, Fin (c n.1), if ω i then ((i.1.1 : ℕ) : ℝ)⁻¹ else 0) * Complex.I) *
            Complex.exp (↑(-2 * π * u * y₀) * Complex.I) := (mul_assoc _ _ _).symm

private lemma bernoulli_good_hExp_eq
    {ι : Type} [DecidableEq ι] [Fintype ι] (w ms : (ι → Bool) → ℝ) (y₀ η : ℝ) (hη_pos : 0 < η)
    (Φ : ℝ → ℂ)
    (hΦ_eq : ∀ u : ℝ, ∑ ω : ι → Bool, (w ω : ℂ) * Complex.exp (↑(2 * π * u * (ms ω - y₀)) * Complex.I) = Φ u) :
    ∑ ω : ι → Bool, w ω * tri ((ms ω - y₀) / η) =
      η * ∫ u : ℝ, (Φ u).re * Real.sinc (π * η * u) ^ 2 := by
  have h1 : ∑ ω : ι → Bool, w ω * tri ((ms ω - y₀) / η) =
      ∑ ω : ι → Bool, w ω * (η * ∫ u : ℝ, Real.cos (2 * π * u * (ms ω - y₀)) *
        Real.sinc (π * η * u) ^ 2) := by
    refine Finset.sum_congr rfl fun ω _ => ?_
    rw [tri_eq_fourier_integral η hη_pos]
  rw [h1]
  simp_rw [← mul_assoc, mul_comm (w _) η, mul_assoc, ← Finset.mul_sum]
  congr 1
  have hint_ω : ∀ ω : ι → Bool, Integrable (fun u : ℝ =>
      w ω * (Real.cos (2 * π * u * (ms ω - y₀)) * Real.sinc (π * η * u) ^ 2)) := by
    intro ω
    refine ((integrable_sinc_eta_sq η hη_pos).mono'
      (((Real.continuous_cos.comp ((continuous_const.mul continuous_id).mul continuous_const)).mul
        ((Real.continuous_sinc.comp (continuous_const.mul continuous_id)).pow 2)).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun u => ?_)).const_mul (w ω)
    change |Real.cos (2 * π * u * (ms ω - y₀)) * Real.sinc (π * η * u) ^ 2| ≤ Real.sinc (π * η * u) ^ 2
    rw [abs_mul, abs_of_nonneg (sq_nonneg (Real.sinc (π * η * u)))]
    nlinarith only [Real.abs_cos_le_one (2 * π * u * (ms ω - y₀)), sq_nonneg (Real.sinc (π * η * u))]
  have hassoc : ∀ ω a, w ω * (Real.cos (2 * (π * (a * (ms ω - y₀)))) * Real.sinc (π * (η * a)) ^ 2) =
      w ω * (Real.cos (2 * π * a * (ms ω - y₀)) * Real.sinc (π * η * a) ^ 2) := by
    intro ω a
    rw [show 2 * (π * (a * (ms ω - y₀))) = 2 * π * a * (ms ω - y₀) by ring,
      show π * (η * a) = π * η * a by ring]
  refine (Finset.sum_congr rfl fun ω _ => ?_).trans
    ((integral_finsetSum Finset.univ (fun ω _ => hint_ω ω)).symm.trans ?_)
  · rw [← integral_const_mul]
    exact integral_congr_ae (Filter.Eventually.of_forall fun a => hassoc ω a)
  refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
  have hre := congrArg Complex.re (hΦ_eq u)
  simp only [Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.exp_ofReal_mul_I_re, sub_zero, zero_mul] at hre
  dsimp only
  rw [← hre, Finset.sum_mul]
  refine Finset.sum_congr rfl fun ω _ => by
    rw [show π * (η * u) = π * η * u by ring]; ring

private lemma bernoulli_good_main_pos
    (N D : ℕ) (hD : 10000 * Real.log N ^ 4 ≤ (D : ℝ)) (hDN : D ≤ N)
    (hDpos : (0 : ℝ) < D) (hNpos : (0 : ℝ) < (N : ℝ) + 1)
    (hlogN : 10 ^ 12 ≤ Real.log N) (hlogN_pos : 0 < Real.log N)
    (S : Finset ℕ) (c : ℕ → ℕ)
    (hS : ∀ n ∈ S, D ≤ n ∧ n ≤ 2 * D ∧ 1 ≤ c n)
    (M y₀ θ η σ2 σ t₀ : ℝ) (hM_eq : M = ∑ n ∈ S, (c n : ℝ) / n)
    (hmass : 100 ≤ M) (hθ_pos : 0 < θ) (hθ_le : θ ≤ 1 / 100) (h1θ_ge : 3 / 4 ≤ 1 - θ)
    (hθ_eq : θ = y₀ / M) (hη_eq : η = ((N : ℝ) + 1)⁻¹ / 2) (hη_pos : 0 < η)
    (hσ2_eq : σ2 = θ * (1 - θ) * ∑ n ∈ S, (c n : ℝ) / (n : ℝ) ^ 2)
    (hσ2_lo : 1 / (4 * (D : ℝ)) ≤ σ2) (hσ_eq : σ = Real.sqrt σ2)
    (hσ_pos : 0 < σ) (hσ_lo : 1 / (2 * Real.sqrt D) ≤ σ)
    (ht0_eq : t₀ = 20 * Real.sqrt (Real.log N) / σ) (ht0_pos : 0 < t₀)
    (ht0_le : t₀ ≤ 40 * Real.sqrt ((D : ℝ) * Real.log N))
    (Φ : ℝ → ℂ)
    (hΦ_eq_def : Φ = fun u =>
      (∏ n ∈ S, ((1 - θ : ℂ) + (θ : ℂ) * Complex.exp (↑(2 * π * u / n) * Complex.I)) ^ c n) *
        Complex.exp (↑(-2 * π * u * y₀) * Complex.I))
    (hΦ_cont : Continuous Φ) :
    η / (64 * σ) ≤ η * ∫ u in Set.Icc (-t₀) t₀, (Φ u).re * Real.sinc (π * η * u) ^ 2 := by
  have hre_nonneg : ∀ u ∈ Set.Icc (-t₀) t₀, 0 ≤ (Φ u).re := by
    rw [hΦ_eq_def]
    exact bernoulli_char_re_nonneg N D S c M y₀ θ σ2 σ t₀ hD hDpos hlogN hlogN_pos hS hmass hM_eq hθ_pos hθ_le h1θ_ge hθ_eq hσ2_eq hσ2_lo hσ_eq ht0_eq ht0_pos ht0_le
  -- Lower bound on [-1/(16σ), 1/(16σ)]
  set s := 1 / (16 * σ)
  have hs_le_t0 : s ≤ t₀ := by
    simp only [s]; rw [ht0_eq]
    rw [div_le_div_iff₀ (by positivity) hσ_pos]
    have : 1 ≤ Real.sqrt (Real.log N) := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by linarith only [hlogN])
    nlinarith only [this, hσ_pos]
  have hinner : ∀ u ∈ Set.Icc (-s) s, (1 / 8 : ℝ) ≤ (Φ u).re * Real.sinc (π * η * u) ^ 2 := by
    rw [hΦ_eq_def]
    exact bernoulli_char_inner_ge N D S c M y₀ θ η σ2 σ t₀ s hD hDN hDpos hNpos hlogN hlogN_pos hS hmass hM_eq hθ_pos hθ_le h1θ_ge hθ_eq hη_eq hη_pos hσ2_eq hσ2_lo hσ_eq hσ_pos hσ_lo ht0_eq ht0_pos ht0_le rfl hs_le_t0
  have hint_big : IntegrableOn (fun u : ℝ => (Φ u).re * Real.sinc (π * η * u) ^ 2) (Set.Icc (-t₀) t₀) := by
    refine Continuous.integrableOn_Icc ?_
    exact (Complex.continuous_re.comp hΦ_cont).mul
      ((Real.continuous_sinc.comp (continuous_const.mul continuous_id)).pow 2)
  have hsub : Set.Icc (-s) s ⊆ Set.Icc (-t₀) t₀ := Set.Icc_subset_Icc (by linarith) hs_le_t0
  have hint_sub : ∫ u in Set.Icc (-s) s, (1 / 8 : ℝ) ≤
      ∫ u in Set.Icc (-s) s, (Φ u).re * Real.sinc (π * η * u) ^ 2 := by
    refine setIntegral_mono_on (continuous_const.integrableOn_Icc) (hint_big.mono_set hsub)
      measurableSet_Icc hinner
  have hmon : ∫ u in Set.Icc (-s) s, (Φ u).re * Real.sinc (π * η * u) ^ 2 ≤
      ∫ u in Set.Icc (-t₀) t₀, (Φ u).re * Real.sinc (π * η * u) ^ 2 := by
    refine setIntegral_mono_set hint_big ?_ hsub.eventuallyLE
    exact (ae_restrict_iff' measurableSet_Icc).mpr
      (Filter.Eventually.of_forall fun u hu => mul_nonneg (hre_nonneg u hu) (sq_nonneg _))
  have hconst : ∫ _u in Set.Icc (-s) s, (1 / 8 : ℝ) = 1 / (64 * σ) := by
    rw [setIntegral_const, smul_eq_mul, Real.volume_real_Icc_of_le (by linarith only [show 0 < s by positivity] : -s ≤ s)]
    simp only [s]
    field_simp [hσ_pos.ne']
    ring
  have := (hconst.symm.trans_le (hint_sub.trans hmon))
  calc η / (64 * σ) = η * (1 / (64 * σ)) := by ring
    _ ≤ η * ∫ u in Set.Icc (-t₀) t₀, (Φ u).re * Real.sinc (π * η * u) ^ 2 := by gcongr

private lemma bernoulli_good_stats
    (N D : ℕ) (hD : 10000 * Real.log N ^ 4 ≤ (D : ℝ))
    (hDpos : (0 : ℝ) < D) (hlogN : 10 ^ 12 ≤ Real.log N) (hlogN_pos : 0 < Real.log N)
    (S : Finset ℕ) (c : ℕ → ℕ)
    (hS : ∀ n ∈ S, D ≤ n ∧ n ≤ 2 * D ∧ 1 ≤ c n)
    (M y₀ θ σ2 σ t₀ : ℝ) (hM_eq : M = ∑ n ∈ S, (c n : ℝ) / n)
    (hmass : 100 ≤ M) (hy0_ge : 3 / 4 ≤ y₀) (hy0_le : y₀ ≤ 1)
    (hθ_pos : 0 < θ) (hθ_le : θ ≤ 1 / 100) (h1θ_ge : 3 / 4 ≤ 1 - θ)
    (hθ_eq : θ = y₀ / M)
    (hσ2_eq : σ2 = θ * (1 - θ) * ∑ n ∈ S, (c n : ℝ) / (n : ℝ) ^ 2)
    (hσ_eq : σ = Real.sqrt σ2)
    (ht0_eq : t₀ = 20 * Real.sqrt (Real.log N) / σ) :
    1 / (4 * (D : ℝ)) ≤ σ2 ∧ 0 < σ ∧ 1 / (2 * Real.sqrt D) ≤ σ ∧ σ ≤ 1 ∧
      0 < t₀ ∧ t₀ ≤ 40 * Real.sqrt ((D : ℝ) * Real.log N) ∧ t₀ < (D : ℝ) / 2 := by
  have hσ2_lo : 1 / (4 * (D : ℝ)) ≤ σ2 := by
    have hsum : M / (2 * D) ≤ ∑ n ∈ S, (c n : ℝ) / (n : ℝ) ^ 2 := by
      rw [hM_eq]; simp only [Finset.sum_div]
      refine Finset.sum_le_sum fun n hn => ?_
      have hnD := hS n hn
      have hn_ge : (D : ℝ) ≤ n := by exact_mod_cast hnD.1
      have hn_pos : (0 : ℝ) < n := lt_of_lt_of_le hDpos hn_ge
      have hn_le : (n : ℝ) ≤ 2 * D := by exact_mod_cast hnD.2.1
      rw [div_div]
      exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity) (by nlinarith)
    have hθM : θ * M = y₀ := by rw [hθ_eq]; exact div_mul_cancel₀ y₀ (by linarith only [hmass])
    calc 1 / (4 * (D : ℝ)) ≤ y₀ * (1 - θ) / (2 * D) := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          have hy1 : (1 / 2 : ℝ) ≤ y₀ * (1 - θ) := by nlinarith
          nlinarith
      _ = θ * (1 - θ) * (M / (2 * D)) := by rw [← hθM]; ring
      _ ≤ σ2 := by rw [hσ2_eq]; gcongr
  have hσ2_hi : σ2 ≤ 1 / (D : ℝ) := by
    have hsum : ∑ n ∈ S, (c n : ℝ) / (n : ℝ) ^ 2 ≤ M / D := by
      rw [hM_eq]; simp only [Finset.sum_div]
      refine Finset.sum_le_sum fun n hn => ?_
      have hnD := hS n hn
      have hn_ge : (D : ℝ) ≤ n := by exact_mod_cast hnD.1
      have hn_pos : (0 : ℝ) < n := lt_of_lt_of_le hDpos hn_ge
      rw [div_div]
      exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity) (by nlinarith)
    have hθM : θ * M = y₀ := by rw [hθ_eq]; exact div_mul_cancel₀ y₀ (by linarith only [hmass])
    calc σ2 ≤ θ * (1 - θ) * (M / D) := by rw [hσ2_eq]; gcongr
      _ = y₀ * (1 - θ) / D := by rw [← hθM]; ring
      _ ≤ 1 / D := by
          gcongr; nlinarith
  have hσ_pos : 0 < σ := by rw [hσ_eq]; exact Real.sqrt_pos.mpr (lt_of_lt_of_le (by positivity) hσ2_lo)
  have hσ_lo : 1 / (2 * Real.sqrt D) ≤ σ := by
    rw [hσ_eq, ← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 1 / (2 * Real.sqrt D))]
    refine Real.sqrt_le_sqrt ?_
    rw [div_pow, one_pow, mul_pow, Real.sq_sqrt hDpos.le]
    linarith
  have hσ_le_one : σ ≤ 1 := by
    rw [hσ_eq, Real.sqrt_le_one]
    have hD1 : (1 : ℝ) ≤ D := by
      have h1 : (1 : ℝ) ≤ Real.log N := by linarith
      have h4 : (1 : ℝ) ≤ Real.log N ^ 4 := one_le_pow₀ h1
      linarith
    exact hσ2_hi.trans (div_le_one_of_le₀ hD1 hDpos.le)
  have ht0_pos : 0 < t₀ := by rw [ht0_eq]; positivity
  have ht0_le : t₀ ≤ 40 * Real.sqrt ((D : ℝ) * Real.log N) := by
    rw [ht0_eq]
    rw [div_le_iff₀ hσ_pos]
    calc 20 * Real.sqrt (Real.log N)
        = 40 * Real.sqrt ((D : ℝ) * Real.log N) * (1 / (2 * Real.sqrt D)) := by
          rw [Real.sqrt_mul hDpos.le]
          field_simp [(Real.sqrt_pos.mpr hDpos).ne']
          ring
      _ ≤ 40 * Real.sqrt ((D : ℝ) * Real.log N) * σ := by gcongr
  have ht0_lt_half : t₀ < (D : ℝ) / 2 := by
    have hsq : (40 * Real.sqrt ((D : ℝ) * Real.log N)) ^ 2 < ((D : ℝ) / 2) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]
      have hl3 : 10000 * Real.log N ^ 3 ≤ (D : ℝ) / Real.log N := by
        rw [le_div_iff₀ hlogN_pos]
        have : Real.log N ^ 3 * Real.log N = Real.log N ^ 4 := by ring
        linarith
      have h6400 : 6400 * Real.log N < (D : ℝ) := by
        have h1 : (1 : ℝ) ≤ Real.log N := by linarith
        have h3 : (1 : ℝ) ≤ Real.log N ^ 3 := one_le_pow₀ h1
        have h4 : Real.log N ≤ Real.log N ^ 4 := by nlinarith
        linarith
      have hsqD : 1600 * (D : ℝ) * Real.log N < (D : ℝ) ^ 2 / 4 := by
        nlinarith
      linarith
    have := lt_of_le_of_lt ht0_le (by nlinarith [Real.sqrt_nonneg ((D : ℝ) * Real.log N)] :
      40 * Real.sqrt ((D : ℝ) * Real.log N) < (D : ℝ) / 2)
    exact this
  exact ⟨hσ2_lo, hσ_pos, hσ_lo, hσ_le_one, ht0_pos, ht0_le, ht0_lt_half⟩

private lemma exists_sub_of_bernoulli_good
    (N D : ℕ) (hN : 1000 ≤ N) (hD : 10000 * Real.log N ^ 4 ≤ (D : ℝ)) (hDN : D ≤ N)
    (S : Finset ℕ) (c : ℕ → ℕ)
    (hS : ∀ n ∈ S, D ≤ n ∧ n ≤ 2 * D ∧ 1 ≤ c n)
    (hmass : 100 ≤ ∑ n ∈ S, (c n : ℝ) / n)
    (hbad : ∀ u : ℝ, (D : ℝ) / 2 ≤ u → u ≤ 1000 * ((N : ℝ) + 1) ^ 2 →
      ∑ n ∈ S.filter (fun n : ℕ => distInt (u / (n : ℝ)) < Real.sqrt (10 * Real.log N / D)), (c n : ℝ) / (n : ℝ) ≤
        (∑ n ∈ S, (c n : ℝ) / (n : ℝ)) / 2)
    (hlogN : 10 ^ 12 ≤ Real.log N) :
    ∃ (b : ℕ → ℕ), (∀ n ∈ S, b n ≤ c n) ∧
      1 - ((N : ℝ) + 1)⁻¹ < ∑ n ∈ S, (b n : ℝ) / n ∧
      ∑ n ∈ S, (b n : ℝ) / n ≤ 1 := by
  set M := ∑ n ∈ S, (c n : ℝ) / n
  set η : ℝ := ((N : ℝ) + 1)⁻¹ / 2
  set y₀ : ℝ := 1 - η
  set θ : ℝ := y₀ / M
  set Tmax : ℝ := 1000 * ((N : ℝ) + 1) ^ 2
  set σ2 : ℝ := θ * (1 - θ) * ∑ n ∈ S, (c n : ℝ) / (n : ℝ) ^ 2
  set σ : ℝ := Real.sqrt σ2
  have hlogN_pos : 0 < Real.log N := by linarith
  have hNpos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  have hDpos : (0 : ℝ) < D := by
    have : (0 : ℝ) < 10000 * Real.log N ^ 4 := by positivity
    linarith
  have hη_pos : 0 < η := by positivity
  have hη_le : η ≤ 1 / 2000 := by
    simp only [η]
    have h1 : (1001 : ℝ) ≤ (N : ℝ) + 1 := by exact_mod_cast (by omega : 1001 ≤ N + 1)
    have : ((N : ℝ) + 1)⁻¹ ≤ (1001 : ℝ)⁻¹ := inv_anti₀ (by norm_num) h1
    linarith
  have hy0_ge : 3 / 4 ≤ y₀ := by simp only [y₀]; linarith
  have hy0_le : y₀ ≤ 1 := by simp only [y₀]; linarith
  have hθ_pos : 0 < θ := by positivity
  have hθ_le : θ ≤ 1 / 100 := by
    simp only [θ]
    rw [div_le_iff₀ (by linarith)]
    linarith
  have h1θ_ge : 3 / 4 ≤ 1 - θ := by linarith
  set t₀ : ℝ := 20 * Real.sqrt (Real.log N) / σ
  obtain ⟨hσ2_lo, hσ_pos, hσ_lo, hσ_le_one, ht0_pos, ht0_le, ht0_lt_half⟩ :=
    bernoulli_good_stats N D hD hDpos hlogN hlogN_pos S c hS M y₀ θ σ2 σ t₀
      rfl hmass hy0_ge hy0_le hθ_pos hθ_le h1θ_ge rfl rfl rfl rfl
  set ι := Σ n : S, Fin (c n.1)
  set w : (ι → Bool) → ℝ := fun ω => ∏ i : ι, if ω i then θ else 1 - θ
  set ms : (ι → Bool) → ℝ := fun ω => ∑ i : ι, if ω i then ((i.1.1 : ℕ) : ℝ)⁻¹ else 0
  set Φ : ℝ → ℂ := fun u =>
    (∏ n ∈ S, ((1 - θ : ℂ) + (θ : ℂ) * Complex.exp (↑(2 * π * u / n) * Complex.I)) ^ c n) *
      Complex.exp (↑(-2 * π * u * y₀) * Complex.I)
  have hΦ_eq : ∀ u : ℝ,
      ∑ ω : ι → Bool, (w ω : ℂ) * Complex.exp (↑(2 * π * u * (ms ω - y₀)) * Complex.I) = Φ u :=
    fun u => bernoulli_good_hΦ_eq S c y₀ θ w ms (fun _ => rfl) (fun _ => rfl) Φ rfl u
  have hΦ_norm_le : ∀ u : ℝ, ‖Φ u‖ ≤ 1 := by
    intro u
    simp only [Φ, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, norm_prod, norm_pow]
    refine Finset.prod_le_one (fun _ _ => by positivity) fun n _ => ?_
    refine pow_le_one₀ (norm_nonneg _) ?_
    have h := norm_bernoulli_char_le_exp hθ_pos.le (by linarith only [hθ_le]) (u / n)
    rw [show 2 * π * (u / n) = 2 * π * u / n by ring] at h
    refine h.trans (Real.exp_le_one_iff.mpr ?_)
    have hprod_nn : 0 ≤ θ * (1 - θ) := by nlinarith only [hθ_pos, h1θ_ge]
    nlinarith only [hprod_nn, sq_nonneg (distInt (u / n))]
  have hΦ_cont : Continuous Φ := by
    refine Continuous.mul ?_ ?_
    · refine continuous_finsetProd _ fun n _ => ?_
      refine Continuous.pow ?_ _
      refine continuous_const.add (continuous_const.mul ?_)
      exact Complex.continuous_exp.comp
        ((Complex.continuous_ofReal.comp ((continuous_const.mul continuous_id).div_const _)).mul continuous_const)
    · exact Complex.continuous_exp.comp
        ((Complex.continuous_ofReal.comp ((continuous_const.mul continuous_id).mul continuous_const)).mul continuous_const)
  have hExp_eq :
      ∑ ω : ι → Bool, w ω * tri ((ms ω - y₀) / η) =
        η * ∫ u : ℝ, (Φ u).re * Real.sinc (π * η * u) ^ 2 :=
    bernoulli_good_hExp_eq w ms y₀ η hη_pos Φ hΦ_eq
  -- Main term: [-t₀, t₀]
  have hmain_pos : η / (64 * σ) ≤
      η * ∫ u in Set.Icc (-t₀) t₀, (Φ u).re * Real.sinc (π * η * u) ^ 2 :=
    bernoulli_good_main_pos N D hD hDN hDpos hNpos hlogN hlogN_pos S c hS M y₀ θ η σ2 σ t₀ rfl hmass
      hθ_pos hθ_le h1θ_ge rfl rfl hη_pos rfl hσ2_lo rfl hσ_pos hσ_lo rfl ht0_pos ht0_le Φ rfl hΦ_cont
  -- Bounds on mid range (t₀ < |u| ≤ D/2), bad range (D/2 < |u| ≤ Tmax), and tail (|u| > Tmax)
  have hmid_bd : ∀ u : ℝ, t₀ < |u| → |u| ≤ (D : ℝ) / 2 → ‖Φ u‖ ≤ (N : ℝ) ^ (-400 : ℝ) :=
    fun u hu1 hu2 => bernoulli_good_mid N D hN hDpos S c hS y₀ θ σ2 σ t₀ hθ_pos hθ_le rfl hσ2_lo rfl rfl ht0_pos hlogN_pos Φ rfl u hu1 hu2
  have hrange3_bd : ∀ u : ℝ, (D : ℝ) / 2 < |u| → |u| ≤ Tmax → ‖Φ u‖ ≤ (N : ℝ) ^ (-20 : ℝ) :=
    fun u hu1 hu2 => bernoulli_good_r3 N D hN hDpos S c hS M y₀ θ Tmax rfl hmass hy0_ge
      hθ_pos hθ_le h1θ_ge rfl hlogN_pos rfl hbad Φ rfl u hu1 hu2
  have hpos_exp : 0 < ∑ ω : ι → Bool, w ω * tri ((ms ω - y₀) / η) := by
    rw [hExp_eq]
    exact mul_pos hη_pos (bernoulli_good_combine N D hN hDN hDpos η σ t₀ Tmax hη_pos hσ_pos hσ_le_one
      ht0_lt_half rfl hNpos rfl Φ hΦ_cont hΦ_norm_le hmain_pos hmid_bd hrange3_bd)
  have hex : ∃ ω : ι → Bool, 0 < tri ((ms ω - y₀) / η) :=
    bernoulli_good_exists_pos w ms y₀ η θ hθ_pos h1θ_ge (fun _ => rfl) hpos_exp
  obtain ⟨ω, hω⟩ := hex
  have hlt := (tri_pos_iff _).mp hω
  rw [abs_div, abs_of_pos hη_pos, div_lt_iff₀ hη_pos, one_mul] at hlt
  have hms_lo : 1 - ((N : ℝ) + 1)⁻¹ < ms ω := by
    have h1 := (abs_lt.mp hlt).1
    simp only [y₀, η] at h1
    linarith only [h1]
  have hms_hi : ms ω ≤ 1 := by
    have h2 := (abs_lt.mp hlt).2
    simp only [y₀, η] at h2
    linarith only [h2]
  let b : ℕ → ℕ := fun n => if hn : n ∈ S then ((Finset.univ.filter (fun j : Fin (c n) => ω ⟨⟨n, hn⟩, j⟩)).card) else 0
  have hbeq : ∑ n ∈ S, (b n : ℝ) / n = ms ω := by
    rw [← Finset.sum_coe_sort S]
    have hms_s : ms ω = ∑ n : S, ∑ j : Fin (c n.1),
        if ω ⟨n, j⟩ = true then ((n.1 : ℕ) : ℝ)⁻¹ else 0 := by
      change (∑ i : ι, if ω i = true then ((i.1.1 : ℕ) : ℝ)⁻¹ else 0) = _
      exact Fintype.sum_sigma (fun i : ι => if ω i = true then ((i.1.1 : ℕ) : ℝ)⁻¹ else 0)
    rw [hms_s]
    refine Finset.sum_congr rfl fun n _ => ?_
    simp only [b, dif_pos n.2, Finset.sum_ite, Finset.sum_const_zero, add_zero,
      Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]
  refine ⟨b, ?_, by rwa [hbeq], by rwa [hbeq]⟩
  intro n hn
  simp only [b, dif_pos hn]
  exact (Finset.card_filter_le _ _).trans (by simp)

/- Section 4: Fourier Engine 2 — Product discrete uniform distribution -/

private lemma uniform_char_sum {α : Type*} (I : Finset α) (den : α → ℕ) (c : α → ℕ)
    (_hc : ∀ e ∈ I, 1 ≤ c e) (u : ℝ) :
    let ι := I
    let μ : ℝ := ∑ e ∈ I, ((c e : ℝ) / 2) / den e
    (∏ e : ι, ((c e.1 + 1 : ℂ)⁻¹)) *
      ∑ ω : (e : ι) → Fin (c e.1 + 1),
        Complex.exp (↑(2 * π * u * ((∑ e : ι, ((ω e).1 : ℝ) / den e.1) - μ)) * Complex.I) =
      ∏ e ∈ I, (dirichletRatio (c e + 1) (u / den e) : ℂ) := by
  intro ι μ
  have h1 : ∑ ω : (e : ι) → Fin (c e.1 + 1),
      Complex.exp (↑(2 * π * u * ∑ e : ι, ((ω e).1 : ℝ) / den e.1) * Complex.I) =
      ∏ e : ι, ∑ j ∈ Finset.range (c e.1 + 1),
        Complex.exp (↑(2 * π * j * (u / den e.1)) * Complex.I) := by
    have ht : ∀ ω : (e : ι) → Fin (c e.1 + 1),
        Complex.exp (↑(2 * π * u * ∑ e : ι, ((ω e).1 : ℝ) / den e.1) * Complex.I) =
        ∏ e : ι, Complex.exp (↑(2 * π * ((ω e).1 : ℝ) * (u / den e.1)) * Complex.I) := by
      intro ω
      rw [Finset.mul_sum, Complex.ofReal_sum, Finset.sum_mul, Complex.exp_sum]
      refine Finset.prod_congr rfl fun e _ => by congr 1; push_cast; ring
    simp_rw [ht]
    rw [← Fintype.prod_sum (fun (e : ι) (j : Fin (c e.1 + 1)) =>
      Complex.exp (↑(2 * π * (j.1 : ℝ) * (u / den e.1)) * Complex.I))]
    refine Finset.prod_congr rfl fun e _ => Fin.sum_univ_eq_sum_range (fun j : ℕ =>
      Complex.exp (↑(2 * π * (j : ℝ) * (u / den e.1)) * Complex.I)) _
  have hshift :
      ∑ ω : (e : ι) → Fin (c e.1 + 1),
        Complex.exp (↑(2 * π * u * ((∑ e : ι, ((ω e).1 : ℝ) / den e.1) - μ)) * Complex.I) =
      Complex.exp (↑(-2 * π * u * μ) * Complex.I) *
        ∑ ω : (e : ι) → Fin (c e.1 + 1),
          Complex.exp (↑(2 * π * u * ∑ e : ι, ((ω e).1 : ℝ) / den e.1) * Complex.I) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun ω _ => ?_
    rw [← Complex.exp_add]
    congr 1; push_cast; ring
  rw [hshift, h1]
  rw [← mul_assoc, mul_comm (∏ e : ι, ((c e.1 + 1 : ℂ)⁻¹)) _, mul_assoc, ← Finset.prod_mul_distrib]
  have havg : ∏ e : ι, (c e.1 + 1 : ℂ)⁻¹ *
      ∑ j ∈ Finset.range (c e.1 + 1), Complex.exp (↑(2 * π * j * (u / den e.1)) * Complex.I) =
      (∏ e : ι, Complex.exp (↑(π * ((c e.1 : ℝ)) * (u / den e.1)) * Complex.I)) *
      (∏ e : ι, (dirichletRatio (c e.1 + 1) (u / den e.1) : ℂ)) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun e _ => ?_
    have h := avg_exp_range_eq_dirichletRatio (c e.1 + 1) (by omega) (u / den e.1)
    rw [show ((c e.1 + 1 : ℕ) : ℝ) - 1 = (c e.1 : ℝ) by push_cast; ring] at h
    simpa only [Nat.cast_add, Nat.cast_one] using h
  rw [havg, ← mul_assoc, ← Complex.exp_sum, ← Complex.exp_add]
  have hzero : ↑(-2 * π * u * μ) * Complex.I +
      ∑ e : ι, ↑(π * (c e.1 : ℝ) * (u / den e.1)) * Complex.I = 0 := by
    have hr : -2 * π * u * μ + ∑ e : ι, π * (c e.1 : ℝ) * (u / den e.1) = 0 := by
      have heq : ∑ e : ι, π * (c e.1 : ℝ) * (u / den e.1) =
          ∑ e ∈ I, 2 * π * u * ((c e : ℝ) / 2 / den e) := by
        rw [Finset.sum_coe_sort I (fun e => π * (c e : ℝ) * (u / den e))]
        exact Finset.sum_congr rfl fun e _ => by ring
      rw [heq, ← Finset.mul_sum]
      simp only [μ]
      ring
    rw [← Finset.sum_mul, ← Complex.ofReal_sum, ← add_mul, ← Complex.ofReal_add, hr]
    simp
  rw [hzero, Complex.exp_zero, one_mul]
  exact Finset.prod_coe_sort I (fun e => (dirichletRatio (c e + 1) (u / den e) : ℂ))

private lemma exists_sub_of_uniform_good {α : Type*}
    (N : ℕ) (hN : 1000 ≤ N)
    (I : Finset α) (den : α → ℕ) (c : α → ℕ)
    (hI : ∀ e ∈ I, 2 ≤ c e ∧ 1 ≤ den e)
    (μ : ℝ) (hμ_def : μ = ∑ e ∈ I, ((c e : ℝ) / 2) / den e)
    (σ2 : ℝ) (hσ2_def : σ2 = ∑ e ∈ I, ((c e : ℝ) * ((c e : ℝ) + 2) / 12) / (den e : ℝ) ^ 2)
    (hσ2_pos : 0 < σ2) (hσ2_le_one : σ2 ≤ 1)
    (Umid : ℝ) (hUmid_pos : 0 < Umid) (hUmid_le : Umid ≤ (N : ℝ))
    (h_t0 : 20 * Real.sqrt (Real.log N) / Real.sqrt σ2 < Umid)
    (h_mu : 2 * π * (20 * Real.sqrt (Real.log N) / Real.sqrt σ2) *
      |μ - (1 - ((N : ℝ) + 1)⁻¹ / 2)| ≤ π / 3)
    (h_main : π * (((N : ℝ) + 1)⁻¹ / 2) / (16 * Real.sqrt σ2) ≤ 1 / 2)
    (h_phase : ∀ e ∈ I, ((c e : ℝ) + 1) * (20 * Real.sqrt (Real.log N) / Real.sqrt σ2) / den e ≤ 1 / 2)
    (h_mid : ∀ e ∈ I, ((c e : ℝ) + 1) * Umid / den e ≤ 1 / 2)
    (h_range3 : ∀ u : ℝ, Umid < u → u ≤ 1000 * ((N : ℝ) + 1) ^ 2 →
      ∏ e ∈ I, |dirichletRatio (c e + 1) (u / den e)| ≤ (N : ℝ) ^ (-100 : ℝ))
    (hlogN : 1 ≤ Real.log N) :
    ∃ (b : α → ℕ), (∀ e ∈ I, b e ≤ c e) ∧
      1 - ((N : ℝ) + 1)⁻¹ < ∑ e ∈ I, (b e : ℝ) / den e ∧
      ∑ e ∈ I, (b e : ℝ) / den e ≤ 1 := by
  set η : ℝ := ((N : ℝ) + 1)⁻¹ / 2
  set y₀ : ℝ := 1 - η
  set Tmax : ℝ := 1000 * ((N : ℝ) + 1) ^ 2
  set σ : ℝ := Real.sqrt σ2
  set t₀ : ℝ := 20 * Real.sqrt (Real.log N) / σ
  have hNpos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  have hη_pos : 0 < η := by positivity
  have hσ_pos : 0 < σ := Real.sqrt_pos.mpr hσ2_pos
  have hσ_le_one : σ ≤ 1 := Real.sqrt_le_one.mpr hσ2_le_one
  have ht0_pos : 0 < t₀ := by positivity
  set P : ℝ → ℝ := fun u => ∏ e ∈ I, dirichletRatio (c e + 1) (u / den e)
  set F : ℝ → ℝ := fun u => η * (Real.cos (2 * π * u * (μ - y₀)) * P u * Real.sinc (π * η * u) ^ 2)
  have hP_even : ∀ u : ℝ, P (-u) = P u := by
    intro u; simp only [P, neg_div, dirichletRatio_neg]
  have hP_abs_le_one : ∀ u : ℝ, |P u| ≤ 1 := by
    intro u
    simp only [P, Finset.abs_prod]
    exact Finset.prod_le_one (fun _ _ => abs_nonneg _) fun e _ =>
      abs_dirichletRatio_le_one (c e + 1) (by omega) (u / den e)
  have hP_cont : Continuous P := by
    have hcont_d : ∀ e ∈ I, Continuous (fun u : ℝ => dirichletRatio (c e + 1) (u / den e)) := by
      intro e he
      have hheq : (fun u : ℝ => dirichletRatio (c e + 1) (u / den e)) =
          fun u : ℝ => ((Complex.exp (↑(-π * (c e : ℝ) * (u / den e)) * Complex.I)) *
            ((c e + 1 : ℂ)⁻¹ * ∑ j ∈ Finset.range (c e + 1),
              Complex.exp (↑(2 * π * j * (u / den e)) * Complex.I))).re := by
        ext u
        have h := avg_exp_range_eq_dirichletRatio (c e + 1) (by omega) (u / den e)
        rw [show ((c e + 1 : ℕ) : ℝ) - 1 = (c e : ℝ) by push_cast; ring] at h
        rw [show ((c e + 1 : ℕ) : ℂ) = (c e : ℂ) + 1 by push_cast; ring] at h
        rw [h, ← mul_assoc, ← Complex.exp_add]
        have hz : ↑(-π * (c e : ℝ) * (u / den e)) * Complex.I +
            ↑(π * (c e : ℝ) * (u / den e)) * Complex.I = 0 := by push_cast; ring
        rw [hz, Complex.exp_zero, one_mul, Complex.ofReal_re]
      rw [hheq]
      refine Complex.continuous_re.comp (Continuous.mul ?_ (continuous_const.mul (continuous_finsetSum _ fun j _ => ?_)))
      · exact Complex.continuous_exp.comp
          ((Complex.continuous_ofReal.comp (continuous_const.mul (continuous_id.div_const _))).mul continuous_const)
      · exact Complex.continuous_exp.comp
          ((Complex.continuous_ofReal.comp (continuous_const.mul (continuous_id.div_const _))).mul continuous_const)
    exact continuous_finsetProd I hcont_d
  set ι := I
  set W : ℝ := (∏ e : ι, ((c e.1 + 1 : ℝ)⁻¹))
  set ms : ((e : ι) → Fin (c e.1 + 1)) → ℝ := fun ω => ∑ e : ι, ((ω e).1 : ℝ) / den e.1
  have hExp_eq : W * ∑ ω : (e : ι) → Fin (c e.1 + 1), tri ((ms ω - y₀) / η) =
      ∫ u : ℝ, F u := by
    have h1 : ∑ ω : (e : ι) → Fin (c e.1 + 1), tri ((ms ω - y₀) / η) =
        ∑ ω : (e : ι) → Fin (c e.1 + 1),
          η * ∫ u : ℝ, Real.cos (2 * π * u * (ms ω - y₀)) * Real.sinc (π * η * u) ^ 2 := by
      refine Finset.sum_congr rfl fun ω _ => (tri_eq_fourier_integral η hη_pos _).symm
    rw [h1, ← Finset.mul_sum, ← mul_assoc, mul_comm W η, mul_assoc]
    have hint_ω : ∀ ω : (e : ι) → Fin (c e.1 + 1), Integrable (fun u : ℝ =>
        Real.cos (2 * π * u * (ms ω - y₀)) * Real.sinc (π * η * u) ^ 2) := by
      intro ω
      refine (integrable_sinc_eta_sq η hη_pos).mono'
        (((Real.continuous_cos.comp ((continuous_const.mul continuous_id).mul continuous_const)).mul
          ((Real.continuous_sinc.comp (continuous_const.mul continuous_id)).pow 2)).aestronglyMeasurable)
        (Filter.Eventually.of_forall fun u => ?_)
      change |Real.cos (2 * π * u * (ms ω - y₀)) * Real.sinc (π * η * u) ^ 2| ≤ Real.sinc (π * η * u) ^ 2
      rw [abs_mul, abs_of_nonneg (sq_nonneg (Real.sinc (π * η * u)))]
      nlinarith [Real.abs_cos_le_one (2 * π * u * (ms ω - y₀)), sq_nonneg (Real.sinc (π * η * u))]
    rw [← integral_finsetSum _ (fun ω _ => hint_ω ω), ← integral_const_mul, ← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
    have hch := uniform_char_sum I den c (fun e he => by have := (hI e he).1; omega) u
    have hch' : (W : ℂ) * ∑ ω : (e : ι) → Fin (c e.1 + 1),
        Complex.exp (↑(2 * π * u * (ms ω - y₀)) * Complex.I) =
        Complex.exp (↑(2 * π * u * (μ - y₀)) * Complex.I) * (P u : ℂ) := by
      have hfac : ∑ ω : (e : ι) → Fin (c e.1 + 1),
          Complex.exp (↑(2 * π * u * (ms ω - y₀)) * Complex.I) =
          Complex.exp (↑(2 * π * u * (μ - y₀)) * Complex.I) *
          ∑ ω : (e : ι) → Fin (c e.1 + 1),
            Complex.exp (↑(2 * π * u * (ms ω - μ)) * Complex.I) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun ω _ => ?_
        rw [← Complex.exp_add]
        congr 1; push_cast; ring
      rw [hfac, ← mul_assoc, mul_comm (W : ℂ), mul_assoc]
      congr 1
      have hWcast : (W : ℂ) = ∏ e : ι, ((c e.1 + 1 : ℂ)⁻¹) := by
        simp only [W]; push_cast; rfl
      have hPcast : (P u : ℂ) = ∏ e ∈ I, (dirichletRatio (c e + 1) (u / den e) : ℂ) := by
        simp only [P]; push_cast; rfl
      rw [hWcast, hPcast, hμ_def]
      exact hch
    have hre := congrArg Complex.re hch'
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.re_sum,
      Complex.exp_ofReal_mul_I_re, mul_zero, sub_zero, zero_mul] at hre
    have hre' : W * ∑ ω : (e : ι) → Fin (c e.1 + 1), Real.cos (2 * π * u * (ms ω - y₀)) =
        Real.cos (2 * π * u * (μ - y₀)) * P u := hre
    change η * (W * ∑ ω : (e : ι) → Fin (c e.1 + 1),
        Real.cos (2 * π * u * (ms ω - y₀)) * Real.sinc (π * η * u) ^ 2) =
      η * (Real.cos (2 * π * u * (μ - y₀)) * P u * Real.sinc (π * η * u) ^ 2)
    rw [← Finset.sum_mul, ← mul_assoc W, hre']
  have hF_int : Integrable F := by
    refine ((integrable_sinc_eta_sq η hη_pos).const_mul η).mono' (by
      exact (continuous_const.mul (((Real.continuous_cos.comp ((continuous_const.mul continuous_id).mul continuous_const)).mul hP_cont).mul
        ((Real.continuous_sinc.comp (continuous_const.mul continuous_id)).pow 2))).aestronglyMeasurable) ?_
    refine Filter.Eventually.of_forall fun u => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_of_pos hη_pos,
      abs_of_nonneg (sq_nonneg (Real.sinc (π * η * u)))]
    have hc1 := Real.abs_cos_le_one (2 * π * u * (μ - y₀))
    have hp1 := hP_abs_le_one u
    have hprod : |Real.cos (2 * π * u * (μ - y₀))| * |P u| ≤ 1 := by
      nlinarith only [hc1, hp1, abs_nonneg (Real.cos (2 * π * u * (μ - y₀))), abs_nonneg (P u)]
    have hmul : η * (|Real.cos (2 * π * u * (μ - y₀))| * |P u| * Real.sinc (π * η * u) ^ 2) ≤
        η * Real.sinc (π * η * u) ^ 2 := by
      exact mul_le_mul_of_nonneg_left
        (by nlinarith only [hprod, sq_nonneg (Real.sinc (π * η * u))]) hη_pos.le
    linarith only [hmul]
  -- Region 1: [-t₀, t₀]
  have hmain : η / (64 * σ) ≤ ∫ u in Set.Icc (-t₀) t₀, F u := by
    have hnonneg : ∀ u ∈ Set.Icc (-t₀) t₀, 0 ≤ F u := by
      intro u hu
      have hu_abs : |u| ≤ t₀ := abs_le.mpr hu
      have hP_nn : 0 ≤ P u := Finset.prod_nonneg fun e he => by
        refine (Real.exp_pos _).le.trans (dirichletRatio_ge_exp (by have := (hI e he).1; omega) ?_)
        rw [abs_div, abs_of_pos (by exact_mod_cast (hI e he).2 : (0 : ℝ) < den e)]
        have hp := h_phase e he
        calc ((c e + 1 : ℕ) : ℝ) * (|u| / den e)
            = ((c e : ℝ) + 1) * |u| / den e := by push_cast; ring
          _ ≤ ((c e : ℝ) + 1) * t₀ / den e := by gcongr
          _ ≤ 1 / 2 := hp
      have hcos_nn : 0 ≤ Real.cos (2 * π * u * (μ - y₀)) := by
        rw [← Real.cos_abs]
        refine Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos, abs_nonneg (2 * π * u * (μ - y₀))], ?_⟩
        calc |2 * π * u * (μ - y₀)| = 2 * π * |u| * |μ - y₀| := by
              rw [abs_mul, abs_mul, abs_of_pos (by positivity : 0 < 2 * π)]
          _ ≤ 2 * π * t₀ * |μ - y₀| := by gcongr
          _ ≤ π / 3 := h_mu
          _ ≤ π / 2 := by linarith [Real.pi_pos]
      exact mul_nonneg hη_pos.le (mul_nonneg (mul_nonneg hcos_nn hP_nn) (sq_nonneg _))
    set s := 1 / (16 * σ)
    have hs_le_t0 : s ≤ t₀ := by
      simp only [s, t₀]
      rw [div_le_div_iff₀ (by positivity) hσ_pos]
      have : 1 ≤ Real.sqrt (Real.log N) := by
        rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hlogN
      nlinarith
    have hinner : ∀ u ∈ Set.Icc (-s) s, η / 8 ≤ F u := by
      intro u hu
      have hu_abs : |u| ≤ s := abs_le.mpr hu
      have hcos_ge : (1 / 2 : ℝ) ≤ Real.cos (2 * π * u * (μ - y₀)) := by
        have habs : |2 * π * u * (μ - y₀)| ≤ π / 3 := by
          calc |2 * π * u * (μ - y₀)| = 2 * π * |u| * |μ - y₀| := by
                rw [abs_mul, abs_mul, abs_of_pos (by positivity : 0 < 2 * π)]
            _ ≤ 2 * π * t₀ * |μ - y₀| := by gcongr; exact hu_abs.trans hs_le_t0
            _ ≤ π / 3 := h_mu
        rw [← Real.cos_abs, ← Real.cos_pi_div_three]
        exact Real.strictAntiOn_cos.antitoneOn
          (Set.mem_Icc.mpr ⟨abs_nonneg _, habs.trans (by linarith [Real.pi_pos])⟩)
          (Set.mem_Icc.mpr ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩) habs
      have hP_ge : (1 / 2 : ℝ) ≤ P u := by
        have hstep : Real.exp (-4 * u ^ 2 * ∑ e ∈ I, (((c e : ℝ) + 1) / den e) ^ 2) ≤ P u := by
          have : Real.exp (-4 * u ^ 2 * ∑ e ∈ I, (((c e : ℝ) + 1) / den e) ^ 2) =
              ∏ e ∈ I, Real.exp (-4 * (((c e + 1 : ℕ) : ℝ) * (u / den e)) ^ 2) := by
            rw [← Real.exp_sum]; congr 1; rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun e _ => by push_cast; ring
          rw [this]
          refine Finset.prod_le_prod (fun _ _ => (Real.exp_pos _).le) fun e he => ?_
          refine dirichletRatio_ge_exp (by have := (hI e he).1; omega) ?_
          rw [abs_div, abs_of_pos (by exact_mod_cast (hI e he).2 : (0 : ℝ) < den e)]
          calc ((c e + 1 : ℕ) : ℝ) * (|u| / den e)
              = ((c e : ℝ) + 1) * |u| / den e := by push_cast; ring
            _ ≤ ((c e : ℝ) + 1) * t₀ / den e := by gcongr; exact hu_abs.trans hs_le_t0
            _ ≤ 1 / 2 := h_phase e he
        refine le_trans ?_ hstep
        have hsum_le : ∑ e ∈ I, (((c e : ℝ) + 1) / den e) ^ 2 ≤ 16 * σ2 := by
          rw [hσ2_def, Finset.mul_sum]
          refine Finset.sum_le_sum fun e he => ?_
          have hc1 : (1 : ℝ) ≤ c e := by exact_mod_cast (show 1 ≤ c e by have := (hI e he).1; omega)
          rw [div_pow, show 16 * ((c e : ℝ) * ((c e : ℝ) + 2) / 12 / (den e : ℝ) ^ 2) =
            (4 / 3 * (c e : ℝ) * ((c e : ℝ) + 2)) / (den e : ℝ) ^ 2 by ring]
          gcongr
          nlinarith only [hc1]
        have hu2 : u ^ 2 * σ2 ≤ 1 / 256 := by
          have h1 : (|u| * σ) ^ 2 ≤ (1 / 16 : ℝ) ^ 2 := by
            have hle : |u| * σ ≤ s * σ := by gcongr
            have hsσ : s * σ = 1 / 16 := by simp only [s]; field_simp [hσ_pos.ne']
            rw [hsσ] at hle
            have hnn : 0 ≤ |u| * σ := mul_nonneg (abs_nonneg u) hσ_pos.le
            nlinarith only [hle, hnn]
          rw [mul_pow, sq_abs, Real.sq_sqrt hσ2_pos.le] at h1
          linarith only [h1]
        have := Real.add_one_le_exp (-4 * u ^ 2 * ∑ e ∈ I, (((c e : ℝ) + 1) / den e) ^ 2)
        nlinarith [sq_nonneg u]
      have hsinc_ge : (1 / 2 : ℝ) ≤ Real.sinc (π * η * u) ^ 2 := by
        have harg : |π * η * u| ≤ 1 / 2 := by
          rw [abs_mul, abs_of_pos (by positivity : 0 < π * η)]
          calc π * η * |u| ≤ π * η * s := mul_le_mul_of_nonneg_left hu_abs (by positivity)
            _ = π * η / (16 * σ) := by simp only [s]; ring
            _ ≤ 1 / 2 := h_main
        have hs1 : 1 - (π * η * u) ^ 2 / 6 ≤ Real.sinc (π * η * u) := by
          by_cases h0 : π * η * u = 0
          · simp [h0]
          · rw [Real.sinc_of_ne_zero h0]
            have h1 := Real.sin_ge_sub_cube (abs_nonneg (π * η * u))
            have hev : Real.sin |π * η * u| / |π * η * u| = Real.sin (π * η * u) / (π * η * u) := by
              by_cases hp : 0 ≤ π * η * u
              · rw [abs_of_nonneg hp]
              · push Not at hp; rw [abs_of_neg hp, Real.sin_neg, neg_div_neg_eq]
            rw [← hev, le_div_iff₀ (abs_pos.mpr h0), ← sq_abs (π * η * u)]
            linarith
        have hsq : (π * η * u) ^ 2 ≤ 1 / 4 := by
          have := pow_le_pow_left₀ (abs_nonneg (π * η * u)) harg 2
          rw [sq_abs] at this; linarith only [this]
        have hlo : (1 - (1 / 4 : ℝ) / 6) ≤ Real.sinc (π * η * u) := by linarith only [hs1, hsq]
        nlinarith only [hlo]
      simp only [F]
      have h1 : (1 / 4 : ℝ) ≤ Real.cos (2 * π * u * (μ - y₀)) * P u := by
        nlinarith only [hcos_ge, hP_ge]
      have h2 : (1 / 8 : ℝ) ≤ Real.cos (2 * π * u * (μ - y₀)) * P u * Real.sinc (π * η * u) ^ 2 := by
        nlinarith only [h1, hsinc_ge]
      nlinarith only [h2, hη_pos]
    have hsub : Set.Icc (-s) s ⊆ Set.Icc (-t₀) t₀ := Set.Icc_subset_Icc (by linarith) hs_le_t0
    have h1 := setIntegral_mono_on (continuous_const.integrableOn_Icc)
      (hF_int.integrableOn.mono_set hsub) measurableSet_Icc hinner
    have h2 := setIntegral_mono_set hF_int.integrableOn
      ((ae_restrict_iff' measurableSet_Icc).mpr (Filter.Eventually.of_forall hnonneg)) hsub.eventuallyLE
    have hc : ∫ _u in Set.Icc (-s) s, (η / 8 : ℝ) = η / (64 * σ) := by
      rw [setIntegral_const, smul_eq_mul, Real.volume_real_Icc_of_le (by linarith only [show 0 < s by positivity])]
      simp only [s]; field_simp [hσ_pos.ne']; ring
    linarith only [h1, h2, hc]
  -- Region 2: t₀ < |u| ≤ Umid
  have hmid_bd : ∀ u : ℝ, t₀ < |u| → |u| ≤ Umid → |P u| ≤ (N : ℝ) ^ (-1000 : ℝ) := by
    intro u hu1 hu2
    simp only [P, Finset.abs_prod]
    calc ∏ e ∈ I, |dirichletRatio (c e + 1) (u / den e)|
        ≤ ∏ e ∈ I, Real.exp (-(9 / 10 : ℝ) * (((c e + 1 : ℕ) : ℝ) * |u / den e|) ^ 2) := by
          refine Finset.prod_le_prod (fun _ _ => abs_nonneg _) fun e he => ?_
          by_cases h0 : u = 0
          · simp [h0] at hu1; linarith
          have hx0 : 0 < |u / den e| := abs_pos.mpr (div_ne_zero h0 (by exact_mod_cast (show den e ≠ 0 by have := (hI e he).2; omega)))
          have hv : ((c e + 1 : ℕ) : ℝ) * |u / den e| ≤ 1 / 2 := by
            rw [abs_div, abs_of_pos (by exact_mod_cast (hI e he).2 : (0 : ℝ) < den e)]
            calc ((c e + 1 : ℕ) : ℝ) * (|u| / den e)
                = ((c e : ℝ) + 1) * |u| / den e := by push_cast; ring
              _ ≤ ((c e : ℝ) + 1) * Umid / den e := by gcongr
              _ ≤ 1 / 2 := h_mid e he
          have hx1 : |u / den e| ≤ 1 / 6 := by
            have h3c : (3 : ℝ) ≤ ((c e + 1 : ℕ) : ℝ) := by
              exact_mod_cast (show 3 ≤ c e + 1 by have := (hI e he).1; omega)
            have h3x : (3 : ℝ) * |u / den e| ≤ 1 / 2 := (mul_le_mul_of_nonneg_right h3c (abs_nonneg _)).trans hv
            linarith only [h3x]
          have h := abs_dirichletRatio_le_exp (by have := (hI e he).1; omega : 2 ≤ c e + 1) hx0 hx1
          rwa [min_eq_left hv] at h
      _ = Real.exp (-(9 / 10 : ℝ) * u ^ 2 * ∑ e ∈ I, (((c e : ℝ) + 1) / den e) ^ 2) := by
          rw [← Real.exp_sum]; congr 1; rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun e _ => by
            push_cast; rw [mul_pow, sq_abs, div_pow]; ring
      _ ≤ Real.exp (-1000 * Real.log N) := by
          refine Real.exp_le_exp.mpr ?_
          have hsum_ge : 4 * σ2 ≤ ∑ e ∈ I, (((c e : ℝ) + 1) / den e) ^ 2 := by
            rw [hσ2_def, Finset.mul_sum]
            refine Finset.sum_le_sum fun e he => ?_
            have hc1 : (1 : ℝ) ≤ c e := by exact_mod_cast (show 1 ≤ c e by have := (hI e he).1; omega)
            rw [div_pow, show 4 * ((c e : ℝ) * ((c e : ℝ) + 2) / 12 / (den e : ℝ) ^ 2) =
              ((c e : ℝ) * ((c e : ℝ) + 2) / 3) / (den e : ℝ) ^ 2 by ring]
            gcongr; nlinarith only [hc1]
          have ht02 : 400 * Real.log N ≤ u ^ 2 * σ2 := by
            have hsq : t₀ ^ 2 < u ^ 2 := by
              have h1 := pow_lt_pow_left₀ hu1 ht0_pos.le (by norm_num : 2 ≠ 0)
              rwa [sq_abs] at h1
            have ht0σ : t₀ ^ 2 * σ2 = 400 * Real.log N := by
              simp only [t₀, σ, div_pow, mul_pow, Real.sq_sqrt (by linarith only [hlogN] : 0 ≤ Real.log N)]
              field_simp [hσ_pos.ne']
              rw [Real.sq_sqrt hσ2_pos.le]; ring
            nlinarith only [hsq, ht0σ, hσ2_pos]
          have h1 : 4 * (u ^ 2 * σ2) ≤ u ^ 2 * ∑ e ∈ I, (((c e : ℝ) + 1) / den e) ^ 2 := by
            nlinarith only [hsum_ge, sq_nonneg u]
          have h2 : 1600 * Real.log N ≤ u ^ 2 * ∑ e ∈ I, (((c e : ℝ) + 1) / den e) ^ 2 := by
            linarith only [h1, ht02]
          linarith only [h2, hlogN]
      _ = (N : ℝ) ^ (-1000 : ℝ) := by
          rw [Real.rpow_def_of_pos (by exact_mod_cast (show 0 < N by omega))]; congr 1; ring
  set A1 := Set.Icc (-t₀) t₀
  set A2 := {u : ℝ | t₀ < |u| ∧ |u| ≤ Umid}
  set A3 := {u : ℝ | Umid < |u| ∧ |u| ≤ Tmax}
  set A4 := {u : ℝ | Tmax < |u|}
  have hm2 : MeasurableSet A2 := (measurableSet_lt measurable_const continuous_abs.measurable).inter
    (measurableSet_le continuous_abs.measurable measurable_const)
  have hm3 : MeasurableSet A3 := (measurableSet_lt measurable_const continuous_abs.measurable).inter
    (measurableSet_le continuous_abs.measurable measurable_const)
  have hm4 : MeasurableSet A4 := measurableSet_lt measurable_const continuous_abs.measurable
  have huniv : (Set.univ : Set ℝ) = A1 ∪ (A2 ∪ (A3 ∪ A4)) := by
    ext u
    simp only [Set.mem_univ, Set.mem_union, Set.mem_Icc, Set.mem_ofPred_eq, A1, A2, A3, A4,
      true_iff, ← abs_le]
    by_cases h1 : |u| ≤ t₀
    · exact Or.inl h1
    · by_cases h2 : |u| ≤ Umid
      · exact Or.inr (Or.inl ⟨lt_of_not_ge h1, h2⟩)
      · by_cases h3 : |u| ≤ Tmax
        · exact Or.inr (Or.inr (Or.inl ⟨lt_of_not_ge h2, h3⟩))
        · exact Or.inr (Or.inr (Or.inr (lt_of_not_ge h3)))
  have hsplit_int : ∫ u : ℝ, F u =
      (∫ u in A1, F u) + (∫ u in A2, F u) + (∫ u in A3, F u) + (∫ u in A4, F u) := by
    rw [← setIntegral_univ, huniv]
    rw [setIntegral_union (Set.disjoint_left.mpr fun u h1 h2 => by
      have ha : |u| ≤ t₀ := abs_le.mpr h1
      have hUT : Umid ≤ Tmax := by
        simp only [Tmax]; have hNR : (1000 : ℝ) ≤ N := by exact_mod_cast hN
        nlinarith only [hNR, hUmid_le]
      rcases h2 with h2 | h2 | h2
      · linarith only [ha, h2.1]
      · linarith only [ha, h2.1, h_t0]
      · linarith only [ha, show Tmax < |u| from h2, h_t0, hUT]) (hm2.union (hm3.union hm4))
      hF_int.integrableOn hF_int.integrableOn]
    rw [setIntegral_union (Set.disjoint_left.mpr fun u h2 h3 => by
      have hUT : Umid ≤ Tmax := by
        simp only [Tmax]; have hNR : (1000 : ℝ) ≤ N := by exact_mod_cast hN
        nlinarith only [hNR, hUmid_le]
      rcases h3 with h3 | h3
      · linarith only [h2.2, h3.1]
      · linarith only [h2.2, show Tmax < |u| from h3, hUT]) (hm3.union hm4)
      hF_int.integrableOn hF_int.integrableOn]
    rw [setIntegral_union (Set.disjoint_left.mpr fun u h3 h4 => by linarith only [h3.2, show Tmax < |u| from h4]) hm4
      hF_int.integrableOn hF_int.integrableOn]
    ring
  have hbound2 : |∫ u in A2, F u| ≤ η / (256 * σ) := by
    have hsub : A2 ⊆ Set.Icc (-Umid) Umid := fun u hu => abs_le.mp hu.2
    have hle : |∫ u in A2, F u| ≤ ∫ _u in Set.Icc (-Umid) Umid, η * (N : ℝ) ^ (-1000 : ℝ) := by
      calc |∫ u in A2, F u| ≤ ∫ u in A2, |F u| := abs_integral_le_integral_abs
        _ ≤ ∫ _u in A2, η * (N : ℝ) ^ (-1000 : ℝ) := by
            refine setIntegral_mono_on hF_int.abs.integrableOn
              (continuous_const.integrableOn_Icc.mono_set hsub) hm2 fun u hu => ?_
            simp only [F, abs_mul, abs_of_pos hη_pos, abs_of_nonneg (sq_nonneg (Real.sinc (π * η * u)))]
            have h1 := Real.abs_cos_le_one (2 * π * u * (μ - y₀))
            have h2 := hmid_bd u hu.1 hu.2
            have h3 : Real.sinc (π * η * u) ^ 2 ≤ 1 := by
              have hsc := abs_le.mp (Real.abs_sinc_le_one (π * η * u))
              nlinarith only [hsc]
            have h12 : |Real.cos (2 * π * u * (μ - y₀))| * |P u| ≤ (N : ℝ) ^ (-1000 : ℝ) := by
              nlinarith only [h1, h2, abs_nonneg (Real.cos (2 * π * u * (μ - y₀))), abs_nonneg (P u)]
            have h123 : |Real.cos (2 * π * u * (μ - y₀))| * |P u| * Real.sinc (π * η * u) ^ 2 ≤
                (N : ℝ) ^ (-1000 : ℝ) := by
              nlinarith only [h12, h3, sq_nonneg (Real.sinc (π * η * u)), Real.rpow_pos_of_pos (by exact_mod_cast (show 0 < N by omega) : (0 : ℝ) < N) (-1000 : ℝ)]
            exact mul_le_mul_of_nonneg_left h123 hη_pos.le
        _ ≤ ∫ _u in Set.Icc (-Umid) Umid, η * (N : ℝ) ^ (-1000 : ℝ) :=
            setIntegral_mono_set continuous_const.integrableOn_Icc
              (Filter.Eventually.of_forall fun _ => by positivity) hsub.eventuallyLE
    rw [setIntegral_const, smul_eq_mul, Real.volume_real_Icc_of_le (by linarith only [hUmid_pos])] at hle
    refine hle.trans ?_
    have hNR : (1000 : ℝ) ≤ N := by exact_mod_cast hN
    have hmul : 2 * Umid * (N : ℝ) ^ (-1000 : ℝ) ≤ 1 / 256 := by
      rw [show (-1000 : ℝ) = -((1000 : ℕ) : ℝ) by norm_num, Real.rpow_neg (by positivity),
        Real.rpow_natCast, mul_inv_le_iff₀ (by positivity)]
      have hpow : (N : ℝ) ^ 2 ≤ (N : ℝ) ^ 1000 := pow_le_pow_right₀ (by linarith only [hNR]) (by norm_num)
      nlinarith only [hpow, hNR, hUmid_le]
    calc (Umid - -Umid) * (η * (N : ℝ) ^ (-1000 : ℝ))
        = η * (2 * Umid * (N : ℝ) ^ (-1000 : ℝ)) := by ring
      _ ≤ η * (1 / 256) := by gcongr
      _ ≤ η / (256 * σ) := by
          rw [show η * (1 / 256) = η / 256 by ring]
          exact div_le_div_of_nonneg_left hη_pos.le (by positivity) (by nlinarith only [hσ_le_one])
  have hbound3 : |∫ u in A3, F u| ≤ η / (256 * σ) := by
    have hsub : A3 ⊆ Set.Icc (-Tmax) Tmax := fun u hu => abs_le.mp hu.2
    have hle : |∫ u in A3, F u| ≤ ∫ _u in Set.Icc (-Tmax) Tmax, η * (N : ℝ) ^ (-100 : ℝ) := by
      calc |∫ u in A3, F u| ≤ ∫ u in A3, |F u| := abs_integral_le_integral_abs
        _ ≤ ∫ _u in A3, η * (N : ℝ) ^ (-100 : ℝ) := by
            refine setIntegral_mono_on hF_int.abs.integrableOn
              (continuous_const.integrableOn_Icc.mono_set hsub) hm3 fun u hu => ?_
            simp only [F, abs_mul, abs_of_pos hη_pos, abs_of_nonneg (sq_nonneg (Real.sinc (π * η * u)))]
            have h1 := Real.abs_cos_le_one (2 * π * u * (μ - y₀))
            have h2 : |P u| ≤ (N : ℝ) ^ (-100 : ℝ) := by
              have hpeq : |P u| = |P (|u|)| := by
                by_cases h : 0 ≤ u
                · rw [abs_of_nonneg h]
                · push Not at h; rw [abs_of_neg h, hP_even]
              rw [hpeq]; simp only [P, Finset.abs_prod]
              exact h_range3 |u| hu.1 hu.2
            have h3 : Real.sinc (π * η * u) ^ 2 ≤ 1 := by
              have hsc := abs_le.mp (Real.abs_sinc_le_one (π * η * u))
              nlinarith only [hsc]
            have h12 : |Real.cos (2 * π * u * (μ - y₀))| * |P u| ≤ (N : ℝ) ^ (-100 : ℝ) := by
              nlinarith only [h1, h2, abs_nonneg (Real.cos (2 * π * u * (μ - y₀))), abs_nonneg (P u)]
            have h123 : |Real.cos (2 * π * u * (μ - y₀))| * |P u| * Real.sinc (π * η * u) ^ 2 ≤
                (N : ℝ) ^ (-100 : ℝ) := by
              nlinarith only [h12, h3, sq_nonneg (Real.sinc (π * η * u)), Real.rpow_pos_of_pos (by exact_mod_cast (show 0 < N by omega) : (0 : ℝ) < N) (-100 : ℝ)]
            exact mul_le_mul_of_nonneg_left h123 hη_pos.le
        _ ≤ ∫ _u in Set.Icc (-Tmax) Tmax, η * (N : ℝ) ^ (-100 : ℝ) :=
            setIntegral_mono_set continuous_const.integrableOn_Icc
              (Filter.Eventually.of_forall fun _ => by positivity) hsub.eventuallyLE
    rw [setIntegral_const, smul_eq_mul, Real.volume_real_Icc_of_le (by linarith only [show 0 < Tmax by positivity])] at hle
    refine hle.trans ?_
    have hNR : (1000 : ℝ) ≤ N := by exact_mod_cast hN
    have hmul : 2 * Tmax * (N : ℝ) ^ (-100 : ℝ) ≤ 1 / 256 := by
      rw [show (-100 : ℝ) = -((100 : ℕ) : ℝ) by norm_num, Real.rpow_neg (by positivity),
        Real.rpow_natCast, mul_inv_le_iff₀ (by positivity)]
      simp only [Tmax]
      have hpow : (N : ℝ) ^ 4 ≤ (N : ℝ) ^ 100 := pow_le_pow_right₀ (by linarith only [hNR]) (by norm_num)
      have hN2 : 2 * (1000 * ((N : ℝ) + 1) ^ 2) * 256 ≤ (N : ℝ) ^ 4 := by
        have h2 : 2 * (1000 * ((N : ℝ) + 1) ^ 2) * 256 ≤ 10 ^ 6 * (N : ℝ) ^ 2 := by nlinarith only [hNR]
        have h3 : (10 ^ 6 : ℝ) ≤ (N : ℝ) ^ 2 := by nlinarith only [hNR]
        have h4 : (10 ^ 6 : ℝ) * (N : ℝ) ^ 2 ≤ (N : ℝ) ^ 4 := by
          have : (N : ℝ) ^ 4 = (N : ℝ) ^ 2 * (N : ℝ) ^ 2 := by ring
          nlinarith only [this, h3, sq_nonneg (N : ℝ)]
        linarith only [h2, h4]
      linarith only [hN2.trans hpow]
    calc (Tmax - -Tmax) * (η * (N : ℝ) ^ (-100 : ℝ))
        = η * (2 * Tmax * (N : ℝ) ^ (-100 : ℝ)) := by ring
      _ ≤ η * (1 / 256) := by gcongr
      _ ≤ η / (256 * σ) := by
          rw [show η * (1 / 256) = η / 256 by ring]
          exact div_le_div_of_nonneg_left hη_pos.le (by positivity) (by nlinarith only [hσ_le_one])
  have hbound4 : |∫ u in A4, F u| ≤ η / (256 * σ) := by
    have htail := sinc_sq_tail_le η Tmax hη_pos (by positivity)
    have hle : |∫ u in A4, F u| ≤ ∫ u in A4, η * Real.sinc (π * η * u) ^ 2 := by
      calc |∫ u in A4, F u| ≤ ∫ u in A4, |F u| := abs_integral_le_integral_abs
        _ ≤ ∫ u in A4, η * Real.sinc (π * η * u) ^ 2 := by
            refine setIntegral_mono_on hF_int.abs.integrableOn
              ((integrable_sinc_eta_sq η hη_pos).const_mul η).integrableOn hm4 fun u _ => ?_
            simp only [F, abs_mul, abs_of_pos hη_pos, abs_of_nonneg (sq_nonneg (Real.sinc (π * η * u)))]
            have h1 := Real.abs_cos_le_one (2 * π * u * (μ - y₀))
            have h2 := hP_abs_le_one u
            have h12 : |Real.cos (2 * π * u * (μ - y₀))| * |P u| ≤ 1 := by
              nlinarith only [h1, h2, abs_nonneg (Real.cos (2 * π * u * (μ - y₀))), abs_nonneg (P u)]
            exact mul_le_mul_of_nonneg_left
              (by nlinarith only [h12, sq_nonneg (Real.sinc (π * η * u))]) hη_pos.le
    refine (hle.trans htail).trans ?_
    have hpi : 9 ≤ π ^ 2 := by nlinarith [Real.pi_gt_three]
    calc 2 / (π ^ 2 * η * Tmax)
        = 4 / (π ^ 2 * 1000 * ((N : ℝ) + 1)) := by
          simp only [η, Tmax]; field_simp [hNpos.ne', Real.pi_ne_zero]; ring
      _ ≤ 4 / (9000 * ((N : ℝ) + 1)) := by gcongr; nlinarith
      _ ≤ η / 256 := by
          rw [show η = 1 / (2 * ((N : ℝ) + 1)) by simp only [η, inv_eq_one_div]; field_simp [hNpos.ne'],
            div_div, div_le_div_iff₀ (by positivity) (by positivity)]
          linarith only [hNpos]
      _ ≤ η / (256 * σ) :=
          div_le_div_of_nonneg_left hη_pos.le (by positivity) (by nlinarith only [hσ_le_one])
  have hpos_exp : 0 < W * ∑ ω : (e : ι) → Fin (c e.1 + 1), tri ((ms ω - y₀) / η) := by
    rw [hExp_eq, hsplit_int]
    have h2 := neg_le_of_abs_le hbound2
    have h3 := neg_le_of_abs_le hbound3
    have h4 := neg_le_of_abs_le hbound4
    have hpos : 0 < η / (256 * σ) := by positivity
    have h4x : η / (64 * σ) = 4 * (η / (256 * σ)) := by ring
    linarith only [hmain, h2, h3, h4, hpos, h4x]
  have hW_pos : 0 < W := Finset.prod_pos fun e _ => by positivity
  have hex : ∃ ω : (e : ι) → Fin (c e.1 + 1), 0 < tri ((ms ω - y₀) / η) := by
    by_contra h
    push Not at h
    have hle : ∑ ω : (e : ι) → Fin (c e.1 + 1), tri ((ms ω - y₀) / η) ≤ 0 :=
      Finset.sum_nonpos fun ω _ => h ω
    have hleW : W * ∑ ω : (e : ι) → Fin (c e.1 + 1), tri ((ms ω - y₀) / η) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hW_pos.le hle
    linarith only [hpos_exp, hleW]
  obtain ⟨ω, hω⟩ := hex
  have hlt := (tri_pos_iff _).mp hω
  rw [abs_div, abs_of_pos hη_pos, div_lt_iff₀ hη_pos, one_mul] at hlt
  let b : α → ℕ := fun e => if he : e ∈ I then (ω ⟨e, he⟩).1 else 0
  have hbeq : ∑ e ∈ I, (b e : ℝ) / den e = ms ω := by
    simp only [ms, ← Finset.sum_coe_sort I]
    exact Finset.sum_congr rfl fun e _ => by simp [b, dif_pos e.2]
  refine ⟨b, ?_, ?_, ?_⟩
  · intro e he
    dsimp only [b]; rw [dif_pos he]
    exact Nat.lt_succ_iff.mp (ω ⟨e, he⟩).isLt
  · rw [hbeq]
    have := (abs_lt.mp hlt).1; simp only [y₀, η] at this; linarith
  · rw [hbeq]
    have := (abs_lt.mp hlt).2; simp only [y₀, η] at this; linarith

/- Section 5: Helpers for semiprime decomposition, greedy selection, and bad-set bounds -/

private noncomputable def mass (X : Multiset ℕ) : ℝ :=
  (X.map (fun n : ℕ => (n : ℝ)⁻¹)).sum

private lemma mass_eq_sum_toFinset (X : Multiset ℕ) :
    mass X = ∑ n ∈ X.toFinset, (X.count n : ℝ) / n := by
  unfold mass
  induction X using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons, ih]
    by_cases ha : a ∈ s.toFinset
    · have htf : (a ::ₘ s).toFinset = s.toFinset := by
        ext x; simp only [Multiset.mem_toFinset, Multiset.mem_cons]
        exact ⟨fun h => h.elim (fun he => he ▸ (Multiset.mem_toFinset.mp ha)) id, Or.inr⟩
      rw [htf, ← Finset.add_sum_erase _ _ ha, ← Finset.add_sum_erase _ _ ha]
      have hrest : ∑ x ∈ s.toFinset.erase a, ((a ::ₘ s).count x : ℝ) / x =
          ∑ x ∈ s.toFinset.erase a, (s.count x : ℝ) / x := by
        refine Finset.sum_congr rfl fun x hx => ?_
        rw [Multiset.count_cons_of_ne (Finset.mem_erase.mp hx).1]
      rw [hrest, Multiset.count_cons_self, Nat.cast_add, Nat.cast_one, add_div, one_div]
      ring
    · have htf : (a ::ₘ s).toFinset = insert a s.toFinset := by
        ext x; simp [Multiset.mem_toFinset]
      rw [htf, Finset.sum_insert ha]
      have hrest : ∑ x ∈ s.toFinset, ((a ::ₘ s).count x : ℝ) / x =
          ∑ x ∈ s.toFinset, (s.count x : ℝ) / x := by
        refine Finset.sum_congr rfl fun x hx => ?_
        have hne : x ≠ a := fun he => ha (he ▸ hx)
        rw [Multiset.count_cons_of_ne hne]
      have hcnt0 : s.count a = 0 := Multiset.count_eq_zero.mpr (by simpa [Multiset.mem_toFinset] using ha)
      rw [hrest, Multiset.count_cons_self, hcnt0]
      norm_num

private lemma submultiset_of_counts (C : Multiset ℕ) (S : Finset ℕ) (b : ℕ → ℕ)
    (hS : ∀ n ∈ S, b n ≤ C.count n) :
    ∃ T ≤ C, mass T = ∑ n ∈ S, (b n : ℝ) / n := by
  let T : Multiset ℕ := ∑ n ∈ S, Multiset.replicate (b n) n
  have hle : T ≤ C := by
    rw [Multiset.le_iff_count]
    intro x
    have hcnt : ∀ S' : Finset ℕ, (∑ n ∈ S', Multiset.replicate (b n) n).count x =
        ∑ n ∈ S', (Multiset.replicate (b n) n).count x := by
      intro S'
      induction S' using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih => rw [Finset.sum_insert ha, Multiset.count_add, ih, Finset.sum_insert ha]
    rw [show T.count x = ∑ n ∈ S, (Multiset.replicate (b n) n).count x from hcnt S]
    by_cases hx : x ∈ S
    · rw [Finset.sum_eq_single x]
      · simp [hS x hx]
      · intro n _ hne; simp [Multiset.count_replicate, hne]
      · intro h; exact absurd hx h
    · have hz : ∑ n ∈ S, (Multiset.replicate (b n) n).count x = 0 :=
        Finset.sum_eq_zero fun n hn => by
          have : n ≠ x := fun he => hx (he ▸ hn)
          simp [Multiset.count_replicate, this]
      rw [hz]; exact Nat.zero_le _
  have hm : mass T = ∑ n ∈ S, (b n : ℝ) / n := by
    have hm' : ∀ S' : Finset ℕ, mass (∑ n ∈ S', Multiset.replicate (b n) n) = ∑ n ∈ S', (b n : ℝ) / n := by
      intro S'
      induction S' using Finset.induction_on with
      | empty => simp [mass]
      | @insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha]
        simp only [mass, Multiset.map_add, Multiset.sum_add] at ih ⊢
        rw [ih]
        simp [Multiset.map_replicate, Multiset.sum_replicate, nsmul_eq_mul, div_eq_mul_inv]
    exact hm' S
  exact ⟨T, hle, hm⟩

private lemma minimal_cover_ge {α : Type*} (s : Finset α) (g : α → ℝ) (target : ℝ)
    (hg : ∀ x ∈ s, 0 ≤ g x) (ht : target ≤ ∑ x ∈ s, g x) (hpos : 0 < target) :
    ∃ t ⊆ s, target ≤ ∑ x ∈ t, g x ∧ ∃ x₀ ∈ t, ∑ x ∈ t.erase x₀, g x < target := by
  induction s using Finset.strongInduction with
  | H s ih =>
    by_cases hex : ∃ x ∈ s, target ≤ ∑ y ∈ s.erase x, g y
    · obtain ⟨x, hx, hxe⟩ := hex
      have hsub : s.erase x ⊂ s := Finset.erase_ssubset hx
      obtain ⟨t, ht_sub, ht_ge, ht_min⟩ := ih (s.erase x) hsub
        (fun y hy => hg y (Finset.mem_of_mem_erase hy)) hxe
      exact ⟨t, ht_sub.trans (Finset.erase_subset x s), ht_ge, ht_min⟩
    · push Not at hex
      have hne : s.Nonempty := by
        by_contra he
        rw [Finset.not_nonempty_iff_eq_empty] at he
        subst he; simp at ht; linarith
      obtain ⟨x₀, hx₀⟩ := hne
      exact ⟨s, Finset.Subset.rfl, ht, x₀, hx₀, hex x₀ hx₀⟩

private lemma semiprime_minFac_decomp {n : ℕ} (hnp : 2 ≤ n ∧ ¬ Nat.Prime n)
    (hsemi : ∃ p r : ℕ, Nat.Prime p ∧ Nat.Prime r ∧ n = p * r) :
    Nat.Prime n.minFac ∧ Nat.Prime (n / n.minFac) ∧ n.minFac ≤ n / n.minFac ∧
      n = n.minFac * (n / n.minFac) := by
  obtain ⟨p, r, hp, hr, hpr⟩ := hsemi
  have h1 : Nat.Prime n.minFac := Nat.minFac_prime (by omega)
  have hdiv : n.minFac ∣ n := Nat.minFac_dvd n
  have hmul : n.minFac * (n / n.minFac) = n := Nat.mul_div_cancel' hdiv
  have hq_prime : Nat.Prime (n / n.minFac) := by
    have hdp : n.minFac ∣ p * r := hpr ▸ hdiv
    rcases (h1.dvd_mul.mp hdp) with h | h
    · have heq := (Nat.prime_dvd_prime_iff_eq h1 hp).mp h
      have hqr : n / n.minFac = r := by
        rw [heq, hpr, Nat.mul_div_cancel_left r hp.pos]
      rwa [hqr]
    · have heq := (Nat.prime_dvd_prime_iff_eq h1 hr).mp h
      have hqp : n / n.minFac = p := by
        rw [heq, hpr, Nat.mul_div_cancel p hr.pos]
      rwa [hqp]
  have hle : n.minFac ≤ n / n.minFac := by
    have hd : n / n.minFac ∣ n := ⟨n.minFac, by linarith⟩
    exact Nat.minFac_le_of_dvd hq_prime.two_le hd
  exact ⟨h1, hq_prime, hle, hmul.symm⟩

private lemma exists_near_int_of_distInt_lt {u : ℝ} {n : ℕ} {δ : ℝ}
    (hu : 0 ≤ u) (hn : 1 ≤ n) (hδ : distInt (u / n) < δ) :
    ∃ m : ℕ, n ∣ m ∧ |(m : ℝ) - ⌊u⌋₊| ≤ δ * n + 1 := by
  set k : ℤ := round (u / n)
  have h1 : |u / n - k| < δ := hδ
  have hnR : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have h2 : |u - (k : ℝ) * n| < δ * n := by
    have heq : (u - (k : ℝ) * n) / n = u / n - k := by field_simp [hnR.ne']
    have := abs_div (u - (k : ℝ) * n) (n : ℝ)
    rw [heq, abs_of_pos hnR] at this
    rw [this] at h1
    rwa [div_lt_iff₀ hnR] at h1
  by_cases hk : 0 ≤ k
  · refine ⟨(k.toNat * n), dvd_mul_left n k.toNat, ?_⟩
    have hkc : ((k.toNat * n : ℕ) : ℝ) = (k : ℝ) * n := by
      rw [Nat.cast_mul, show ((k.toNat : ℕ) : ℝ) = (k : ℝ) by exact_mod_cast Int.toNat_of_nonneg hk]
    rw [hkc]
    have hfl := Nat.floor_le hu
    have hfl2 := Nat.lt_floor_add_one u
    rw [abs_lt] at h2; rw [abs_le]
    constructor <;> linarith
  · push Not at hk
    refine ⟨0, dvd_zero n, ?_⟩
    have hk1 : (k : ℝ) ≤ -1 := by exact_mod_cast (show k ≤ -1 by omega)
    have hfl := Nat.floor_le hu
    rw [abs_lt] at h2; rw [abs_le]
    push_cast
    constructor <;> nlinarith

/-- Bounds the reciprocal mass of semiprimes `n = p * r ∈ [D, 2D]` with `distInt (u / n) < δ`
in a dyadic prime box `p ∈ (P, 2P], r ∈ (R, 2R]`. -/
private lemma bad_mass_dyadic_box
    (N D P R : ℕ) (hN : 10000 ≤ N) (hP : 2 ≤ P) (hR : 2 ≤ R)
    (hD : 10000 * Real.log N ^ 4 ≤ (D : ℝ)) (hDN : D ≤ N)
    (u : ℝ) (hu_lo : (D : ℝ) / 2 ≤ u) (hu_hi : u ≤ 1000 * ((N : ℝ) + 1) ^ 2)
    (B : Finset ℕ) (c : ℕ → ℕ) (Cmax : ℝ) (hCmax : 0 ≤ Cmax)
    (hB : ∀ n ∈ B, D ≤ n ∧ n ≤ 2 * D ∧
      (c n : ℝ) / n ≤ Cmax ∧
      distInt (u / n) < Real.sqrt (10 * Real.log N / D) ∧
      ∃ p r : ℕ, Nat.Prime p ∧ Nat.Prime r ∧ P < p ∧ p ≤ 2 * P ∧ R < r ∧ r ≤ 2 * R ∧ n = p * r) :
    ∑ n ∈ B, (c n : ℝ) / n ≤
      Cmax * ((3 * Real.log N / Real.log P) * (3 * Real.log N / Real.log R) +
        (3 * Real.log N / Real.log P) *
          (3 * R / Real.log R + 2 * (4 * Real.sqrt (10 * (D : ℝ) * Real.log N) + 1) * (3 / Real.log R))) := by
  set δ : ℝ := Real.sqrt (10 * Real.log N / D)
  set H : ℕ := ⌈2 * δ * D + 1⌉₊
  set T : ℕ := ⌊u⌋₊
  have hlogN : 0 < Real.log N := Real.log_pos (by exact_mod_cast (show 1 < N by omega))
  have hDpos : (0 : ℝ) < D := by
    have : (0 : ℝ) < 10000 * Real.log N ^ 4 := by positivity
    linarith
  have hlogP : 0 < Real.log P := Real.log_pos (by exact_mod_cast (show 1 < P by omega))
  have hlogR : 0 < Real.log R := Real.log_pos (by exact_mod_cast (show 1 < R by omega))
  have hδ_pos : 0 < δ := by positivity
  have h2δD : 2 * δ * D = 2 * Real.sqrt (10 * (D : ℝ) * Real.log N) := by
    simp only [δ]
    rw [show 10 * (D : ℝ) * Real.log N = (10 * Real.log N / D) * D ^ 2 by field_simp [hDpos.ne'],
      Real.sqrt_mul (by positivity), Real.sqrt_sq hDpos.le]
    ring
  have hH_le : (H : ℝ) ≤ 4 * Real.sqrt (10 * (D : ℝ) * Real.log N) + 1 := by
    have h1 : (H : ℝ) ≤ 2 * δ * D + 1 + 1 := by
      have := Nat.ceil_lt_add_one (by positivity : 0 ≤ 2 * δ * D + 1)
      linarith
    have h2 : 1 ≤ Real.sqrt (10 * (D : ℝ) * Real.log N) := by
      rw [← Real.sqrt_one]
      have hlog1 : (1 : ℝ) ≤ Real.log N := by
        have h1000 : Real.exp 1 ≤ (N : ℝ) := by
          have := Real.exp_one_lt_d9
          have hNR : (10000 : ℝ) ≤ N := by exact_mod_cast hN
          linarith
        have := Real.log_le_log (Real.exp_pos 1) h1000
        rwa [Real.log_exp] at this
      have hD1 : (1 : ℝ) ≤ D := by
        have := one_le_pow₀ hlog1 (n := 4)
        linarith
      exact Real.sqrt_le_sqrt (by nlinarith)
    linarith
  have hlog1 : (1 : ℝ) ≤ Real.log N := by
    have h1000 : Real.exp 1 ≤ (N : ℝ) := by
      have := Real.exp_one_lt_d9
      have hNR : (10000 : ℝ) ≤ N := by exact_mod_cast hN
      linarith
    have := Real.log_le_log (Real.exp_pos 1) h1000
    rwa [Real.log_exp] at this
  have hT_gt_H : H < T := by
    have hu_lo' : (D : ℝ) / 2 - 1 ≤ (T : ℝ) := by
      have := Nat.lt_floor_add_one u; linarith
    have hH_lt : 4 * Real.sqrt (10 * (D : ℝ) * Real.log N) + 1 < (D : ℝ) / 2 - 1 := by
      have hD1 : (10000 : ℝ) ≤ D := by
        have := one_le_pow₀ hlog1 (n := 4)
        linarith
      have hDlog : 2560 * Real.log N < (D : ℝ) := by
        have : Real.log N ≤ Real.log N ^ 4 := by
          have h3 : (1 : ℝ) ≤ Real.log N ^ 3 := one_le_pow₀ hlog1
          nlinarith
        linarith
      have hsq : (4 * Real.sqrt (10 * (D : ℝ) * Real.log N)) ^ 2 < ((D : ℝ) / 4) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by positivity)]
        nlinarith
      have hlt1 : 4 * Real.sqrt (10 * (D : ℝ) * Real.log N) < (D : ℝ) / 4 := by
        nlinarith [Real.sqrt_nonneg (10 * (D : ℝ) * Real.log N)]
      linarith
    exact_mod_cast (lt_of_le_of_lt hH_le (hH_lt.trans_le hu_lo'))
  have hTH_le : T + H ≤ N ^ 3 := by
    have hT_le : (T : ℝ) ≤ 1000 * ((N : ℝ) + 1) ^ 2 :=
      (Nat.floor_le (by linarith)).trans hu_hi
    have hH_leD : (H : ℝ) ≤ D := by
      have hD1 : (10000 : ℝ) ≤ D := by
        have := one_le_pow₀ hlog1 (n := 4); linarith
      have hDlog : 2560 * Real.log N < (D : ℝ) := by
        have h3 : (1 : ℝ) ≤ Real.log N ^ 3 := one_le_pow₀ hlog1
        have : Real.log N ≤ Real.log N ^ 4 := by nlinarith
        linarith
      have hsq : (4 * Real.sqrt (10 * (D : ℝ) * Real.log N)) ^ 2 < ((D : ℝ) / 4) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by positivity)]; nlinarith
      nlinarith [Real.sqrt_nonneg (10 * (D : ℝ) * Real.log N)]
    have hNR : (10000 : ℝ) ≤ N := by exact_mod_cast hN
    have hDN' : (D : ℝ) ≤ N := by exact_mod_cast hDN
    have hN2 : (1000 : ℝ) * ((N : ℝ) + 1) ^ 2 + N ≤ (N : ℝ) ^ 3 := by
      have hsq : 1000 * ((N : ℝ) + 1) ^ 2 + N ≤ 10000 * (N : ℝ) ^ 2 := by
        nlinarith only [hNR]
      have hcube : 10000 * (N : ℝ) ^ 2 ≤ (N : ℝ) ^ 3 := by
        nlinarith only [hNR, sq_nonneg (N : ℝ)]
      linarith only [hsq, hcube]
    have : ((T + H : ℕ) : ℝ) ≤ (N : ℝ) ^ 3 := by
      push_cast; linarith
    exact_mod_cast this
  have hlogTH : Real.log ((T + H : ℕ) : ℝ) ≤ 3 * Real.log N := by
    have h := Real.log_le_log (by exact_mod_cast (show 0 < T + H by omega))
      (show ((T + H : ℕ) : ℝ) ≤ (N : ℝ) ^ 3 by exact_mod_cast hTH_le)
    rwa [Real.log_pow] at h
  -- Every n ∈ B divides some m ∈ [T - H, T + H], and decomposes as p * r with p ∈ (P, 2P], r ∈ (R, 2R].
  set PP := (Finset.Ioc P (2 * P)).filter Nat.Prime
  set RR := (Finset.Ioc R (2 * R)).filter Nat.Prime
  set Mset := Finset.Icc (T - H) (T + H)
  have hMset_bd : ∑ m ∈ Mset, ((PP.filter (fun p => p ∣ m)).card : ℝ) * ((RR.filter (fun r => r ∣ m)).card : ℝ) ≤
      (3 * Real.log N / Real.log P) *
        (3 * R / Real.log R + 2 * (4 * Real.sqrt (10 * (D : ℝ) * Real.log N) + 1) * (3 / Real.log R)) := by
    have hPdiv : ∀ m ∈ Mset, ((PP.filter (fun p => p ∣ m)).card : ℝ) ≤ 3 * Real.log N / Real.log P := by
      intro m hm
      have hm1 : 1 ≤ m := by have := (Finset.mem_Icc.mp hm).1; omega
      have hm2 : m ≤ T + H := (Finset.mem_Icc.mp hm).2
      have hsub : PP.filter (fun p => p ∣ m) ⊆ (Finset.Icc P m).filter (fun p => Nat.Prime p ∧ p ∣ m) := by
        intro p hp
        obtain ⟨hpPP, hd⟩ := Finset.mem_filter.mp hp
        obtain ⟨hpI, hpr⟩ := Finset.mem_filter.mp hpPP
        exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨(Finset.mem_Ioc.mp hpI).1.le, Nat.le_of_dvd (by omega) hd⟩, hpr, hd⟩
      calc ((PP.filter (fun p => p ∣ m)).card : ℝ)
          ≤ (((Finset.Icc P m).filter (fun p => Nat.Prime p ∧ p ∣ m)).card : ℝ) := by exact_mod_cast Finset.card_le_card hsub
        _ ≤ Real.log m / Real.log P := card_prime_divisors_ge_le hm1 hP
        _ ≤ Real.log ((T + H : ℕ) : ℝ) / Real.log P := by gcongr
        _ ≤ 3 * Real.log N / Real.log P := by gcongr
    calc ∑ m ∈ Mset, ((PP.filter (fun p => p ∣ m)).card : ℝ) * ((RR.filter (fun r => r ∣ m)).card : ℝ)
        ≤ ∑ m ∈ Mset, (3 * Real.log N / Real.log P) * ((RR.filter (fun r => r ∣ m)).card : ℝ) := by
          refine Finset.sum_le_sum fun m hm => by gcongr; exact hPdiv m hm
      _ = (3 * Real.log N / Real.log P) * ∑ m ∈ Mset, ((RR.filter (fun r => r ∣ m)).card : ℝ) := by
          rw [← Finset.mul_sum]
      _ = (3 * Real.log N / Real.log P) * ∑ r ∈ RR, ((Mset.filter (fun m => r ∣ m)).card : ℝ) := by
          congr 1
          have hswap : ∑ m ∈ Mset, (RR.filter (fun r => r ∣ m)).card =
              ∑ r ∈ RR, (Mset.filter (fun m => r ∣ m)).card := by
            simp_rw [Finset.card_filter]
            exact Finset.sum_comm
          exact_mod_cast hswap
      _ ≤ (3 * Real.log N / Real.log P) * ∑ r ∈ RR, (1 + (2 * H : ℝ) / r) := by
          gcongr with r hr
          have hr1 : 1 ≤ r := by
            have := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hr).1).1; omega
          have h := card_multiples_Icc_le_real (T - H) (T + H) r hr1
          have hdiff : ((T + H - (T - H) : ℕ) : ℝ) ≤ 2 * H := by
            have : T + H - (T - H) = 2 * H := by omega
            exact_mod_cast this.le
          refine h.trans ?_
          gcongr
      _ = (3 * Real.log N / Real.log P) * ((RR.card : ℝ) + (2 * H : ℝ) * ∑ r ∈ RR, (r : ℝ)⁻¹) := by
          congr 1
          rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
          congr 1
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun r _ => by ring
      _ ≤ (3 * Real.log N / Real.log P) *
          (3 * R / Real.log R + 2 * (4 * Real.sqrt (10 * (D : ℝ) * Real.log N) + 1) * (3 / Real.log R)) := by
          gcongr
          · exact card_prime_Ioc_le hR
          · exact sum_inv_prime_Ioc_le hR
  have hB_card' : (B.card : ℝ) ≤
      ∑ m ∈ Mset, ((PP.filter (fun p => p ∣ m)).card : ℝ) * ((RR.filter (fun r => r ∣ m)).card : ℝ) := by
    have hcov : B ⊆ (Mset.biUnion fun m => (PP.filter (fun p => p ∣ m) ×ˢ RR.filter (fun r => r ∣ m)).image
        (fun pr => pr.1 * pr.2)) := by
      intro n hn
      obtain ⟨hnD, hn2D, _, hdist, p, r, hp, hr, hP1, hP2, hR1, hR2, hnpr⟩ := hB n hn
      have hn1 : 1 ≤ n := by
        have hD1 : (1 : ℝ) ≤ D := by have := one_le_pow₀ hlog1 (n := 4); linarith
        exact_mod_cast (show (1 : ℝ) ≤ n by linarith [show (D : ℝ) ≤ n by exact_mod_cast hnD])
      obtain ⟨m, hmdiv, hmabs⟩ := exists_near_int_of_distInt_lt (by linarith) hn1 hdist
      have hm_le_H : |(m : ℝ) - T| ≤ H := by
        calc |(m : ℝ) - T| ≤ δ * n + 1 := hmabs
          _ ≤ δ * (2 * D) + 1 := by gcongr; exact_mod_cast hn2D
          _ = 2 * δ * D + 1 := by ring
          _ ≤ H := Nat.le_ceil _
      have hm_mem : m ∈ Mset := by
        simp only [Mset, Finset.mem_Icc]
        have hb := abs_le.mp hm_le_H
        have h1 : T - H ≤ m := by
          have : ((T - H : ℕ) : ℝ) = (T : ℝ) - H := by exact_mod_cast Nat.cast_sub hT_gt_H.le
          exact_mod_cast (by linarith : ((T - H : ℕ) : ℝ) ≤ m)
        have h2 : m ≤ T + H := by exact_mod_cast (by push_cast; linarith : (m : ℝ) ≤ ((T + H : ℕ) : ℝ))
        exact ⟨h1, h2⟩
      rw [Finset.mem_biUnion]
      refine ⟨m, hm_mem, Finset.mem_image.mpr ⟨(p, r), Finset.mem_product.mpr ⟨?_, ?_⟩, hnpr.symm⟩⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hP1, hP2⟩, hp⟩,
          (dvd_mul_right p r).trans (hnpr ▸ hmdiv)⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hR1, hR2⟩, hr⟩,
          (dvd_mul_left r p).trans (hnpr ▸ hmdiv)⟩
    calc (B.card : ℝ)
        ≤ ((Mset.biUnion fun m => (PP.filter (fun p => p ∣ m) ×ˢ RR.filter (fun r => r ∣ m)).image
            (fun pr => pr.1 * pr.2)).card : ℝ) := by exact_mod_cast Finset.card_le_card hcov
      _ ≤ ∑ m ∈ Mset, (((PP.filter (fun p => p ∣ m) ×ˢ RR.filter (fun r => r ∣ m)).image
            (fun pr => pr.1 * pr.2)).card : ℝ) := by exact_mod_cast Finset.card_biUnion_le
      _ ≤ ∑ m ∈ Mset, ((PP.filter (fun p => p ∣ m)).card : ℝ) * ((RR.filter (fun r => r ∣ m)).card : ℝ) := by
          refine Finset.sum_le_sum fun m _ => ?_
          have := Finset.card_image_le (f := fun pr : ℕ × ℕ => pr.1 * pr.2)
            (s := PP.filter (fun p => p ∣ m) ×ˢ RR.filter (fun r => r ∣ m))
          rw [Finset.card_product] at this
          exact_mod_cast this
  calc ∑ n ∈ B, (c n : ℝ) / n
      ≤ ∑ _n ∈ B, Cmax := Finset.sum_le_sum fun n hn => (hB n hn).2.2.1
    _ = Cmax * (B.card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
    _ ≤ Cmax * ((3 * Real.log N / Real.log P) *
          (3 * R / Real.log R + 2 * (4 * Real.sqrt (10 * (D : ℝ) * Real.log N) + 1) * (3 / Real.log R))) := by
        gcongr; exact hB_card'.trans hMset_bd
    _ ≤ Cmax * ((3 * Real.log N / Real.log P) * (3 * Real.log N / Real.log R) +
          (3 * Real.log N / Real.log P) *
            (3 * R / Real.log R + 2 * (4 * Real.sqrt (10 * (D : ℝ) * Real.log N) + 1) * (3 / Real.log R))) := by
        gcongr; exact le_add_of_nonneg_left (by positivity)

/- Section 6: Final proof of `OMA.R_Erdos312_erdos_312_R3_H2_R1.H1` -/

private lemma unbalanced_shell_bad_le
    (N k : ℕ) (C : Multiset ℕ) (S₁ : Finset ℕ) (u : ℝ)
    (hN1000 : 10000 ≤ N) (hlogN_big : 10 ^ 12 ≤ Real.log N)
    (hNexp : Real.exp (Real.exp 10) ≤ (N : ℝ))
    (hS₁ : ∀ n ∈ S₁, n ≤ N ∧ 2 ≤ n ∧ ¬ Nat.Prime n ∧
      (∃ p r : ℕ, Nat.Prime p ∧ Nat.Prime r ∧ n = p * r) ∧
      (∀ p : ℕ, Nat.Prime p → p ∣ n → C.count n < p) ∧
      200 * Real.log N < (n.minFac : ℝ) ∧
      (n.minFac : ℝ) * Real.log N ^ 2 ≤ ((n / n.minFac : ℕ) : ℝ))
    (hshell : ∀ n ∈ S₁, 2 ^ Nat.log 2 n ≤ n ∧ n ≤ 2 * 2 ^ Nat.log 2 n ∧
      10000 * Real.log N ^ 4 ≤ ((2 ^ Nat.log 2 n : ℕ) : ℝ))
    (hk0 : k ≠ 0)
    (hD_big : 10000 * Real.log N ^ 4 ≤ ((2 ^ k : ℕ) : ℝ))
    (hDN : 2 ^ k ≤ N)
    (hu1 : ((2 ^ k : ℕ) : ℝ) / 2 ≤ u) (hu2 : u ≤ 1000 * ((N : ℝ) + 1) ^ 2)
    (hlogN : 0 < Real.log N)
    (hllN : 0 < Real.log (Real.log N)) :
    let D : ℕ := 2 ^ k
    let shell := S₁.filter (fun n => Nat.log 2 n = k)
    let B := shell.filter (fun n : ℕ => distInt (u / (n : ℝ)) < Real.sqrt (10 * Real.log N / D))
    let bk := 12 / (Real.log N * ((k : ℝ) * Real.log 2)) +
      4000 * Real.sqrt (Real.log N) * Real.log (Real.log N) / ((k : ℝ) * Real.log 2)
    ∑ n ∈ B, (C.count n : ℝ) / n ≤ bk := by
  intro D shell B bk
  have hDpos : (0 : ℝ) < D := by simp only [D]; positivity
  have hlogD_eq : Real.log D = (k : ℝ) * Real.log 2 := by
    simp only [D]; push_cast; rw [Real.log_pow]
  have hlogD_pos : 0 < Real.log D := by
    rw [hlogD_eq]; have : 0 < Real.log 2 := Real.log_pos (by norm_num); positivity
  have hD_big' : 10000 * Real.log N ^ 4 ≤ (D : ℝ) := by change 10000 * Real.log N ^ 4 ≤ ((2 ^ k : ℕ) : ℝ); exact hD_big
  set δ : ℝ := Real.sqrt (10 * Real.log N / D)
  set H : ℕ := ⌈2 * δ * D + 1⌉₊
  set T : ℕ := ⌊u⌋₊
  have hH_le : (H : ℝ) ≤ 4 * Real.sqrt (10 * (D : ℝ) * Real.log N) + 1 := by
    have h2δD : 2 * δ * D = 2 * Real.sqrt (10 * (D : ℝ) * Real.log N) := by
      simp only [δ]
      rw [show 10 * (D : ℝ) * Real.log N = (10 * Real.log N / D) * D ^ 2 by field_simp [hDpos.ne'],
        Real.sqrt_mul (by positivity), Real.sqrt_sq hDpos.le]; ring
    have h1 : (H : ℝ) ≤ 2 * δ * D + 1 + 1 := by
      have := Nat.ceil_lt_add_one (by positivity : 0 ≤ 2 * δ * D + 1); linarith
    have hD1 : (1 : ℝ) ≤ D := by
      have h4 := one_le_pow₀ (by linarith only [hlogN_big] : (1 : ℝ) ≤ Real.log N) (n := 4)
      linarith only [hD_big', h4]
    have h2 : 1 ≤ Real.sqrt (10 * (D : ℝ) * Real.log N) := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by nlinarith only [hD1, hlogN_big])
    linarith only [h1, h2δD, h2]
  have hDlog : 2560 * Real.log N < (D : ℝ) := by
    have h3 : (1 : ℝ) ≤ Real.log N ^ 3 := one_le_pow₀ (by linarith only [hlogN_big] : (1 : ℝ) ≤ Real.log N)
    have h4 : Real.log N ≤ Real.log N ^ 4 := by nlinarith only [h3, hlogN]
    linarith only [hD_big', h4, hlogN]
  have hT_gt_H : H < T := by
    have hu1' : (D : ℝ) / 2 ≤ u := by change ((2 ^ k : ℕ) : ℝ) / 2 ≤ u; exact hu1
    have hu_lo' : (D : ℝ) / 2 - 1 ≤ (T : ℝ) := by linarith only [hu1', Nat.lt_floor_add_one u]
    have hsq : (4 * Real.sqrt (10 * (D : ℝ) * Real.log N)) ^ 2 < ((D : ℝ) / 4) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]; nlinarith only [hDlog, hDpos]
    have hlt1 : 4 * Real.sqrt (10 * (D : ℝ) * Real.log N) < (D : ℝ) / 4 := by
      nlinarith only [hsq, Real.sqrt_nonneg (10 * (D : ℝ) * Real.log N), hDpos]
    have hD1 : (10000 : ℝ) ≤ D := by
      have h4 := one_le_pow₀ (by linarith only [hlogN_big] : (1 : ℝ) ≤ Real.log N) (n := 4)
      linarith only [hD_big', h4]
    exact_mod_cast (by linarith only [hH_le, hlt1, hu_lo', hD1] : (H : ℝ) < T)
  have hTH_le : T + H ≤ N ^ 3 := by
    have hT_le : (T : ℝ) ≤ 1000 * ((N : ℝ) + 1) ^ 2 :=
      (Nat.floor_le (by linarith only [hu1, hDpos, show (D : ℝ) = ((2 ^ k : ℕ) : ℝ) from rfl])).trans hu2
    have hH_leD : (H : ℝ) ≤ D := by
      have hD1 : (10000 : ℝ) ≤ D := by
        have h4 := one_le_pow₀ (by linarith only [hlogN_big] : (1 : ℝ) ≤ Real.log N) (n := 4)
        linarith only [hD_big', h4]
      have hsq : (4 * Real.sqrt (10 * (D : ℝ) * Real.log N)) ^ 2 < ((D : ℝ) / 4) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by positivity)]; nlinarith only [hDlog, hDpos]
      nlinarith only [hH_le, hsq, Real.sqrt_nonneg (10 * (D : ℝ) * Real.log N), hD1]
    have hNR : (10000 : ℝ) ≤ N := by exact_mod_cast hN1000
    have hDN' : (D : ℝ) ≤ N := by change ((2 ^ k : ℕ) : ℝ) ≤ N; exact_mod_cast hDN
    have hN2 : (1000 : ℝ) * ((N : ℝ) + 1) ^ 2 + N ≤ (N : ℝ) ^ 3 := by
      have hsq : 1000 * ((N : ℝ) + 1) ^ 2 + N ≤ 10000 * (N : ℝ) ^ 2 := by nlinarith only [hNR]
      have hcube : 10000 * (N : ℝ) ^ 2 ≤ (N : ℝ) ^ 3 := by nlinarith only [hNR, sq_nonneg (N : ℝ)]
      linarith only [hsq, hcube]
    exact_mod_cast (by push_cast; linarith only [hT_le, hH_leD, hDN', hN2] : ((T + H : ℕ) : ℝ) ≤ (N : ℝ) ^ 3)
  set Rlo : ℕ := ⌈Real.sqrt D * Real.log N⌉₊
  set Pmax : ℕ := ⌊Real.sqrt (2 * D) / Real.log N⌋₊
  set Mset := Finset.Icc (T - H) (T + H)
  have hRlo_ge : 2 ≤ Rlo := by
    have hD1 : (1 : ℝ) ≤ D := by have := one_le_pow₀ (by linarith : (1 : ℝ) ≤ Real.log N) (n := 4); linarith
    have h1 : (2 : ℝ) ≤ Real.sqrt D * Real.log N := by
      have : (1 : ℝ) ≤ Real.sqrt D := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hD1
      nlinarith
    exact_mod_cast (h1.trans (Nat.le_ceil _))
  have hlogRlo : Real.log D / 2 ≤ Real.log Rlo := by
    have h1 : Real.sqrt D ≤ (Rlo : ℝ) :=
      (le_mul_of_one_le_right (Real.sqrt_nonneg _) (by linarith : (1 : ℝ) ≤ Real.log N)).trans (Nat.le_ceil _)
    have h := Real.log_le_log (Real.sqrt_pos.mpr hDpos) h1
    rwa [Real.log_sqrt hDpos.le] at h
  have hR_sum : ∀ m ∈ Mset,
      ∑ r ∈ (Finset.Icc Rlo m).filter (fun r => Nat.Prime r ∧ r ∣ m), (r : ℝ)⁻¹ ≤
        6 / (Real.sqrt D * Real.log D) := by
    intro m hm
    have hm1 : 1 ≤ m := by have := (Finset.mem_Icc.mp hm).1; omega
    have hlogm : Real.log m ≤ 3 * Real.log N := by
      have := Real.log_le_log (by exact_mod_cast hm1)
        (show (m : ℝ) ≤ (N : ℝ) ^ 3 by exact_mod_cast (Finset.mem_Icc.mp hm).2.trans hTH_le)
      rwa [Real.log_pow] at this
    calc ∑ r ∈ (Finset.Icc Rlo m).filter (fun r => Nat.Prime r ∧ r ∣ m), (r : ℝ)⁻¹
        ≤ ∑ _r ∈ (Finset.Icc Rlo m).filter (fun r => Nat.Prime r ∧ r ∣ m), (Real.sqrt D * Real.log N)⁻¹ := by
          refine Finset.sum_le_sum fun r hr => inv_anti₀ (by positivity) ?_
          exact (Nat.le_ceil _).trans (by exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp hr).1).1)
      _ = (((Finset.Icc Rlo m).filter (fun r => Nat.Prime r ∧ r ∣ m)).card : ℝ) *
          (Real.sqrt D * Real.log N)⁻¹ := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (Real.log m / Real.log Rlo) * (Real.sqrt D * Real.log N)⁻¹ := by
          gcongr; exact card_prime_divisors_ge_le hm1 hRlo_ge
      _ ≤ (3 * Real.log N / (Real.log D / 2)) * (Real.sqrt D * Real.log N)⁻¹ := by gcongr
      _ = 6 / (Real.sqrt D * Real.log D) := by
          field_simp [hlogN.ne', hlogD_pos.ne', (Real.sqrt_pos.mpr hDpos).ne']; ring
  have hsum_B : ∑ n ∈ B, (C.count n : ℝ) / n ≤
      ∑ m ∈ Mset,
        (∑ p ∈ (Finset.Icc 1 Pmax).filter (fun p => Nat.Prime p ∧ p ∣ m), (1 : ℝ)) *
        (∑ r ∈ (Finset.Icc Rlo m).filter (fun r => Nat.Prime r ∧ r ∣ m), (r : ℝ)⁻¹) := by
    -- Every n ∈ B maps injectively to (n.minFac, n / n.minFac) and hits some m ∈ Mset.
    have hle1 : ∑ n ∈ B, (C.count n : ℝ) / n ≤ ∑ n ∈ B, ((n / n.minFac : ℕ) : ℝ)⁻¹ := by
      refine Finset.sum_le_sum fun n hn => ?_
      have hnS := (Finset.mem_filter.mp (Finset.mem_filter.mp hn).1).1
      obtain ⟨_, hn2, hnp, hsemi, hcnt, _, _⟩ := hS₁ n hnS
      obtain ⟨hp, _, _, hnpr⟩ := semiprime_minFac_decomp ⟨hn2, hnp⟩ hsemi
      have hcp : (C.count n : ℝ) ≤ n.minFac := by
        exact_mod_cast (hcnt n.minFac hp (Nat.minFac_dvd n)).le
      have hne : (n.minFac : ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
      calc (C.count n : ℝ) / n ≤ (n.minFac : ℝ) / ((n.minFac : ℝ) * ((n / n.minFac : ℕ) : ℝ)) := by
            rw [show (n : ℝ) = (n.minFac : ℝ) * ((n / n.minFac : ℕ) : ℝ) by exact_mod_cast hnpr]
            gcongr
        _ = ((n / n.minFac : ℕ) : ℝ)⁻¹ := by field_simp [hne]
    refine hle1.trans ?_
    have hmaps : ∀ n ∈ B, ∃ m ∈ Mset,
        n.minFac ∈ (Finset.Icc 1 Pmax).filter (fun p => Nat.Prime p ∧ p ∣ m) ∧
        n / n.minFac ∈ (Finset.Icc Rlo m).filter (fun r => Nat.Prime r ∧ r ∣ m) := by
      intro n hn
      obtain ⟨hnsh, hdist⟩ := Finset.mem_filter.mp hn
      obtain ⟨hnS, hnk⟩ := Finset.mem_filter.mp hnsh
      obtain ⟨_, hn2, hnp, hsemi, _, _, hunbal⟩ := hS₁ n hnS
      obtain ⟨hp, hr, _, hnpr⟩ := semiprime_minFac_decomp ⟨hn2, hnp⟩ hsemi
      have hs := hshell n hnS; rw [hnk] at hs
      obtain ⟨m, hmdiv, hmabs⟩ := exists_near_int_of_distInt_lt (by linarith) (by omega : 1 ≤ n) hdist
      have hm_le_H : |(m : ℝ) - T| ≤ H := by
        calc |(m : ℝ) - T| ≤ δ * n + 1 := hmabs
          _ ≤ δ * (2 * D) + 1 := by
              linarith only [mul_le_mul_of_nonneg_left (show (n : ℝ) ≤ 2 * D by exact_mod_cast (hs.2.1 : n ≤ 2 * D)) (by positivity : 0 ≤ δ)]
          _ = 2 * δ * D + 1 := by ring
          _ ≤ (H : ℝ) := Nat.le_ceil (2 * δ * D + 1)
      have hm_mem : m ∈ Mset := by
        simp only [Mset, Finset.mem_Icc]
        have hb := abs_le.mp hm_le_H
        have hsub : ((T - H : ℕ) : ℝ) = (T : ℝ) - H := Nat.cast_sub hT_gt_H.le
        have h1 : ((T - H : ℕ) : ℝ) ≤ m := by linarith only [hb.1, hsub]
        have h2 : (m : ℝ) ≤ ((T + H : ℕ) : ℝ) := by rw [Nat.cast_add]; linarith only [hb.2]
        exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩
      have hm1 : 1 ≤ m := by have := (Finset.mem_Icc.mp hm_mem).1; omega
      have hpm : n.minFac ∣ m := (Nat.minFac_dvd n).trans hmdiv
      have hrm : n / n.minFac ∣ m := Nat.dvd_trans (⟨n.minFac, by rw [mul_comm]; exact hnpr⟩ : n / n.minFac ∣ n) hmdiv
      have hr_ge : Rlo ≤ n / n.minFac := by
        refine Nat.ceil_le.mpr ?_
        have hsq : (Real.sqrt D * Real.log N) ^ 2 ≤ ((n / n.minFac : ℕ) : ℝ) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt hDpos.le]
          have h1 : (D : ℝ) ≤ (n.minFac : ℝ) * ((n / n.minFac : ℕ) : ℝ) := by
            rw [← Nat.cast_mul, ← hnpr]; exact_mod_cast (hs.1 : D ≤ n)
          nlinarith only [h1, hunbal, show (0 : ℝ) ≤ (n / n.minFac : ℕ) by positivity]
        exact le_of_pow_le_pow_left₀ (by norm_num : 2 ≠ 0) (by positivity) hsq
      have hp_le : n.minFac ≤ Pmax := by
        refine Nat.le_floor ?_
        rw [le_div_iff₀ hlogN]
        have hsq : ((n.minFac : ℝ) * Real.log N) ^ 2 ≤ (Real.sqrt (2 * D)) ^ 2 := by
          rw [Real.sq_sqrt (by positivity)]
          have h1 : (n.minFac : ℝ) * ((n / n.minFac : ℕ) : ℝ) ≤ 2 * D := by
            rw [← Nat.cast_mul, ← hnpr]; exact_mod_cast (hs.2.1 : n ≤ 2 * D)
          nlinarith only [h1, hunbal, show (0 : ℝ) ≤ (n.minFac : ℝ) by positivity]
        exact le_of_pow_le_pow_left₀ (by norm_num : 2 ≠ 0) (by positivity) hsq
      exact ⟨m, hm_mem,
        Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp.one_lt.le, hp_le⟩, hp, hpm⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hr_ge, Nat.le_of_dvd (by omega) hrm⟩, hr, hrm⟩⟩
    set Big := Mset.biUnion fun m =>
      ((Finset.Icc 1 Pmax).filter (fun p => Nat.Prime p ∧ p ∣ m) ×ˢ
        (Finset.Icc Rlo m).filter (fun r => Nat.Prime r ∧ r ∣ m)).image (fun pr => pr.1 * pr.2)
    have hsubB : B ⊆ Big := by
      intro n hn
      obtain ⟨m, hm, hp, hr⟩ := hmaps n hn
      have hn2 := (hS₁ n (Finset.mem_filter.mp (Finset.mem_filter.mp hn).1).1).2.1
      have hnp := (hS₁ n (Finset.mem_filter.mp (Finset.mem_filter.mp hn).1).1).2.2.1
      have hsemi := (hS₁ n (Finset.mem_filter.mp (Finset.mem_filter.mp hn).1).1).2.2.2.1
      exact Finset.mem_biUnion.mpr ⟨m, hm, Finset.mem_image.mpr
        ⟨(n.minFac, n / n.minFac), Finset.mem_product.mpr ⟨hp, hr⟩,
          (semiprime_minFac_decomp ⟨hn2, hnp⟩ hsemi).2.2.2.symm⟩⟩
    have hsum_big : ∑ n ∈ B, ((n / n.minFac : ℕ) : ℝ)⁻¹ ≤
        ∑ m ∈ Mset, ∑ pr ∈ ((Finset.Icc 1 Pmax).filter (fun p => Nat.Prime p ∧ p ∣ m) ×ˢ
          (Finset.Icc Rlo m).filter (fun r => Nat.Prime r ∧ r ∣ m)), (pr.2 : ℝ)⁻¹ := by
      -- Map each n ∈ B to a single (m, (n.minFac, n/n.minFac)) via Classical.choose
      let mf : ℕ → ℕ := fun n => if hn : n ∈ B then Classical.choose (hmaps n hn) else 0
      have hinj : ∀ x ∈ B, ∀ y ∈ B,
          (mf x, (x.minFac, x / x.minFac)) = (mf y, (y.minFac, y / y.minFac)) → x = y := by
        intro x hx y hy heq
        have hx1 := (semiprime_minFac_decomp
          ⟨(hS₁ x (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1).2.1,
           (hS₁ x (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1).2.2.1⟩
          (hS₁ x (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1).2.2.2.1).2.2.2
        have hy1 := (semiprime_minFac_decomp
          ⟨(hS₁ y (Finset.mem_filter.mp (Finset.mem_filter.mp hy).1).1).2.1,
           (hS₁ y (Finset.mem_filter.mp (Finset.mem_filter.mp hy).1).1).2.2.1⟩
          (hS₁ y (Finset.mem_filter.mp (Finset.mem_filter.mp hy).1).1).2.2.2.1).2.2.2
        have h12 : x.minFac * (x / x.minFac) = y.minFac * (y / y.minFac) :=
          congrArg (fun p : ℕ × ℕ => p.1 * p.2) (congrArg Prod.snd heq)
        exact hx1.trans (h12.trans hy1.symm)
      set Tset := Mset.sigma fun m =>
        ((Finset.Icc 1 Pmax).filter (fun p => Nat.Prime p ∧ p ∣ m) ×ˢ
          (Finset.Icc Rlo m).filter (fun r => Nat.Prime r ∧ r ∣ m))
      calc ∑ n ∈ B, ((n / n.minFac : ℕ) : ℝ)⁻¹
          = ∑ x ∈ B.image (fun n => (⟨mf n, (n.minFac, n / n.minFac)⟩ : Σ m : ℕ, ℕ × ℕ)),
              (x.2.2 : ℝ)⁻¹ := by
            symm
            refine Finset.sum_image fun x hx y hy heq => hinj x hx y hy ?_
            have h1 := congrArg Sigma.fst heq
            have h2 := congrArg Sigma.snd heq
            exact Prod.ext h1 h2
        _ ≤ ∑ x ∈ Tset, (x.2.2 : ℝ)⁻¹ := by
            refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
            intro x hx
            obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hx
            have hspec := Classical.choose_spec (hmaps n hn)
            simp only [Tset, mf, dif_pos hn, Finset.mem_sigma, Finset.mem_product]
            exact ⟨hspec.1, hspec.2.1, hspec.2.2⟩
        _ = ∑ m ∈ Mset, ∑ pr ∈ ((Finset.Icc 1 Pmax).filter (fun p => Nat.Prime p ∧ p ∣ m) ×ˢ
              (Finset.Icc Rlo m).filter (fun r => Nat.Prime r ∧ r ∣ m)), (pr.2 : ℝ)⁻¹ :=
            Finset.sum_sigma _ _ _
    refine hsum_big.trans_eq (Finset.sum_congr rfl fun m _ => ?_)
    rw [Finset.sum_product, Finset.sum_mul]
    simp only [one_mul]
  refine hsum_B.trans ?_
  calc ∑ m ∈ Mset, (∑ p ∈ (Finset.Icc 1 Pmax).filter (fun p => Nat.Prime p ∧ p ∣ m), (1 : ℝ)) *
        (∑ r ∈ (Finset.Icc Rlo m).filter (fun r => Nat.Prime r ∧ r ∣ m), (r : ℝ)⁻¹)
      ≤ ∑ m ∈ Mset, (∑ p ∈ (Finset.Icc 1 Pmax).filter (fun p => Nat.Prime p ∧ p ∣ m), (1 : ℝ)) *
        (6 / (Real.sqrt D * Real.log D)) := by
          refine Finset.sum_le_sum fun m hm => by gcongr; exact hR_sum m hm
    _ = (6 / (Real.sqrt D * Real.log D)) *
        ∑ m ∈ Mset, (((Finset.Icc 1 Pmax).filter Nat.Prime).filter (fun p => p ∣ m)).card := by
          rw [← Finset.sum_mul, mul_comm]
          refine congrArg (fun z => (6 / (Real.sqrt D * Real.log D)) * z) ?_
          push_cast; refine Finset.sum_congr rfl fun m _ => ?_
          simp [Finset.filter_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    _ = (6 / (Real.sqrt D * Real.log D)) *
        ∑ p ∈ (Finset.Icc 1 Pmax).filter Nat.Prime, ((Mset.filter (fun m => p ∣ m)).card : ℝ) := by
          congr 1
          have : ∑ m ∈ Mset, (((Finset.Icc 1 Pmax).filter Nat.Prime).filter (fun p => p ∣ m)).card =
              ∑ p ∈ (Finset.Icc 1 Pmax).filter Nat.Prime, (Mset.filter (fun m => p ∣ m)).card := by
            simp_rw [Finset.card_filter]; exact Finset.sum_comm
          exact_mod_cast this
    _ ≤ (6 / (Real.sqrt D * Real.log D)) *
        ∑ p ∈ (Finset.Icc 1 Pmax).filter Nat.Prime, (1 + (2 * H : ℝ) / p) := by
          gcongr with p hp
          have hp1 : 1 ≤ p := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).1
          have h := card_multiples_Icc_le_real (T - H) (T + H) p hp1
          have : ((T + H - (T - H) : ℕ) : ℝ) = 2 * H := by exact_mod_cast (show T + H - (T - H) = 2 * H by omega)
          rwa [this] at h
    _ = (6 / (Real.sqrt D * Real.log D)) *
        (((Finset.Icc 1 Pmax).filter Nat.Prime).card +
          (2 * H : ℝ) * ∑ p ∈ (Finset.Icc 1 Pmax).filter Nat.Prime, (p : ℝ)⁻¹) := by
          congr 1
          rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one, Finset.mul_sum]
          refine congrArg _ (Finset.sum_congr rfl fun _ _ => by ring)
    _ ≤ (6 / (Real.sqrt D * Real.log D)) *
        (Real.sqrt (2 * D) / Real.log N +
          2 * (4 * Real.sqrt (10 * (D : ℝ) * Real.log N) + 1) * (10 * Real.log (Real.log N))) := by
          gcongr
          · calc (((Finset.Icc 1 Pmax).filter Nat.Prime).card : ℝ)
                ≤ ((Finset.Icc 1 Pmax).card : ℝ) := by exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)
              _ = Pmax := by simp
              _ ≤ Real.sqrt (2 * D) / Real.log N := Nat.floor_le (by positivity)
          · have hPsub : (Finset.Icc 1 Pmax).filter Nat.Prime ⊆ (Finset.Icc 1 N).filter Nat.Prime := by
              refine Finset.filter_subset_filter _ (Finset.Icc_subset_Icc_right ?_)
              have : (Pmax : ℝ) ≤ Real.sqrt (2 * D) / Real.log N := Nat.floor_le (by positivity)
              have hDN' : (D : ℝ) ≤ N := by change ((2 ^ k : ℕ) : ℝ) ≤ N; exact_mod_cast hDN
              have hNR : (10000 : ℝ) ≤ N := by exact_mod_cast hN1000
              have : (Pmax : ℝ) ≤ N := this.trans (by
                rw [div_le_iff₀ hlogN]
                have hsq : (Real.sqrt (2 * D)) ^ 2 ≤ ((N : ℝ) * Real.log N) ^ 2 := by
                  rw [Real.sq_sqrt (by positivity)]
                  have hN2 : 2 * (N : ℝ) ≤ (N : ℝ) ^ 2 * Real.log N ^ 2 := by
                    have hl1 : (1 : ℝ) ≤ Real.log N ^ 2 := by nlinarith only [hlogN_big]
                    nlinarith only [hNR, hl1]
                  nlinarith only [hDN', hN2]
                exact le_of_pow_le_pow_left₀ (by norm_num : 2 ≠ 0) (by positivity) hsq)
              exact_mod_cast this
            exact (Finset.sum_le_sum_of_subset_of_nonneg hPsub fun _ _ _ => by positivity).trans
              (sum_inv_prime_le_15 N hNexp)
    _ ≤ bk := by
          simp only [bk, ← hlogD_eq]
          have hsq2 : Real.sqrt (2 * D) ≤ 2 * Real.sqrt D := by
            rw [Real.sqrt_mul (by norm_num)]
            have : Real.sqrt 2 ≤ 2 := by rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]; exact Real.sqrt_le_sqrt (by norm_num)
            nlinarith [Real.sqrt_nonneg D]
          have hsq10 : Real.sqrt (10 * (D : ℝ) * Real.log N) ≤ 4 * Real.sqrt D * Real.sqrt (Real.log N) := by
            rw [show 10 * (D : ℝ) * Real.log N = 10 * ((D : ℝ) * Real.log N) by ring,
              Real.sqrt_mul (by norm_num), Real.sqrt_mul hDpos.le]
            have hs10 : Real.sqrt 10 ≤ 4 := by rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4)]; exact Real.sqrt_le_sqrt (by norm_num)
            have hm := mul_le_mul_of_nonneg_right hs10 (mul_nonneg (Real.sqrt_nonneg D) (Real.sqrt_nonneg (Real.log N)))
            linarith only [hm]
          have h1_le : (1 : ℝ) ≤ Real.sqrt (10 * (D : ℝ) * Real.log N) := by
            rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by nlinarith)
          have hH_s : 4 * Real.sqrt (10 * (D : ℝ) * Real.log N) + 1 ≤ 20 * Real.sqrt D * Real.sqrt (Real.log N) := by
            linarith
          calc (6 / (Real.sqrt D * Real.log D)) *
                (Real.sqrt (2 * D) / Real.log N +
                  2 * (4 * Real.sqrt (10 * (D : ℝ) * Real.log N) + 1) * (10 * Real.log (Real.log N)))
              ≤ (6 / (Real.sqrt D * Real.log D)) *
                (2 * Real.sqrt D / Real.log N +
                  2 * (20 * Real.sqrt D * Real.sqrt (Real.log N)) * (10 * Real.log (Real.log N))) := by gcongr
            _ = 12 / (Real.log N * Real.log D) +
                2400 * Real.sqrt (Real.log N) * Real.log (Real.log N) / Real.log D := by
                field_simp [(Real.sqrt_pos.mpr hDpos).ne', hlogD_pos.ne', hlogN.ne']; ring
            _ ≤ 12 / (Real.log N * Real.log D) +
                4000 * Real.sqrt (Real.log N) * Real.log (Real.log N) / Real.log D := by gcongr; norm_num

private lemma exists_from_unbalanced'
    (N : ℕ) (hN1000 : 10000 ≤ N)
    (hlogN_big : 10 ^ 12 ≤ Real.log N)
    (hllN_ge : 1000 ≤ Real.log (Real.log N))
    (hNexp : Real.exp (Real.exp 10) ≤ N)
    (hsq_ll : Real.sqrt (Real.log N) * Real.log (Real.log N) ^ 2 ≤ Real.log N / 10000)
    (C : Multiset ℕ) (S₁ : Finset ℕ) (hS₁_sub : S₁ ⊆ C.toFinset)
    (hS₁ : ∀ n ∈ S₁, n ≤ N ∧ 2 ≤ n ∧ ¬ Nat.Prime n ∧
      (∃ p r : ℕ, Nat.Prime p ∧ Nat.Prime r ∧ n = p * r) ∧
      (∀ p : ℕ, Nat.Prime p → p ∣ n → C.count n < p) ∧
      200 * Real.log N < (n.minFac : ℝ) ∧
      (n.minFac : ℝ) * Real.log N ^ 2 ≤ ((n / n.minFac : ℕ) : ℝ))
    (hm₁ : 1000 * Real.log N < ∑ n ∈ S₁, (C.count n : ℝ) / n) :
    ∃ T ≤ C, 1 - ((N : ℝ) + 1)⁻¹ < mass T ∧ mass T ≤ 1 := by
  have hlogN : 0 < Real.log N := by linarith
  have hllN : 0 < Real.log (Real.log N) := by linarith
  set M := Nat.log 2 N
  have hshell : ∀ n ∈ S₁, 2 ^ (Nat.log 2 n) ≤ n ∧ n ≤ 2 * 2 ^ (Nat.log 2 n) ∧
      10000 * Real.log N ^ 4 ≤ ((2 ^ (Nat.log 2 n) : ℕ) : ℝ) ∧ Nat.log 2 n ≤ M := by
    intro n hn
    obtain ⟨hnN, hn2, hnp, hsemi, _, hplo, hunbal⟩ := hS₁ n hn
    obtain ⟨_, _, _, hnpr⟩ := semiprime_minFac_decomp ⟨hn2, hnp⟩ hsemi
    set k := Nat.log 2 n
    have hlo : 2 ^ k ≤ n := Nat.pow_log_le_self 2 (by omega)
    have hlt : n < 2 ^ (k + 1) := Nat.lt_pow_succ_log_self (by norm_num) n
    have hn_ge : 40000 * Real.log N ^ 4 ≤ (n : ℝ) := by
      have : (n : ℝ) = (n.minFac : ℝ) * ((n / n.minFac : ℕ) : ℝ) := by exact_mod_cast hnpr
      have hp0 : (0 : ℝ) ≤ n.minFac := Nat.cast_nonneg _
      have hpsq : (200 * Real.log N) ^ 2 ≤ (n.minFac : ℝ) ^ 2 := by nlinarith only [hplo, hlogN, hp0]
      have hl2 : 0 ≤ Real.log N ^ 2 := sq_nonneg _
      have hpr1 : (n.minFac : ℝ) ^ 2 * Real.log N ^ 2 ≤ (n.minFac : ℝ) * ((n / n.minFac : ℕ) : ℝ) := by
        nlinarith only [hunbal, hp0]
      have hpr2 : (200 * Real.log N) ^ 2 * Real.log N ^ 2 ≤ (n.minFac : ℝ) ^ 2 * Real.log N ^ 2 := by
        exact mul_le_mul_of_nonneg_right hpsq hl2
      linarith only [this, hpr1, hpr2, show (200 * Real.log N) ^ 2 * Real.log N ^ 2 = 40000 * Real.log N ^ 4 by ring]
    have hD_ge : 20000 * Real.log N ^ 4 ≤ ((2 ^ k : ℕ) : ℝ) := by
      have : (n : ℝ) ≤ 2 * ((2 ^ k : ℕ) : ℝ) := by
        exact_mod_cast (by rw [pow_succ'] at hlt; omega : n ≤ 2 * 2 ^ k)
      linarith
    exact ⟨hlo, by rw [pow_succ'] at hlt; omega, by linarith, Nat.log_mono_right hnN⟩
  set shell := fun k : ℕ => S₁.filter (fun n => Nat.log 2 n = k)
  set bk : ℕ → ℝ := fun k =>
    if k = 0 then 0 else
      12 / (Real.log N * ((k : ℝ) * Real.log 2)) +
      4000 * Real.sqrt (Real.log N) * Real.log (Real.log N) / ((k : ℝ) * Real.log 2)
  have hsum_bk : ∑ k ∈ Finset.Icc 1 M, (100 + 2 * bk k) < ∑ k ∈ Finset.Icc 1 M, ∑ n ∈ shell k, (C.count n : ℝ) / n := by
    have hpart : ∑ k ∈ Finset.Icc 1 M, ∑ n ∈ shell k, (C.count n : ℝ) / n =
        ∑ n ∈ S₁, (C.count n : ℝ) / n := by
      rw [← Finset.sum_biUnion]
      · refine Finset.sum_congr ?_ fun _ _ => rfl
        ext n; simp only [Finset.mem_biUnion, Finset.mem_Icc, shell, Finset.mem_filter]
        constructor
        · rintro ⟨_, _, hn, _⟩; exact hn
        · intro hn
          have hk := hshell n hn
          have hk1 : 1 ≤ Nat.log 2 n := by
            by_contra h0
            have hkz : Nat.log 2 n = 0 := by omega
            have h1 := hk.2.2.1; rw [hkz] at h1; norm_num at h1
            have h4 : (1 : ℝ) ≤ Real.log N ^ 4 := one_le_pow₀ (by linarith only [hlogN_big] : (1 : ℝ) ≤ Real.log N)
            linarith only [h1, h4]
          exact ⟨Nat.log 2 n, ⟨hk1, hk.2.2.2⟩, hn, rfl⟩
      · intro k₁ _ k₂ _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro n h1 h2
        exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
    rw [hpart]
    have hM_le : (M : ℝ) ≤ Real.log N / Real.log 2 := by
      have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
      rw [le_div_iff₀ hlog2]
      have hpow : (2 : ℝ) ^ M ≤ N := by exact_mod_cast Nat.pow_log_le_self 2 (by omega)
      have := Real.log_le_log (by positivity) hpow
      rwa [Real.log_pow] at this
    have hharm_M : (harmonic M : ℝ) ≤ 2 * Real.log (Real.log N) := by
      have hM1 : 1 ≤ M := Nat.le_log_of_pow_le (by norm_num) (by omega)
      have h1 : (harmonic M : ℝ) ≤ 1 + Real.log M := by
        simpa only [Nat.floor_natCast] using harmonic_floor_le_one_add_log (M : ℝ) (by exact_mod_cast hM1)
      have hlog2 : 0.69 < Real.log 2 := by linarith [Real.log_two_gt_d9]
      have h2 : Real.log M ≤ Real.log (Real.log N) + 1 := by
        calc Real.log M ≤ Real.log (Real.log N / Real.log 2) :=
              Real.log_le_log (by exact_mod_cast (show 0 < M by omega)) hM_le
          _ = Real.log (Real.log N) - Real.log (Real.log 2) := Real.log_div hlogN.ne' (by linarith)
          _ ≤ Real.log (Real.log N) + 1 := by
              have : Real.exp (-1 : ℝ) ≤ Real.log 2 := by
                have he : (2.6 : ℝ) ≤ Real.exp 1 := by
                  have := Real.sum_le_exp_of_nonneg zero_le_one 4
                  norm_num [Finset.sum_range_succ, Nat.factorial] at this; linarith
                rw [Real.exp_neg]
                have : (Real.exp 1)⁻¹ ≤ (2.6 : ℝ)⁻¹ := inv_anti₀ (by norm_num) he
                linarith [Real.log_two_gt_d9]
              have := Real.log_le_log (Real.exp_pos _) this; rw [Real.log_exp] at this; linarith
      linarith
    have hlhs : ∑ k ∈ Finset.Icc 1 M, (100 + 2 * bk k) ≤ 1000 * Real.log N := by
      rw [Finset.sum_add_distrib, Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
      have hlog2 : 0.69 < Real.log 2 := by linarith [Real.log_two_gt_d9]
      have h1 : ((M + 1 - 1 : ℕ) : ℝ) * 100 ≤ 150 * Real.log N := by
        simp only [Nat.add_sub_cancel]
        have hM1 : (M : ℝ) ≤ Real.log N / 0.69 := hM_le.trans (div_le_div_of_nonneg_left hlogN.le (by norm_num) hlog2.le)
        have hM2 : (M : ℝ) * 100 ≤ (Real.log N / 0.69) * 100 := by linarith only [hM1]
        have hM3 : (Real.log N / 0.69) * 100 ≤ 150 * Real.log N := by
          rw [div_mul_eq_mul_div, div_le_iff₀ (by norm_num : (0 : ℝ) < 0.69)]
          linarith only [hlogN]
        linarith only [hM2, hM3]
      have h2 : ∑ k ∈ Finset.Icc 1 M, 2 * bk k ≤ 500 * Real.log N := by
        have hbk_eq : ∑ k ∈ Finset.Icc 1 M, 2 * bk k =
            (24 / (Real.log N * Real.log 2) +
              8000 * Real.sqrt (Real.log N) * Real.log (Real.log N) / Real.log 2) *
            (harmonic M : ℝ) := by
          simp only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast, Finset.mul_sum]
          refine Finset.sum_congr rfl fun k hk => ?_
          have hk0 : k ≠ 0 := by have := (Finset.mem_Icc.mp hk).1; omega
          simp only [bk, if_neg hk0]
          field_simp [hlogN.ne', (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne']
          ring
        rw [hbk_eq]
        have hharm_nn : 0 ≤ (harmonic M : ℝ) := by
          simp only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]
          exact Finset.sum_nonneg fun _ _ => by positivity
        have hc1 : 24 / (Real.log N * Real.log 2) * (harmonic M : ℝ) ≤ Real.log N := by
          have hfr : 24 / (Real.log N * Real.log 2) ≤ 1 := by
            rw [div_le_one (by positivity)]; nlinarith only [hlogN_big, hlog2]
          have hm1 : 24 / (Real.log N * Real.log 2) * (harmonic M : ℝ) ≤ 1 * (harmonic M : ℝ) :=
            mul_le_mul_of_nonneg_right hfr hharm_nn
          have hll_half : 2 * Real.log (Real.log N) ≤ Real.log N := by
            have h := Real.log_le_sub_one_of_pos (show 0 < Real.log N / 2 by linarith only [hlogN])
            rw [Real.log_div hlogN.ne' (by norm_num)] at h
            linarith only [h, Real.log_two_lt_d9, hlogN_big]
          linarith only [hm1, hharm_M, hll_half]
        have hc2 : 8000 * Real.sqrt (Real.log N) * Real.log (Real.log N) / Real.log 2 *
            (harmonic M : ℝ) ≤ 400 * Real.log N := by
          calc 8000 * Real.sqrt (Real.log N) * Real.log (Real.log N) / Real.log 2 * (harmonic M : ℝ)
              ≤ 8000 * Real.sqrt (Real.log N) * Real.log (Real.log N) / 0.69 * (2 * Real.log (Real.log N)) := by gcongr
            _ = (16000 / 0.69) * (Real.sqrt (Real.log N) * Real.log (Real.log N) ^ 2) := by ring
            _ ≤ 24000 * (Real.log N / 10000) := by gcongr; norm_num
            _ ≤ 400 * Real.log N := by linarith
        linarith
      linarith
    linarith
  have hex : ∃ k ∈ Finset.Icc 1 M, 100 + 2 * bk k < ∑ n ∈ shell k, (C.count n : ℝ) / n := by
    by_contra h
    push Not at h
    linarith [Finset.sum_le_sum h]
  obtain ⟨k, hkM, hkmass⟩ := hex
  have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hkM).1
  set D := 2 ^ k
  have hDN : D ≤ N := Nat.pow_le_pow_right (by norm_num) (Finset.mem_Icc.mp hkM).2 |> fun h =>
    h.trans (Nat.pow_log_le_self 2 (by omega))
  have hne_shell : (shell k).Nonempty := by
    by_contra he; rw [Finset.not_nonempty_iff_eq_empty] at he
    simp only [he, Finset.sum_empty] at hkmass
    have : 0 ≤ bk k := by simp only [bk, if_neg (by omega : k ≠ 0)]; positivity
    linarith
  obtain ⟨n₀, hn₀⟩ := hne_shell
  have hD_big : 10000 * Real.log N ^ 4 ≤ (D : ℝ) := by
    have := (hshell n₀ (Finset.mem_filter.mp hn₀).1).2.2.1
    rwa [(Finset.mem_filter.mp hn₀).2] at this
  have hDpos : (0 : ℝ) < D := by
    have : (0 : ℝ) < 10000 * Real.log N ^ 4 := by positivity
    linarith
  have hlogD_eq : Real.log D = (k : ℝ) * Real.log 2 := by
    simp only [D]; push_cast; rw [Real.log_pow]
  have hlogD_pos : 0 < Real.log D := by
    rw [hlogD_eq]; have : 0 < Real.log 2 := Real.log_pos (by norm_num); positivity
  have hbk_nonneg : 0 ≤ bk k := by simp only [bk, if_neg (by omega : k ≠ 0)]; positivity
  -- Apply Engine 1 to shell k
  obtain ⟨b, hb_le, hlo, hhi⟩ := exists_sub_of_bernoulli_good N D (by omega) hD_big hDN
    (shell k) (fun n => C.count n)
    (fun n hn => by
      obtain ⟨hnS, hnk⟩ := Finset.mem_filter.mp hn
      have hs := hshell n hnS
      rw [hnk] at hs
      have hcnt : 1 ≤ C.count n := Multiset.count_pos.mpr (Multiset.mem_toFinset.mp (hS₁_sub hnS))
      exact ⟨hs.1, hs.2.1, hcnt⟩)
    (by linarith)
    (fun u hu1 hu2 => by
      set B := (shell k).filter (fun n : ℕ => distInt (u / (n : ℝ)) < Real.sqrt (10 * Real.log N / D))
      -- Bound ∑ n ∈ B, c_n / n ≤ bk k directly!
      have hB_le : ∑ n ∈ B, (C.count n : ℝ) / n ≤ bk k := by
        have h := unbalanced_shell_bad_le N k C S₁ u hN1000 hlogN_big hNexp hS₁
          (fun n hn => let hx := hshell n hn; ⟨hx.1, hx.2.1, hx.2.2.1⟩) (by omega) hD_big hDN hu1 hu2 hlogN hllN
        dsimp only at h
        simpa only [B, shell, D, bk, if_neg (by omega : k ≠ 0), Nat.cast_pow, Nat.cast_ofNat] using h
      linarith
    ) hlogN_big
  obtain ⟨T, hTle, hTmass⟩ := submultiset_of_counts C (shell k) b hb_le
  exact ⟨T, hTle, by rwa [hTmass], by rwa [hTmass]⟩

private lemma exists_from_balanced_box_family
    (N : ℕ) (hN1000 : 10000 ≤ N)
    (hlogN_big : 10 ^ 12 ≤ Real.log N)
    (hllN_ge : 1000 ≤ Real.log (Real.log N))
    (C : Multiset ℕ) (S : Finset ℕ) (hS_sub : S ⊆ C.toFinset)
    (hS : ∀ n ∈ S, n ≤ N ∧ 2 ≤ n ∧ ¬ Nat.Prime n ∧
      (∃ p r : ℕ, Nat.Prime p ∧ Nat.Prime r ∧ n = p * r) ∧
      (∀ p : ℕ, Nat.Prime p → p ∣ n → C.count n < p) ∧
      200 * Real.log N < (n.minFac : ℝ) ∧
      ((n / n.minFac : ℕ) : ℝ) < (n.minFac : ℝ) * Real.log N ^ 2)
    (kmin : ℕ) (hkmin : ∀ n ∈ S, kmin ≤ Nat.log 2 n)
    (hDmin : 10000 * Real.log N ^ 4 ≤ ((2 ^ kmin : ℕ) : ℝ))
    (Kscale : ℝ) (hKscale_pos : 0 < Kscale)
    (hcount_bd : ∀ n ∈ S, (C.count n : ℝ) / n ≤ Kscale / ((n / n.minFac : ℕ) : ℝ))
    (hbound_sum : ∑ k ∈ Finset.Icc kmin (Nat.log 2 N),
      (100 + 2 * (600000 * Kscale * Real.log N * Real.sqrt (Real.log N) * Real.log (Real.log N) / ((k : ℝ) * Real.log 2) ^ 2))
        < ∑ n ∈ S, (C.count n : ℝ) / n) :
    ∃ T ≤ C, 1 - ((N : ℝ) + 1)⁻¹ < mass T ∧ mass T ≤ 1 := by
  have hlogN : 0 < Real.log N := by linarith
  have hllN : 0 < Real.log (Real.log N) := by linarith
  set M := Nat.log 2 N
  set shell := fun k : ℕ => S.filter (fun n => Nat.log 2 n = k)
  set bk : ℕ → ℝ := fun k =>
    600000 * Kscale * Real.log N * Real.sqrt (Real.log N) * Real.log (Real.log N) / ((k : ℝ) * Real.log 2) ^ 2
  have hpart : ∑ k ∈ Finset.Icc kmin M, ∑ n ∈ shell k, (C.count n : ℝ) / n =
      ∑ n ∈ S, (C.count n : ℝ) / n := by
    rw [← Finset.sum_biUnion]
    · refine Finset.sum_congr ?_ fun _ _ => rfl
      ext n; simp only [Finset.mem_biUnion, Finset.mem_Icc, shell, Finset.mem_filter]
      exact ⟨fun ⟨_, _, hn, _⟩ => hn, fun hn =>
        ⟨Nat.log 2 n, ⟨hkmin n hn, Nat.log_mono_right (hS n hn).1⟩, hn, rfl⟩⟩
    · intro k₁ _ k₂ _ hne
      dsimp only [Function.onFun]; rw [Finset.disjoint_left]
      intro n h1 h2
      exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
  rw [← hpart] at hbound_sum
  have hex : ∃ k ∈ Finset.Icc kmin M, 100 + 2 * bk k < ∑ n ∈ shell k, (C.count n : ℝ) / n := by
    by_contra h; push Not at h; linarith [Finset.sum_le_sum h]
  obtain ⟨k, hkM, hkmass⟩ := hex
  set D := 2 ^ k
  have hk_ge : kmin ≤ k := (Finset.mem_Icc.mp hkM).1
  have hDN : D ≤ N := (Nat.pow_le_pow_right (by norm_num) (Finset.mem_Icc.mp hkM).2).trans
    (Nat.pow_log_le_self 2 (by omega))
  have hD_big : 10000 * Real.log N ^ 4 ≤ (D : ℝ) :=
    hDmin.trans (by exact_mod_cast Nat.pow_le_pow_right (by norm_num) hk_ge)
  have hDpos : (0 : ℝ) < D := by
    have : (0 : ℝ) < 10000 * Real.log N ^ 4 := by positivity
    linarith
  have hlogD_eq : Real.log D = (k : ℝ) * Real.log 2 := by
    simp only [D]; push_cast; rw [Real.log_pow]
  have hlogD_pos : 0 < Real.log D := by
    have hD1 : (1 : ℝ) ≤ Real.log N := by linarith
    have : (2 : ℝ) ≤ D := by have := one_le_pow₀ hD1 (n := 4); linarith
    exact Real.log_pos (by linarith)
  have hbk_nn : 0 ≤ bk k := by positivity
  obtain ⟨b, hb_le, hlo, hhi⟩ := exists_sub_of_bernoulli_good N D (by omega) hD_big hDN
    (shell k) (fun n => C.count n)
    (fun n hn => by
      obtain ⟨hnS, hnk⟩ := Finset.mem_filter.mp hn
      have h1 : D ≤ n := by rw [show D = 2 ^ k from rfl, ← hnk]; exact Nat.pow_log_le_self 2 (by have := (hS n hnS).2.1; omega)
      have h2 : n ≤ 2 * D := by
        have hlt := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) n
        rw [hnk, pow_succ'] at hlt; omega
      exact ⟨h1, h2, Multiset.count_pos.mpr (Multiset.mem_toFinset.mp (hS_sub hnS))⟩)
    (by linarith)
    (fun u hu1 hu2 => by
      set B := (shell k).filter (fun n : ℕ => distInt (u / (n : ℝ)) < Real.sqrt (10 * Real.log N / D))
      have hB_le : ∑ n ∈ B, (C.count n : ℝ) / n ≤ bk k := by
        set rmin : ℕ := ⌈Real.sqrt D⌉₊
        have hlogp_lo : ∀ n ∈ B, Real.log D / 4 ≤ Real.log (n.minFac : ℝ) := by
          intro n hn
          obtain ⟨hnsh, _⟩ := Finset.mem_filter.mp hn
          obtain ⟨hnS, hnk⟩ := Finset.mem_filter.mp hnsh
          obtain ⟨_, hn2, hnp, hsemi, _, hplo, hbal⟩ := hS n hnS
          obtain ⟨hp, _, hpr, hnpr⟩ := semiprime_minFac_decomp ⟨hn2, hnp⟩ hsemi
          have h1 : (D : ℝ) ≤ (n.minFac : ℝ) * ((n / n.minFac : ℕ) : ℝ) := by
            rw [← Nat.cast_mul, ← hnpr, show D = 2 ^ k from rfl, ← hnk]
            exact_mod_cast Nat.pow_log_le_self 2 (by omega)
          have hp4 : (D : ℝ) ≤ (n.minFac : ℝ) ^ 4 := by
            have h2 : (D : ℝ) ≤ (n.minFac : ℝ) ^ 2 * Real.log N ^ 2 := by
              have hp0 : (0 : ℝ) ≤ n.minFac := Nat.cast_nonneg _
              nlinarith only [h1, hbal, hp0]
            have h3 : Real.log N ^ 2 ≤ (n.minFac : ℝ) ^ 2 := by
              have : Real.log N ≤ n.minFac := by linarith only [hplo, hlogN]
              nlinarith only [this, hlogN]
            have : (n.minFac : ℝ) ^ 4 = (n.minFac : ℝ) ^ 2 * (n.minFac : ℝ) ^ 2 := by ring
            nlinarith only [h2, h3, sq_nonneg (n.minFac : ℝ), this]
          have hl := Real.log_le_log hDpos hp4
          rw [Real.log_pow] at hl
          push_cast at hl
          linarith only [hl]
        -- Partition B by a = Nat.log 2 (n.minFac - 1), at most 4 * log (log N) values of a
        set aOf : ℕ → ℕ := fun n => Nat.log 2 (n.minFac - 1)
        set bOf : ℕ → ℕ := fun n => Nat.log 2 (n / n.minFac - 1)
        set abOf : ℕ → ℕ × ℕ := fun n => (aOf n, bOf n)
        set AB := B.image abOf
        have hAB_card : (AB.card : ℝ) ≤ 10 * Real.log (Real.log N) := by
          have hsub_tight : AB ⊆
              (Finset.Icc 0 2 ×ˢ Finset.Icc 0 (Nat.log 2 ⌈Real.log N ^ 2⌉₊ + 1)).image
                (fun ds => ((k - ds.1 - ds.2) / 2, (k - ds.1 - ds.2) / 2 + ds.2)) := by
            intro ab hab
            obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hab
            obtain ⟨hnsh, _⟩ := Finset.mem_filter.mp hn
            obtain ⟨hnS, hnk⟩ := Finset.mem_filter.mp hnsh
            obtain ⟨_, hn2, hnp, hsemi, _, _, hbal⟩ := hS n hnS
            obtain ⟨hp, hr, _, hnpr⟩ := semiprime_minFac_decomp ⟨hn2, hnp⟩ hsemi
            have hDlo : D ≤ n := by rw [show D = 2 ^ k from rfl, ← hnk]; exact Nat.pow_log_le_self 2 (by omega)
            have hDhi : n ≤ 2 * D := by
              have hlt := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) n
              rw [hnk, pow_succ'] at hlt; omega
            have ha_lo : 2 ^ aOf n < n.minFac := by
              have h1 := Nat.pow_log_le_self 2 (show n.minFac - 1 ≠ 0 by have := hp.two_le; omega)
              have h2 := Nat.sub_lt hp.pos one_pos
              exact Nat.lt_of_le_of_lt h1 h2
            have ha_hi : n.minFac ≤ 2 * 2 ^ aOf n := by
              have h1 : n.minFac - 1 < 2 * 2 ^ aOf n := by
                simpa only [pow_succ'] using Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) (n.minFac - 1)
              have h1' := Nat.succ_le_of_lt h1
              rwa [Nat.succ_eq_add_one, Nat.sub_add_cancel hp.pos] at h1'
            have hb_lo : 2 ^ bOf n < n / n.minFac := by
              have h1 := Nat.pow_log_le_self 2 (show n / n.minFac - 1 ≠ 0 by have := hr.two_le; omega)
              have h2 := Nat.sub_lt hr.pos one_pos
              exact Nat.lt_of_le_of_lt h1 h2
            have hb_hi : n / n.minFac ≤ 2 * 2 ^ bOf n := by
              have h1 : n / n.minFac - 1 < 2 * 2 ^ bOf n := by
                simpa only [pow_succ'] using Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) (n / n.minFac - 1)
              have h1' := Nat.succ_le_of_lt h1
              rwa [Nat.succ_eq_add_one, Nat.sub_add_cancel hr.pos] at h1'
            have hab_le : aOf n ≤ bOf n := Nat.log_mono_right (by
              have := (semiprime_minFac_decomp ⟨hn2, hnp⟩ hsemi).2.2.1; omega)
            have hsum_lo : k ≤ aOf n + bOf n + 2 := by
              have : 2 ^ k ≤ 2 ^ (aOf n + bOf n + 2) := by
                calc 2 ^ k = D := rfl
                  _ ≤ n := hDlo
                  _ = n.minFac * (n / n.minFac) := hnpr
                  _ ≤ (2 * 2 ^ aOf n) * (2 * 2 ^ bOf n) := Nat.mul_le_mul ha_hi hb_hi
                  _ = 2 ^ (aOf n + bOf n + 2) := by rw [pow_add, pow_add]; ring
              exact (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).mp this
            have hsum_hi : aOf n + bOf n ≤ k := by
              have : 2 ^ (aOf n + bOf n) < 2 ^ (k + 1) := by
                calc 2 ^ (aOf n + bOf n) = 2 ^ aOf n * 2 ^ bOf n := by rw [pow_add]
                  _ < n.minFac * (n / n.minFac) := Nat.mul_lt_mul_of_lt_of_lt ha_lo hb_lo
                  _ = n := hnpr.symm
                  _ < 2 ^ (k + 1) := by
                      have hlt := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) n
                      rwa [hnk] at hlt
              have := (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).mp this
              omega
            have hdiff : bOf n - aOf n ≤ Nat.log 2 ⌈Real.log N ^ 2⌉₊ + 1 := by
              have hpow : 2 ^ (bOf n - aOf n) < 2 * ⌈Real.log N ^ 2⌉₊ := by
                have h1 : (2 ^ bOf n : ℝ) < (2 * 2 ^ aOf n : ℝ) * Real.log N ^ 2 := by
                  have haR : (n.minFac : ℝ) ≤ 2 * (2 ^ aOf n : ℝ) := by exact_mod_cast ha_hi
                  have hbR : (2 ^ bOf n : ℝ) < ((n / n.minFac : ℕ) : ℝ) := by exact_mod_cast hb_lo
                  nlinarith only [hbal, haR, hbR, sq_nonneg (Real.log N)]
                have h2 : (2 ^ (bOf n - aOf n) : ℝ) < 2 * Real.log N ^ 2 := by
                  have heq : (2 ^ bOf n : ℝ) = (2 ^ aOf n : ℝ) * (2 ^ (bOf n - aOf n) : ℝ) := by
                    rw [← pow_add, Nat.add_sub_cancel' hab_le]
                  rw [heq] at h1
                  have ha_pos : (0 : ℝ) < 2 ^ aOf n := by positivity
                  nlinarith only [h1, ha_pos]
                have hceil : Real.log N ^ 2 ≤ ⌈Real.log N ^ 2⌉₊ := Nat.le_ceil _
                exact_mod_cast (by push_cast; linarith only [h2, hceil] :
                  (2 ^ (bOf n - aOf n) : ℝ) < ((2 * ⌈Real.log N ^ 2⌉₊ : ℕ) : ℝ))
              have hlt := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) ⌈Real.log N ^ 2⌉₊
              have : 2 ^ (bOf n - aOf n) < 2 ^ (Nat.log 2 ⌈Real.log N ^ 2⌉₊ + 2) := by
                calc 2 ^ (bOf n - aOf n) < 2 * ⌈Real.log N ^ 2⌉₊ := hpow
                  _ < 2 * 2 ^ (Nat.log 2 ⌈Real.log N ^ 2⌉₊ + 1) := by omega
                  _ = 2 ^ (Nat.log 2 ⌈Real.log N ^ 2⌉₊ + 2) := by rw [pow_succ', pow_succ']; ring
              have := (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).mp this
              omega
            refine Finset.mem_image.mpr ⟨(k - (aOf n + bOf n), bOf n - aOf n),
              Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩,
                Finset.mem_Icc.mpr ⟨by omega, hdiff⟩⟩, ?_⟩
            refine Prod.ext ?_ ?_
            · change (k - (k - (aOf n + bOf n)) - (bOf n - aOf n)) / 2 = aOf n
              omega
            · change (k - (k - (aOf n + bOf n)) - (bOf n - aOf n)) / 2 + (bOf n - aOf n) = bOf n
              omega
          have hc1 : AB.card ≤ 3 * (Nat.log 2 ⌈Real.log N ^ 2⌉₊ + 2) := by
            calc AB.card ≤ _ := Finset.card_le_card hsub_tight
              _ ≤ _ := Finset.card_image_le
              _ = 3 * (Nat.log 2 ⌈Real.log N ^ 2⌉₊ + 2) := by
                  rw [Finset.card_product, Nat.card_Icc, Nat.card_Icc]; norm_num
          have hlogc : (Nat.log 2 ⌈Real.log N ^ 2⌉₊ : ℝ) ≤ 3 * Real.log (Real.log N) := by
            have hlog2 : 0.69 < Real.log 2 := by linarith only [Real.log_two_gt_d9]
            have hpow : (2 : ℝ) ^ (Nat.log 2 ⌈Real.log N ^ 2⌉₊) ≤ ⌈Real.log N ^ 2⌉₊ := by
              exact_mod_cast Nat.pow_log_le_self 2 (by
                have : 0 < ⌈Real.log N ^ 2⌉₊ := Nat.ceil_pos.mpr (by positivity); omega)
            have hceil : (⌈Real.log N ^ 2⌉₊ : ℝ) ≤ 2 * Real.log N ^ 2 := by
              have hlt := (Nat.ceil_lt_add_one (by positivity : 0 ≤ Real.log N ^ 2)).le
              have hl2 : (1 : ℝ) ≤ Real.log N ^ 2 := one_le_pow₀ (by linarith only [hlogN_big])
              linarith only [hlt, hl2]
            have hl := Real.log_le_log (by positivity) (hpow.trans hceil)
            rw [Real.log_pow, Real.log_mul (by norm_num) (by positivity), Real.log_pow] at hl
            push_cast at hl
            have hll_nn : (0 : ℝ) ≤ Nat.log 2 ⌈Real.log N ^ 2⌉₊ := Nat.cast_nonneg _
            nlinarith only [hl, hlog2, Real.log_two_lt_d9, hll_nn, hllN_ge]
          calc (AB.card : ℝ) ≤ 3 * ((Nat.log 2 ⌈Real.log N ^ 2⌉₊ : ℝ) + 2) := by exact_mod_cast hc1
            _ ≤ 3 * (3 * Real.log (Real.log N) + 2) := by linarith
            _ ≤ 10 * Real.log (Real.log N) := by linarith
        have hbox : ∀ ab ∈ AB,
            ∑ n ∈ B.filter (fun n => abOf n = ab), (C.count n : ℝ) / n ≤
              60000 * Kscale * Real.log N * Real.sqrt (Real.log N) / Real.log D ^ 2 := by
          intro ab hab
          obtain ⟨n₁, hn₁, rfl⟩ := Finset.mem_image.mp hab
          set Bab := B.filter (fun n => abOf n = abOf n₁)
          set P := 2 ^ aOf n₁
          set R := 2 ^ bOf n₁
          have hn₁sh := (Finset.mem_filter.mp hn₁).1
          have hn₁S := (Finset.mem_filter.mp hn₁sh).1
          have hn₁k := (Finset.mem_filter.mp hn₁sh).2
          obtain ⟨_, hn₁2, hnp₁, hsemi₁, _, hplo₁, _⟩ := hS n₁ hn₁S
          obtain ⟨hp₁, hr₁, hpr₁, hnpr₁⟩ := semiprime_minFac_decomp ⟨hn₁2, hnp₁⟩ hsemi₁
          have hP_ge2 : 2 ≤ P := by
            have h1 : 100 * Real.log N < n₁.minFac := by linarith only [hplo₁, hlogN]
            have h2 : n₁.minFac ≤ 2 * P := by
              have hlt : n₁.minFac - 1 < 2 * P := by
                simpa only [pow_succ'] using Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) (n₁.minFac - 1)
              have hlt' := Nat.succ_le_of_lt hlt; rwa [Nat.succ_eq_add_one, Nat.sub_add_cancel hp₁.pos] at hlt'
            have h3 : (100 : ℝ) < (2 * P : ℝ) := by linarith only [h1, hlogN_big, show (n₁.minFac : ℝ) ≤ 2 * P by exact_mod_cast h2]
            exact_mod_cast (by linarith only [h3] : (2 : ℝ) ≤ P)
          have hR_ge2 : 2 ≤ R := by
            have : aOf n₁ ≤ bOf n₁ := Nat.log_mono_right (by omega)
            exact hP_ge2.trans (Nat.pow_le_pow_right (by norm_num) this)
          have hPR_lo : (D : ℝ) / 4 ≤ (P : ℝ) * R := by
            have h1 : D ≤ n₁ := by rw [show D = 2 ^ k from rfl, ← hn₁k]; exact Nat.pow_log_le_self 2 (by omega)
            have h2 : n₁.minFac ≤ 2 * P := by
              have hlt : n₁.minFac - 1 < 2 * P := by
                simpa only [pow_succ'] using Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) (n₁.minFac - 1)
              have hlt' := Nat.succ_le_of_lt hlt; rwa [Nat.succ_eq_add_one, Nat.sub_add_cancel hp₁.pos] at hlt'
            have h3 : n₁ / n₁.minFac ≤ 2 * R := by
              have hlt : n₁ / n₁.minFac - 1 < 2 * R := by
                simpa only [pow_succ'] using Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) (n₁ / n₁.minFac - 1)
              have hlt' := Nat.succ_le_of_lt hlt; rwa [Nat.succ_eq_add_one, Nat.sub_add_cancel hr₁.pos] at hlt'
            have hnat : D ≤ (2 * P) * (2 * R) :=
              calc D ≤ n₁ := h1
                _ = n₁.minFac * (n₁ / n₁.minFac) := hnpr₁
                _ ≤ (2 * P) * (2 * R) := Nat.mul_le_mul h2 h3
            have h4 : (D : ℝ) ≤ (2 * P : ℝ) * (2 * R : ℝ) := by exact_mod_cast hnat
            linarith only [h4]
          have hPR_hi : (P : ℝ) * R ≤ 2 * D := by
            have h1 : n₁ ≤ 2 * D := by
              have hlt := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) n₁
              rw [hn₁k, pow_succ'] at hlt; omega
            have h2 : P < n₁.minFac :=
              Nat.lt_of_le_of_lt (Nat.pow_log_le_self 2 (show n₁.minFac - 1 ≠ 0 by have := hp₁.two_le; omega))
                (Nat.sub_lt hp₁.pos one_pos)
            have h3 : R < n₁ / n₁.minFac :=
              Nat.lt_of_le_of_lt (Nat.pow_log_le_self 2 (show n₁ / n₁.minFac - 1 ≠ 0 by have := hr₁.two_le; omega))
                (Nat.sub_lt hr₁.pos one_pos)
            have hnat : P * R ≤ 2 * D :=
              calc P * R ≤ n₁.minFac * (n₁ / n₁.minFac) := Nat.mul_le_mul h2.le h3.le
                _ = n₁ := hnpr₁.symm
                _ ≤ 2 * D := h1
            exact_mod_cast hnat
          have hR_lo : Real.sqrt D / 2 ≤ R := by
            have hP_le_R : P ≤ R := Nat.pow_le_pow_right (by norm_num) (Nat.log_mono_right (by omega))
            have hR2 : (D : ℝ) / 4 ≤ (R : ℝ) ^ 2 := by
              have hPR' : (P : ℝ) ≤ R := by exact_mod_cast hP_le_R
              nlinarith only [hPR_lo, hPR', show (0 : ℝ) ≤ R by positivity]
            have hsq : (Real.sqrt D / 2) ^ 2 ≤ (R : ℝ) ^ 2 := by
              rw [div_pow, Real.sq_sqrt hDpos.le]; linarith only [hR2]
            exact le_of_pow_le_pow_left₀ (by norm_num : 2 ≠ 0) (Nat.cast_nonneg R) hsq
          have hlogP_ge : Real.log D / 8 ≤ Real.log P := by
            have h2P : Real.log D / 4 ≤ Real.log (2 * P : ℝ) := by
              refine (hlogp_lo n₁ hn₁).trans (Real.log_le_log (by exact_mod_cast hp₁.pos) ?_)
              have hlt : n₁.minFac - 1 < 2 * P := by
                simpa only [pow_succ'] using Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) (n₁.minFac - 1)
              have hlt' := Nat.succ_le_of_lt hlt; rw [Nat.succ_eq_add_one, Nat.sub_add_cancel hp₁.pos] at hlt'
              exact_mod_cast hlt'
            rw [Real.log_mul (by norm_num) (by positivity)] at h2P
            have : Real.log 2 ≤ Real.log P := Real.log_le_log (by norm_num) (by exact_mod_cast hP_ge2)
            linarith only [h2P, this]
          have hlogR_ge : Real.log D / 8 ≤ Real.log R := by
            refine hlogP_ge.trans (Real.log_le_log (by positivity) ?_)
            exact_mod_cast Nat.pow_le_pow_right (by norm_num) (Nat.log_mono_right (by omega))
          have hbd := bad_mass_dyadic_box N D P R hN1000 hP_ge2 hR_ge2 hD_big hDN u hu1 hu2
            Bab (fun n => C.count n) (Kscale / R) (by positivity) (fun n hn => by
              obtain ⟨hnB, hnab⟩ := Finset.mem_filter.mp hn
              obtain ⟨hnsh, hdist⟩ := Finset.mem_filter.mp hnB
              obtain ⟨hnS, hnk⟩ := Finset.mem_filter.mp hnsh
              obtain ⟨_, hn2, hnp, hsemi, _, _, _⟩ := hS n hnS
              obtain ⟨hp, hr, _, hnpr⟩ := semiprime_minFac_decomp ⟨hn2, hnp⟩ hsemi
              have ha_eq : aOf n = aOf n₁ := (Prod.ext_iff.mp hnab).1
              have hb_eq : bOf n = bOf n₁ := (Prod.ext_iff.mp hnab).2
              have hP1 : P < n.minFac := by
                have hlt := Nat.pow_log_le_self 2 (show n.minFac - 1 ≠ 0 by have := hp.two_le; omega)
                rw [show Nat.log 2 (n.minFac - 1) = aOf n₁ from ha_eq] at hlt
                exact Nat.lt_of_le_of_lt hlt (Nat.sub_lt hp.pos one_pos)
              have hP2 : n.minFac ≤ 2 * P := by
                have hlt : n.minFac - 1 < 2 * P := by
                  simpa only [pow_succ', show Nat.log 2 (n.minFac - 1) = aOf n₁ from ha_eq] using
                    Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) (n.minFac - 1)
                have hlt' := Nat.succ_le_of_lt hlt; rwa [Nat.succ_eq_add_one, Nat.sub_add_cancel hp.pos] at hlt'
              have hR1 : R < n / n.minFac := by
                have hlt := Nat.pow_log_le_self 2 (show n / n.minFac - 1 ≠ 0 by have := hr.two_le; omega)
                rw [show Nat.log 2 (n / n.minFac - 1) = bOf n₁ from hb_eq] at hlt
                exact Nat.lt_of_le_of_lt hlt (Nat.sub_lt hr.pos one_pos)
              have hR2 : n / n.minFac ≤ 2 * R := by
                have hlt : n / n.minFac - 1 < 2 * R := by
                  simpa only [pow_succ', show Nat.log 2 (n / n.minFac - 1) = bOf n₁ from hb_eq] using
                    Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) (n / n.minFac - 1)
                have hlt' := Nat.succ_le_of_lt hlt; rwa [Nat.succ_eq_add_one, Nat.sub_add_cancel hr.pos] at hlt'
              have hcb : (C.count n : ℝ) / n ≤ Kscale / R :=
                (hcount_bd n hnS).trans (div_le_div_of_nonneg_left hKscale_pos.le (by positivity) (by exact_mod_cast hR1.le))
              refine ⟨by rw [show D = 2 ^ k from rfl, ← hnk]; exact Nat.pow_log_le_self 2 (by omega),
                by have hlt := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) n; rw [hnk, pow_succ'] at hlt; exact hlt.le,
                hcb, hdist, n.minFac, n / n.minFac, hp, hr, hP1, hP2, hR1, hR2, hnpr⟩)
          refine hbd.trans ?_
          have hlogR_pos : 0 < Real.log R := by linarith only [hlogR_ge, hlogD_pos]
          have hlogP_pos : 0 < Real.log P := by linarith only [hlogP_ge, hlogD_pos]
          have h1 : 3 * Real.log N / Real.log P ≤ 24 * Real.log N / Real.log D := by
            calc 3 * Real.log N / Real.log P ≤ 3 * Real.log N / (Real.log D / 8) := by gcongr
              _ = 24 * Real.log N / Real.log D := by ring
          have h2 : 3 * Real.log N / Real.log R ≤ 24 * Real.log N / Real.log D := by
            calc 3 * Real.log N / Real.log R ≤ 3 * Real.log N / (Real.log D / 8) := by gcongr
              _ = 24 * Real.log N / Real.log D := by ring
          have h3 : 3 / Real.log R ≤ 24 / Real.log D := by
            calc 3 / Real.log R ≤ 3 / (Real.log D / 8) := by gcongr
              _ = 24 / Real.log D := by ring
          have hR_ge_logN : Real.log N ≤ R := by
            have h1' : 200 * Real.log N < n₁.minFac := hplo₁
            have h2' : n₁.minFac ≤ n₁ / n₁.minFac := hpr₁
            have h3' : n₁ / n₁.minFac ≤ 2 * R := by
              have hlt : n₁ / n₁.minFac - 1 < 2 * R := by
                simpa only [pow_succ'] using Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) (n₁ / n₁.minFac - 1)
              have hlt' := Nat.succ_le_of_lt hlt; rwa [Nat.succ_eq_add_one, Nat.sub_add_cancel hr₁.pos] at hlt'
            have h2R : ((n₁ / n₁.minFac : ℕ) : ℝ) ≤ 2 * R := by exact_mod_cast h3'
            have hprR : (n₁.minFac : ℝ) ≤ ((n₁ / n₁.minFac : ℕ) : ℝ) := by exact_mod_cast h2'
            linarith only [h1', hprR, h2R, hlogN]
          have h4 : (Kscale / R) * (3 * Real.log N / Real.log R) ≤ Kscale * (24 / Real.log D) := by
            calc (Kscale / R) * (3 * Real.log N / Real.log R)
                ≤ (Kscale / Real.log N) * (24 * Real.log N / Real.log D) := by gcongr
              _ = Kscale * (24 / Real.log D) := by field_simp [hlogN.ne']
          have h5 : (Kscale / R) * (4 * Real.sqrt (10 * (D : ℝ) * Real.log N) + 1) ≤
              Kscale * (40 * Real.sqrt (Real.log N)) := by
            have hsq10 : Real.sqrt (10 * (D : ℝ) * Real.log N) ≤ 4 * Real.sqrt D * Real.sqrt (Real.log N) := by
              rw [show 10 * (D : ℝ) * Real.log N = 10 * ((D : ℝ) * Real.log N) by ring,
                Real.sqrt_mul (by norm_num), Real.sqrt_mul hDpos.le]
              have hs10 : Real.sqrt 10 ≤ 4 := by
                rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4)]; exact Real.sqrt_le_sqrt (by norm_num)
              have hnn : 0 ≤ Real.sqrt D * Real.sqrt (Real.log N) :=
                mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
              have := mul_le_mul_of_nonneg_right hs10 hnn
              linarith only [this]
            have h1_le : (1 : ℝ) ≤ Real.sqrt D * Real.sqrt (Real.log N) := by
              have hD1 : (1 : ℝ) ≤ D := by
                have := one_le_pow₀ (by linarith only [hlogN_big] : (1 : ℝ) ≤ Real.log N) (n := 4)
                linarith only [hD_big, this]
              have ha : (1 : ℝ) ≤ Real.sqrt D := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hD1
              have hb : (1 : ℝ) ≤ Real.sqrt (Real.log N) := by
                rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by linarith only [hlogN_big])
              exact one_le_mul_of_one_le_of_one_le ha hb
            have htop : 4 * Real.sqrt (10 * (D : ℝ) * Real.log N) + 1 ≤ 20 * Real.sqrt D * Real.sqrt (Real.log N) := by
              linarith only [hsq10, h1_le]
            calc (Kscale / R) * (4 * Real.sqrt (10 * (D : ℝ) * Real.log N) + 1)
                ≤ (Kscale / (Real.sqrt D / 2)) * (20 * Real.sqrt D * Real.sqrt (Real.log N)) := by gcongr
              _ = Kscale * (40 * Real.sqrt (Real.log N)) := by field_simp [(Real.sqrt_pos.mpr hDpos).ne']; ring
          have hsq_ge : (1 : ℝ) ≤ Real.sqrt (Real.log N) := by
            rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by linarith)
          calc (Kscale / R) * ((3 * Real.log N / Real.log P) * (3 * Real.log N / Real.log R) +
                (3 * Real.log N / Real.log P) *
                  (3 * R / Real.log R + 2 * (4 * Real.sqrt (10 * (D : ℝ) * Real.log N) + 1) * (3 / Real.log R)))
              = (3 * Real.log N / Real.log P) * ((Kscale / R) * (3 * Real.log N / Real.log R)) +
                (3 * Real.log N / Real.log P) * (Kscale * (3 / Real.log R)) +
                (3 * Real.log N / Real.log P) * (2 * ((Kscale / R) * (4 * Real.sqrt (10 * (D : ℝ) * Real.log N) + 1)) * (3 / Real.log R)) := by
                  field_simp [(by positivity : (0 : ℝ) < R).ne']; ring
            _ ≤ (24 * Real.log N / Real.log D) * (Kscale * (24 / Real.log D)) +
                (24 * Real.log N / Real.log D) * (Kscale * (24 / Real.log D)) +
                (24 * Real.log N / Real.log D) * (2 * (Kscale * (40 * Real.sqrt (Real.log N))) * (24 / Real.log D)) := by gcongr
            _ = (1152 + 46080 * Real.sqrt (Real.log N)) * (Kscale * Real.log N / Real.log D ^ 2) := by ring
            _ ≤ 60000 * Real.sqrt (Real.log N) * (Kscale * Real.log N / Real.log D ^ 2) := by gcongr; nlinarith
            _ = 60000 * Kscale * Real.log N * Real.sqrt (Real.log N) / Real.log D ^ 2 := by ring
        have hsum_ab : ∑ n ∈ B, (C.count n : ℝ) / n =
            ∑ ab ∈ AB, ∑ n ∈ B.filter (fun n => abOf n = ab), (C.count n : ℝ) / n := by
          rw [← Finset.sum_biUnion]
          · refine Finset.sum_congr ?_ fun _ _ => rfl
            ext n; simp only [Finset.mem_biUnion, Finset.mem_filter, AB, Finset.mem_image]
            exact ⟨fun hn => ⟨abOf n, ⟨n, hn, rfl⟩, hn, rfl⟩, fun ⟨_, _, hn, _⟩ => hn⟩
          · intro a₁ _ a₂ _ hne
            dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro n h1 h2
            exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
        rw [hsum_ab]
        calc ∑ ab ∈ AB, ∑ n ∈ B.filter (fun n => abOf n = ab), (C.count n : ℝ) / n
            ≤ ∑ _ab ∈ AB, (60000 * Kscale * Real.log N * Real.sqrt (Real.log N) / Real.log D ^ 2) :=
              Finset.sum_le_sum hbox
          _ = (AB.card : ℝ) * (60000 * Kscale * Real.log N * Real.sqrt (Real.log N) / Real.log D ^ 2) := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (10 * Real.log (Real.log N)) * (60000 * Kscale * Real.log N * Real.sqrt (Real.log N) / Real.log D ^ 2) := by
              gcongr
          _ = bk k := by simp only [bk, ← hlogD_eq]; ring
      linarith
    ) hlogN_big
  obtain ⟨T, hTle, hTmass⟩ := submultiset_of_counts C (shell k) b hb_le
  exact ⟨T, hTle, by rwa [hTmass], by rwa [hTmass]⟩

private lemma uniform_slice_mu_bd
    (N R dmin dmax : ℕ) (M_I μ σ2 Δmax : ℝ)
    (hlogN_big : 10 ^ 12 ≤ Real.log N)
    (hlogN : 0 < Real.log N)
    (hR_pos : (0 : ℝ) < R)
    (hR_lo : 10 ^ 6 * Real.log N ≤ (2 ^ dmin : ℝ) * R)
    (hR_mix : dmin = dmax ∨ (dmin = 0 ∧ (2 ^ dmax : ℝ) ≤ 2 * Real.log N ^ 2 ∧ 10 ^ 5 * Real.log N ^ 6 ≤ (R : ℝ)))
    (hΔ_eq : Δmax = 1 / ((2 ^ dmin : ℝ) * R))
    (hμ_eq : μ = M_I / 2)
    (hMI_lo : 2 ≤ M_I) (hMI_hi : M_I ≤ 2 + Δmax)
    (hσ2_lo : 1 / (24 * (2 ^ dmax : ℝ) * R) ≤ σ2)
    (hσ2_pos : 0 < σ2)
    (h2dminR_le_N : (2 ^ dmin : ℝ) * R ≤ N) :
    2 * π * (20 * Real.sqrt (Real.log N) / Real.sqrt σ2) *
      |μ - (1 - ((N : ℝ) + 1)⁻¹ / 2)| ≤ π / 3 := by
  have hμ_diff : |μ - (1 - ((N : ℝ) + 1)⁻¹ / 2)| ≤ Δmax := by
    have h1 : 1 ≤ μ := by linarith
    have h2 : μ ≤ 1 + Δmax / 2 := by linarith
    have h3 : ((N : ℝ) + 1)⁻¹ ≤ Δmax := by
      rw [hΔ_eq, one_div]
      have hpos : (0 : ℝ) < (2 ^ dmin : ℝ) * R := by positivity
      exact inv_anti₀ hpos (by linarith only [h2dminR_le_N])
    rw [abs_le]
    constructor <;> linarith only [h1, h2, h3, show 0 ≤ ((N : ℝ) + 1)⁻¹ by positivity]
  have ht0_bd : 20 * Real.sqrt (Real.log N) / Real.sqrt σ2 * Δmax ≤ 1 / 10 := by
    have hsq : (20 * Real.sqrt (Real.log N) * Δmax) ^ 2 ≤ (1 / 10 : ℝ) ^ 2 * σ2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt hlogN.le]
      rcases hR_mix with hd_eq | ⟨hd0, hdmax_le, hR6⟩
      · subst hd_eq
        have h1 : 400 * Real.log N * Δmax ^ 2 ≤ (1 / 10 : ℝ) ^ 2 * (1 / (24 * (2 ^ dmin : ℝ) * R)) := by
          rw [hΔ_eq]
          rw [div_pow, one_pow, mul_div_assoc', mul_one, div_le_iff₀ (by positivity)]
          have hR_lo' : 10 ^ 6 * Real.log N ≤ (2 ^ dmin : ℝ) * R := hR_lo
          calc 400 * Real.log N ≤ (1 / 2400 : ℝ) * ((2 ^ dmin : ℝ) * R) := by linarith only [hR_lo', hlogN]
            _ = (1 / 10 : ℝ) ^ 2 * (1 / (24 * (2 ^ dmin : ℝ) * R)) * ((2 ^ dmin : ℝ) * R) ^ 2 := by
                field_simp [(by positivity : (0 : ℝ) < (2 ^ dmin : ℝ) * R).ne']; ring
        rw [show (20 : ℝ) ^ 2 = 400 by norm_num]
        have h2 := mul_le_mul_of_nonneg_left hσ2_lo (by norm_num : (0 : ℝ) ≤ (1 / 10 : ℝ) ^ 2)
        exact h1.trans h2
      · subst hd0
        have h1 : 400 * Real.log N * Δmax ^ 2 ≤ (1 / 10 : ℝ) ^ 2 * (1 / (24 * (2 ^ dmax : ℝ) * R)) := by
          rw [hΔ_eq]; simp only [pow_zero, one_mul]
          rw [div_pow, one_pow, mul_div_assoc', mul_one, div_le_iff₀ (by positivity)]
          have hbig : 400 * Real.log N * (2400 * (2 ^ dmax : ℝ)) ≤ R := by
            have h1l : (1 : ℝ) ≤ Real.log N := by linarith only [hlogN_big]
            have h2l : (100 : ℝ) ≤ Real.log N ^ 2 := by nlinarith only [hlogN_big]
            have h3l : (100 : ℝ) ≤ Real.log N ^ 3 := by nlinarith only [hlogN_big, h2l]
            have h6l : 100 * Real.log N ^ 3 ≤ Real.log N ^ 6 := by
              have : Real.log N ^ 6 = Real.log N ^ 3 * Real.log N ^ 3 := by ring
              nlinarith only [this, h3l]
            have hprod : 400 * Real.log N * (2400 * (2 ^ dmax : ℝ)) ≤ 1920000 * Real.log N ^ 3 := by
              nlinarith only [hdmax_le, hlogN]
            have hprod2 : 1920000 * Real.log N ^ 3 ≤ 10 ^ 5 * Real.log N ^ 6 := by nlinarith only [h6l, h3l]
            linarith only [hprod, hprod2, hR6]
          calc 400 * Real.log N ≤ R / (2400 * (2 ^ dmax : ℝ)) := (le_div_iff₀ (by positivity)).mpr hbig
            _ = (1 / 10 : ℝ) ^ 2 * (1 / (24 * (2 ^ dmax : ℝ) * R)) * R ^ 2 := by
                field_simp [hR_pos.ne', (by positivity : (0 : ℝ) < 2 ^ dmax).ne']; ring
        rw [show (20 : ℝ) ^ 2 = 400 by norm_num]
        have h2 := mul_le_mul_of_nonneg_left hσ2_lo (by norm_num : (0 : ℝ) ≤ (1 / 10 : ℝ) ^ 2)
        exact h1.trans h2
    have hsq2 : (20 * Real.sqrt (Real.log N) / Real.sqrt σ2 * Δmax) ^ 2 ≤ (1 / 10 : ℝ) ^ 2 := by
      rw [div_mul_eq_mul_div, div_pow, Real.sq_sqrt hσ2_pos.le, div_le_iff₀ hσ2_pos]; exact hsq
    exact le_of_pow_le_pow_left₀ (by norm_num : 2 ≠ 0) (by norm_num : (0 : ℝ) ≤ 1 / 10) hsq2
  calc 2 * π * (20 * Real.sqrt (Real.log N) / Real.sqrt σ2) * |μ - (1 - ((N : ℝ) + 1)⁻¹ / 2)|
      ≤ 2 * π * (20 * Real.sqrt (Real.log N) / Real.sqrt σ2 * Δmax) := by
        rw [mul_assoc]; gcongr
    _ ≤ 2 * π * (1 / 10) := by gcongr
    _ ≤ π / 3 := by linarith only [Real.pi_pos]

private lemma uniform_slice_main_bd
    (N R dmin dmax : ℕ) (σ2 : ℝ)
    (hN1000 : 1000 ≤ N)
    (hlogN_big : 10 ^ 12 ≤ Real.log N)
    (hlogN : 0 < Real.log N)
    (hR_pos : (0 : ℝ) < R)
    (hRN : (R : ℝ) ≤ N)
    (hR_mix : dmin = dmax ∨ (dmin = 0 ∧ (2 ^ dmax : ℝ) ≤ 2 * Real.log N ^ 2 ∧ 10 ^ 5 * Real.log N ^ 6 ≤ (R : ℝ)))
    (hσ2_lo : 1 / (24 * (2 ^ dmax : ℝ) * R) ≤ σ2)
    (h2dminR_le_N : (2 ^ dmin : ℝ) * R ≤ N) :
    π * (((N : ℝ) + 1)⁻¹ / 2) / (16 * Real.sqrt σ2) ≤ 1 / 2 := by
  have hinv_σ : (Real.sqrt σ2)⁻¹ ≤ Real.sqrt (24 * (2 ^ dmax : ℝ) * R) := by
    rw [← Real.sqrt_inv]
    exact Real.sqrt_le_sqrt (by
      have := inv_anti₀ (by positivity) hσ2_lo
      simpa [one_div, inv_inv] using this)
  have hsq_le : Real.sqrt (24 * (2 ^ dmax : ℝ) * R) ≤ 2 * ((N : ℝ) + 1) := by
    rw [← Real.sqrt_sq (by positivity : 0 ≤ 2 * ((N : ℝ) + 1))]
    refine Real.sqrt_le_sqrt ?_
    rcases hR_mix with hd_eq | ⟨hd0, hdmax_le, _⟩
    · subst hd_eq
      have hNR : (1000 : ℝ) ≤ N := by exact_mod_cast hN1000
      have h1 : (2 ^ dmin : ℝ) * R ≤ N := h2dminR_le_N
      nlinarith only [h1, hNR]
    · have hlog_le : Real.log N ^ 2 ≤ N / 100 := by
        have h1 := log_le_eight_rpow (by positivity : (0 : ℝ) < N)
        have h2 : (N : ℝ) ^ (1 / 8 : ℝ) * (N : ℝ) ^ (1 / 8 : ℝ) = (N : ℝ) ^ (1 / 4 : ℝ) := by
          rw [← Real.rpow_add (by positivity)]; norm_num
        have h3 : 64 * (N : ℝ) ^ (1 / 4 : ℝ) ≤ N / 100 := by
          have h4 : (6400 : ℝ) ≤ (N : ℝ) ^ (3 / 4 : ℝ) := by
            have hNR : (10 ^ 20 : ℝ) ≤ N := by
              have h := Real.exp_le_exp.mpr hlogN_big
              rw [Real.exp_log (by positivity : (0 : ℝ) < N)] at h
              have h2 : (10 ^ 20 : ℝ) ≤ Real.exp (10 ^ 12) := by
                have h10 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
                calc (10 ^ 20 : ℝ) ≤ 2 ^ 100 := by norm_num
                  _ ≤ Real.exp 1 ^ 100 := pow_le_pow_left₀ (by norm_num) h10 100
                  _ = Real.exp 100 := by rw [← Real.exp_nat_mul]; norm_num
                  _ ≤ Real.exp (10 ^ 12) := Real.exp_le_exp.mpr (by norm_num)
              exact h2.trans h
            have hpow : (6400 : ℝ) ^ (4 : ℕ) ≤ ((N : ℝ) ^ (3 / 4 : ℝ)) ^ (4 : ℕ) := by
              rw [← Real.rpow_natCast ((N : ℝ) ^ (3 / 4 : ℝ)) 4, ← Real.rpow_mul (by positivity)]
              norm_num
              calc (1677721600000000 : ℝ) ≤ (10 ^ 20 : ℝ) := by norm_num
                _ ≤ (N : ℝ) := hNR
                _ ≤ (N : ℝ) ^ 3 := by
                    have h1N : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
                    nlinarith only [h1N, sq_nonneg (N : ℝ)]
            exact le_of_pow_le_pow_left₀ (by norm_num : 4 ≠ 0) (by positivity) hpow
          calc 64 * (N : ℝ) ^ (1 / 4 : ℝ)
              = (N : ℝ) ^ (1 / 4 : ℝ) * (6400 / 100) := by ring
            _ ≤ (N : ℝ) ^ (1 / 4 : ℝ) * ((N : ℝ) ^ (3 / 4 : ℝ) / 100) := by gcongr
            _ = (N : ℝ) ^ (1 / 4 + 3 / 4 : ℝ) / 100 := by rw [mul_div_assoc', ← Real.rpow_add (by positivity)]
            _ = N / 100 := by norm_num
        have hsq1 : Real.log N ^ 2 ≤ 64 * (N : ℝ) ^ (1 / 4 : ℝ) := by
          rw [← h2]; nlinarith only [h1, hlogN, show (0 : ℝ) ≤ (N : ℝ) ^ (1 / 8 : ℝ) by positivity]
        exact hsq1.trans h3
      have hdm : (2 ^ dmax : ℝ) ≤ 2 * ((N : ℝ) / 100) := by linarith only [hdmax_le, hlog_le]
      nlinarith only [hdm, hRN, show (0 : ℝ) ≤ R by positivity, show (0 : ℝ) ≤ (N : ℝ) by positivity]
  calc π * (((N : ℝ) + 1)⁻¹ / 2) / (16 * Real.sqrt σ2)
      = (π / (32 * ((N : ℝ) + 1))) * (Real.sqrt σ2)⁻¹ := by field_simp [(by positivity : (0 : ℝ) < (N : ℝ) + 1)]; ring
    _ ≤ (π / (32 * ((N : ℝ) + 1))) * (2 * ((N : ℝ) + 1)) :=
        mul_le_mul_of_nonneg_left (hinv_σ.trans hsq_le) (by positivity)
    _ = π / 16 := by field_simp [(by positivity : (0 : ℝ) < (N : ℝ) + 1)]; norm_num
    _ ≤ 1 / 2 := by linarith [Real.pi_lt_d2]

private lemma uniform_slice_range3
    (N R : ℕ) (hN1000 : 1000 ≤ N)
    (hlogN_big : 10 ^ 12 ≤ Real.log N) (hlogN : 0 < Real.log N)
    (C : Multiset ℕ)
    (S : Finset (ℕ × ℕ))
    (dmin dmax : ℕ)
    (hS : ∀ e ∈ S,
      Nat.Prime e.1 ∧ Nat.Prime e.2 ∧ e.1 < e.2 ∧ e.1 * e.2 ≤ N ∧
      R < e.2 ∧ e.2 ≤ 2 * R ∧
      10 ^ 5 < C.count (e.1 * e.2) ∧
      2 ^ (Nat.log 2 (e.1 / C.count (e.1 * e.2))) * C.count (e.1 * e.2) < e.1 ∧
      e.1 < 2 ^ (Nat.log 2 (e.1 / C.count (e.1 * e.2)) + 1) * C.count (e.1 * e.2) ∧
      dmin ≤ Nat.log 2 (e.1 / C.count (e.1 * e.2)) ∧
      Nat.log 2 (e.1 / C.count (e.1 * e.2)) ≤ dmax ∧
      Real.log R / 4 ≤ Real.log e.1)
    (hR_ge_big : 10 ^ 6 * Real.log N ≤ (R : ℝ))
    (hR_lo : 10 ^ 6 * Real.log N ≤ (2 ^ dmin : ℝ) * R)
    (hR_pos : (0 : ℝ) < R) (hR_ge16 : 16 ≤ R) (hR_ge2 : 2 ≤ R)
    (hR_mix : (dmin = dmax) ∨ (dmin = 0 ∧ (2 ^ dmax : ℝ) ≤ 2 * Real.log N ^ 2 ∧
      10 ^ 5 * Real.log N ^ 6 ≤ (R : ℝ)))
    (Rset : Finset ℕ)
    (hgood_r : ∀ r ∈ Rset, ∀ d : ℕ, dmin ≤ d → d ≤ dmax →
      let Mrd := S.filter (fun e => e.2 = r ∧ Nat.log 2 (e.1 / C.count (e.1 * e.2)) = d)
      Mrd.Nonempty → 1000 * Real.log N / Real.log r ≤ ∑ e ∈ Mrd, (C.count (e.1 * e.2) : ℝ) / e.1)
    (SR : Finset ℕ) (hSR_sub : SR ⊆ Rset) (rlast : ℕ)
    (fullI lastAll Blast I : Finset (ℕ × ℕ))
    (hfull_eq : fullI = (SR.erase rlast).biUnion fun r => S.filter (fun e => e.2 = r))
    (hlast_eq : lastAll = S.filter (fun e => e.2 = rlast))
    (hBlast_sub : Blast ⊆ lastAll)
    (hlast_ne : lastAll.Nonempty)
    (hI_eq : I = fullI ∪ Blast)
    (hI_sub : I ⊆ S) (hdisj_IB : Disjoint fullI Blast)
    (hI_card_lo : 2 * (2 ^ dmin : ℝ) * R ≤ I.card)
    (Umid : ℝ) (hUmid_eq : Umid = (2 ^ dmin : ℝ) * R / 4) (hUmid_pos : 0 < Umid)
    (u : ℝ) (hu1 : Umid < u) (hu2 : u ≤ 1000 * ((N : ℝ) + 1) ^ 2) :
    ∏ e ∈ I, |dirichletRatio (C.count (e.1 * e.2) + 1) (u / (e.1 * e.2))| ≤ (N : ℝ) ^ (-100 : ℝ) := by
  set Tmax : ℝ := 1000 * ((N : ℝ) + 1) ^ 2
  set decay : ℝ := (9 / 10 : ℝ) * (1 / (16 * (2 ^ (dmax - dmin) : ℝ))) ^ 2
  have hdecay_pos : 0 < decay := by positivity
  have hdecay_lt_half : decay ≤ 1 / 2 := by
    have : (1 : ℝ) ≤ (2 ^ (dmax - dmin) : ℝ) := by exact_mod_cast Nat.one_le_pow _ _ (by norm_num)
    simp only [decay]
    have : (1 / (16 * (2 ^ (dmax - dmin) : ℝ))) ^ 2 ≤ (1 / 16 : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith only [this])) 2
    linarith
  -- For each e = (p, r) ∈ I, define bad(e) := u / r > 2^(d(e)+3) + 1 ∧ ∃ m ∈ [q_r - 2^(d+3), q_r + 2^(d+3)], p ∣ m
  let de : ℕ × ℕ → ℕ := fun e => Nat.log 2 (e.1 / C.count (e.1 * e.2))
  let isBad : ℕ × ℕ → Prop := fun e =>
    (2 ^ (de e + 3) + 1 : ℝ) < u / e.2 ∧
    ∃ m : ℕ, 1 ≤ m ∧ m ≤ 2 * ⌈Tmax⌉₊ ∧
      |(m : ℝ) - round (u / e.2)| ≤ (2 ^ (de e + 3) : ℝ) ∧ e.1 ∣ m
  have hgood_fac : ∀ e ∈ I, ¬ isBad e →
      |dirichletRatio (C.count (e.1 * e.2) + 1) (u / (e.1 * e.2))| ≤ Real.exp (-decay) := by
    intro e he hnb
    have hs := hS e (hI_sub he)
    have hc1 : 1 ≤ C.count (e.1 * e.2) := Nat.le_of_lt (lt_trans (by norm_num : 1 < 10 ^ 5) hs.2.2.2.2.2.2.1)
    have hc_lo_e : (e.1 : ℝ) < (2 ^ (de e + 1) : ℝ) * C.count (e.1 * e.2) := by
      exact_mod_cast hs.2.2.2.2.2.2.2.2.1
    have hde_le : de e ≤ dmax := hs.2.2.2.2.2.2.2.2.2.2.1
    have hde_ge : dmin ≤ de e := hs.2.2.2.2.2.2.2.2.2.1
    have hp_gt : (10 ^ 5 : ℝ) * (2 ^ (de e) : ℝ) < e.1 := by
      have h1 : (10 ^ 5 : ℝ) < C.count (e.1 * e.2) := by exact_mod_cast hs.2.2.2.2.2.2.1
      have h2 : (2 ^ de e : ℝ) * C.count (e.1 * e.2) < e.1 := by exact_mod_cast hs.2.2.2.2.2.2.2.1
      calc (10 ^ 5 : ℝ) * (2 ^ de e : ℝ) < (C.count (e.1 * e.2) : ℝ) * (2 ^ de e : ℝ) :=
            mul_lt_mul_of_pos_right h1 (by positivity)
        _ = (2 ^ de e : ℝ) * C.count (e.1 * e.2) := by ring
        _ < e.1 := h2
    by_cases hcase : u / e.2 ≤ (2 ^ (de e + 3) + 1 : ℝ)
    · -- Case 3a: small u / r
      have hrpos : (0 : ℝ) < e.2 := Nat.cast_pos.mpr hs.2.1.pos
      have hppos : (0 : ℝ) < e.1 := Nat.cast_pos.mpr hs.1.pos
      have hpr_pos : (0 : ℝ) < (e.1 : ℝ) * e.2 := mul_pos hppos hrpos
      have hu_pos : 0 < u := lt_trans hUmid_pos hu1
      have hx_pos : 0 < |u / (e.1 * e.2)| := by
        rw [abs_of_pos (div_pos hu_pos hpr_pos)]
        exact div_pos hu_pos hpr_pos
      have hx_le : |u / (e.1 * e.2)| ≤ 1 / 6 := by
        rw [abs_of_pos (div_pos hu_pos hpr_pos),
          show u / ((e.1 : ℝ) * e.2) = (u / e.2) / e.1 by ring, div_le_iff₀ hppos]
        have h23 : (2 ^ (de e + 3) : ℝ) = 8 * (2 ^ de e : ℝ) := by rw [pow_add]; norm_num; ring
        have h2ge1 : (1 : ℝ) ≤ (2 ^ de e : ℝ) := by exact_mod_cast Nat.one_le_pow _ _ (by norm_num)
        nlinarith only [hcase, hp_gt, h23, h2ge1]
      have hv_ge : 1 / (16 * (2 ^ (dmax - dmin) : ℝ)) ≤
          ((C.count (e.1 * e.2) + 1 : ℕ) : ℝ) * |u / (e.1 * e.2)| := by
        rw [abs_of_pos (div_pos hu_pos hpr_pos)]
        have h2de_pos : (0 : ℝ) < (2 ^ de e : ℝ) := by positivity
        have h2dm_pos : (0 : ℝ) < (2 ^ dmin : ℝ) := by positivity
        have h1 : (e.1 : ℝ) / (2 * (2 ^ de e : ℝ)) ≤ ((C.count (e.1 * e.2) + 1 : ℕ) : ℝ) := by
          push_cast; rw [div_le_iff₀ (mul_pos (by norm_num) h2de_pos)]
          have h21 : (2 ^ (de e + 1) : ℝ) = 2 * (2 ^ de e : ℝ) := by rw [pow_succ]; ring
          nlinarith only [hc_lo_e, h21, h2de_pos]
        have h2 : (2 ^ dmin : ℝ) / 8 ≤ u / e.2 := by
          rw [div_le_div_iff₀ (by norm_num) hrpos]
          have hr2R : (e.2 : ℝ) ≤ 2 * R := by exact_mod_cast hs.2.2.2.2.2.1
          have hu1' : (2 ^ dmin : ℝ) * R / 4 < u := by rwa [hUmid_eq] at hu1
          nlinarith only [hr2R, hu1', h2dm_pos]
        have hpow : (2 ^ de e : ℝ) / (2 ^ dmin : ℝ) ≤ (2 ^ (dmax - dmin) : ℝ) := by
          rw [div_le_iff₀ h2dm_pos, ← pow_add]
          exact_mod_cast Nat.pow_le_pow_right (by norm_num) (by omega)
        have hdiv_le : ((2 ^ dmin : ℝ) / 8) / e.1 ≤ (u / e.2) / e.1 :=
          div_le_div_of_nonneg_right h2 hppos.le
        calc 1 / (16 * (2 ^ (dmax - dmin) : ℝ))
            ≤ 1 / (16 * ((2 ^ de e : ℝ) / (2 ^ dmin : ℝ))) :=
              one_div_le_one_div_of_le (mul_pos (by norm_num) (div_pos h2de_pos h2dm_pos))
                (mul_le_mul_of_nonneg_left hpow (by norm_num))
          _ = (1 / (2 * (2 ^ de e : ℝ))) * ((2 ^ dmin : ℝ) / 8) := by
              field_simp [h2de_pos.ne', h2dm_pos.ne']; ring
          _ ≤ ((e.1 : ℝ) / (2 * (2 ^ de e : ℝ))) * ((u / e.2) / e.1) := by
              have heq1 : (1 / (2 * (2 ^ de e : ℝ))) * ((2 ^ dmin : ℝ) / 8) =
                  ((e.1 : ℝ) / (2 * (2 ^ de e : ℝ))) * (((2 ^ dmin : ℝ) / 8) / e.1) := by
                field_simp [hppos.ne']
              rw [heq1]
              exact mul_le_mul_of_nonneg_left hdiv_le (div_nonneg hppos.le (mul_pos (by norm_num) h2de_pos).le)
          _ ≤ ((C.count (e.1 * e.2) + 1 : ℕ) : ℝ) * (u / (e.1 * e.2)) := by
              rw [show (u / e.2) / e.1 = u / ((e.1 : ℝ) * e.2) by ring]
              exact mul_le_mul_of_nonneg_right h1 (div_nonneg hu_pos.le hpr_pos.le)
      have hmin_ge : 1 / (16 * (2 ^ (dmax - dmin) : ℝ)) ≤
          min (((C.count (e.1 * e.2) + 1 : ℕ) : ℝ) * |u / (e.1 * e.2)|) (1 / 2) := by
        refine le_min hv_ge ?_
        have : (1 : ℝ) ≤ (2 ^ (dmax - dmin) : ℝ) := by exact_mod_cast Nat.one_le_pow _ _ (by norm_num)
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
      refine (abs_dirichletRatio_le_exp (by omega) hx_pos hx_le).trans (Real.exp_le_exp.mpr ?_)
      simp only [decay]
      have := pow_le_pow_left₀ (by positivity) hmin_ge 2
      linarith
    · -- Case 3b: u / r > 2^(d+3) + 1 and not bad => distInt(u/(pr)) ≥ 2/(c+1) => |ratio| ≤ 1/4
      push Not at hcase
      have hdist : 2 ≤ ((C.count (e.1 * e.2) + 1 : ℕ) : ℝ) * distInt (u / (e.1 * e.2)) := by
        have hrpos : (0 : ℝ) < e.2 := by exact_mod_cast hs.2.1.pos
        have hppos : (0 : ℝ) < e.1 := by exact_mod_cast hs.1.pos
        set qr : ℤ := round (u / e.2)
        have hqr_ge : (2 ^ (de e + 3) + 1 : ℤ) ≤ qr := by
          have h1 := (abs_le.mp (abs_sub_round (u / e.2))).2
          have hlt : ((2 ^ (de e + 3) : ℤ) : ℝ) < (qr : ℝ) := by
            push_cast; linarith only [h1, hcase]
          have hltZ : (2 ^ (de e + 3) : ℤ) < qr := by exact_mod_cast hlt
          omega
        have hfar : ∀ j : ℤ, (2 ^ (de e + 3) : ℝ) < |(qr : ℝ) - (j : ℝ) * e.1| := by
          intro j
          by_contra hle
          push Not at hle
          have hjp_lo : (1 : ℤ) ≤ j * (e.1 : ℤ) := by
            have h2 := (abs_le.mp hle).2
            have hqR : (2 ^ (de e + 3) : ℝ) + 1 ≤ (qr : ℝ) := by
              have := Int.cast_le (R := ℝ).mpr hqr_ge
              simpa only [Int.cast_add, Int.cast_pow, Int.cast_ofNat, Int.cast_one] using this
            have h1R : ((1 : ℤ) : ℝ) ≤ ((j * (e.1 : ℤ) : ℤ) : ℝ) := by
              push_cast; linarith only [h2, hqR]
            exact_mod_cast h1R
          set m : ℕ := (j * (e.1 : ℤ)).toNat
          have hm_cast : (m : ℝ) = (j : ℝ) * e.1 := by
            have := Int.toNat_of_nonneg (by omega : 0 ≤ j * (e.1 : ℤ))
            exact_mod_cast this
          have hm1 : 1 ≤ m := by omega
          have hm2 : m ≤ 2 * ⌈Tmax⌉₊ := by
            have hq_le : (qr : ℝ) ≤ u / e.2 + 1 / 2 := by
              linarith only [(abs_le.mp (abs_sub_round (u / e.2))).1]
            have hm_le : (m : ℝ) ≤ u / e.2 + 1 / 2 + (2 ^ (de e + 3) : ℝ) := by
              linarith only [(abs_le.mp hle).1, hm_cast, hq_le]
            have hu_le_T : u / e.2 ≤ Tmax := by
              have h1r : (1 : ℝ) ≤ e.2 := by exact_mod_cast hs.2.1.one_lt.le
              exact (div_le_self (lt_trans hUmid_pos hu1).le h1r).trans hu2
            have h2d_le_T : (2 ^ (de e + 3) : ℝ) + 1 / 2 ≤ Tmax := by
              linarith only [hcase, hu_le_T]
            have hcT : Tmax ≤ ⌈Tmax⌉₊ := Nat.le_ceil Tmax
            have hmR : (m : ℝ) ≤ ((2 * ⌈Tmax⌉₊ : ℕ) : ℝ) := by
              push_cast; linarith only [hm_le, hu_le_T, h2d_le_T, hcT]
            exact_mod_cast hmR
          have hdvd : e.1 ∣ m := by
            have : (e.1 : ℤ) ∣ (m : ℤ) := by
              rw [show (m : ℤ) = j * (e.1 : ℤ) from Int.toNat_of_nonneg (by omega)]
              exact dvd_mul_left _ _
            exact_mod_cast this
          exact hnb ⟨hcase, m, hm1, hm2, by rw [hm_cast, abs_sub_comm]; exact hle, hdvd⟩
        have hd_ge : 2 / ((C.count (e.1 * e.2) + 1 : ℕ) : ℝ) ≤ distInt (u / (e.1 * e.2)) := by
          unfold distInt
          set j : ℤ := round (u / (e.1 * e.2))
          have hf := hfar j
          have h1 := abs_sub_round (u / e.2)
          have h2 : (2 ^ (de e + 3) : ℝ) - 1 / 2 < |u / e.2 - (j : ℝ) * e.1| := by
            have htri := abs_sub_le (qr : ℝ) (u / e.2) ((j : ℝ) * e.1)
            rw [abs_sub_comm (qr : ℝ) (u / e.2)] at htri
            linarith only [hf, h1, htri]
          have h3 : 2 * (e.1 : ℝ) / ((C.count (e.1 * e.2) + 1 : ℕ) : ℝ) ≤ (2 ^ (de e + 3) : ℝ) - 1 / 2 := by
            have hc_pos : (0 : ℝ) < ((C.count (e.1 * e.2) + 1 : ℕ) : ℝ) := by positivity
            rw [div_le_iff₀ hc_pos]
            have h2d1 : (2 ^ (de e + 1) : ℝ) = 2 * (2 ^ de e : ℝ) := by rw [pow_succ]; ring
            have h2d3 : (2 ^ (de e + 3) : ℝ) = 8 * (2 ^ de e : ℝ) := by rw [pow_add]; norm_num; ring
            have h1ge : (1 : ℝ) ≤ (2 ^ de e : ℝ) := by exact_mod_cast Nat.one_le_pow _ _ (by norm_num)
            have hc_ge1 : (1 : ℝ) ≤ C.count (e.1 * e.2) := by exact_mod_cast hc1
            have h4 : 4 * (2 ^ de e : ℝ) ≤ (2 ^ (de e + 3) : ℝ) - 1 / 2 := by linarith only [h2d3, h1ge]
            push_cast
            calc 2 * (e.1 : ℝ)
                ≤ 2 * (2 ^ (de e + 1) * (C.count (e.1 * e.2) : ℝ)) := by linarith only [hc_lo_e]
              _ = 4 * (2 ^ de e : ℝ) * (C.count (e.1 * e.2) : ℝ) := by rw [h2d1]; ring
              _ ≤ (2 ^ (de e + 3) - 1 / 2) * ((C.count (e.1 * e.2) : ℝ) + 1) := by
                  have hC_nn : (0 : ℝ) ≤ (C.count (e.1 * e.2) : ℝ) := Nat.cast_nonneg _
                  have h4_nn : (0 : ℝ) ≤ (2 ^ (de e + 3) : ℝ) - 1 / 2 := by linarith only [h4, h1ge]
                  nlinarith only [h4, hC_nn, h4_nn]
          have h4 : 2 * (e.1 : ℝ) / ((C.count (e.1 * e.2) + 1 : ℕ) : ℝ) ≤ |u / e.2 - (j : ℝ) * e.1| :=
            h3.trans h2.le
          have heq : |u / ((e.1 : ℝ) * e.2) - j| = |u / e.2 - (j : ℝ) * e.1| / e.1 := by
            rw [show |u / e.2 - (j : ℝ) * e.1| / (e.1 : ℝ) = |u / e.2 - (j : ℝ) * e.1| / |(e.1 : ℝ)| by
              rw [abs_of_pos hppos], ← abs_div]
            congr 1; field_simp [hppos.ne', hrpos.ne']
          rw [heq, le_div_iff₀ hppos]
          calc 2 / ((C.count (e.1 * e.2) + 1 : ℕ) : ℝ) * e.1
              = 2 * (e.1 : ℝ) / ((C.count (e.1 * e.2) + 1 : ℕ) : ℝ) := by ring
            _ ≤ |u / e.2 - (j : ℝ) * e.1| := h4
        rwa [div_le_iff₀ (by positivity), mul_comm] at hd_ge
      refine (abs_dirichletRatio_le_quarter (by omega) hdist).trans ?_
      have := Real.exp_le_exp.mpr (by linarith only [hdecay_lt_half] : (-1 : ℝ) ≤ -decay)
      have he1 : (1 / 4 : ℝ) ≤ Real.exp (-1) := by
        have h3 : Real.exp 1 ≤ 3 := by linarith only [Real.exp_one_lt_d9]
        rw [Real.exp_neg]
        have hinv := inv_anti₀ (Real.exp_pos 1) h3
        linarith only [hinv]
      exact he1.trans this
  -- Bound the number of bad elements in each (r, d) slice
  have hbad_rd : ∀ r : ℕ, ∀ d : ℕ, dmin ≤ d → d ≤ dmax →
      ((S.filter (fun e => e.2 = r ∧ de e = d)).filter isBad).card ≤
        408 * (2 ^ d : ℝ) * Real.log N / Real.log r := by
    intro r d _ _
    set Mrd := S.filter (fun e => e.2 = r ∧ de e = d)
    by_cases hempty : Mrd = ∅
    · by_cases hr0 : r = 0
      · simp [hempty, hr0]
      · simp only [hempty, Finset.filter_empty, Finset.card_empty, Nat.cast_zero]
        have hlr : 0 ≤ Real.log r := Real.log_nonneg (by exact_mod_cast (show 1 ≤ r by omega))
        positivity
    obtain ⟨e₀, he₀⟩ := Finset.nonempty_iff_ne_empty.mpr hempty
    have hs0 := hS e₀ (Finset.mem_filter.mp he₀).1
    have hr_eq : e₀.2 = r := (Finset.mem_filter.mp he₀).2.1
    have hlogR_pos : 0 < Real.log R := Real.log_pos (by exact_mod_cast (show 1 < R by omega))
    have hlogr_pos : 0 < Real.log r := Real.log_pos (by rw [← hr_eq]; exact_mod_cast hs0.2.1.one_lt)
    set qr : ℤ := round (u / r)
    set Mwin := (Finset.Icc 1 (2 * ⌈Tmax⌉₊)).filter (fun m : ℕ => |(m : ℝ) - qr| ≤ (2 ^ (d + 3) : ℝ))
    set Pmin : ℕ := ⌈Real.exp (Real.log R / 4)⌉₊
    have hPmin_ge2 : 2 ≤ Pmin := by
      have hR4 : (2 : ℝ) ≤ Real.exp (Real.log R / 4) := by
        have h16 : (16 : ℝ) ≤ R := by exact_mod_cast hR_ge16
        have h := Real.log_le_log (by norm_num) h16
        rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow] at h
        push_cast at h
        have := Real.exp_le_exp.mpr (by linarith only [h] : Real.log 2 ≤ Real.log R / 4)
        rwa [Real.exp_log (by norm_num)] at this
      exact_mod_cast (hR4.trans (Nat.le_ceil _))
    have hlogPmin : Real.log R / 4 ≤ Real.log Pmin := by
      have := Real.log_le_log (Real.exp_pos _) (Nat.le_ceil (Real.exp (Real.log R / 4)))
      rwa [Real.log_exp] at this
    have hlogr_le : Real.log r ≤ 2 * Real.log R := by
      have h1 : (r : ℝ) ≤ 2 * R := by rw [← hr_eq]; exact_mod_cast hs0.2.2.2.2.2.1
      have h2 := Real.log_le_log (by rw [← hr_eq]; exact_mod_cast hs0.2.1.pos) h1
      rw [Real.log_mul (by norm_num) hR_pos.ne'] at h2
      have : Real.log 2 ≤ Real.log R := Real.log_le_log (by norm_num) (by exact_mod_cast hR_ge2)
      linarith
    have hMwin_card : (Mwin.card : ℝ) ≤ 17 * (2 ^ d : ℝ) := by
      by_cases hM0 : Mwin = ∅
      · simp only [hM0, Finset.card_empty, Nat.cast_zero]; positivity
      have hm0 : Mwin.Nonempty := Finset.nonempty_iff_ne_empty.mpr hM0
      set a : ℕ := ⌈(qr : ℝ) - (2 ^ (d + 3) : ℝ)⌉₊
      set b : ℕ := ⌊(qr : ℝ) + (2 ^ (d + 3) : ℝ)⌋₊
      have hsub : Mwin ⊆ Finset.Icc a b := by
        intro m hm
        have habs := abs_le.mp (Finset.mem_filter.mp hm).2
        exact Finset.mem_Icc.mpr ⟨Nat.ceil_le.mpr (by linarith only [habs.1]), Nat.le_floor (by linarith only [habs.2])⟩
      have hcard : Mwin.card ≤ b + 1 - a := by
        have := Finset.card_le_card hsub; rwa [Nat.card_Icc] at this
      have h1 : (Mwin.card : ℝ) ≤ (2 * (2 ^ (d + 3) : ℝ) + 1) := by
        have ha_ge : (qr : ℝ) - (2 ^ (d + 3) : ℝ) ≤ a := Nat.le_ceil _
        have hb_le : (b : ℝ) ≤ (qr : ℝ) + (2 ^ (d + 3) : ℝ) := Nat.floor_le (by
          obtain ⟨m, hm⟩ := hm0
          have := (abs_le.mp (Finset.mem_filter.mp hm).2).2
          linarith only [this, (Nat.cast_nonneg m : (0 : ℝ) ≤ m)])
        by_cases hab : b + 1 < a
        · have : Mwin.card = 0 := by omega
          simp [this]; positivity
        · have hcast : ((b + 1 - a : ℕ) : ℝ) = (b : ℝ) + 1 - a := by
            exact_mod_cast Nat.cast_sub (by omega : a ≤ b + 1)
          calc (Mwin.card : ℝ) ≤ ((b + 1 - a : ℕ) : ℝ) := by exact_mod_cast hcard
            _ = (b : ℝ) + 1 - a := hcast
            _ ≤ 2 * (2 ^ (d + 3) : ℝ) + 1 := by linarith
      have h2d3 : (2 ^ (d + 3) : ℝ) = 8 * (2 ^ d : ℝ) := by rw [pow_add]; norm_num; ring
      have h1le : (1 : ℝ) ≤ (2 ^ d : ℝ) := by exact_mod_cast Nat.one_le_pow _ _ (by norm_num)
      linarith
    have hcov : (Mrd.filter isBad).image Prod.fst ⊆
        Mwin.biUnion fun m => (Finset.Icc Pmin m).filter (fun p => Nat.Prime p ∧ p ∣ m) := by
      intro p hp
      obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hp
      obtain ⟨heMrd, hbad_e⟩ := Finset.mem_filter.mp he
      obtain ⟨heS, her, hed⟩ := Finset.mem_filter.mp heMrd
      have hs := hS e heS
      obtain ⟨_, m, hm1, hm2, hmabs, hpm⟩ := hbad_e
      rw [her, hed] at hmabs
      rw [Finset.mem_biUnion]
      refine ⟨m, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hm1, hm2⟩, hmabs⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨?_, Nat.le_of_dvd (by omega) hpm⟩, hs.1, hpm⟩⟩
      refine Nat.ceil_le.mpr ?_
      have := Real.exp_le_exp.mpr hs.2.2.2.2.2.2.2.2.2.2.2
      rwa [Real.exp_log (by exact_mod_cast hs.1.pos)] at this
    have hinj : Set.InjOn Prod.fst (Mrd.filter isBad : Set (ℕ × ℕ)) := by
      intro e₁ he₁ e₂ he₂ heq
      have h1 := (Finset.mem_filter.mp (Finset.mem_filter.mp he₁).1).2.1
      have h2 := (Finset.mem_filter.mp (Finset.mem_filter.mp he₂).1).2.1
      exact Prod.ext heq (h1.trans h2.symm)
    have hTmax_log : Real.log ((2 * ⌈Tmax⌉₊ : ℕ) : ℝ) ≤ 3 * Real.log N := by
      have hNR : (1000 : ℝ) ≤ N := by exact_mod_cast hN1000
      have hle : ((2 * ⌈Tmax⌉₊ : ℕ) : ℝ) ≤ (N : ℝ) ^ 3 := by
        have : (⌈Tmax⌉₊ : ℝ) ≤ Tmax + 1 := (Nat.ceil_lt_add_one (by positivity)).le
        simp only [Tmax] at this
        push_cast; nlinarith [sq_nonneg (N : ℝ)]
      have := Real.log_le_log (by
        have : (0 : ℝ) < Tmax := by positivity
        have : 0 < ⌈Tmax⌉₊ := Nat.ceil_pos.mpr this
        exact_mod_cast (by omega : 0 < 2 * ⌈Tmax⌉₊)) hle
      rwa [Real.log_pow] at this
    calc (((Mrd.filter isBad).card : ℕ) : ℝ)
        = (((Mrd.filter isBad).image Prod.fst).card : ℝ) := by exact_mod_cast (Finset.card_image_of_injOn hinj).symm
      _ ≤ ((Mwin.biUnion fun m => (Finset.Icc Pmin m).filter (fun p => Nat.Prime p ∧ p ∣ m)).card : ℝ) := by
          exact_mod_cast Finset.card_le_card hcov
      _ ≤ ∑ m ∈ Mwin, (((Finset.Icc Pmin m).filter (fun p => Nat.Prime p ∧ p ∣ m)).card : ℝ) := by
          exact_mod_cast Finset.card_biUnion_le
      _ ≤ ∑ _m ∈ Mwin, (3 * Real.log N / (Real.log R / 4)) := by
          refine Finset.sum_le_sum fun m hm => ?_
          have hm1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).1
          have hm2 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).2
          calc (((Finset.Icc Pmin m).filter (fun p => Nat.Prime p ∧ p ∣ m)).card : ℝ)
              ≤ Real.log m / Real.log Pmin := card_prime_divisors_ge_le hm1 hPmin_ge2
            _ ≤ Real.log ((2 * ⌈Tmax⌉₊ : ℕ) : ℝ) / (Real.log R / 4) := by
                gcongr
            _ ≤ 3 * Real.log N / (Real.log R / 4) := by gcongr
      _ = (Mwin.card : ℝ) * (12 * Real.log N / Real.log R) := by
          rw [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ (17 * (2 ^ d : ℝ)) * (12 * Real.log N / Real.log R) := by gcongr
      _ = 204 * (2 ^ d : ℝ) * Real.log N / Real.log R := by ring
      _ ≤ 408 * (2 ^ d : ℝ) * Real.log N / Real.log r := by
          rw [div_le_div_iff₀ hlogR_pos hlogr_pos]
          have hnn : 0 ≤ (2 ^ d : ℝ) * Real.log N := by positivity
          nlinarith only [hlogr_le, hnn]
  -- Count good elements in I
  have hbad_full : ∀ r ∈ SR.erase rlast,
      (((S.filter (fun e => e.2 = r)).filter isBad).card : ℝ) ≤
        (41 / 100 : ℝ) * ((S.filter (fun e => e.2 = r)).card : ℝ) := by
    intro r hr
    have hr_in : r ∈ Rset := hSR_sub (Finset.mem_of_mem_erase hr)
    set Mr := S.filter (fun e => e.2 = r)
    set Dset := Finset.Icc dmin dmax
    have hpart_bad : ((Mr.filter isBad).card : ℝ) =
        ∑ d ∈ Dset, (((S.filter (fun e => e.2 = r ∧ de e = d)).filter isBad).card : ℝ) := by
      have heq : Mr.filter isBad = Dset.biUnion fun d => (S.filter (fun e => e.2 = r ∧ de e = d)).filter isBad := by
        ext e; simp only [Mr, Dset, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_Icc]
        constructor
        · rintro ⟨⟨heS, her⟩, hb⟩
          have hs := hS e heS
          exact ⟨de e, ⟨hs.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.1⟩, ⟨heS, her, rfl⟩, hb⟩
        · rintro ⟨_, _, ⟨heS, her, _⟩, hb⟩; exact ⟨⟨heS, her⟩, hb⟩
      rw [heq, Finset.card_biUnion (by
        intro d₁ _ d₂ _ hne
        dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro e h1 h2
        exact hne ((Finset.mem_filter.mp (Finset.mem_filter.mp h1).1).2.2.symm.trans
          (Finset.mem_filter.mp (Finset.mem_filter.mp h2).1).2.2))]
      exact Nat.cast_sum _ _
    have hpart_all : (Mr.card : ℝ) =
        ∑ d ∈ Dset, ((S.filter (fun e => e.2 = r ∧ de e = d)).card : ℝ) := by
      have heq : Mr = Dset.biUnion fun d => S.filter (fun e => e.2 = r ∧ de e = d) := by
        ext e; simp only [Mr, Dset, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_Icc]
        constructor
        · rintro ⟨heS, her⟩
          have hs := hS e heS
          exact ⟨de e, ⟨hs.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.1⟩, heS, her, rfl⟩
        · rintro ⟨_, _, heS, her, _⟩; exact ⟨heS, her⟩
      rw [heq, Finset.card_biUnion (by
        intro d₁ _ d₂ _ hne
        dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro e h1 h2
        exact hne ((Finset.mem_filter.mp h1).2.2.symm.trans (Finset.mem_filter.mp h2).2.2))]
      exact Nat.cast_sum _ _
    rw [hpart_bad, hpart_all, Finset.mul_sum]
    refine Finset.sum_le_sum fun d hd => ?_
    set Mrd := S.filter (fun e => e.2 = r ∧ de e = d)
    by_cases hempty : Mrd = ∅
    · simp [hempty]
    have hne_rd : Mrd.Nonempty := Finset.nonempty_iff_ne_empty.mpr hempty
    have hgm := hgood_r r hr_in d (Finset.mem_Icc.mp hd).1 (Finset.mem_Icc.mp hd).2 hne_rd
    have hcard_rd : (2 ^ d : ℝ) * (∑ e ∈ Mrd, (C.count (e.1 * e.2) : ℝ) / e.1) ≤ (Mrd.card : ℝ) := by
      rw [Finset.mul_sum]
      calc ∑ e ∈ Mrd, (2 ^ d : ℝ) * ((C.count (e.1 * e.2) : ℝ) / e.1)
          ≤ ∑ _e ∈ Mrd, (1 : ℝ) := by
            refine Finset.sum_le_sum fun e he => ?_
            have heS := (Finset.mem_filter.mp he).1
            have hed := (Finset.mem_filter.mp he).2.2
            have hs := hS e heS
            have hppos : (0 : ℝ) < e.1 := by exact_mod_cast hs.1.pos
            rw [mul_div_assoc', div_le_one hppos]
            have h1 : 2 ^ d * C.count (e.1 * e.2) < e.1 := by
              have := hs.2.2.2.2.2.2.2.1; rw [show Nat.log 2 (e.1 / C.count (e.1 * e.2)) = d from hed] at this; exact this
            exact_mod_cast h1.le
        _ = Mrd.card := by simp
    have hlogr_pos : 0 < Real.log r := by
      obtain ⟨e₀, he₀⟩ := hne_rd
      have hs0 := hS e₀ (Finset.mem_filter.mp he₀).1
      rw [← (Finset.mem_filter.mp he₀).2.1]
      exact Real.log_pos (by exact_mod_cast hs0.2.1.one_lt)
    calc (((Mrd.filter isBad).card : ℕ) : ℝ)
        ≤ 408 * (2 ^ d : ℝ) * Real.log N / Real.log r := hbad_rd r d (Finset.mem_Icc.mp hd).1 (Finset.mem_Icc.mp hd).2
      _ ≤ (41 / 100 : ℝ) * ((2 ^ d : ℝ) * (1000 * Real.log N / Real.log r)) := by
          have hnn : (0 : ℝ) ≤ (2 ^ d : ℝ) * Real.log N / Real.log r := by positivity
          have hlhs : 408 * (2 ^ d : ℝ) * Real.log N / Real.log r =
              408 * ((2 ^ d : ℝ) * Real.log N / Real.log r) := by ring
          have hrhs : (41 / 100 : ℝ) * ((2 ^ d : ℝ) * (1000 * Real.log N / Real.log r)) =
              410 * ((2 ^ d : ℝ) * Real.log N / Real.log r) := by ring
          rw [hlhs, hrhs]; linarith only [hnn]
      _ ≤ (41 / 100 : ℝ) * ((2 ^ d : ℝ) * ∑ e ∈ Mrd, (C.count (e.1 * e.2) : ℝ) / e.1) := by gcongr
      _ ≤ (41 / 100 : ℝ) * (Mrd.card : ℝ) := by gcongr
  have hbad_last : ((Blast.filter isBad).card : ℝ) ≤ (1 / 100 : ℝ) * (I.card : ℝ) := by
    have hsub1 : Blast.filter isBad ⊆ lastAll.filter isBad := Finset.filter_subset_filter _ hBlast_sub
    have hpart_last : ((lastAll.filter isBad).card : ℝ) =
        ∑ d ∈ Finset.Icc dmin dmax, (((S.filter (fun e => e.2 = rlast ∧ de e = d)).filter isBad).card : ℝ) := by
      have heq : lastAll.filter isBad =
          (Finset.Icc dmin dmax).biUnion fun d => (S.filter (fun e => e.2 = rlast ∧ de e = d)).filter isBad := by
        rw [hlast_eq]; ext e; simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_Icc]
        constructor
        · rintro ⟨⟨heS, her⟩, hb⟩
          have hs := hS e heS
          exact ⟨de e, ⟨hs.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.1⟩, ⟨heS, her, rfl⟩, hb⟩
        · rintro ⟨_, _, ⟨heS, her, _⟩, hb⟩; exact ⟨⟨heS, her⟩, hb⟩
      rw [heq, Finset.card_biUnion (by
        intro d₁ _ d₂ _ hne
        dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro e h1 h2
        exact hne ((Finset.mem_filter.mp (Finset.mem_filter.mp h1).1).2.2.symm.trans
          (Finset.mem_filter.mp (Finset.mem_filter.mp h2).1).2.2))]
      exact Nat.cast_sum _ _
    have hlogr_ge1 : 1 ≤ Real.log rlast := by
      obtain ⟨e₀, he₀⟩ := hlast_ne
      rw [hlast_eq] at he₀
      have hs0 := hS e₀ (Finset.mem_filter.mp he₀).1
      have h1 : (R : ℝ) ≤ rlast := by rw [← (Finset.mem_filter.mp he₀).2]; exact_mod_cast hs0.2.2.2.2.1.le
      have : (16 : ℝ) ≤ rlast := (by exact_mod_cast hR_ge16 : (16 : ℝ) ≤ R).trans h1
      have := Real.log_le_log (by norm_num) this
      rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow] at this
      push_cast at this
      linarith only [this, Real.log_two_gt_d9]
    have hsum_2d : ∑ d ∈ Finset.Icc dmin dmax, (2 ^ d : ℝ) ≤ 2 * (2 ^ dmax : ℝ) := by
      have hsub : Finset.Icc dmin dmax ⊆ Finset.range (dmax + 1) := by
        intro d hd; simp only [Finset.mem_range, Finset.mem_Icc] at hd ⊢; omega
      calc ∑ d ∈ Finset.Icc dmin dmax, (2 ^ d : ℝ)
          ≤ ∑ d ∈ Finset.range (dmax + 1), (2 : ℝ) ^ d :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
        _ = 2 ^ (dmax + 1) - 1 := by
            have := geom_sum_eq (by norm_num : (2 : ℝ) ≠ 1) (dmax + 1); linarith
        _ ≤ 2 * (2 ^ dmax : ℝ) := by rw [pow_succ']; linarith
    calc ((Blast.filter isBad).card : ℝ)
        ≤ ((lastAll.filter isBad).card : ℝ) := by exact_mod_cast Finset.card_le_card hsub1
      _ = ∑ d ∈ Finset.Icc dmin dmax, (((S.filter (fun e => e.2 = rlast ∧ de e = d)).filter isBad).card : ℝ) := hpart_last
      _ ≤ ∑ d ∈ Finset.Icc dmin dmax, 408 * (2 ^ d : ℝ) * Real.log N / Real.log rlast :=
          Finset.sum_le_sum fun d hd => hbad_rd rlast d (Finset.mem_Icc.mp hd).1 (Finset.mem_Icc.mp hd).2
      _ ≤ ∑ d ∈ Finset.Icc dmin dmax, 408 * (2 ^ d : ℝ) * Real.log N :=
          Finset.sum_le_sum fun d _ => div_le_self (by positivity) hlogr_ge1
      _ = 408 * Real.log N * ∑ d ∈ Finset.Icc dmin dmax, (2 ^ d : ℝ) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
      _ ≤ 408 * Real.log N * (2 * (2 ^ dmax : ℝ)) := by gcongr
      _ = 816 * (2 ^ dmax : ℝ) * Real.log N := by ring
      _ ≤ (1 / 100 : ℝ) * (2 * (2 ^ dmin : ℝ) * R) := by
          rcases hR_mix with hd_eq | ⟨hd0, hdmax_le, hR6⟩
          · subst hd_eq
            have h2pos : (0 : ℝ) < (2 ^ dmin : ℝ) := by positivity
            nlinarith only [hR_ge_big, h2pos]
          · subst hd0; simp only [pow_zero, mul_one]
            have h1l : (1 : ℝ) ≤ Real.log N := by linarith only [hlogN_big]
            have h36 : Real.log N ^ 3 ≤ Real.log N ^ 6 :=
              pow_le_pow_right₀ h1l (by norm_num)
            have hprod : 816 * (2 ^ dmax : ℝ) * Real.log N ≤ 1632 * Real.log N ^ 3 := by
              have h := mul_le_mul_of_nonneg_right hdmax_le hlogN.le
              linarith only [h]
            nlinarith only [hprod, h36, hR6]
      _ ≤ (1 / 100 : ℝ) * (I.card : ℝ) := by gcongr
  have hbad_tot : ((I.filter isBad).card : ℝ) ≤ (42 / 100 : ℝ) * (I.card : ℝ) := by
    have hfull_bad : ((fullI.filter isBad).card : ℝ) ≤ (41 / 100 : ℝ) * (fullI.card : ℝ) := by
      have h1 : fullI.filter isBad = (SR.erase rlast).biUnion fun r => (S.filter (fun e => e.2 = r)).filter isBad := by
        rw [hfull_eq]; ext e; simp only [Finset.mem_filter, Finset.mem_biUnion]
        exact ⟨fun ⟨⟨r, hr, he⟩, hb⟩ => ⟨r, hr, he, hb⟩, fun ⟨r, hr, he, hb⟩ => ⟨⟨r, hr, he⟩, hb⟩⟩
      have h2 : ((fullI.filter isBad).card : ℝ) ≤
          ∑ r ∈ SR.erase rlast, (((S.filter (fun e => e.2 = r)).filter isBad).card : ℝ) := by
        rw [h1]; exact_mod_cast Finset.card_biUnion_le
      have h3 : (fullI.card : ℝ) = ∑ r ∈ SR.erase rlast, ((S.filter (fun e => e.2 = r)).card : ℝ) := by
        rw [hfull_eq]
        have := Finset.card_biUnion (s := SR.erase rlast) (t := fun r => S.filter (fun e => e.2 = r)) (by
          intro r₁ _ r₂ _ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro e h1 h2
          exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2))
        exact_mod_cast this
      calc ((fullI.filter isBad).card : ℝ)
          ≤ ∑ r ∈ SR.erase rlast, (41 / 100 : ℝ) * ((S.filter (fun e => e.2 = r)).card : ℝ) :=
            h2.trans (Finset.sum_le_sum hbad_full)
        _ = (41 / 100 : ℝ) * (fullI.card : ℝ) := by rw [← Finset.mul_sum, h3]
    have hunion : I.filter isBad = fullI.filter isBad ∪ Blast.filter isBad := by
      rw [hI_eq]; ext e; simp only [Finset.mem_filter, Finset.mem_union]
      exact ⟨fun ⟨he, hb⟩ => he.elim (fun h => Or.inl ⟨h, hb⟩) (fun h => Or.inr ⟨h, hb⟩),
        fun h => h.elim (fun ⟨h1, hb⟩ => ⟨Or.inl h1, hb⟩) (fun ⟨h2, hb⟩ => ⟨Or.inr h2, hb⟩)⟩
    have hcardI : (I.card : ℝ) = (fullI.card : ℝ) + (Blast.card : ℝ) := by
      rw [hI_eq]; exact_mod_cast Finset.card_union_of_disjoint hdisj_IB
    calc ((I.filter isBad).card : ℝ)
        ≤ ((fullI.filter isBad).card : ℝ) + ((Blast.filter isBad).card : ℝ) := by
          rw [hunion]; exact_mod_cast Finset.card_union_le _ _
      _ ≤ (41 / 100 : ℝ) * (fullI.card : ℝ) + (1 / 100 : ℝ) * (I.card : ℝ) :=
          add_le_add hfull_bad hbad_last
      _ ≤ (42 / 100 : ℝ) * (I.card : ℝ) := by
          linarith only [hcardI, (Nat.cast_nonneg Blast.card : (0 : ℝ) ≤ Blast.card)]
  have hgood_cnt : (58 / 100 : ℝ) * (I.card : ℝ) ≤ ((I.filter (fun e => ¬ isBad e)).card : ℝ) := by
    have hsp : (I.filter isBad).card + (I.filter (fun e => ¬ isBad e)).card = I.card :=
      Finset.card_filter_add_card_filter_not isBad
    have hspR : ((I.filter isBad).card : ℝ) + ((I.filter (fun e => ¬ isBad e)).card : ℝ) = (I.card : ℝ) := by
      exact_mod_cast hsp
    linarith
  have hdecay_core : 100 * Real.log N ≤ (58 / 100 : ℝ) * (decay * (2 * (2 ^ dmin : ℝ) * R)) := by
    simp only [decay]
    rcases hR_mix with hd_eq | ⟨hd0, hdmax_le, hR6⟩
    · subst hd_eq; simp only [Nat.sub_self, pow_zero, mul_one]
      have hmul : (58 / 100 : ℝ) * (9 / 10 * (1 / 16) ^ 2 * (2 * (2 ^ dmin : ℝ) * R)) =
          (522 / 128000 : ℝ) * ((2 ^ dmin : ℝ) * R) := by ring
      rw [hmul]; linarith only [hR_lo, hlogN]
    · subst hd0; simp only [Nat.sub_zero, pow_zero]
      have hsq : (2 ^ dmax : ℝ) ^ 2 ≤ 4 * Real.log N ^ 4 := by
        have hnn : (0 : ℝ) ≤ (2 ^ dmax : ℝ) := by positivity
        nlinarith only [hdmax_le, hnn]
      have hlow : (9 / 10 : ℝ) * (1 / (256 * 4 * Real.log N ^ 4)) * (2 * 10 ^ 5 * Real.log N ^ 6) ≤
          (9 / 10 : ℝ) * (1 / (16 * (2 ^ dmax : ℝ))) ^ 2 * (2 * R) := by
        have h1 : 1 / (256 * 4 * Real.log N ^ 4) ≤ (1 / (16 * (2 ^ dmax : ℝ))) ^ 2 := by
          rw [one_div_pow]
          exact one_div_le_one_div_of_le (by positivity) (by linarith only [hsq])
        have h2 : (9 / 10 : ℝ) * (1 / (256 * 4 * Real.log N ^ 4)) ≤
            (9 / 10 : ℝ) * (1 / (16 * (2 ^ dmax : ℝ))) ^ 2 :=
          mul_le_mul_of_nonneg_left h1 (by norm_num)
        exact mul_le_mul h2 (by linarith only [hR6]) (by positivity) (by positivity)
      have heq_low : (22500 / 128 : ℝ) * Real.log N ^ 2 =
          (9 / 10 : ℝ) * (1 / (256 * 4 * Real.log N ^ 4)) * (2 * 10 ^ 5 * Real.log N ^ 6) := by
        field_simp [hlogN.ne']
        ring
      have hlow' := heq_low.trans_le hlow
      nlinarith only [hlow', hlogN_big, hlogN]
  have hdecay_prod : 100 * Real.log N ≤ decay * ((I.filter (fun e => ¬ isBad e)).card : ℝ) := by
    calc 100 * Real.log N
        ≤ (58 / 100 : ℝ) * (decay * (2 * (2 ^ dmin : ℝ) * R)) := hdecay_core
      _ = decay * ((58 / 100 : ℝ) * (2 * (2 ^ dmin : ℝ) * R)) := by ring
      _ ≤ decay * ((58 / 100 : ℝ) * (I.card : ℝ)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hI_card_lo (by norm_num)) hdecay_pos.le
      _ ≤ decay * ((I.filter (fun e => ¬ isBad e)).card : ℝ) :=
          mul_le_mul_of_nonneg_left hgood_cnt hdecay_pos.le
  calc ∏ e ∈ I, |dirichletRatio (C.count (e.1 * e.2) + 1) (u / (e.1 * e.2))|
      = (∏ e ∈ I.filter (fun e => ¬ isBad e), |dirichletRatio (C.count (e.1 * e.2) + 1) (u / (e.1 * e.2))|) *
        (∏ e ∈ I.filter isBad, |dirichletRatio (C.count (e.1 * e.2) + 1) (u / (e.1 * e.2))|) := by
        rw [mul_comm, Finset.prod_filter_mul_prod_filter_not]
    _ ≤ (∏ _e ∈ I.filter (fun e => ¬ isBad e), Real.exp (-decay)) * 1 := by
        refine mul_le_mul ?_ ?_ (Finset.prod_nonneg fun _ _ => abs_nonneg _) (Finset.prod_nonneg fun _ _ => by positivity)
        · exact Finset.prod_le_prod (fun _ _ => abs_nonneg _) fun e he =>
            hgood_fac e (Finset.mem_filter.mp he).1 (Finset.mem_filter.mp he).2
        · exact Finset.prod_le_one (fun _ _ => abs_nonneg _) fun e _ =>
            abs_dirichletRatio_le_one _ (by omega) _
    _ = Real.exp (-(decay * ((I.filter (fun e => ¬ isBad e)).card : ℝ))) := by
        rw [mul_one, Finset.prod_const, ← Real.exp_nat_mul]; congr 1; ring
    _ ≤ Real.exp (-100 * Real.log N) := Real.exp_le_exp.mpr (by linarith)
    _ = (N : ℝ) ^ (-100 : ℝ) := by
        rw [Real.rpow_def_of_pos (by exact_mod_cast (show 0 < N by omega))]; congr 1; ring

private lemma exists_from_uniform_slice
    (N R : ℕ) (hN1000 : 1000 ≤ N)
    (hlogN_big : 10 ^ 12 ≤ Real.log N)
    (_hllN_ge : 1000 ≤ Real.log (Real.log N))
    (C : Multiset ℕ)
    (S : Finset (ℕ × ℕ))
    (dmin dmax : ℕ) (hd_le : dmin ≤ dmax)
    (hS : ∀ e ∈ S,
      Nat.Prime e.1 ∧ Nat.Prime e.2 ∧ e.1 < e.2 ∧ e.1 * e.2 ≤ N ∧
      R < e.2 ∧ e.2 ≤ 2 * R ∧
      10 ^ 5 < C.count (e.1 * e.2) ∧
      2 ^ (Nat.log 2 (e.1 / C.count (e.1 * e.2))) * C.count (e.1 * e.2) < e.1 ∧
      e.1 < 2 ^ (Nat.log 2 (e.1 / C.count (e.1 * e.2)) + 1) * C.count (e.1 * e.2) ∧
      dmin ≤ Nat.log 2 (e.1 / C.count (e.1 * e.2)) ∧
      Nat.log 2 (e.1 / C.count (e.1 * e.2)) ≤ dmax ∧
      Real.log R / 4 ≤ Real.log e.1)
    (hmass : 2 ≤ ∑ e ∈ S, (C.count (e.1 * e.2) : ℝ) / (e.1 * e.2))
    (hR_ge_big : 10 ^ 6 * Real.log N ≤ (R : ℝ))
    (hR_mix : (dmin = dmax) ∨ (dmin = 0 ∧ (2 ^ dmax : ℝ) ≤ 2 * Real.log N ^ 2 ∧
      10 ^ 5 * Real.log N ^ 6 ≤ (R : ℝ)))
    (hgood_r : ∀ r : ℕ, r ∈ S.image Prod.snd → ∀ d : ℕ, dmin ≤ d → d ≤ dmax →
      let Mrd := S.filter (fun e => e.2 = r ∧ Nat.log 2 (e.1 / C.count (e.1 * e.2)) = d)
      Mrd.Nonempty → 1000 * Real.log N / Real.log r ≤ ∑ e ∈ Mrd, (C.count (e.1 * e.2) : ℝ) / e.1) :
    ∃ T ≤ C, 1 - ((N : ℝ) + 1)⁻¹ < mass T ∧ mass T ≤ 1 := by
  have hlogN : 0 < Real.log N := by linarith
  have hR_lo : 10 ^ 6 * Real.log N ≤ (2 ^ dmin * R : ℝ) := by
    have h1 : (1 : ℝ) ≤ (2 ^ dmin : ℝ) := by exact_mod_cast Nat.one_le_pow dmin 2 (by norm_num)
    nlinarith
  have hR_pos : (0 : ℝ) < R := by linarith
  have hR_ge16 : 16 ≤ R := by exact_mod_cast (show (16 : ℝ) ≤ R by linarith)
  have hR_ge2 : 2 ≤ R := by omega
  -- Pick minimal set of r's S_R covering mass >= 2, then trim only r_last!
  set Rset := S.image Prod.snd
  set g : ℕ → ℝ := fun r => ∑ e ∈ S.filter (fun e => e.2 = r), (C.count (e.1 * e.2) : ℝ) / (e.1 * e.2)
  have hsum_R : ∑ r ∈ Rset, g r = ∑ e ∈ S, (C.count (e.1 * e.2) : ℝ) / (e.1 * e.2) := by
    simp only [g]
    rw [← Finset.sum_biUnion]
    · refine Finset.sum_congr ?_ fun _ _ => rfl
      ext e; simp only [Finset.mem_biUnion, Finset.mem_filter, Rset, Finset.mem_image]
      exact ⟨fun ⟨_, _, he, _⟩ => he, fun he => ⟨e.2, ⟨e, he, rfl⟩, he, rfl⟩⟩
    · intro r₁ _ r₂ _ hne
      dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro e h1 h2
      exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
  obtain ⟨SR, hSR_sub, hSR_ge, rlast, hrlast, hSR_min⟩ :=
    minimal_cover_ge Rset g 2 (fun _ _ => Finset.sum_nonneg fun _ _ => by positivity)
      (hsum_R ▸ hmass) (by norm_num)
  set fullI := (SR.erase rlast).biUnion fun r => S.filter (fun e => e.2 = r)
  set lastAll := S.filter (fun e => e.2 = rlast)
  have hdisj_fl : Disjoint fullI lastAll := by
    rw [Finset.disjoint_left]; intro e h1 h2
    obtain ⟨r, hr, he⟩ := Finset.mem_biUnion.mp h1
    have hne := (Finset.mem_erase.mp hr).1
    exact hne ((Finset.mem_filter.mp he).2.symm.trans (Finset.mem_filter.mp h2).2)
  have hfull_mass : ∑ e ∈ fullI, (C.count (e.1 * e.2) : ℝ) / (e.1 * e.2) =
      ∑ r ∈ SR.erase rlast, g r := by
    simp only [fullI, g]
    rw [Finset.sum_biUnion]
    intro r₁ _ r₂ _ hne
    dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro e h1 h2
    exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
  set rem : ℝ := 2 - ∑ r ∈ SR.erase rlast, g r
  have hrem_pos : 0 < rem := by
    dsimp only [rem]
    have hSR_prev : ∑ r ∈ SR.erase rlast, g r < 2 := by convert hSR_min
    linarith only [hSR_prev]
  have hrem_le : rem ≤ ∑ e ∈ lastAll, (C.count (e.1 * e.2) : ℝ) / (e.1 * e.2) := by
    dsimp only [rem]
    have heq : ∑ r ∈ SR, g r = g rlast + ∑ r ∈ SR.erase rlast, g r :=
      (Finset.add_sum_erase SR g hrlast).symm
    have hgr : g rlast = ∑ e ∈ lastAll, (C.count (e.1 * e.2) : ℝ) / (e.1 * e.2) := rfl
    linarith only [hSR_ge, heq, hgr]
  obtain ⟨Blast, hBlast_sub, hBlast_ge, elast, helast, hBlast_min⟩ :=
    minimal_cover_ge lastAll (fun e => (C.count (e.1 * e.2) : ℝ) / (e.1 * e.2)) rem
      (fun _ _ => by positivity) hrem_le hrem_pos
  set I := fullI ∪ Blast
  have hI_sub : I ⊆ S := Finset.union_subset
    (Finset.biUnion_subset.mpr fun _ _ => Finset.filter_subset _ _)
    (hBlast_sub.trans (Finset.filter_subset _ _))
  have hdisj_IB : Disjoint fullI Blast := hdisj_fl.mono_right hBlast_sub
  set Δmax : ℝ := 1 / ((2 ^ dmin : ℝ) * R)
  have hc_upper : ∀ e ∈ S, (C.count (e.1 * e.2) : ℝ) / (e.1 * e.2) ≤ Δmax := by
    intro e he
    have hs := hS e he
    have hd : 2 ^ dmin ≤ 2 ^ Nat.log 2 (e.1 / C.count (e.1 * e.2)) :=
      Nat.pow_le_pow_right (by norm_num) hs.2.2.2.2.2.2.2.2.2.1
    have hmul : (2 ^ dmin : ℝ) * C.count (e.1 * e.2) ≤ e.1 := by
      have : 2 ^ dmin * C.count (e.1 * e.2) ≤ e.1 :=
        (Nat.mul_le_mul_right _ hd).trans hs.2.2.2.2.2.2.2.1.le
      exact_mod_cast this
    have hr : (R : ℝ) ≤ e.2 := by exact_mod_cast hs.2.2.2.2.1.le
    rw [div_le_div_iff₀ (by
      have := hs.1.pos; have := hs.2.1.pos; positivity) (by positivity)]
    nlinarith
  have hc_lower : ∀ e ∈ S, 1 / (4 * (2 ^ dmax : ℝ) * R) ≤ (C.count (e.1 * e.2) : ℝ) / (e.1 * e.2) := by
    intro e he
    have hs := hS e he
    have hd : Nat.log 2 (e.1 / C.count (e.1 * e.2)) ≤ dmax := hs.2.2.2.2.2.2.2.2.2.2.1
    have hmul : (e.1 : ℝ) ≤ 2 * (2 ^ dmax : ℝ) * C.count (e.1 * e.2) := by
      have h1 : e.1 ≤ 2 ^ (dmax + 1) * C.count (e.1 * e.2) :=
        hs.2.2.2.2.2.2.2.2.1.le.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) (by omega)))
      rw [pow_succ'] at h1
      exact_mod_cast h1
    have hr : (e.2 : ℝ) ≤ 2 * R := by exact_mod_cast hs.2.2.2.2.2.1
    rw [div_le_div_iff₀ (by positivity) (by have := hs.1.pos; have := hs.2.1.pos; positivity)]
    nlinarith
  set M_I : ℝ := ∑ e ∈ I, (C.count (e.1 * e.2) : ℝ) / (e.1 * e.2)
  have hMI_lo : 2 ≤ M_I := by
    simp only [M_I, I, Finset.sum_union hdisj_IB, hfull_mass]
    linarith
  have hMI_hi : M_I ≤ 2 + Δmax := by
    simp only [M_I, I, Finset.sum_union hdisj_IB, hfull_mass]
    have h1 := Finset.add_sum_erase Blast (fun e => (C.count (e.1 * e.2) : ℝ) / (e.1 * e.2)) helast
    have h2 := hc_upper elast (hBlast_sub.trans (Finset.filter_subset _ _) helast)
    have h3 : ∑ e ∈ Blast.erase elast, (C.count (e.1 * e.2) : ℝ) / (e.1 * e.2) < rem := by convert hBlast_min
    linarith only [h1, h2, h3, show rem = 2 - ∑ r ∈ SR.erase rlast, g r from rfl]
  have hI_card_lo : 2 * (2 ^ dmin : ℝ) * R ≤ I.card := by
    have hΔpos : 0 < Δmax := by positivity
    calc 2 * (2 ^ dmin : ℝ) * R = 2 / Δmax := by
          simp only [Δmax]; field_simp [(by positivity : (0 : ℝ) < (2 ^ dmin : ℝ) * R).ne']
      _ ≤ M_I / Δmax := by gcongr
      _ ≤ (I.card * Δmax) / Δmax := by
          gcongr
          calc M_I ≤ ∑ _e ∈ I, Δmax := Finset.sum_le_sum fun e he => hc_upper e (hI_sub he)
            _ = I.card * Δmax := by rw [Finset.sum_const, nsmul_eq_mul]
      _ = I.card := mul_div_cancel_right₀ (I.card : ℝ) hΔpos.ne'
  set μ : ℝ := ∑ e ∈ I, ((C.count (e.1 * e.2) : ℝ) / 2) / (e.1 * e.2)
  set σ2 : ℝ := ∑ e ∈ I, ((C.count (e.1 * e.2) : ℝ) * ((C.count (e.1 * e.2) : ℝ) + 2) / 12) / ((e.1 * e.2 : ℕ) : ℝ) ^ 2
  have hμ_eq : μ = M_I / 2 := by
    simp only [μ, M_I, Finset.sum_div]
    exact Finset.sum_congr rfl fun e _ => by ring
  have hσ2_lo : 1 / (24 * (2 ^ dmax : ℝ) * R) ≤ σ2 := by
    calc 1 / (24 * (2 ^ dmax : ℝ) * R)
        = (1 / 12) * (1 / (4 * (2 ^ dmax : ℝ) * R)) * 2 := by ring
      _ ≤ (1 / 12) * (1 / (4 * (2 ^ dmax : ℝ) * R)) * M_I := by gcongr
      _ = ∑ e ∈ I, ((1 / 12) * (1 / (4 * (2 ^ dmax : ℝ) * R))) * ((C.count (e.1 * e.2) : ℝ) / (e.1 * e.2)) := by
          rw [Finset.mul_sum]
      _ ≤ σ2 := by
          simp only [σ2]
          refine Finset.sum_le_sum fun e he => ?_
          have hc1 : (0 : ℝ) ≤ C.count (e.1 * e.2) := Nat.cast_nonneg _
          have hlo := hc_lower e (hI_sub he)
          have hcast : ((e.1 * e.2 : ℕ) : ℝ) ^ 2 = ((e.1 : ℝ) * e.2) ^ 2 := by push_cast; ring
          rw [hcast]
          calc (1 / 12) * (1 / (4 * (2 ^ dmax : ℝ) * R)) * ((C.count (e.1 * e.2) : ℝ) / ((e.1 : ℝ) * e.2))
              ≤ (1 / 12) * ((C.count (e.1 * e.2) : ℝ) / ((e.1 : ℝ) * e.2)) *
                ((C.count (e.1 * e.2) : ℝ) / ((e.1 : ℝ) * e.2)) := by gcongr
            _ = (C.count (e.1 * e.2) : ℝ) ^ 2 / 12 / ((e.1 : ℝ) * e.2) ^ 2 := by ring
            _ ≤ (C.count (e.1 * e.2) : ℝ) * ((C.count (e.1 * e.2) : ℝ) + 2) / 12 / ((e.1 : ℝ) * e.2) ^ 2 := by
                gcongr; nlinarith
  have hσ2_hi : σ2 ≤ 1 / ((2 ^ dmin : ℝ) * R) := by
    calc σ2 ≤ ∑ e ∈ I, ((1 / 4) * Δmax) * ((C.count (e.1 * e.2) : ℝ) / (e.1 * e.2)) := by
          simp only [σ2]
          refine Finset.sum_le_sum fun e he => ?_
          have hs := hS e (hI_sub he)
          have hc1 : (1 : ℝ) ≤ C.count (e.1 * e.2) := by
            exact_mod_cast (show 1 ≤ C.count (e.1 * e.2) by have h105 := hs.2.2.2.2.2.2.1; omega)
          have hup := hc_upper e (hI_sub he)
          have hcast : ((e.1 * e.2 : ℕ) : ℝ) ^ 2 = ((e.1 : ℝ) * e.2) ^ 2 := by push_cast; ring
          rw [hcast]
          calc (C.count (e.1 * e.2) : ℝ) * ((C.count (e.1 * e.2) : ℝ) + 2) / 12 / ((e.1 : ℝ) * e.2) ^ 2
              ≤ (3 * (C.count (e.1 * e.2) : ℝ) ^ 2) / 12 / ((e.1 : ℝ) * e.2) ^ 2 := by
                have hnum : (C.count (e.1 * e.2) : ℝ) * ((C.count (e.1 * e.2) : ℝ) + 2) ≤
                    3 * (C.count (e.1 * e.2) : ℝ) ^ 2 := by nlinarith
                gcongr
            _ = (1 / 4) * ((C.count (e.1 * e.2) : ℝ) / ((e.1 : ℝ) * e.2)) *
                ((C.count (e.1 * e.2) : ℝ) / ((e.1 : ℝ) * e.2)) := by ring
            _ ≤ (1 / 4) * Δmax * ((C.count (e.1 * e.2) : ℝ) / ((e.1 : ℝ) * e.2)) := by gcongr
      _ = (1 / 4) * Δmax * M_I := by rw [← Finset.mul_sum]
      _ ≤ (1 / 4) * Δmax * 3 := by
          have : Δmax ≤ 1 := by simp only [Δmax]; rw [div_le_one (by positivity)]; linarith
          gcongr; linarith
      _ ≤ Δmax := by linarith [show 0 ≤ Δmax by positivity]
  have hσ2_pos : 0 < σ2 := lt_of_lt_of_le (by positivity) hσ2_lo
  have hσ2_le_one : σ2 ≤ 1 := hσ2_hi.trans (by rw [div_le_one (by positivity)]; linarith)
  set Umid : ℝ := (2 ^ dmin : ℝ) * R / 4
  have h2dminR_le_N : (2 ^ dmin : ℝ) * R ≤ N := by
    have : I.Nonempty := by
      by_contra he; rw [Finset.not_nonempty_iff_eq_empty] at he
      simp only [M_I, he, Finset.sum_empty] at hMI_lo; norm_num at hMI_lo
    obtain ⟨e, he⟩ := this
    have hs := hS e (hI_sub he)
    have h1 : 2 ^ dmin ≤ e.1 := (Nat.pow_le_pow_right (by norm_num) hs.2.2.2.2.2.2.2.2.2.1).trans
      ((Nat.le_mul_of_pos_right _ (by omega : 0 < C.count (e.1 * e.2))).trans hs.2.2.2.2.2.2.2.1.le)
    have h2 : R ≤ e.2 := hs.2.2.2.2.1.le
    exact_mod_cast (Nat.mul_le_mul h1 h2).trans hs.2.2.2.1
  have hUmid_pos : 0 < Umid := by positivity
  have hUmid_le : Umid ≤ N := by simp only [Umid]; linarith
  -- Verify Engine 2 hypotheses in both regimes
  have h_t0 : 20 * Real.sqrt (Real.log N) / Real.sqrt σ2 < Umid := by
    have hsq_goal : (20 * Real.sqrt (Real.log N)) ^ 2 < Umid ^ 2 * σ2 := by
      rw [mul_pow, Real.sq_sqrt hlogN.le]
      rcases hR_mix with hd_eq | ⟨hd0, hdmax_le, hR6⟩
      · subst hd_eq
        calc 20 ^ 2 * Real.log N = 400 * Real.log N := by norm_num
          _ < (2 ^ dmin * R : ℝ) / 384 := by linarith
          _ = (((2 ^ dmin : ℝ) * R / 4) ^ 2) * (1 / (24 * (2 ^ dmin : ℝ) * R)) := by
              field_simp [(by positivity : (0 : ℝ) < (2 ^ dmin : ℝ) * R)]; ring
          _ ≤ Umid ^ 2 * σ2 := by gcongr
      · subst hd0
        have hdmax_pos : (0 : ℝ) < 2 ^ dmax := by positivity
        have h384 : 384 * (2 ^ dmax : ℝ) ≤ 768 * Real.log N ^ 2 := by linarith
        have hRgt : 400 * Real.log N * (768 * Real.log N ^ 2) < (R : ℝ) := by
          have : 400 * Real.log N * (768 * Real.log N ^ 2) = 307200 * Real.log N ^ 3 := by ring
          have hl3 : Real.log N ^ 3 ≤ Real.log N ^ 6 := by
            have h1 : (1 : ℝ) ≤ Real.log N := by linarith
            exact pow_le_pow_right₀ h1 (by norm_num)
          have : 307200 * Real.log N ^ 3 < 10 ^ 5 * Real.log N ^ 6 := by
            have h1 : (1 : ℝ) ≤ Real.log N := by linarith only [hlogN_big]
            have h2 : (10 : ℝ) ≤ Real.log N ^ 2 := by nlinarith only [hlogN_big]
            have h3 : (10 : ℝ) ≤ Real.log N ^ 3 := by nlinarith only [hlogN_big, h2]
            have h6 : 10 * Real.log N ^ 3 ≤ Real.log N ^ 6 := by
              have : Real.log N ^ 6 = Real.log N ^ 3 * Real.log N ^ 3 := by ring
              nlinarith only [this, h3]
            linarith only [h6, h3]
          linarith only [this, hR6]
        calc 20 ^ 2 * Real.log N = 400 * Real.log N := by norm_num
          _ < (R : ℝ) / (768 * Real.log N ^ 2) := (lt_div_iff₀ (by positivity)).mpr hRgt
          _ ≤ (R : ℝ) / (384 * (2 ^ dmax : ℝ)) :=
              div_le_div_of_nonneg_left hR_pos.le (by positivity) h384
          _ = (((2 ^ 0 : ℝ) * R / 4) ^ 2) * (1 / (24 * (2 ^ dmax : ℝ) * R)) := by
              simp only [pow_zero, one_mul]; field_simp [hR_pos.ne', hdmax_pos.ne']; ring
          _ ≤ Umid ^ 2 * σ2 := mul_le_mul_of_nonneg_left hσ2_lo (sq_nonneg Umid)
    have hlt_sq : (20 * Real.sqrt (Real.log N) / Real.sqrt σ2) ^ 2 < Umid ^ 2 := by
      rw [div_pow, Real.sq_sqrt hσ2_pos.le, div_lt_iff₀ hσ2_pos]; exact hsq_goal
    exact lt_of_pow_lt_pow_left₀ 2 hUmid_pos.le hlt_sq
  have h_mu : 2 * π * (20 * Real.sqrt (Real.log N) / Real.sqrt σ2) *
      |μ - (1 - ((N : ℝ) + 1)⁻¹ / 2)| ≤ π / 3 :=
    uniform_slice_mu_bd N R dmin dmax M_I μ σ2 Δmax hlogN_big hlogN hR_pos hR_lo hR_mix rfl hμ_eq hMI_lo hMI_hi hσ2_lo hσ2_pos h2dminR_le_N
  have hRN_le_N : (R : ℝ) ≤ N := by
    have hne : I.Nonempty := by
      by_contra he; rw [Finset.not_nonempty_iff_eq_empty] at he
      simp only [M_I, he, Finset.sum_empty] at hMI_lo; norm_num at hMI_lo
    obtain ⟨e, he⟩ := hne
    have hs := hS e (hI_sub he)
    exact_mod_cast (hs.2.2.2.2.1.le.trans (Nat.le_mul_of_pos_left _ hs.1.pos)).trans hs.2.2.2.1
  have h_main : π * (((N : ℝ) + 1)⁻¹ / 2) / (16 * Real.sqrt σ2) ≤ 1 / 2 :=
    uniform_slice_main_bd N R dmin dmax σ2 hN1000 hlogN_big hlogN hR_pos hRN_le_N hR_mix hσ2_lo h2dminR_le_N
  have h_mid : ∀ e ∈ I, ((C.count (e.1 * e.2) : ℝ) + 1) * Umid / (e.1 * e.2) ≤ 1 / 2 := by
    intro e he
    have hs := hS e (hI_sub he)
    have hup := hc_upper e (hI_sub he)
    have hc1 : (1 : ℝ) ≤ C.count (e.1 * e.2) := by
      exact_mod_cast Nat.le_of_lt (lt_trans (by norm_num : 1 < 10 ^ 5) hs.2.2.2.2.2.2.1)
    have h2 : ((C.count (e.1 * e.2) : ℝ) + 1) / (e.1 * e.2) ≤ 2 * Δmax := by
      have hc2 : (C.count (e.1 * e.2) : ℝ) + 1 ≤ 2 * C.count (e.1 * e.2) := by linarith only [hc1]
      calc ((C.count (e.1 * e.2) : ℝ) + 1) / (e.1 * e.2)
          ≤ (2 * C.count (e.1 * e.2)) / (e.1 * e.2) := div_le_div_of_nonneg_right hc2 (by positivity)
        _ = 2 * ((C.count (e.1 * e.2) : ℝ) / (e.1 * e.2)) := by ring
        _ ≤ 2 * Δmax := mul_le_mul_of_nonneg_left hup (by norm_num)
    calc ((C.count (e.1 * e.2) : ℝ) + 1) * Umid / (e.1 * e.2)
        = (((C.count (e.1 * e.2) : ℝ) + 1) / (e.1 * e.2)) * Umid := by ring
      _ ≤ (2 * Δmax) * Umid := mul_le_mul_of_nonneg_right h2 hUmid_pos.le
      _ = 1 / 2 := by simp only [Δmax, Umid]; field_simp [(by positivity : (0 : ℝ) < (2 ^ dmin : ℝ) * R)]; ring
  have h_phase : ∀ e ∈ I, ((C.count (e.1 * e.2) : ℝ) + 1) *
      (20 * Real.sqrt (Real.log N) / Real.sqrt σ2) / (e.1 * e.2) ≤ 1 / 2 := by
    intro e he
    refine le_trans ?_ (h_mid e he)
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h_t0.le (by positivity)) (by positivity)
  -- Range 3: Umid < u ≤ 1000 * (N + 1)^2
  have hlast_ne : lastAll.Nonempty := by
    by_contra he; rw [Finset.not_nonempty_iff_eq_empty] at he
    simp only [he, Finset.sum_empty] at hrem_le; linarith only [hrem_pos, hrem_le]
  have h_range3 : ∀ u : ℝ, Umid < u → u ≤ 1000 * ((N : ℝ) + 1) ^ 2 →
      ∏ e ∈ I, |dirichletRatio (C.count (e.1 * e.2) + 1) (u / (e.1 * e.2))| ≤ (N : ℝ) ^ (-100 : ℝ) :=
    fun u hu1 hu2 => uniform_slice_range3 N R hN1000 hlogN_big hlogN C S dmin dmax hS
      hR_ge_big hR_lo hR_pos hR_ge16 hR_ge2 hR_mix Rset hgood_r SR hSR_sub rlast fullI lastAll Blast I
      rfl rfl hBlast_sub hlast_ne rfl hI_sub hdisj_IB hI_card_lo Umid rfl hUmid_pos u hu1 hu2
  -- Call Engine 2 and lift back to a submultiset of C
  obtain ⟨b, hb_le, hlo, hhi⟩ := exists_sub_of_uniform_good N hN1000 I (fun e => e.1 * e.2)
    (fun e => C.count (e.1 * e.2))
    (fun e he => by
      have hs := hS e (hI_sub he)
      exact ⟨by linarith [hs.2.2.2.2.2.2.1], Nat.mul_pos hs.1.pos hs.2.1.pos⟩)
    μ (by simp only [μ, Nat.cast_mul]) σ2 (by simp only [σ2, Nat.cast_mul]) hσ2_pos hσ2_le_one
    Umid hUmid_pos hUmid_le h_t0 h_mu h_main
    (fun e he => by simpa only [Nat.cast_mul] using h_phase e he)
    (fun e he => by simpa only [Nat.cast_mul] using h_mid e he)
    (fun u hu1 hu2 => by simpa only [Nat.cast_mul] using h_range3 u hu1 hu2)
    (by linarith)
  have hinj_I : Set.InjOn (fun e : ℕ × ℕ => e.1 * e.2) (I : Set (ℕ × ℕ)) := by
    intro e₁ he₁ e₂ he₂ heq
    dsimp only at heq
    have h1 := hS e₁ (hI_sub he₁)
    have h2 := hS e₂ (hI_sub he₂)
    have hp1 : e₁.1 ∣ e₂.1 * e₂.2 := heq ▸ dvd_mul_right _ _
    have hpe : e₁.1 = e₂.1 ∨ e₁.1 = e₂.2 := by
      rcases h1.1.dvd_mul.mp hp1 with h | h
      · exact Or.inl ((Nat.prime_dvd_prime_iff_eq h1.1 h2.1).mp h)
      · exact Or.inr ((Nat.prime_dvd_prime_iff_eq h1.1 h2.2.1).mp h)
    rcases hpe with hp | hp
    · have hr : e₁.2 = e₂.2 := Nat.eq_of_mul_eq_mul_left h1.1.pos (hp ▸ heq)
      exact Prod.ext hp hr
    · exfalso
      have hr : e₁.2 = e₂.1 := by rw [hp, mul_comm e₂.1 e₂.2] at heq; exact Nat.eq_of_mul_eq_mul_left h2.2.1.pos heq
      omega
  set Sden := I.image (fun e : ℕ × ℕ => e.1 * e.2)
  let bden : ℕ → ℕ := fun n => if h : ∃ e ∈ I, e.1 * e.2 = n then b (Classical.choose h) else 0
  have hbden_le : ∀ n ∈ Sden, bden n ≤ C.count n := by
    intro n hn
    have h : ∃ e ∈ I, e.1 * e.2 = n := Finset.mem_image.mp hn
    have hspec := Classical.choose_spec h
    simp only [bden, dif_pos h]
    have hle := hb_le _ hspec.1
    rwa [hspec.2] at hle
  have hsum_eq : ∑ n ∈ Sden, (bden n : ℝ) / n = ∑ e ∈ I, (b e : ℝ) / ((e.1 * e.2 : ℕ) : ℝ) := by
    rw [Finset.sum_image hinj_I]
    refine Finset.sum_congr rfl fun e he => ?_
    have hex : ∃ e' ∈ I, e'.1 * e'.2 = e.1 * e.2 := ⟨e, he, rfl⟩
    have hspec := Classical.choose_spec hex
    have heq : Classical.choose hex = e := hinj_I hspec.1 he hspec.2
    simp only [bden, dif_pos hex, heq]
  obtain ⟨T, hTle, hTmass⟩ := submultiset_of_counts C Sden bden hbden_le
  exact ⟨T, hTle, by rwa [hTmass, hsum_eq], by rwa [hTmass, hsum_eq]⟩

private lemma main_trash_le
    (N : ℕ) (C : Multiset ℕ)
    (hNexp10 : Real.exp (Real.exp 10) ≤ (N : ℝ))
    (hlogN_big : (10 ^ 24 : ℝ) ≤ Real.log N)
    (hlogN_pos : 0 < Real.log N)
    (hllN_ge : (10 ^ 6 : ℝ) ≤ Real.log (Real.log N))
    (hmem : ∀ n ∈ C, 2 ≤ n ∧ ¬ Nat.Prime n ∧ n ≤ N)
    (hsemi : ∀ n ∈ C, ∃ p r : ℕ, Nat.Prime p ∧ Nat.Prime r ∧ n = p * r)
    (hcnt : ∀ n ∈ C, ∀ p : ℕ, Nat.Prime p → p ∣ n → C.count n < p) :
    let U := C.toFinset
    let Strash := U.filter (fun n =>
      (n.minFac : ℝ) ≤ 200 * Real.log N ∨ n.minFac = n / n.minFac ∨ ((n / n.minFac : ℕ) : ℝ) ≤ 2 * 10 ^ 6 * Real.log N)
    ∑ n ∈ Strash, (C.count n : ℝ) / n ≤ 22000 * Real.log N := by
  intro U Strash
  set T1 := U.filter (fun n => (n.minFac : ℝ) ≤ 200 * Real.log N)
  set T2 := U.filter (fun n => n.minFac = n / n.minFac)
  set T3 := U.filter (fun n => ((n / n.minFac : ℕ) : ℝ) ≤ 2 * 10 ^ 6 * Real.log N)
  have hcov : Strash ⊆ T1 ∪ (T2 ∪ T3) := by
    intro n hn
    simp only [Strash, T1, T2, T3, Finset.mem_union, Finset.mem_filter] at hn ⊢
    rcases hn.2 with h | h | h
    · exact Or.inl ⟨hn.1, h⟩
    · exact Or.inr (Or.inl ⟨hn.1, h⟩)
    · exact Or.inr (Or.inr ⟨hn.1, h⟩)
  have hT1 : ∑ n ∈ T1, (C.count n : ℝ) / n ≤ 20000 * Real.log N := by
    set P1 : ℕ := ⌊200 * Real.log N⌋₊
    have hP1_ge : 16 ≤ P1 := by
      exact_mod_cast (by linarith : (16 : ℝ) ≤ 200 * Real.log N) |> fun h =>
        Nat.le_floor h
    have hlogP1 : Real.log (Real.log N) ≤ Real.log P1 := by
      have h1 : Real.log N ≤ P1 := by
        have hlt := Nat.lt_floor_add_one (200 * Real.log N)
        linarith only [hlt, hlogN_big]
      exact Real.log_le_log hlogN_pos h1
    set PP1 := (Finset.Icc 1 P1).filter Nat.Prime
    set RR1 := (Finset.Icc 1 N).filter Nat.Prime
    have hinj : ∀ x ∈ T1, ∀ y ∈ T1, (x.minFac, x / x.minFac) = (y.minFac, y / y.minFac) → x = y := by
      intro x hx y hy heq
      have hx1 := hmem x (Multiset.mem_toFinset.mp (Finset.mem_filter.mp hx).1)
      have hy1 := hmem y (Multiset.mem_toFinset.mp (Finset.mem_filter.mp hy).1)
      have dx := (semiprime_minFac_decomp ⟨hx1.1, hx1.2.1⟩ (hsemi x (Multiset.mem_toFinset.mp (Finset.mem_filter.mp hx).1))).2.2.2
      have dy := (semiprime_minFac_decomp ⟨hy1.1, hy1.2.1⟩ (hsemi y (Multiset.mem_toFinset.mp (Finset.mem_filter.mp hy).1))).2.2.2
      exact dx.trans ((congrArg₂ (· * ·) (congrArg Prod.fst heq) (congrArg Prod.snd heq)).trans dy.symm)
    calc ∑ n ∈ T1, (C.count n : ℝ) / n
        ≤ ∑ n ∈ T1, ((n / n.minFac : ℕ) : ℝ)⁻¹ := by
          refine Finset.sum_le_sum fun n hn => ?_
          have hnC := Multiset.mem_toFinset.mp (Finset.mem_filter.mp hn).1
          have hm := hmem n hnC
          obtain ⟨hp, _, _, hnpr⟩ := semiprime_minFac_decomp ⟨hm.1, hm.2.1⟩ (hsemi n hnC)
          have hc := (hcnt n hnC n.minFac hp (Nat.minFac_dvd n)).le
          rw [show (n : ℝ) = (n.minFac : ℝ) * ((n / n.minFac : ℕ) : ℝ) by exact_mod_cast hnpr]
          have hne : (n.minFac : ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
          calc (C.count n : ℝ) / ((n.minFac : ℝ) * ((n / n.minFac : ℕ) : ℝ))
              ≤ (n.minFac : ℝ) / ((n.minFac : ℝ) * ((n / n.minFac : ℕ) : ℝ)) := by gcongr
            _ = ((n / n.minFac : ℕ) : ℝ)⁻¹ := by field_simp [hne]
      _ = ∑ pr ∈ T1.image (fun n : ℕ => (n.minFac, n / n.minFac)), ((pr.2 : ℕ) : ℝ)⁻¹ :=
          (Finset.sum_image (f := fun pr : ℕ × ℕ => ((pr.2 : ℕ) : ℝ)⁻¹) hinj).symm
      _ ≤ ∑ pr ∈ PP1 ×ˢ RR1, ((pr.2 : ℕ) : ℝ)⁻¹ := by
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
          intro pr hpr
          obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hpr
          obtain ⟨hnU, hple⟩ := Finset.mem_filter.mp hn
          have hnC := Multiset.mem_toFinset.mp hnU
          have hm := hmem n hnC
          obtain ⟨hp, hr, _, _⟩ := semiprime_minFac_decomp ⟨hm.1, hm.2.1⟩ (hsemi n hnC)
          exact Finset.mem_product.mpr
            ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp.one_lt.le, Nat.le_floor hple⟩, hp⟩,
             Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hr.one_lt.le, (Nat.div_le_self _ _).trans hm.2.2⟩, hr⟩⟩
      _ = (PP1.card : ℝ) * ∑ r ∈ RR1, (r : ℝ)⁻¹ := by
          simp only [Finset.sum_product, Finset.sum_const, nsmul_eq_mul]
      _ ≤ (10 * P1 / Real.log P1) * (10 * Real.log (Real.log N)) := by
          gcongr
          · exact card_prime_le P1 hP1_ge
          · exact sum_inv_prime_le_15 N hNexp10
      _ ≤ (10 * (200 * Real.log N) / Real.log (Real.log N)) * (10 * Real.log (Real.log N)) := by
          gcongr; exact Nat.floor_le (by positivity)
      _ = 20000 * Real.log N := by
          field_simp [(lt_of_lt_of_le (by norm_num : (0 : ℝ) < 10 ^ 6) hllN_ge).ne']; ring
  have hT2 : ∑ n ∈ T2, (C.count n : ℝ) / n ≤ 100 * Real.log N := by
    have hinj : ∀ x ∈ T2, ∀ y ∈ T2, x.minFac = y.minFac → x = y := by
      intro x hx y hy heq
      have hx1 := hmem x (Multiset.mem_toFinset.mp (Finset.mem_filter.mp hx).1)
      have hy1 := hmem y (Multiset.mem_toFinset.mp (Finset.mem_filter.mp hy).1)
      have dx := (semiprime_minFac_decomp ⟨hx1.1, hx1.2.1⟩ (hsemi x (Multiset.mem_toFinset.mp (Finset.mem_filter.mp hx).1))).2.2.2
      have dy := (semiprime_minFac_decomp ⟨hy1.1, hy1.2.1⟩ (hsemi y (Multiset.mem_toFinset.mp (Finset.mem_filter.mp hy).1))).2.2.2
      have hx2 := (Finset.mem_filter.mp hx).2
      have hy2 := (Finset.mem_filter.mp hy).2
      rw [dx, dy, ← hx2, ← hy2, heq]
    calc ∑ n ∈ T2, (C.count n : ℝ) / n
        ≤ ∑ n ∈ T2, (n.minFac : ℝ)⁻¹ := by
          refine Finset.sum_le_sum fun n hn => ?_
          have hnC := Multiset.mem_toFinset.mp (Finset.mem_filter.mp hn).1
          have hm := hmem n hnC
          obtain ⟨hp, _, _, hnpr⟩ := semiprime_minFac_decomp ⟨hm.1, hm.2.1⟩ (hsemi n hnC)
          have hc := (hcnt n hnC n.minFac hp (Nat.minFac_dvd n)).le
          rw [show (n : ℝ) = (n.minFac : ℝ) * (n.minFac : ℝ) by
            have := (Finset.mem_filter.mp hn).2; rw [← this] at hnpr; exact_mod_cast hnpr]
          have hne : (n.minFac : ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
          calc (C.count n : ℝ) / ((n.minFac : ℝ) * n.minFac)
              ≤ (n.minFac : ℝ) / ((n.minFac : ℝ) * n.minFac) := by gcongr
            _ = (n.minFac : ℝ)⁻¹ := by field_simp [hne]
      _ = ∑ p ∈ T2.image Nat.minFac, ((p : ℕ) : ℝ)⁻¹ := (Finset.sum_image (f := fun p : ℕ => ((p : ℕ) : ℝ)⁻¹) hinj).symm
      _ ≤ ∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime, (p : ℝ)⁻¹ := by
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
          intro p hp; obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hp
          have hnC := Multiset.mem_toFinset.mp (Finset.mem_filter.mp hn).1
          have hm := hmem n hnC
          have hpr := (semiprime_minFac_decomp ⟨hm.1, hm.2.1⟩ (hsemi n hnC)).1
          exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hpr.one_lt.le, (Nat.le_of_dvd (by omega) (Nat.minFac_dvd n)).trans hm.2.2⟩, hpr⟩
      _ ≤ 10 * Real.log (Real.log N) := sum_inv_prime_le_15 N hNexp10
      _ ≤ 100 * Real.log N := by
          have hll_le : Real.log (Real.log N) ≤ Real.log N :=
            (Real.log_le_sub_one_of_pos hlogN_pos).trans (by linarith only [])
          linarith only [hll_le, hlogN_pos]
  have hT3' : ∑ n ∈ T3, (C.count n : ℝ) / n ≤ 1000 * Real.log N := by
    set R3 : ℕ := ⌊2 * 10 ^ 6 * Real.log N⌋₊
    set Rs : ℕ := Nat.sqrt R3
    have hR3_ge : 256 ≤ R3 := Nat.le_floor (by linarith only [hlogN_big] : (256 : ℝ) ≤ 2 * 10 ^ 6 * Real.log N)
    have hlogR3 : Real.log (Real.log N) ≤ Real.log R3 :=
      Real.log_le_log hlogN_pos (by
        have hlt := Nat.lt_floor_add_one (2 * 10 ^ 6 * Real.log N)
        linarith only [hlt, hlogN_big])
    have hRs_ge : 16 ≤ Rs := Nat.le_sqrt.mpr (by omega)
    have hinj : ∀ x ∈ T3, ∀ y ∈ T3, (x.minFac, x / x.minFac) = (y.minFac, y / y.minFac) → x = y := by
      intro x hx y hy heq
      have hx1 := hmem x (Multiset.mem_toFinset.mp (Finset.mem_filter.mp hx).1)
      have hy1 := hmem y (Multiset.mem_toFinset.mp (Finset.mem_filter.mp hy).1)
      have dx := (semiprime_minFac_decomp ⟨hx1.1, hx1.2.1⟩ (hsemi x (Multiset.mem_toFinset.mp (Finset.mem_filter.mp hx).1))).2.2.2
      have dy := (semiprime_minFac_decomp ⟨hy1.1, hy1.2.1⟩ (hsemi y (Multiset.mem_toFinset.mp (Finset.mem_filter.mp hy).1))).2.2.2
      have h12 : x.minFac * (x / x.minFac) = y.minFac * (y / y.minFac) :=
        congrArg (fun p : ℕ × ℕ => p.1 * p.2) heq
      exact dx.trans (h12.trans dy.symm)
    set RR3 := (Finset.Icc 1 R3).filter Nat.Prime
    have h1 : ∑ n ∈ T3, (C.count n : ℝ) / n ≤
        ∑ r ∈ RR3, (((Finset.Icc 1 r).filter Nat.Prime).card : ℝ) / r := by
      calc ∑ n ∈ T3, (C.count n : ℝ) / n
          ≤ ∑ n ∈ T3, ((n / n.minFac : ℕ) : ℝ)⁻¹ := by
            refine Finset.sum_le_sum fun n hn => ?_
            have hnC := Multiset.mem_toFinset.mp (Finset.mem_filter.mp hn).1
            have hm := hmem n hnC
            obtain ⟨hp, _, _, hnpr⟩ := semiprime_minFac_decomp ⟨hm.1, hm.2.1⟩ (hsemi n hnC)
            have hc := (hcnt n hnC n.minFac hp (Nat.minFac_dvd n)).le
            rw [show (n : ℝ) = (n.minFac : ℝ) * ((n / n.minFac : ℕ) : ℝ) by exact_mod_cast hnpr]
            have hne : (n.minFac : ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
            calc (C.count n : ℝ) / ((n.minFac : ℝ) * ((n / n.minFac : ℕ) : ℝ))
                ≤ (n.minFac : ℝ) / ((n.minFac : ℝ) * ((n / n.minFac : ℕ) : ℝ)) := by gcongr
              _ = ((n / n.minFac : ℕ) : ℝ)⁻¹ := by field_simp [hne]
        _ = ∑ x ∈ T3.image (fun n : ℕ => (⟨n / n.minFac, n.minFac⟩ : Σ _r : ℕ, ℕ)), ((x.1 : ℕ) : ℝ)⁻¹ := by
            have hinj' : ∀ x ∈ T3, ∀ y ∈ T3,
                (⟨x / x.minFac, x.minFac⟩ : Σ _r : ℕ, ℕ) = ⟨y / y.minFac, y.minFac⟩ → x = y := by
              intro x hx y hy h
              exact hinj x hx y hy (Prod.ext (congrArg Sigma.snd h) (congrArg Sigma.fst h))
            exact (Finset.sum_image (f := fun x : Σ _r : ℕ, ℕ => ((x.1 : ℕ) : ℝ)⁻¹) hinj').symm
        _ ≤ ∑ x ∈ RR3.sigma (fun r => (Finset.Icc 1 r).filter Nat.Prime), ((x.1 : ℕ) : ℝ)⁻¹ := by
            refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => by positivity
            intro x hx; obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hx
            obtain ⟨hnU, hrle⟩ := Finset.mem_filter.mp hn
            have hnC := Multiset.mem_toFinset.mp hnU
            have hm := hmem n hnC
            obtain ⟨hp, hr, hprle, _⟩ := semiprime_minFac_decomp ⟨hm.1, hm.2.1⟩ (hsemi n hnC)
            exact Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hr.one_lt.le, Nat.le_floor hrle⟩, hr⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp.one_lt.le, hprle⟩, hp⟩⟩
        _ = ∑ r ∈ RR3, (((Finset.Icc 1 r).filter Nat.Prime).card : ℝ) / r := by
            rw [Finset.sum_sigma]; refine Finset.sum_congr rfl fun r _ => by
              simp only [Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]
    refine h1.trans ?_
    have hsplit : RR3 = RR3.filter (fun r => r ≤ Rs) ∪ RR3.filter (fun r => Rs < r) := by
      ext r; simp only [Finset.mem_union, Finset.mem_filter]; by_cases h : r ≤ Rs <;> simp [h, not_le.mp]
    rw [hsplit, Finset.sum_union (Finset.disjoint_left.mpr fun r h1 h2 => by
      linarith [(Finset.mem_filter.mp h1).2, (Finset.mem_filter.mp h2).2])]
    have hsmall : ∑ r ∈ RR3.filter (fun r => r ≤ Rs), (((Finset.Icc 1 r).filter Nat.Prime).card : ℝ) / r ≤
        Real.sqrt (2 * 10 ^ 6 * Real.log N) := by
      calc ∑ r ∈ RR3.filter (fun r => r ≤ Rs), (((Finset.Icc 1 r).filter Nat.Prime).card : ℝ) / r
          ≤ ∑ _r ∈ RR3.filter (fun r => r ≤ Rs), (1 : ℝ) := by
            refine Finset.sum_le_sum fun r hr => ?_
            have hr1 : 1 ≤ r := (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hr).1).1).1
            rw [div_le_one (by exact_mod_cast (show 0 < r by omega))]
            exact_mod_cast (Finset.card_le_card (Finset.filter_subset _ _)).trans (by simp)
        _ ≤ (Rs : ℝ) := by
            have : (RR3.filter (fun r => r ≤ Rs)).card ≤ (Finset.Icc 1 Rs).card :=
              Finset.card_le_card fun r hr =>
                Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hr).1).1).1,
                  (Finset.mem_filter.mp hr).2⟩
            simpa using (show ((RR3.filter (fun r => r ≤ Rs)).card : ℝ) ≤ (Finset.Icc 1 Rs).card by exact_mod_cast this)
        _ ≤ Real.sqrt (2 * 10 ^ 6 * Real.log N) := by
            rw [← Real.sqrt_sq (Nat.cast_nonneg Rs)]
            exact Real.sqrt_le_sqrt (by
              have hsq' : (Rs : ℝ) ^ 2 ≤ R3 := by
                have hnat : Rs * Rs ≤ R3 := Nat.sqrt_le R3
                have hR : (Rs : ℝ) * Rs ≤ R3 := by exact_mod_cast hnat
                rwa [← sq] at hR
              exact hsq'.trans (Nat.floor_le (by positivity)))
    have hbig : ∑ r ∈ RR3.filter (fun r => Rs < r), (((Finset.Icc 1 r).filter Nat.Prime).card : ℝ) / r ≤
        400 * Real.log N := by
      calc ∑ r ∈ RR3.filter (fun r => Rs < r), (((Finset.Icc 1 r).filter Nat.Prime).card : ℝ) / r
          ≤ ∑ _r ∈ RR3.filter (fun r => Rs < r), (20 / Real.log (Real.log N)) := by
            refine Finset.sum_le_sum fun r hr => ?_
            have hrr := (Finset.mem_filter.mp hr).2
            have hr16 : 16 ≤ r := by omega
            have hlogr : Real.log (Real.log N) / 2 ≤ Real.log r := by
              have hsq : (R3 : ℝ) ≤ (r : ℝ) ^ 2 := by
                have : R3 < (Rs + 1) * (Rs + 1) := Nat.lt_succ_sqrt R3
                have : Rs + 1 ≤ r := hrr
                have hnat : R3 ≤ r ^ 2 := by rw [sq]; nlinarith only [‹R3 < (Rs + 1) * (Rs + 1)›, hrr]
                exact_mod_cast hnat
              have hl := Real.log_le_log (by exact_mod_cast (show 0 < R3 by omega)) hsq
              rw [Real.log_pow] at hl; push_cast at hl
              linarith only [hl, hlogR3]
            calc (((Finset.Icc 1 r).filter Nat.Prime).card : ℝ) / r
                ≤ (10 * r / Real.log r) / r := by gcongr; exact card_prime_le r hr16
              _ = 10 / Real.log r := by field_simp [(by exact_mod_cast (show 0 < r by omega) : (0 : ℝ) < r).ne']
              _ ≤ 10 / (Real.log (Real.log N) / 2) := by gcongr
              _ = 20 / Real.log (Real.log N) := by ring
        _ ≤ (RR3.card : ℝ) * (20 / Real.log (Real.log N)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
            exact mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)) (by positivity)
        _ ≤ (10 * R3 / Real.log R3) * (20 / Real.log (Real.log N)) := by
            gcongr; exact card_prime_le R3 (by omega)
        _ ≤ (10 * (2 * 10 ^ 6 * Real.log N) / Real.log (Real.log N)) * (20 / Real.log (Real.log N)) := by
            gcongr; exact Nat.floor_le (by positivity)
        _ = 4 * 10 ^ 8 * Real.log N / Real.log (Real.log N) ^ 2 := by ring
        _ ≤ 400 * Real.log N := by
            rw [div_le_iff₀ (by positivity)]
            have hll2 : (10 ^ 12 : ℝ) ≤ Real.log (Real.log N) ^ 2 := by nlinarith only [hllN_ge]
            nlinarith only [hll2, hlogN_pos]
    have hsq_le : Real.sqrt (2 * 10 ^ 6 * Real.log N) ≤ 100 * Real.log N := by
      have h1 : (2 * 10 ^ 6 * Real.log N) ≤ (100 * Real.log N) ^ 2 := by nlinarith only [hlogN_big]
      rw [← Real.sqrt_sq (by positivity : 0 ≤ 100 * Real.log N)]
      exact Real.sqrt_le_sqrt h1
    exact (add_le_add hsmall hbig).trans (by linarith only [hsq_le, hlogN_pos])
  -- Total trash ≤ 20000 + 100 + 1000 = 21100 ≤ 22000 log N
  have h1_tr : ∑ n ∈ Strash, (C.count n : ℝ) / n ≤ ∑ n ∈ T1 ∪ (T2 ∪ T3), (C.count n : ℝ) / n :=
    Finset.sum_le_sum_of_subset_of_nonneg hcov (fun _ _ _ => by positivity)
  have h2_tr : ∑ n ∈ T1 ∪ (T2 ∪ T3), (C.count n : ℝ) / n ≤
      ∑ n ∈ T1, (C.count n : ℝ) / n + ∑ n ∈ T2 ∪ T3, (C.count n : ℝ) / n :=
    sum_union_le_of_nonneg (fun _ => by positivity)
  have h3_tr : ∑ n ∈ T2 ∪ T3, (C.count n : ℝ) / n ≤
      ∑ n ∈ T2, (C.count n : ℝ) / n + ∑ n ∈ T3, (C.count n : ℝ) / n :=
    sum_union_le_of_nonneg (fun _ => by positivity)
  linarith only [h1_tr, h2_tr, h3_tr, hT1, hT2, hT3', hlogN_pos]

private lemma main_Ebad_le
    (N : ℕ) (C : Multiset ℕ) (Efinal : Finset (ℕ × ℕ)) (dMax : ℕ)
    (hlogN_big : (10 ^ 24 : ℝ) ≤ Real.log N)
    (hlogN_pos : 0 < Real.log N)
    (hllN_pos : 0 < Real.log (Real.log N))
    (hdMax_le : (dMax : ℝ) + 1 ≤ 4 * Real.log (Real.log N))
    (hE_prop : ∀ e ∈ Efinal,
      Nat.Prime e.1 ∧ Nat.Prime e.2 ∧ e.1 < e.2 ∧ e.1 * e.2 ≤ N ∧
      10 ^ 5 < C.count (e.1 * e.2) ∧
      200 * Real.log N < (e.1 : ℝ) ∧
      2 * 10 ^ 6 * Real.log N < (e.2 : ℝ) ∧
      (e.2 : ℝ) < (e.1 : ℝ) * Real.log N ^ 2 ∧
      (e.1 : ℝ) < (C.count (e.1 * e.2) : ℝ) * Real.log N ^ 2 ∧
      2 ^ (Nat.log 2 (e.1 / C.count (e.1 * e.2))) * C.count (e.1 * e.2) < e.1 ∧
      e.1 < 2 ^ (Nat.log 2 (e.1 / C.count (e.1 * e.2)) + 1) * C.count (e.1 * e.2) ∧
      Nat.log 2 (e.1 / C.count (e.1 * e.2)) ≤ dMax) :
    let de : ℕ × ℕ → ℕ := fun e => Nat.log 2 (e.1 / C.count (e.1 * e.2))
    let Egood := Efinal.filter (fun e =>
      1000 * Real.log N / Real.log e.2 ≤
        ∑ e' ∈ Efinal.filter (fun e' => e'.2 = e.2 ∧ de e' = de e), (C.count (e'.1 * e'.2) : ℝ) / e'.1)
    ∑ e ∈ Efinal \ Egood, (C.count (e.1 * e.2) : ℝ) / (e.1 * e.2) ≤ 80000 * Real.log N := by
  intro de Egood
  set R0 : ℕ := ⌊10 ^ 6 * Real.log N⌋₊
  have hR0_ge : 16 ≤ R0 := Nat.le_floor (by linarith only [hlogN_big] : (16 : ℝ) ≤ 10 ^ 6 * Real.log N)
  have hlogR0 : Real.log (Real.log N) ≤ Real.log R0 :=
    Real.log_le_log hlogN_pos (by
      have hlt := Nat.lt_floor_add_one (10 ^ 6 * Real.log N)
      linarith only [hlt, hlogN_big])
  set RR0 := (Finset.Icc R0 N).filter Nat.Prime
  set Dset := Finset.Icc 0 dMax
  have hcov : Efinal \ Egood ⊆
      (Dset ×ˢ RR0).biUnion fun dr => (Efinal \ Egood).filter (fun e => de e = dr.1 ∧ e.2 = dr.2) := by
    intro e he
    have heF := (Finset.mem_sdiff.mp he).1
    have hp := hE_prop e heF
    rw [Finset.mem_biUnion]
    refine ⟨(de e, e.2), Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.zero_le _, hp.2.2.2.2.2.2.2.2.2.2.2⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.floor_le_of_le (by linarith only [hp.2.2.2.2.2.2.1, hlogN_pos]),
        (Nat.le_mul_of_pos_left _ hp.1.pos).trans hp.2.2.2.1⟩, hp.2.1⟩⟩,
      Finset.mem_filter.mpr ⟨he, rfl, rfl⟩⟩
  calc ∑ e ∈ Efinal \ Egood, (C.count (e.1 * e.2) : ℝ) / (e.1 * e.2)
      ≤ ∑ dr ∈ Dset ×ˢ RR0, ∑ e ∈ (Efinal \ Egood).filter (fun e => de e = dr.1 ∧ e.2 = dr.2),
          (C.count (e.1 * e.2) : ℝ) / (e.1 * e.2) := by
        refine (Finset.sum_le_sum_of_subset_of_nonneg hcov fun _ _ _ => by positivity).trans ?_
        exact sum_biUnion_le_of_nonneg (fun _ => by positivity)
    _ ≤ ∑ dr ∈ Dset ×ˢ RR0, 1000 * Real.log N * ((dr.2 : ℝ) * Real.log dr.2)⁻¹ := by
        refine Finset.sum_le_sum fun dr hdr => ?_
        set Bdr := (Efinal \ Egood).filter (fun e => de e = dr.1 ∧ e.2 = dr.2)
        by_cases hem : Bdr = ∅
        · rw [hem, Finset.sum_empty]
          have hr1 : 1 < dr.2 := (Finset.mem_filter.mp (Finset.mem_product.mp hdr).2).2.one_lt
          have hlr : 0 < Real.log dr.2 := Real.log_pos (by exact_mod_cast hr1)
          have hr0 : (0 : ℝ) < dr.2 := by exact_mod_cast (by omega : 0 < dr.2)
          positivity
        obtain ⟨e₀, he₀⟩ := Finset.nonempty_iff_ne_empty.mpr hem
        obtain ⟨he₀s, he₀d, he₀r⟩ := Finset.mem_filter.mp he₀
        have he₀nb := (Finset.mem_sdiff.mp he₀s).2
        simp only [Egood, Finset.mem_filter, (Finset.mem_sdiff.mp he₀s).1, true_and, not_le] at he₀nb
        have hsub : Bdr ⊆ Efinal.filter (fun e' => e'.2 = e₀.2 ∧ de e' = de e₀) := by
          intro e he
          obtain ⟨hes, hed, her⟩ := Finset.mem_filter.mp he
          exact Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hes).1, her.trans he₀r.symm, hed.trans he₀d.symm⟩
        have hrpos : (0 : ℝ) < dr.2 := by
          exact_mod_cast (Finset.mem_filter.mp (Finset.mem_product.mp hdr).2).2.pos
        calc ∑ e ∈ Bdr, (C.count (e.1 * e.2) : ℝ) / (e.1 * e.2)
            = (dr.2 : ℝ)⁻¹ * ∑ e ∈ Bdr, (C.count (e.1 * e.2) : ℝ) / e.1 := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun e he => by
                rw [(Finset.mem_filter.mp he).2.2]; ring
          _ ≤ (dr.2 : ℝ)⁻¹ * ∑ e' ∈ Efinal.filter (fun e' => e'.2 = e₀.2 ∧ de e' = de e₀),
                (C.count (e'.1 * e'.2) : ℝ) / e'.1 := by
              gcongr
          _ ≤ (dr.2 : ℝ)⁻¹ * (1000 * Real.log N / Real.log dr.2) := by
              exact mul_le_mul_of_nonneg_left (by rw [← he₀r]; exact he₀nb.le) (by positivity)
          _ = 1000 * Real.log N * ((dr.2 : ℝ) * Real.log dr.2)⁻¹ := by ring
    _ = (Dset.card : ℝ) * (1000 * Real.log N * ∑ r ∈ RR0, ((r : ℝ) * Real.log r)⁻¹) := by
        rw [Finset.sum_product]
        simp only [Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
    _ ≤ (4 * Real.log (Real.log N)) * (1000 * Real.log N * (20 / Real.log R0)) := by
        have hDc : (Dset.card : ℝ) ≤ 4 * Real.log (Real.log N) := by
          simp only [Dset, Nat.card_Icc, Nat.sub_zero]; exact_mod_cast hdMax_le
        have hRs := mul_le_mul_of_nonneg_left (sum_inv_prime_mul_log_ge_le (N := N) hR0_ge) (by positivity : (0 : ℝ) ≤ 1000 * Real.log N)
        exact mul_le_mul hDc hRs (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => by positivity)) (by positivity)
    _ ≤ (4 * Real.log (Real.log N)) * (1000 * Real.log N * (20 / Real.log (Real.log N))) := by
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (by norm_num) hllN_pos hlogR0) (by positivity))
          (by positivity)
    _ = 80000 * Real.log N := by field_simp [hllN_pos.ne']; ring

private lemma main_esmall_sub
    (N : ℕ) (C : Multiset ℕ) (Efinal Egood Esmall : Finset (ℕ × ℕ)) (dMax : ℕ)
    (hN1000 : 1000 ≤ N) (hlogN_12 : (10 ^ 12 : ℝ) ≤ Real.log N)
    (hllN_ge : (10 ^ 6 : ℝ) ≤ Real.log (Real.log N))
    (hlogN_pos : 0 < Real.log N) (hllN_pos : 0 < Real.log (Real.log N))
    (hsq_ll : Real.sqrt (Real.log N) * Real.log (Real.log N) ^ 2 ≤ Real.log N / 10000)
    (hdMax_le : (dMax : ℝ) + 1 ≤ 4 * Real.log (Real.log N))
    (hE_prop : ∀ e ∈ Efinal,
      Nat.Prime e.1 ∧ Nat.Prime e.2 ∧ e.1 < e.2 ∧ e.1 * e.2 ≤ N ∧
      10 ^ 5 < C.count (e.1 * e.2) ∧
      200 * Real.log N < e.1 ∧ 2 * 10 ^ 6 * Real.log N < e.2 ∧
      (e.2 : ℝ) < e.1 * Real.log N ^ 2 ∧
      (e.1 : ℝ) < C.count (e.1 * e.2) * Real.log N ^ 2 ∧
      2 ^ Nat.log 2 (e.1 / C.count (e.1 * e.2)) * C.count (e.1 * e.2) < e.1 ∧
      e.1 < 2 ^ (Nat.log 2 (e.1 / C.count (e.1 * e.2)) + 1) * C.count (e.1 * e.2) ∧
      Nat.log 2 (e.1 / C.count (e.1 * e.2)) ≤ dMax)
    (hEgood_sub : Egood ⊆ Efinal)
    (hEgood_r : ∀ r ∈ Egood.image Prod.snd, ∀ d ≤ dMax,
      let Mrd := Egood.filter (fun e => e.2 = r ∧ Nat.log 2 (e.1 / C.count (e.1 * e.2)) = d)
      Mrd.Nonempty → 1000 * Real.log N / Real.log r ≤ ∑ e ∈ Mrd, (C.count (e.1 * e.2) : ℝ) / e.1)
    (hlogp_R : ∀ e ∈ Egood, ∀ R : ℕ, R < e.2 → e.2 ≤ 2 * R → Real.log R / 4 ≤ Real.log e.1)
    (hEsmall_eq : Esmall = Egood.filter (fun e => (e.2 : ℝ) ≤ 2 * 10 ^ 5 * Real.log N ^ 6))
    (hEs : 1000 * Real.log N < ∑ e ∈ Esmall, (C.count (e.1 * e.2) : ℝ) / (e.1 * e.2)) :
    ∃ T ≤ C, 1 - ((N : ℝ) + 1)⁻¹ < (T.map (fun n : ℕ => (n : ℝ)⁻¹)).sum ∧
      (T.map (fun n : ℕ => (n : ℝ)⁻¹)).sum ≤ 1 := by
  let de : ℕ × ℕ → ℕ := fun e => Nat.log 2 (e.1 / C.count (e.1 * e.2))
  have hEsmall_sub : Esmall ⊆ Egood := by rw [hEsmall_eq]; exact Finset.filter_subset _ _
  have hEsmall_le : ∀ e ∈ Esmall, (e.2 : ℝ) ≤ 2 * 10 ^ 5 * Real.log N ^ 6 := fun e he => by
    rw [hEsmall_eq] at he; exact (Finset.mem_filter.mp he).2
  set bMin : ℕ := Nat.log 2 (⌊2 * 10 ^ 6 * Real.log N⌋₊ - 1)
  set bMax : ℕ := Nat.log 2 ⌈2 * 10 ^ 5 * Real.log N ^ 6⌉₊
  set Bset := Finset.Icc bMin bMax
  set Dset := Finset.Icc 0 dMax
  have hcov : Esmall ⊆ (Bset ×ˢ Dset).biUnion fun bd =>
      Esmall.filter (fun e => Nat.log 2 (e.2 - 1) = bd.1 ∧ de e = bd.2) := by
    intro e he
    have hp := hE_prop e (hEgood_sub (hEsmall_sub he))
    have hle := hEsmall_le e he
    rw [Finset.mem_biUnion]
    refine ⟨(Nat.log 2 (e.2 - 1), de e), Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨?_, ?_⟩,
      Finset.mem_Icc.mpr ⟨Nat.zero_le _, hp.2.2.2.2.2.2.2.2.2.2.2⟩⟩,
      Finset.mem_filter.mpr ⟨he, rfl, rfl⟩⟩
    · dsimp only
      exact Nat.log_mono_right (Nat.sub_le_sub_right (Nat.floor_le_of_le hp.2.2.2.2.2.2.1.le) 1)
    · dsimp only
      exact Nat.log_mono_right ((Nat.sub_le e.2 1).trans (by
        have := Nat.le_ceil (2 * 10 ^ 5 * Real.log N ^ 6)
        exact_mod_cast hle.trans this))
  have hBD_card : ((Bset ×ˢ Dset).card : ℝ) ≤ 100 * Real.log (Real.log N) ^ 2 := by
    have hB : (Bset.card : ℝ) ≤ 20 * Real.log (Real.log N) := by
      have hlog2 : (0.69 : ℝ) < Real.log 2 := by linarith only [Real.log_two_gt_d9]
      have hceil_pos : 0 < ⌈2 * 10 ^ 5 * Real.log N ^ 6⌉₊ :=
        Nat.ceil_pos.mpr (mul_pos (by norm_num) (pow_pos hlogN_pos 6))
      have h1nat : 2 ^ bMax ≤ ⌈2 * 10 ^ 5 * Real.log N ^ 6⌉₊ :=
        Nat.pow_log_le_self 2 hceil_pos.ne'
      have h1 : (2 : ℝ) ^ bMax ≤ (⌈2 * 10 ^ 5 * Real.log N ^ 6⌉₊ : ℝ) := by
        have := Nat.cast_le (α := ℝ).mpr h1nat
        simpa only [Nat.cast_pow, Nat.cast_ofNat] using this
      have hlogN6_ge : (1 : ℝ) ≤ Real.log N ^ 6 := one_le_pow₀ (by linarith only [hlogN_12])
      have h2 : (⌈2 * 10 ^ 5 * Real.log N ^ 6⌉₊ : ℝ) ≤ 4 * 10 ^ 5 * Real.log N ^ 6 := by
        have hcl := (Nat.ceil_lt_add_one (mul_nonneg (by norm_num) (pow_nonneg hlogN_pos.le 6) : 0 ≤ 2 * 10 ^ 5 * Real.log N ^ 6)).le
        linarith only [hcl, hlogN6_ge]
      have hl := Real.log_le_log (pow_pos (by norm_num) bMax) (h1.trans h2)
      rw [Real.log_pow, Real.log_mul (by norm_num) (pow_pos hlogN_pos 6).ne', Real.log_pow] at hl
      push_cast at hl
      have hlog4e5 : Real.log (4 * 10 ^ 5 : ℝ) ≤ 15 := by
        have hexp15 : (4 * 10 ^ 5 : ℝ) ≤ Real.exp 15 := by
          have he1 : (2.7 : ℝ) ≤ Real.exp 1 := by linarith only [Real.exp_one_gt_d9]
          have hpow : (2.7 : ℝ) ^ (15 : ℕ) ≤ Real.exp 1 ^ (15 : ℕ) :=
            pow_le_pow_left₀ (by norm_num) he1 15
          rw [← Real.exp_nat_mul, mul_one] at hpow
          have hnum : (4 * 10 ^ 5 : ℝ) ≤ (2.7 : ℝ) ^ (15 : ℕ) := by norm_num
          have h15 : Real.exp ((15 : ℕ) : ℝ) = Real.exp 15 := by norm_num
          rw [h15] at hpow
          exact hnum.trans hpow
        have := Real.log_le_log (by norm_num) hexp15
        rwa [Real.log_exp] at this
      have hcard : (Bset.card : ℝ) ≤ (bMax : ℝ) + 1 := by
        simp only [Bset, Nat.card_Icc]
        exact_mod_cast (show bMax + 1 - bMin ≤ bMax + 1 by omega)
      have hbm_nn : (0 : ℝ) ≤ (bMax : ℝ) := Nat.cast_nonneg bMax
      have hbm_mul : (bMax : ℝ) * 0.69 ≤ (bMax : ℝ) * Real.log 2 :=
        mul_le_mul_of_nonneg_left hlog2.le hbm_nn
      linarith only [hbm_mul, hl, hlog4e5, hcard, hllN_ge]
    have hD : (Dset.card : ℝ) ≤ 4 * Real.log (Real.log N) := by
      simp only [Dset, Nat.card_Icc, Nat.sub_zero]; exact_mod_cast hdMax_le
    rw [Finset.card_product]; push_cast
    calc (Bset.card : ℝ) * (Dset.card : ℝ)
        ≤ (20 * Real.log (Real.log N)) * (4 * Real.log (Real.log N)) :=
          mul_le_mul hB hD (Nat.cast_nonneg _) (by linarith only [hllN_pos])
      _ = 80 * Real.log (Real.log N) ^ 2 := by ring
      _ ≤ 100 * Real.log (Real.log N) ^ 2 := by
          linarith only [sq_nonneg (Real.log (Real.log N))]
  have hsum_ge : ∑ bd ∈ Bset ×ˢ Dset, (2 : ℝ) <
      ∑ bd ∈ Bset ×ˢ Dset, ∑ e ∈ Esmall.filter (fun e => Nat.log 2 (e.2 - 1) = bd.1 ∧ de e = bd.2),
        (C.count (e.1 * e.2) : ℝ) / (e.1 * e.2) := by
    have h1 : ∑ bd ∈ Bset ×ˢ Dset, (2 : ℝ) ≤ 200 * Real.log (Real.log N) ^ 2 := by
      rw [Finset.sum_const, nsmul_eq_mul]; linarith only [hBD_card]
    have h2 : 200 * Real.log (Real.log N) ^ 2 ≤ 1000 * Real.log N := by
      have hsq1 : (1 : ℝ) ≤ Real.sqrt (Real.log N) := by
        rw [Real.le_sqrt (by norm_num) hlogN_pos.le]; linarith only [hlogN_12]
      nlinarith only [hsq_ll, hsq1, sq_nonneg (Real.log (Real.log N))]
    have h3 : ∑ e ∈ Esmall, (C.count (e.1 * e.2) : ℝ) / (e.1 * e.2) ≤
        ∑ bd ∈ Bset ×ˢ Dset, ∑ e ∈ Esmall.filter (fun e => Nat.log 2 (e.2 - 1) = bd.1 ∧ de e = bd.2),
          (C.count (e.1 * e.2) : ℝ) / (e.1 * e.2) :=
      (Finset.sum_le_sum_of_subset_of_nonneg hcov fun _ _ _ =>
        div_nonneg (Nat.cast_nonneg _) (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))).trans
        (sum_biUnion_le_of_nonneg fun _ => div_nonneg (Nat.cast_nonneg _) (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)))
    linarith only [h1, h2, h3, hEs]
  have hex : ∃ bd ∈ Bset ×ˢ Dset,
      2 < ∑ e ∈ Esmall.filter (fun e => Nat.log 2 (e.2 - 1) = bd.1 ∧ de e = bd.2),
        (C.count (e.1 * e.2) : ℝ) / (e.1 * e.2) := by
    by_contra h; push Not at h; linarith only [hsum_ge, Finset.sum_le_sum h]
  obtain ⟨bd, hbd, hbd_mass⟩ := hex
  set Sbd := Esmall.filter (fun e => Nat.log 2 (e.2 - 1) = bd.1 ∧ de e = bd.2)
  set R := 2 ^ bd.1
  have hR_ge_big : 10 ^ 6 * Real.log N ≤ (R : ℝ) := by
    have hne_s : Sbd.Nonempty := by
      by_contra he; rw [Finset.not_nonempty_iff_eq_empty] at he; simp only [he, Finset.sum_empty] at hbd_mass; linarith only [hbd_mass]
    obtain ⟨e₀, he₀⟩ := hne_s
    obtain ⟨he₀S, he₀b, _⟩ := Finset.mem_filter.mp he₀
    have hp := hE_prop e₀ (hEgood_sub (hEsmall_sub he₀S))
    have h2R : e₀.2 ≤ 2 * R := by
      have := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) (e₀.2 - 1)
      rw [he₀b, pow_succ'] at this; omega
    have h2R' : (2 * 10 ^ 6 * Real.log N : ℝ) < 2 * R := hp.2.2.2.2.2.2.1.trans_le (by exact_mod_cast h2R)
    linarith only [h2R']
  refine exists_from_uniform_slice N R hN1000 hlogN_12 (by linarith only [hllN_ge]) C Sbd bd.2 bd.2 le_rfl ?_ hbd_mass.le
    hR_ge_big (Or.inl rfl) ?_
  · intro e he
    obtain ⟨heS, heb, hed⟩ := Finset.mem_filter.mp he
    have heG := hEsmall_sub heS
    have hp := hE_prop e (hEgood_sub heG)
    have hR1 : R < e.2 := by
      have := Nat.pow_log_le_self 2 (show e.2 - 1 ≠ 0 by have := hp.2.1.two_le; omega)
      rw [heb] at this; omega
    have hR2 : e.2 ≤ 2 * R := by
      have := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) (e.2 - 1)
      rw [heb, pow_succ'] at this; omega
    exact ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1, hR1, hR2, hp.2.2.2.2.1,
      hp.2.2.2.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.2.2.2.1,
      by rw [show Nat.log 2 (e.1 / C.count (e.1 * e.2)) = de e from rfl, hed],
      by rw [show Nat.log 2 (e.1 / C.count (e.1 * e.2)) = de e from rfl, hed],
      hlogp_R e heG R hR1 hR2⟩
  · intro r _ d hd1 hd2 _ hne
    have hd_eq : d = bd.2 := le_antisymm hd2 hd1
    subst hd_eq
    obtain ⟨e₀, he₀⟩ := hne
    obtain ⟨he₀Sbd, he₀r, _⟩ := Finset.mem_filter.mp he₀
    obtain ⟨he₀S, he₀b, he₀d⟩ := Finset.mem_filter.mp he₀Sbd
    have he₀G := hEsmall_sub he₀S
    have hgm := hEgood_r r (Finset.mem_image.mpr ⟨e₀, he₀G, he₀r⟩) bd.2
      (Finset.mem_Icc.mp (Finset.mem_product.mp hbd).2).2
      ⟨e₀, Finset.mem_filter.mpr ⟨he₀G, he₀r, he₀d⟩⟩
    have hsub : Egood.filter (fun e => e.2 = r ∧ de e = bd.2) ⊆
        Sbd.filter (fun e => e.2 = r ∧ de e = bd.2) := by
      intro e he
      obtain ⟨heG, her, hed⟩ := Finset.mem_filter.mp he
      have he_small : e ∈ Esmall := by
        rw [hEsmall_eq]
        exact Finset.mem_filter.mpr ⟨heG, by rw [her, ← he₀r]; exact hEsmall_le e₀ he₀S⟩
      have he_b : Nat.log 2 (e.2 - 1) = bd.1 := by rw [her, ← he₀r, he₀b]
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨he_small, he_b, hed⟩, her, hed⟩
    exact hgm.trans (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity)

private lemma main_ebig_sub
    (N : ℕ) (C : Multiset ℕ) (Efinal Egood Esmall : Finset (ℕ × ℕ)) (dMax : ℕ)
    (hN1000 : 1000 ≤ N) (hlogN_12 : (10 ^ 12 : ℝ) ≤ Real.log N)
    (hllN_ge : (10 ^ 6 : ℝ) ≤ Real.log (Real.log N))
    (hlogN_pos : 0 < Real.log N)
    (hdMax_2 : (2 ^ dMax : ℝ) ≤ Real.log N ^ 2)
    (hE_prop : ∀ e ∈ Efinal,
      Nat.Prime e.1 ∧ Nat.Prime e.2 ∧ e.1 < e.2 ∧ e.1 * e.2 ≤ N ∧
      10 ^ 5 < C.count (e.1 * e.2) ∧
      200 * Real.log N < e.1 ∧ 2 * 10 ^ 6 * Real.log N < e.2 ∧
      (e.2 : ℝ) < e.1 * Real.log N ^ 2 ∧
      (e.1 : ℝ) < C.count (e.1 * e.2) * Real.log N ^ 2 ∧
      2 ^ Nat.log 2 (e.1 / C.count (e.1 * e.2)) * C.count (e.1 * e.2) < e.1 ∧
      e.1 < 2 ^ (Nat.log 2 (e.1 / C.count (e.1 * e.2)) + 1) * C.count (e.1 * e.2) ∧
      Nat.log 2 (e.1 / C.count (e.1 * e.2)) ≤ dMax)
    (hEgood_sub : Egood ⊆ Efinal)
    (hEgood_mass : 886000 * Real.log N < ∑ e ∈ Egood, (C.count (e.1 * e.2) : ℝ) / (e.1 * e.2))
    (hEgood_r : ∀ r ∈ Egood.image Prod.snd, ∀ d ≤ dMax,
      let Mrd := Egood.filter (fun e => e.2 = r ∧ Nat.log 2 (e.1 / C.count (e.1 * e.2)) = d)
      Mrd.Nonempty → 1000 * Real.log N / Real.log r ≤ ∑ e ∈ Mrd, (C.count (e.1 * e.2) : ℝ) / e.1)
    (hlogp_R : ∀ e ∈ Egood, ∀ R : ℕ, R < e.2 → e.2 ≤ 2 * R → Real.log R / 4 ≤ Real.log e.1)
    (hEsmall_eq : Esmall = Egood.filter (fun e => (e.2 : ℝ) ≤ 2 * 10 ^ 5 * Real.log N ^ 6))
    (hEs : ¬ 1000 * Real.log N < ∑ e ∈ Esmall, (C.count (e.1 * e.2) : ℝ) / (e.1 * e.2)) :
    ∃ T ≤ C, 1 - ((N : ℝ) + 1)⁻¹ < (T.map (fun n : ℕ => (n : ℝ)⁻¹)).sum ∧
      (T.map (fun n : ℕ => (n : ℝ)⁻¹)).sum ≤ 1 := by
  let de : ℕ × ℕ → ℕ := fun e => Nat.log 2 (e.1 / C.count (e.1 * e.2))
  have hEsmall_sub : Esmall ⊆ Egood := by rw [hEsmall_eq]; exact Finset.filter_subset _ _
  set Ebig := Egood \ Esmall
  have hEb : 885000 * Real.log N < ∑ e ∈ Ebig, (C.count (e.1 * e.2) : ℝ) / (e.1 * e.2) := by
    have hsp := Finset.sum_sdiff (s₁ := Esmall) (s₂ := Egood)
      (f := fun e => (C.count (e.1 * e.2) : ℝ) / (e.1 * e.2)) hEsmall_sub
    linarith only [hsp, hEgood_mass, hEs]
  set M := Nat.log 2 N
  set Bset := Finset.Icc 0 M
  have hcov : Ebig ⊆ Bset.biUnion fun b => Ebig.filter (fun e => Nat.log 2 (e.2 - 1) = b) := by
    intro e he
    have hp := hE_prop e (hEgood_sub (Finset.mem_sdiff.mp he).1)
    rw [Finset.mem_biUnion]
    refine ⟨Nat.log 2 (e.2 - 1), Finset.mem_Icc.mpr ⟨Nat.zero_le _,
      Nat.log_mono_right (by have := (Nat.le_mul_of_pos_left _ hp.1.pos).trans hp.2.2.2.1; omega)⟩,
      Finset.mem_filter.mpr ⟨he, rfl⟩⟩
  have hM_le : (M : ℝ) ≤ Real.log N / Real.log 2 := by
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    rw [le_div_iff₀ hlog2]
    have hpow : (2 : ℝ) ^ M ≤ N := by
      have := Nat.cast_le (α := ℝ).mpr (Nat.pow_log_le_self 2 (show N ≠ 0 by omega))
      simpa only [Nat.cast_pow, Nat.cast_ofNat] using this
    have := Real.log_le_log (pow_pos (by norm_num) M) hpow; rwa [Real.log_pow] at this
  have hsum_ge : ∑ b ∈ Bset, (2 : ℝ) <
      ∑ b ∈ Bset, ∑ e ∈ Ebig.filter (fun e => Nat.log 2 (e.2 - 1) = b),
        (C.count (e.1 * e.2) : ℝ) / (e.1 * e.2) := by
    have hlog2 : (0.69 : ℝ) < Real.log 2 := by linarith only [Real.log_two_gt_d9]
    have h1 : ∑ _b ∈ Bset, (2 : ℝ) ≤ 10 * Real.log N := by
      rw [Finset.sum_const, Nat.card_Icc, Nat.sub_zero, nsmul_eq_mul]
      have hMd : (M : ℝ) ≤ Real.log N / 0.69 :=
        hM_le.trans (div_le_div_of_nonneg_left hlogN_pos.le (by norm_num) hlog2.le)
      have hMd2 : (M : ℝ) * 0.69 ≤ Real.log N := (le_div_iff₀ (by norm_num)).mp hMd
      push_cast; linarith only [hMd2, hlogN_12]
    have h2 : ∑ e ∈ Ebig, (C.count (e.1 * e.2) : ℝ) / (e.1 * e.2) ≤
        ∑ b ∈ Bset, ∑ e ∈ Ebig.filter (fun e => Nat.log 2 (e.2 - 1) = b),
          (C.count (e.1 * e.2) : ℝ) / (e.1 * e.2) :=
      (Finset.sum_le_sum_of_subset_of_nonneg hcov fun _ _ _ =>
        div_nonneg (Nat.cast_nonneg _) (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))).trans
        (sum_biUnion_le_of_nonneg fun _ => div_nonneg (Nat.cast_nonneg _) (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)))
    linarith only [h1, h2, hEb, hlogN_pos]
  have hex : ∃ b ∈ Bset, 2 < ∑ e ∈ Ebig.filter (fun e => Nat.log 2 (e.2 - 1) = b),
      (C.count (e.1 * e.2) : ℝ) / (e.1 * e.2) := by
    by_contra h; push Not at h; linarith only [hsum_ge, Finset.sum_le_sum h]
  obtain ⟨b, _, hb_mass⟩ := hex
  set Sb := Ebig.filter (fun e => Nat.log 2 (e.2 - 1) = b)
  set R := 2 ^ b
  have hR_big : 10 ^ 5 * Real.log N ^ 6 ≤ (R : ℝ) := by
    have hne_s : Sb.Nonempty := by
      by_contra he; rw [Finset.not_nonempty_iff_eq_empty] at he; simp only [he, Finset.sum_empty] at hb_mass; linarith only [hb_mass]
    obtain ⟨e₀, he₀⟩ := hne_s
    obtain ⟨he₀B, he₀b⟩ := Finset.mem_filter.mp he₀
    obtain ⟨he₀G, he₀ns⟩ := Finset.mem_sdiff.mp he₀B
    rw [hEsmall_eq] at he₀ns
    simp only [Finset.mem_filter, he₀G, true_and, not_le] at he₀ns
    have hp := hE_prop e₀ (hEgood_sub he₀G)
    have h2R : e₀.2 ≤ 2 * R := by
      have := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) (e₀.2 - 1)
      rw [he₀b, pow_succ'] at this; omega
    have h2R' : (2 * 10 ^ 5 * Real.log N ^ 6 : ℝ) < 2 * R := he₀ns.trans_le (by exact_mod_cast h2R)
    linarith only [h2R']
  have hR_ge_big : 10 ^ 6 * Real.log N ≤ (R : ℝ) := by
    have hlogN1 : (100 : ℝ) ≤ Real.log N := by linarith only [hlogN_12]
    have h5 : (100 : ℝ) ≤ Real.log N ^ 5 := by
      have := pow_le_pow_left₀ (by norm_num) hlogN1 5
      norm_num at this; linarith only [this]
    have h6eq : Real.log N ^ 6 = Real.log N * Real.log N ^ 5 := by ring
    nlinarith only [hR_big, h5, h6eq, hlogN_pos]
  refine exists_from_uniform_slice N R hN1000 hlogN_12 (by linarith only [hllN_ge]) C Sb 0 dMax (Nat.zero_le _) ?_ hb_mass.le
    hR_ge_big (Or.inr ⟨rfl, by linarith only [hdMax_2, sq_nonneg (Real.log N)], hR_big⟩) ?_
  · intro e he
    obtain ⟨heB, heb⟩ := Finset.mem_filter.mp he
    have heG := (Finset.mem_sdiff.mp heB).1
    have hp := hE_prop e (hEgood_sub heG)
    have hR1 : R < e.2 := by
      have := Nat.pow_log_le_self 2 (show e.2 - 1 ≠ 0 by have := hp.2.1.two_le; omega)
      rw [heb] at this; omega
    have hR2 : e.2 ≤ 2 * R := by
      have := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) (e.2 - 1)
      rw [heb, pow_succ'] at this; omega
    exact ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1, hR1, hR2, hp.2.2.2.2.1,
      hp.2.2.2.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.2.2.2.1,
      Nat.zero_le _, hp.2.2.2.2.2.2.2.2.2.2.2,
      hlogp_R e heG R hR1 hR2⟩
  · intro r _ d _ hdmax _ hne
    obtain ⟨e₀, he₀⟩ := hne
    obtain ⟨he₀Sb, he₀r, he₀d⟩ := Finset.mem_filter.mp he₀
    obtain ⟨he₀B, he₀b⟩ := Finset.mem_filter.mp he₀Sb
    have he₀G := (Finset.mem_sdiff.mp he₀B).1
    have hgm := hEgood_r r (Finset.mem_image.mpr ⟨e₀, he₀G, he₀r⟩) d hdmax
      ⟨e₀, Finset.mem_filter.mpr ⟨he₀G, he₀r, he₀d⟩⟩
    have hsub : Egood.filter (fun e => e.2 = r ∧ de e = d) ⊆
        Sb.filter (fun e => e.2 = r ∧ de e = d) := by
      intro e he
      obtain ⟨heG, her, hed⟩ := Finset.mem_filter.mp he
      have heB : e ∈ Ebig := Finset.mem_sdiff.mpr ⟨heG, fun hs => by
        rw [hEsmall_eq] at hs
        have := (Finset.mem_filter.mp hs).2
        rw [her, ← he₀r] at this
        exact (Finset.mem_sdiff.mp he₀B).2 (by rw [hEsmall_eq]; exact Finset.mem_filter.mpr ⟨he₀G, this⟩)⟩
      have heb' : Nat.log 2 (e.2 - 1) = b := by rw [her, ← he₀r, he₀b]
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨heB, heb'⟩, her, hed⟩
    exact hgm.trans (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity)

private lemma main_case2a
    (N : ℕ) (C : Multiset ℕ) (S2a : Finset ℕ) (kmin2a : ℕ)
    (hN10000 : 10000 ≤ N) (hlogN_big : (10 ^ 24 : ℝ) ≤ Real.log N)
    (hlogN_12 : (10 ^ 12 : ℝ) ≤ Real.log N) (hlogN_pos : 0 < Real.log N)
    (hllN_ge : (10 ^ 6 : ℝ) ≤ Real.log (Real.log N))
    (hllN_pos : 0 < Real.log (Real.log N))
    (hkmin2a_eq : kmin2a = ⌈1000 * Real.sqrt (Real.log N) * Real.log (Real.log N) / Real.log 2⌉₊)
    (hC2a : 10000 * Real.log N < ∑ n ∈ S2a, (C.count n : ℝ) / n)
    (hS2a_subU : S2a ⊆ C.toFinset)
    (hS2a_prop : ∀ n ∈ S2a,
      (n ≤ N ∧ 2 ≤ n ∧ ¬ Nat.Prime n ∧ (∃ p r : ℕ, Nat.Prime p ∧ Nat.Prime r ∧ n = p * r) ∧
        (∀ p : ℕ, Nat.Prime p → p ∣ n → C.count n < p) ∧ 10 ^ 5 < C.count n ∧
        200 * Real.log N < (n.minFac : ℝ) ∧ n.minFac < n / n.minFac ∧
        2 * 10 ^ 6 * Real.log N < ((n / n.minFac : ℕ) : ℝ)) ∧
      ((n / n.minFac : ℕ) : ℝ) < (n.minFac : ℝ) * Real.log N ^ 2)
    (hS2a_k : ∀ n ∈ S2a, kmin2a ≤ Nat.log 2 n) :
    ∃ T ≤ C, 1 - ((N : ℝ) + 1)⁻¹ < mass T ∧ mass T ≤ 1 := by
  have hDmin2a : 10000 * Real.log N ^ 4 ≤ ((2 ^ kmin2a : ℕ) : ℝ) := by
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hl : 1000 * Real.sqrt (Real.log N) * Real.log (Real.log N) ≤ Real.log ((2 ^ kmin2a : ℕ) : ℝ) := by
      push_cast; rw [Real.log_pow]
      have : 1000 * Real.sqrt (Real.log N) * Real.log (Real.log N) / Real.log 2 ≤ (kmin2a : ℝ) := by
        rw [hkmin2a_eq]; exact Nat.le_ceil _
      rwa [div_le_iff₀ hlog2] at this
    have hl2 : Real.log (10000 * Real.log N ^ 4) ≤ 1000 * Real.sqrt (Real.log N) * Real.log (Real.log N) := by
      rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]
      have h1 : Real.log 10000 ≤ 10 := by
        have : (10000 : ℝ) ≤ Real.exp 10 := by
          have he : (2.6 : ℝ) ≤ Real.exp 1 := by
            have := Real.sum_le_exp_of_nonneg zero_le_one 4
            norm_num [Finset.sum_range_succ, Nat.factorial] at this; linarith only [this]
          have hp : (2.6 : ℝ) ^ 10 ≤ Real.exp 1 ^ 10 := pow_le_pow_left₀ (by norm_num) he 10
          rw [← Real.exp_nat_mul] at hp; norm_num at hp; linarith only [hp]
        have := Real.log_le_log (by norm_num) this; rwa [Real.log_exp] at this
      have hsq : (1 : ℝ) ≤ Real.sqrt (Real.log N) := by
        rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by linarith only [hlogN_big])
      have hll1 : (10 : ℝ) ≤ Real.log (Real.log N) := by linarith only [hllN_ge]
      have hprod1 : 10 ≤ Real.sqrt (Real.log N) * Real.log (Real.log N) := by nlinarith only [hsq, hll1]
      have hprod2 : 4 * Real.log (Real.log N) ≤ 4 * Real.sqrt (Real.log N) * Real.log (Real.log N) := by
        nlinarith only [hsq, hll1]
      have hprod_nn : 0 ≤ Real.sqrt (Real.log N) * Real.log (Real.log N) := by positivity
      push_cast; linarith only [h1, hprod1, hprod2, hprod_nn]
    have h := Real.exp_le_exp.mpr (hl2.trans hl)
    rwa [Real.exp_log (by positivity), Real.exp_log (by positivity)] at h
  have hM_le : (Nat.log 2 N : ℝ) ≤ Real.log N / Real.log 2 := by
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    rw [le_div_iff₀ hlog2]
    have hpow : (2 : ℝ) ^ Nat.log 2 N ≤ N := by exact_mod_cast Nat.pow_log_le_self 2 (by omega)
    have := Real.log_le_log (by positivity) hpow; rwa [Real.log_pow] at this
  have hsum_bd : ∑ k ∈ Finset.Icc kmin2a (Nat.log 2 N),
      (100 + 2 * (600000 * 1 * Real.log N * Real.sqrt (Real.log N) * Real.log (Real.log N) / ((k : ℝ) * Real.log 2) ^ 2))
        < ∑ n ∈ S2a, (C.count n : ℝ) / n := by
    refine lt_of_le_of_lt ?_ hC2a
    have hlog2 : 0.69 < Real.log 2 := by linarith [Real.log_two_gt_d9]
    have hkmin2 : 2 ≤ kmin2a := by
      have : (2 : ℝ) ≤ 1000 * Real.sqrt (Real.log N) * Real.log (Real.log N) / Real.log 2 := by
        rw [le_div_iff₀ (by linarith)]
        have : (1 : ℝ) ≤ Real.sqrt (Real.log N) := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by linarith)
        nlinarith [Real.log_two_lt_d9]
      rw [hkmin2a_eq]; exact_mod_cast (this.trans (Nat.le_ceil _))
    have hk1_ge : 500 * Real.sqrt (Real.log N) * Real.log (Real.log N) / Real.log 2 ≤ ((kmin2a - 1 : ℕ) : ℝ) := by
      have hbig : 1000 * Real.sqrt (Real.log N) * Real.log (Real.log N) / Real.log 2 ≤ kmin2a := by
        rw [hkmin2a_eq]; exact Nat.le_ceil _
      have hcast : ((kmin2a - 1 : ℕ) : ℝ) = (kmin2a : ℝ) - 1 := by exact_mod_cast Nat.cast_sub (by omega : 1 ≤ kmin2a)
      have h2 : (2 : ℝ) ≤ 500 * Real.sqrt (Real.log N) * Real.log (Real.log N) / Real.log 2 := by
        rw [le_div_iff₀ (by linarith only [hlog2])]
        have hsq : (1 : ℝ) ≤ Real.sqrt (Real.log N) := by
          rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by linarith only [hlogN_big])
        have hll1 : (1 : ℝ) ≤ Real.log (Real.log N) := by linarith only [hllN_ge]
        have hmul : 1 ≤ Real.sqrt (Real.log N) * Real.log (Real.log N) := by nlinarith only [hsq, hll1]
        nlinarith only [hmul, Real.log_two_lt_d9]
      have h2x : 1000 * Real.sqrt (Real.log N) * Real.log (Real.log N) / Real.log 2 =
          2 * (500 * Real.sqrt (Real.log N) * Real.log (Real.log N) / Real.log 2) := by ring
      linarith only [hbig, hcast, h2, h2x]
    rw [Finset.sum_add_distrib, Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
    have h1 : ((Nat.log 2 N + 1 - kmin2a : ℕ) : ℝ) * 100 ≤ 200 * Real.log N := by
      have hle : (Nat.log 2 N + 1 - kmin2a : ℕ) ≤ Nat.log 2 N := by omega
      have hMl : (Nat.log 2 N : ℝ) ≤ Real.log N / 0.69 :=
        hM_le.trans (div_le_div_of_nonneg_left hlogN_pos.le (by norm_num) hlog2.le)
      have h2 : ((Nat.log 2 N + 1 - kmin2a : ℕ) : ℝ) ≤ (Nat.log 2 N : ℝ) := by exact_mod_cast hle
      have h3 : (Real.log N / 0.69) * 100 ≤ 200 * Real.log N := by
        rw [div_mul_eq_mul_div, div_le_iff₀ (by norm_num : (0 : ℝ) < 0.69)]
        linarith only [hlogN_pos]
      linarith only [h2, hMl, h3]
    have h2 : ∑ k ∈ Finset.Icc kmin2a (Nat.log 2 N),
        2 * (600000 * 1 * Real.log N * Real.sqrt (Real.log N) * Real.log (Real.log N) / ((k : ℝ) * Real.log 2) ^ 2)
          ≤ 8000 * Real.log N := by
      have heq : ∑ k ∈ Finset.Icc kmin2a (Nat.log 2 N),
          2 * (600000 * 1 * Real.log N * Real.sqrt (Real.log N) * Real.log (Real.log N) / ((k : ℝ) * Real.log 2) ^ 2) =
          (1200000 * Real.log N * Real.sqrt (Real.log N) * Real.log (Real.log N) / Real.log 2 ^ 2) *
          ∑ k ∈ Finset.Icc kmin2a (Nat.log 2 N), ((k : ℝ) ^ 2)⁻¹ := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
      rw [heq]
      calc (1200000 * Real.log N * Real.sqrt (Real.log N) * Real.log (Real.log N) / Real.log 2 ^ 2) *
            ∑ k ∈ Finset.Icc kmin2a (Nat.log 2 N), ((k : ℝ) ^ 2)⁻¹
          ≤ (1200000 * Real.log N * Real.sqrt (Real.log N) * Real.log (Real.log N) / Real.log 2 ^ 2) *
            ((kmin2a - 1 : ℕ) : ℝ)⁻¹ := by gcongr; exact sum_inv_sq_Icc_le kmin2a _ hkmin2
        _ ≤ (1200000 * Real.log N * Real.sqrt (Real.log N) * Real.log (Real.log N) / Real.log 2 ^ 2) *
            (500 * Real.sqrt (Real.log N) * Real.log (Real.log N) / Real.log 2)⁻¹ := by gcongr
        _ = (2400 / Real.log 2) * Real.log N := by
            field_simp [(Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne',
              (Real.sqrt_pos.mpr hlogN_pos).ne', hllN_pos.ne']
            ring
        _ ≤ 8000 * Real.log N := by
            have : 2400 / Real.log 2 ≤ 8000 := by rw [div_le_iff₀ (by linarith)]; linarith
            gcongr
    linarith
  obtain ⟨T, hTle, hlo, hhi⟩ := exists_from_balanced_box_family N hN10000 hlogN_12 (by linarith) C S2a
    hS2a_subU
    (fun n hn => by
      obtain ⟨hp, hns1⟩ := hS2a_prop n hn
      exact ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2.1, hp.2.2.2.2.2.2.1, hns1⟩)
    kmin2a hS2a_k hDmin2a 1 zero_lt_one
    (fun n hn => by
      have hp := (hS2a_prop n hn).1
      have hdec := semiprime_minFac_decomp ⟨hp.2.1, hp.2.2.1⟩ hp.2.2.2.1
      have hc := (hp.2.2.2.2.1 n.minFac hdec.1 (Nat.minFac_dvd n)).le
      rw [show (n : ℝ) = (n.minFac : ℝ) * ((n / n.minFac : ℕ) : ℝ) by exact_mod_cast hdec.2.2.2]
      have hne : (n.minFac : ℝ) ≠ 0 := by exact_mod_cast hdec.1.ne_zero
      calc (C.count n : ℝ) / ((n.minFac : ℝ) * ((n / n.minFac : ℕ) : ℝ))
          ≤ (n.minFac : ℝ) / ((n.minFac : ℝ) * ((n / n.minFac : ℕ) : ℝ)) := by gcongr
        _ = 1 / ((n / n.minFac : ℕ) : ℝ) := by field_simp [hne])
    hsum_bd
  exact ⟨T, hTle, hlo, hhi⟩

private lemma main_case2bl
    (N : ℕ) (C : Multiset ℕ) (S2bl : Finset ℕ)
    (hN10000 : 10000 ≤ N) (hlogN_big : (10 ^ 24 : ℝ) ≤ Real.log N)
    (hlogN_12 : (10 ^ 12 : ℝ) ≤ Real.log N) (hlogN_pos : 0 < Real.log N)
    (hllN_ge : (10 ^ 6 : ℝ) ≤ Real.log (Real.log N))
    (hllN_pos : 0 < Real.log (Real.log N))
    (hC2bl : 1000 * Real.log N < ∑ n ∈ S2bl, (C.count n : ℝ) / n)
    (hS2bl_subU : S2bl ⊆ C.toFinset)
    (hS2bl_prop : ∀ n ∈ S2bl,
      (n ≤ N ∧ 2 ≤ n ∧ ¬ Nat.Prime n ∧ (∃ p r : ℕ, Nat.Prime p ∧ Nat.Prime r ∧ n = p * r) ∧
        (∀ p : ℕ, Nat.Prime p → p ∣ n → C.count n < p) ∧ 10 ^ 5 < C.count n ∧
        200 * Real.log N < (n.minFac : ℝ) ∧ n.minFac < n / n.minFac ∧
        2 * 10 ^ 6 * Real.log N < ((n / n.minFac : ℕ) : ℝ)) ∧
      ((n / n.minFac : ℕ) : ℝ) < (n.minFac : ℝ) * Real.log N ^ 2)
    (hS2bl_c : ∀ n ∈ S2bl, (C.count n : ℝ) * Real.log N ^ 2 ≤ (n.minFac : ℝ)) :
    ∃ T ≤ C, 1 - ((N : ℝ) + 1)⁻¹ < mass T ∧ mass T ≤ 1 := by
  set kmin2bl : ℕ := ⌈4 * Real.log (Real.log N) / Real.log 2 + 16⌉₊
  have hDmin2bl : 10000 * Real.log N ^ 4 ≤ ((2 ^ kmin2bl : ℕ) : ℝ) := by
    have hlog2 : 0.69 < Real.log 2 := by linarith [Real.log_two_gt_d9]
    have hl : 4 * Real.log (Real.log N) + 16 * Real.log 2 ≤ Real.log ((2 ^ kmin2bl : ℕ) : ℝ) := by
      push_cast; rw [Real.log_pow]
      have := Nat.le_ceil (4 * Real.log (Real.log N) / Real.log 2 + 16)
      have h := mul_le_mul_of_nonneg_right this (show 0 ≤ Real.log 2 by linarith)
      have heq : (4 * Real.log (Real.log N) / Real.log 2 + 16) * Real.log 2 =
          4 * Real.log (Real.log N) + 16 * Real.log 2 := by
        field_simp [(Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne']
      linarith
    have h10k : Real.log 10000 ≤ 16 * Real.log 2 := by
      have : (10000 : ℝ) ≤ (2 : ℝ) ^ 16 := by norm_num
      have := Real.log_le_log (by norm_num) this; rwa [Real.log_pow] at this
    have hl2 : Real.log (10000 * Real.log N ^ 4) ≤ Real.log ((2 ^ kmin2bl : ℕ) : ℝ) := by
      rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]
      rw [Nat.cast_pow, Nat.cast_ofNat] at hl; push_cast at hl ⊢; linarith only [hl, h10k]
    have := Real.exp_le_exp.mpr hl2
    rwa [Real.exp_log (by positivity), Real.exp_log (by positivity)] at this
  have hkmin_2bl : ∀ n ∈ S2bl, kmin2bl ≤ Nat.log 2 n := by
    intro n hn
    have hclow := hS2bl_c n hn
    have hp := (hS2bl_prop n hn).1
    have hdec := semiprime_minFac_decomp ⟨hp.2.1, hp.2.2.1⟩ hp.2.2.2.1
    have hp_lo : (10 ^ 5 : ℝ) * Real.log N ^ 2 < n.minFac := by
      have h105 : (10 ^ 5 : ℝ) < C.count n := by exact_mod_cast hp.2.2.2.2.2.1
      exact (mul_lt_mul_of_pos_right h105 (sq_pos_of_pos hlogN_pos)).trans_le hclow
    have hn_lo : (10 ^ 10 : ℝ) * Real.log N ^ 4 < n := by
      have hr_lo : (10 ^ 5 : ℝ) * Real.log N ^ 2 < (n / n.minFac : ℕ) :=
        hp_lo.trans (by exact_mod_cast hp.2.2.2.2.2.2.2.1)
      have hneq : (n : ℝ) = (n.minFac : ℝ) * ((n / n.minFac : ℕ) : ℝ) := by exact_mod_cast hdec.2.2.2
      rw [hneq]
      calc (10 ^ 10 : ℝ) * Real.log N ^ 4
          = ((10 ^ 5 : ℝ) * Real.log N ^ 2) * ((10 ^ 5 : ℝ) * Real.log N ^ 2) := by ring
        _ < (n.minFac : ℝ) * ((n / n.minFac : ℕ) : ℝ) := mul_lt_mul'' hp_lo hr_lo (by positivity) (by positivity)
    have hpow_le : (2 ^ kmin2bl : ℝ) ≤ n := by
      have h1 : (kmin2bl : ℝ) ≤ 4 * Real.log (Real.log N) / Real.log 2 + 17 := by
        have hc := (Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ 4 * Real.log (Real.log N) / Real.log 2 + 16)).le
        linarith only [hc]
      have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
      have hl : Real.log ((2 ^ kmin2bl : ℕ) : ℝ) ≤ 4 * Real.log (Real.log N) + 17 * Real.log 2 := by
        push_cast; rw [Real.log_pow]
        have hmul2 := mul_le_mul_of_nonneg_right h1 hlog2.le
        have heq : (4 * Real.log (Real.log N) / Real.log 2 + 17) * Real.log 2 =
            4 * Real.log (Real.log N) + 17 * Real.log 2 := by field_simp [hlog2.ne']
        linarith only [hmul2, heq]
      have h17 : 17 * Real.log 2 ≤ Real.log (10 ^ 10 : ℝ) := by
        have : (2 : ℝ) ^ 17 ≤ (10 ^ 10 : ℝ) := by norm_num
        have := Real.log_le_log (by positivity) this; rwa [Real.log_pow] at this
      have hl2 : Real.log ((2 ^ kmin2bl : ℕ) : ℝ) ≤ Real.log n := by
        refine hl.trans ?_
        have hln := Real.log_le_log (by positivity) hn_lo.le
        rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow, Real.log_pow] at hln
        rw [Real.log_pow] at h17; push_cast at h17 hln
        linarith only [h17, hln]
      have := Real.exp_le_exp.mpr hl2
      rw [Real.exp_log (by positivity), Real.exp_log (by exact_mod_cast (show 0 < n by omega))] at this
      exact_mod_cast this
    exact Nat.le_log_of_pow_le (by norm_num) (by exact_mod_cast hpow_le)
  have hM_le : (Nat.log 2 N : ℝ) ≤ Real.log N / Real.log 2 := by
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    rw [le_div_iff₀ hlog2]
    have hpow : (2 : ℝ) ^ Nat.log 2 N ≤ N := by exact_mod_cast Nat.pow_log_le_self 2 (by omega)
    have := Real.log_le_log (by positivity) hpow; rwa [Real.log_pow] at this
  have hsum_bd : ∑ k ∈ Finset.Icc kmin2bl (Nat.log 2 N),
      (100 + 2 * (600000 * (Real.log N ^ 2)⁻¹ * Real.log N * Real.sqrt (Real.log N) * Real.log (Real.log N) / ((k : ℝ) * Real.log 2) ^ 2))
        < ∑ n ∈ S2bl, (C.count n : ℝ) / n := by
    refine lt_of_le_of_lt ?_ hC2bl
    have hlog2 : 0.69 < Real.log 2 := by linarith [Real.log_two_gt_d9]
    rw [Finset.sum_add_distrib, Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
    have hkmin16 : 16 ≤ kmin2bl := by
      have h16 : (16 : ℝ) ≤ 4 * Real.log (Real.log N) / Real.log 2 + 16 := by
        linarith only [show 0 ≤ 4 * Real.log (Real.log N) / Real.log 2 by positivity]
      exact_mod_cast (h16.trans (Nat.le_ceil _))
    have h1 : ((Nat.log 2 N + 1 - kmin2bl : ℕ) : ℝ) * 100 ≤ 200 * Real.log N := by
      have hle : (Nat.log 2 N + 1 - kmin2bl : ℕ) ≤ Nat.log 2 N := by omega
      have hMl : (Nat.log 2 N : ℝ) ≤ Real.log N / 0.69 :=
        hM_le.trans (div_le_div_of_nonneg_left hlogN_pos.le (by norm_num) hlog2.le)
      have h2 : ((Nat.log 2 N + 1 - kmin2bl : ℕ) : ℝ) ≤ (Nat.log 2 N : ℝ) := by exact_mod_cast hle
      have h3 : (Real.log N / 0.69) * 100 ≤ 200 * Real.log N := by
        rw [div_mul_eq_mul_div, div_le_iff₀ (by norm_num : (0 : ℝ) < 0.69)]
        linarith only [hlogN_pos]
      linarith only [h2, hMl, h3]
    have h2 : ∑ k ∈ Finset.Icc kmin2bl (Nat.log 2 N),
        2 * (600000 * (Real.log N ^ 2)⁻¹ * Real.log N * Real.sqrt (Real.log N) * Real.log (Real.log N) / ((k : ℝ) * Real.log 2) ^ 2)
          ≤ 100 * Real.log N := by
      have heq : ∑ k ∈ Finset.Icc kmin2bl (Nat.log 2 N),
          2 * (600000 * (Real.log N ^ 2)⁻¹ * Real.log N * Real.sqrt (Real.log N) * Real.log (Real.log N) / ((k : ℝ) * Real.log 2) ^ 2) =
          (1200000 * Real.sqrt (Real.log N) * Real.log (Real.log N) / (Real.log N * Real.log 2 ^ 2)) *
          ∑ k ∈ Finset.Icc kmin2bl (Nat.log 2 N), ((k : ℝ) ^ 2)⁻¹ := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by field_simp [hlogN_pos.ne']; ring
      rw [heq]
      have hsq_le : Real.sqrt (Real.log N) * Real.log (Real.log N) ≤ Real.log N := by
        have hll_le : Real.log (Real.log N) ≤ Real.sqrt (Real.log N) := by
          have h1 : Real.log (Real.log N) ≤ 8 * (Real.log N) ^ (1 / 8 : ℝ) := log_le_eight_rpow hlogN_pos
          have h8 : (8 : ℝ) ≤ Real.log N ^ (3 / 8 : ℝ) := by
            have hpow : (8 : ℝ) ^ (8 : ℕ) ≤ (Real.log N ^ (3 / 8 : ℝ)) ^ (8 : ℕ) := by
              rw [← Real.rpow_natCast (Real.log N ^ (3 / 8 : ℝ)) 8, ← Real.rpow_mul hlogN_pos.le]; norm_num
              calc (16777216 : ℝ) ≤ (10 ^ 24 : ℝ) := by norm_num
                _ ≤ Real.log N := hlogN_big
                _ ≤ Real.log N ^ 3 := by nlinarith only [hlogN_big, sq_nonneg (Real.log N)]
            exact le_of_pow_le_pow_left₀ (by norm_num : 8 ≠ 0) (by positivity) hpow
          calc Real.log (Real.log N) ≤ 8 * Real.log N ^ (1 / 8 : ℝ) := h1
            _ ≤ Real.log N ^ (3 / 8 : ℝ) * Real.log N ^ (1 / 8 : ℝ) := by gcongr
            _ = Real.log N ^ (1 / 2 : ℝ) := by rw [← Real.rpow_add hlogN_pos]; norm_num
            _ = Real.sqrt (Real.log N) := (Real.sqrt_eq_rpow _).symm
        calc Real.sqrt (Real.log N) * Real.log (Real.log N)
            ≤ Real.sqrt (Real.log N) * Real.sqrt (Real.log N) :=
              mul_le_mul_of_nonneg_left hll_le (Real.sqrt_nonneg _)
          _ = Real.log N := Real.mul_self_sqrt hlogN_pos.le
      have hA : 1200000 * Real.sqrt (Real.log N) * Real.log (Real.log N) / (Real.log N * Real.log 2 ^ 2) ≤
          1200000 * Real.log N / (Real.log N * 0.69 ^ 2) :=
        div_le_div₀ (by positivity)
          (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hsq_le (by norm_num))
          (by positivity)
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) hlog2.le 2) hlogN_pos.le)
      have hB : ∑ k ∈ Finset.Icc kmin2bl (Nat.log 2 N), ((k : ℝ) ^ 2)⁻¹ ≤ ((kmin2bl - 1 : ℕ) : ℝ)⁻¹ :=
        sum_inv_sq_Icc_le kmin2bl _ (by omega)
      calc (1200000 * Real.sqrt (Real.log N) * Real.log (Real.log N) / (Real.log N * Real.log 2 ^ 2)) *
            ∑ k ∈ Finset.Icc kmin2bl (Nat.log 2 N), ((k : ℝ) ^ 2)⁻¹
          ≤ (1200000 * Real.log N / (Real.log N * 0.69 ^ 2)) * ((kmin2bl - 1 : ℕ) : ℝ)⁻¹ :=
            mul_le_mul hA hB (Finset.sum_nonneg fun _ _ => by positivity) (by positivity)
        _ ≤ (1200000 / 0.69 ^ 2) * (15 : ℝ)⁻¹ := by
              have heq2 : 1200000 * Real.log N / (Real.log N * 0.69 ^ 2) = 1200000 / 0.69 ^ 2 := by
                field_simp [hlogN_pos.ne']
              rw [heq2]; gcongr; exact_mod_cast (show 15 ≤ kmin2bl - 1 by omega)
        _ ≤ 100 * Real.log N := by linarith only [hlogN_big]
    linarith only [h1, h2, hlogN_pos]
  obtain ⟨T, hTle, hlo, hhi⟩ := exists_from_balanced_box_family N hN10000 hlogN_12 (by linarith) C S2bl
    hS2bl_subU
    (fun n hn => by
      obtain ⟨hp, hns1⟩ := hS2bl_prop n hn
      exact ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2.1, hp.2.2.2.2.2.2.1, hns1⟩)
    kmin2bl hkmin_2bl hDmin2bl (Real.log N ^ 2)⁻¹ (by positivity)
    (fun n hn => by
      have hclow := hS2bl_c n hn
      have hp := (hS2bl_prop n hn).1
      have hdec := semiprime_minFac_decomp ⟨hp.2.1, hp.2.2.1⟩ hp.2.2.2.1
      have hcl : (C.count n : ℝ) ≤ (Real.log N ^ 2)⁻¹ * n.minFac := by
        rw [inv_mul_eq_div, le_div_iff₀ (by positivity)]; exact hclow
      rw [show (n : ℝ) = (n.minFac : ℝ) * ((n / n.minFac : ℕ) : ℝ) by exact_mod_cast hdec.2.2.2]
      have hne : (n.minFac : ℝ) ≠ 0 := by exact_mod_cast hdec.1.ne_zero
      calc (C.count n : ℝ) / ((n.minFac : ℝ) * ((n / n.minFac : ℕ) : ℝ))
          ≤ ((Real.log N ^ 2)⁻¹ * n.minFac) / ((n.minFac : ℝ) * ((n / n.minFac : ℕ) : ℝ)) := by gcongr
        _ = (Real.log N ^ 2)⁻¹ / ((n / n.minFac : ℕ) : ℝ) := by field_simp [hne])
    hsum_bd
  exact ⟨T, hTle, hlo, hhi⟩

private lemma main_hEgood_r
    (N : ℕ) (C : Multiset ℕ) (Efinal Egood : Finset (ℕ × ℕ)) (dMax : ℕ)
    (hEgood_eq : Egood = Efinal.filter (fun e =>
      1000 * Real.log N / Real.log e.2 ≤
        ∑ e' ∈ Efinal.filter (fun e' => e'.2 = e.2 ∧ Nat.log 2 (e'.1 / C.count (e'.1 * e'.2)) = Nat.log 2 (e.1 / C.count (e.1 * e.2))),
          (C.count (e'.1 * e'.2) : ℝ) / e'.1)) :
    ∀ r : ℕ, r ∈ Egood.image Prod.snd → ∀ d : ℕ, d ≤ dMax →
      let Mrd := Egood.filter (fun e => e.2 = r ∧ Nat.log 2 (e.1 / C.count (e.1 * e.2)) = d)
      Mrd.Nonempty → 1000 * Real.log N / Real.log r ≤ ∑ e ∈ Mrd, (C.count (e.1 * e.2) : ℝ) / e.1 := by
  let de : ℕ × ℕ → ℕ := fun e => Nat.log 2 (e.1 / C.count (e.1 * e.2))
  intro r _ d _ Mrd hne
  obtain ⟨e₀, he₀⟩ := hne
  obtain ⟨he₀g, he₀r, he₀d⟩ := Finset.mem_filter.mp he₀
  have hg : 1000 * Real.log N / Real.log e₀.2 ≤
      ∑ e' ∈ Efinal.filter (fun e' => e'.2 = e₀.2 ∧ de e' = de e₀), (C.count (e'.1 * e'.2) : ℝ) / e'.1 := by
    rw [hEgood_eq] at he₀g; exact (Finset.mem_filter.mp he₀g).2
  have hsub : Efinal.filter (fun e' => e'.2 = e₀.2 ∧ de e' = de e₀) ⊆ Mrd := by
    intro e' he'
    obtain ⟨he'F, he'r, he'd⟩ := Finset.mem_filter.mp he'
    have he'g : e' ∈ Egood := by
      rw [hEgood_eq]
      refine Finset.mem_filter.mpr ⟨he'F, ?_⟩
      have hset : Efinal.filter (fun x => x.2 = e'.2 ∧ de x = de e') =
          Efinal.filter (fun x => x.2 = e₀.2 ∧ de x = de e₀) := by
        ext x; simp only [Finset.mem_filter, he'r, he'd]
      change 1000 * Real.log N / Real.log e'.2 ≤
        ∑ x ∈ Efinal.filter (fun x => x.2 = e'.2 ∧ de x = de e'), (C.count (x.1 * x.2) : ℝ) / x.1
      rw [hset, he'r]; exact hg
    exact Finset.mem_filter.mpr ⟨he'g, he'r.trans he₀r, he'd.trans he₀d⟩
  rw [he₀r] at hg hsub
  exact hg.trans (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ =>
    div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))

private lemma main_hlogp_R
    (N : ℕ) (C : Multiset ℕ) (Efinal Egood : Finset (ℕ × ℕ)) (dMax : ℕ)
    (hlogN_12 : (10 ^ 12 : ℝ) ≤ Real.log N) (hlogN_pos : 0 < Real.log N)
    (hE_prop : ∀ e ∈ Efinal,
      Nat.Prime e.1 ∧ Nat.Prime e.2 ∧ e.1 < e.2 ∧ e.1 * e.2 ≤ N ∧
      10 ^ 5 < C.count (e.1 * e.2) ∧
      200 * Real.log N < (e.1 : ℝ) ∧
      2 * 10 ^ 6 * Real.log N < (e.2 : ℝ) ∧
      (e.2 : ℝ) < (e.1 : ℝ) * Real.log N ^ 2 ∧
      (e.1 : ℝ) < (C.count (e.1 * e.2) : ℝ) * Real.log N ^ 2 ∧
      2 ^ (Nat.log 2 (e.1 / C.count (e.1 * e.2))) * C.count (e.1 * e.2) < e.1 ∧
      e.1 < 2 ^ (Nat.log 2 (e.1 / C.count (e.1 * e.2)) + 1) * C.count (e.1 * e.2) ∧
      Nat.log 2 (e.1 / C.count (e.1 * e.2)) ≤ dMax)
    (hEgood_sub : Egood ⊆ Efinal) :
    ∀ e ∈ Egood, ∀ R : ℕ, R < e.2 → e.2 ≤ 2 * R → Real.log R / 4 ≤ Real.log e.1 := by
  intro e he R hR1 hR2
  have hp := hE_prop e (hEgood_sub he)
  have hRpos : (0 : ℝ) < R := by
    have h2R : (e.2 : ℝ) ≤ 2 * R := by exact_mod_cast hR2
    linarith only [hp.2.2.2.2.2.2.1, h2R, hlogN_pos]
  have hlogR_le : Real.log R ≤ Real.log e.2 := Real.log_le_log hRpos (by exact_mod_cast hR1.le)
  by_cases hr4 : (e.2 : ℝ) ≤ Real.log N ^ 4
  · have hl1 := Real.log_le_log (by exact_mod_cast hp.2.1.pos) hr4
    rw [Real.log_pow] at hl1
    have hl2 := Real.log_le_log hlogN_pos (by linarith only [hp.2.2.2.2.2.1, hlogN_pos] : Real.log N ≤ e.1)
    push_cast at hl1
    linarith only [hlogR_le, hl1, hl2]
  · push Not at hr4
    have hsq : (e.2 : ℝ) ≤ (e.1 : ℝ) ^ 2 := by
      have h1 : (e.2 : ℝ) < (e.1 : ℝ) * Real.log N ^ 2 := hp.2.2.2.2.2.2.2.1
      have hlt_p : Real.log N ^ 2 ≤ (e.1 : ℝ) := by
        have : (e.1 : ℝ) * Real.log N ^ 2 > Real.log N ^ 4 := hr4.trans h1
        have hlog2p : (0 : ℝ) < Real.log N ^ 2 := sq_pos_of_pos hlogN_pos
        nlinarith only [this, hlog2p]
      nlinarith only [h1, hlt_p, show (0 : ℝ) ≤ e.1 by exact_mod_cast hp.1.pos.le]
    have hl := Real.log_le_log (by exact_mod_cast hp.2.1.pos) hsq
    rw [Real.log_pow] at hl; push_cast at hl
    have hlogR_nn : 0 ≤ Real.log R := Real.log_nonneg (by
      have h2R : (e.2 : ℝ) ≤ 2 * R := by exact_mod_cast hR2
      linarith only [hp.2.2.2.2.2.2.1, h2R, hlogN_12])
    linarith only [hlogR_le, hl, hlogR_nn]

private lemma main : OMA.R_Erdos312_erdos_312_R3_H2_R1.H1 := by
  set N₀ : ℕ := ⌈Real.exp (Real.exp (10 ^ 6 : ℝ))⌉₊
  set A : ℝ := max (10 ^ 6 : ℝ) (N₀ : ℝ)
  have hA1 : 1 < A := lt_of_lt_of_le (by norm_num : (1 : ℝ) < 10 ^ 6) (le_max_left _ _)
  refine ⟨A, hA1, ?_⟩
  intro N C m w q L0 hmem hsemi hcnt hexp hmC
  set L : ℝ := 1 + (harmonic N : ℝ)
  have hL_ge1 : 1 ≤ L := by
    have : 0 ≤ (harmonic N : ℝ) := by
      simp only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]
      exact Finset.sum_nonneg fun _ _ => by positivity
    linarith
  have hL_ge_log : Real.log N ≤ L := by
    have h1 : Real.log ((N : ℝ) + 1) ≤ (harmonic N : ℝ) := by
      simpa only [Nat.cast_add, Nat.cast_one, Nat.cast_succ] using log_add_one_le_harmonic N
    have h2 : Real.log N ≤ Real.log ((N : ℝ) + 1) := by
      by_cases hN0 : N = 0
      · subst hN0; simp
      · exact Real.log_le_log (by exact_mod_cast (show 0 < N by omega)) (by linarith)
    linarith
  have hm_eq : mass C = (C.map (fun n : ℕ => (n : ℝ)⁻¹)).sum := rfl
  -- From m(C) ≤ N and A * L < m(C), deduce N ≥ N₀!
  have hm_le_N : mass C ≤ N := by
    rw [mass_eq_sum_toFinset]
    calc ∑ n ∈ C.toFinset, (C.count n : ℝ) / n
        ≤ ∑ _n ∈ C.toFinset, (1 : ℝ) := by
          refine Finset.sum_le_sum fun n hn => ?_
          have hm := hmem n (Multiset.mem_toFinset.mp hn)
          have hps := hsemi n (Multiset.mem_toFinset.mp hn)
          obtain ⟨hp, _, _, hnpr⟩ := semiprime_minFac_decomp ⟨hm.1, hm.2.1⟩ hps
          have hc := hcnt n (Multiset.mem_toFinset.mp hn) n.minFac hp (Nat.minFac_dvd n)
          have hpn : n.minFac ≤ n := Nat.le_of_dvd (by omega) (Nat.minFac_dvd n)
          rw [div_le_one (by exact_mod_cast (show 0 < n by omega))]
          exact_mod_cast (hc.le.trans hpn)
      _ = C.toFinset.card := by simp
      _ ≤ (Finset.Icc 1 N).card := by
          exact_mod_cast Finset.card_le_card fun n hn => by
            have hm := hmem n (Multiset.mem_toFinset.mp hn)
            exact Finset.mem_Icc.mpr ⟨by omega, hm.2.2⟩
      _ = N := by simp
  have hN_ge_N0 : N₀ ≤ N := by
    have : (N₀ : ℝ) ≤ N := by
      have : A ≤ A * L := le_mul_of_one_le_right (by linarith) hL_ge1
      have : (N₀ : ℝ) ≤ A := le_max_right _ _
      linarith
    exact_mod_cast this
  have hN_exp : Real.exp (Real.exp (10 ^ 6 : ℝ)) ≤ N := by
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using (Nat.le_ceil (Real.exp (Real.exp (10 ^ 6 : ℝ)))).trans (Nat.cast_le.mpr hN_ge_N0)
  have hlogN_exp : Real.exp (10 ^ 6 : ℝ) ≤ Real.log N := by
    have := Real.log_le_log (Real.exp_pos _) hN_exp; rwa [Real.log_exp] at this
  have hllN_ge : (10 ^ 6 : ℝ) ≤ Real.log (Real.log N) := by
    have := Real.log_le_log (Real.exp_pos _) hlogN_exp; rwa [Real.log_exp] at this
  have hlogN_big : (10 ^ 24 : ℝ) ≤ Real.log N := by
    have h1 : (10 ^ 24 : ℝ) ≤ Real.exp (10 ^ 6 : ℝ) := by
      calc (10 ^ 24 : ℝ) ≤ ∑ i ∈ Finset.range 6, (10 ^ 6 : ℝ) ^ i / i.factorial := by
            norm_num [Finset.sum_range_succ, Nat.factorial]
        _ ≤ Real.exp (10 ^ 6 : ℝ) := Real.sum_le_exp_of_nonneg (by positivity) 6
    linarith only [h1, hlogN_exp]
  have hlogN_12 : (10 ^ 12 : ℝ) ≤ Real.log N := by linarith only [hlogN_big]
  have hlogN_pos : 0 < Real.log N := by linarith only [hlogN_big]
  have hllN_pos : 0 < Real.log (Real.log N) := by linarith only [hllN_ge]
  have he10000 : (10000 : ℝ) ≤ Real.exp (10 ^ 6 : ℝ) := by
    have h := Real.sum_le_exp_of_nonneg (by positivity : (0 : ℝ) ≤ 10 ^ 6) 2
    norm_num [Finset.sum_range_succ, Nat.factorial] at h
    have h' : (10 ^ 6 : ℝ) = 1000000 := by norm_num
    rw [h']; linarith only [h]
  have hN1000 : 1000 ≤ N := by
    have h1 := Real.add_one_le_exp (Real.exp (10 ^ 6 : ℝ))
    have h2 : (1000 : ℝ) ≤ N := by linarith only [h1, he10000, hN_exp]
    exact_mod_cast h2
  have hN10000 : 10000 ≤ N := by
    have h1 := Real.add_one_le_exp (Real.exp (10 ^ 6 : ℝ))
    have h2 : (10000 : ℝ) ≤ N := by linarith only [h1, he10000, hN_exp]
    exact_mod_cast h2
  have hNexp10 : Real.exp (Real.exp 10) ≤ N :=
    (Real.exp_le_exp.mpr (Real.exp_le_exp.mpr (by norm_num))).trans hN_exp
  have hsq_ll : Real.sqrt (Real.log N) * Real.log (Real.log N) ^ 2 ≤ Real.log N / 10000 := by
    have h1 := log_le_eight_rpow hlogN_pos
    have h2 : Real.log (Real.log N) ^ 2 ≤ 64 * Real.log N ^ (1 / 4 : ℝ) := by
      have := pow_le_pow_left₀ hllN_pos.le h1 2
      rw [mul_pow, ← Real.rpow_natCast (Real.log N ^ (1 / 8 : ℝ)), ← Real.rpow_mul hlogN_pos.le] at this
      norm_num at this
      exact this
    have h3 : (640000 : ℝ) ≤ Real.log N ^ (1 / 4 : ℝ) := by
      have hpow : (640000 : ℝ) ^ 4 ≤ (Real.log N ^ (1 / 4 : ℝ)) ^ 4 := by
        rw [← Real.rpow_natCast (Real.log N ^ (1 / 4 : ℝ)), ← Real.rpow_mul hlogN_pos.le]
        norm_num
        linarith
      exact le_of_pow_le_pow_left₀ (by norm_num : 4 ≠ 0) (by positivity) hpow
    calc Real.sqrt (Real.log N) * Real.log (Real.log N) ^ 2
        ≤ Real.log N ^ (1 / 2 : ℝ) * (64 * Real.log N ^ (1 / 4 : ℝ)) := by
          rw [Real.sqrt_eq_rpow]; gcongr
      _ = 64 * Real.log N ^ (3 / 4 : ℝ) := by
          rw [mul_left_comm, ← Real.rpow_add hlogN_pos]; norm_num
      _ = (Real.log N ^ (3 / 4 : ℝ) * 640000) / 10000 := by ring
      _ ≤ (Real.log N ^ (3 / 4 : ℝ) * Real.log N ^ (1 / 4 : ℝ)) / 10000 := by gcongr
      _ = Real.log N / 10000 := by rw [← Real.rpow_add hlogN_pos]; norm_num
  -- Lower bound C.count n > A / 6 > 10^5 from q-expansion!
  have hcnt_lo : ∀ n ∈ C.toFinset, 10 ^ 5 < C.count n := by
    intro n hn
    have hnm := Multiset.mem_toFinset.mp hn
    have hm := hmem n hnm
    set B := C.filter (fun x => x ≠ n)
    have hBC : B ≤ C := Multiset.filter_le _ _
    have hq_sub : ((n : ℝ)⁻¹) ≤
        (∑ d ∈ (Finset.Icc 1 N).filter (fun d => d ∈ C), (d : ℝ)⁻¹ +
          ∑ d ∈ (Finset.Icc 1 N).filter (fun d => ∃ p : ℕ, Nat.Prime p ∧ d * p ∈ C), (d : ℝ)⁻¹ +
          ∑ d ∈ (Finset.Icc 1 N).filter (fun d => ∃ x ∈ C, d ∣ x), (d : ℝ)⁻¹) -
        (∑ d ∈ (Finset.Icc 1 N).filter (fun d => d ∈ B), (d : ℝ)⁻¹ +
          ∑ d ∈ (Finset.Icc 1 N).filter (fun d => ∃ p : ℕ, Nat.Prime p ∧ d * p ∈ B), (d : ℝ)⁻¹ +
          ∑ d ∈ (Finset.Icc 1 N).filter (fun d => ∃ x ∈ B, d ∣ x), (d : ℝ)⁻¹) := by
      have hw1 : (n : ℝ)⁻¹ ≤
          ∑ d ∈ (Finset.Icc 1 N).filter (fun d => d ∈ C), (d : ℝ)⁻¹ -
          ∑ d ∈ (Finset.Icc 1 N).filter (fun d => d ∈ B), (d : ℝ)⁻¹ := by
        have hsub : (Finset.Icc 1 N).filter (fun d => d ∈ B) ⊆ (Finset.Icc 1 N).filter (fun d => d ∈ C) := by
          intro d hd
          simp only [Finset.mem_filter] at hd ⊢
          exact ⟨hd.1, Multiset.mem_of_le hBC hd.2⟩
        rw [← Finset.sum_sdiff hsub]
        have hn_mem : n ∈ (Finset.Icc 1 N).filter (fun d => d ∈ C) \
            (Finset.Icc 1 N).filter (fun d => d ∈ B) := by
          simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_Icc, B]
          exact ⟨⟨⟨by omega, hm.2.2⟩, hnm⟩, fun h => by simp at h⟩
        have := Finset.single_le_sum (f := fun d : ℕ => (d : ℝ)⁻¹) (fun _ _ => by positivity) hn_mem
        linarith
      have hw2 : 0 ≤
          ∑ d ∈ (Finset.Icc 1 N).filter (fun d => ∃ p : ℕ, Nat.Prime p ∧ d * p ∈ C), (d : ℝ)⁻¹ -
          ∑ d ∈ (Finset.Icc 1 N).filter (fun d => ∃ p : ℕ, Nat.Prime p ∧ d * p ∈ B), (d : ℝ)⁻¹ := by
        refine sub_nonneg.mpr (Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => by positivity)
        intro d hd; simp only [Finset.mem_filter] at hd ⊢
        obtain ⟨p, hp, hdp⟩ := hd.2; exact ⟨hd.1, p, hp, Multiset.mem_of_le hBC hdp⟩
      have hw3 : 0 ≤
          ∑ d ∈ (Finset.Icc 1 N).filter (fun d => ∃ x ∈ C, d ∣ x), (d : ℝ)⁻¹ -
          ∑ d ∈ (Finset.Icc 1 N).filter (fun d => ∃ x ∈ B, d ∣ x), (d : ℝ)⁻¹ := by
        refine sub_nonneg.mpr (Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => by positivity)
        intro d hd; simp only [Finset.mem_filter] at hd ⊢
        obtain ⟨x, hx, hdx⟩ := hd.2; exact ⟨hd.1, x, Multiset.mem_of_le hBC hx, hdx⟩
      linarith
    have hm_sub : mass C - mass B = (C.count n : ℝ) * (n : ℝ)⁻¹ := by
      have hsplit : C = B + C.filter (fun x => x = n) := by
        simpa [B, add_comm] using (Multiset.filter_add_not (fun x => x = n) C).symm
      have heq : C.filter (fun x => x = n) = Multiset.replicate (C.count n) n := by
        ext x; rw [Multiset.count_filter, Multiset.count_replicate]
        by_cases hx : x = n
        · subst hx; simp
        · simp [hx, Ne.symm hx]
      conv_lhs => rw [hsplit, heq]
      simp [mass, Multiset.map_add, Multiset.sum_add, Multiset.map_replicate, Multiset.sum_replicate]
    have hmul := hexp B hBC
    have hq_sub' : (n : ℝ)⁻¹ ≤ q C - q B := by
      refine hq_sub.trans_eq ?_
      dsimp only [q, w]
      refine congrArg₂ (· - ·)
        (congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_)
        (congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_) <;>
        exact Finset.sum_congr (Finset.ext fun _ => by simp only [Finset.mem_filter]) fun _ _ => rfl
    change mass C * (q C - q B) ≤ 6 * L * (mass C - mass B) at hmul
    rw [hm_sub] at hmul
    have hmc0 : 0 ≤ mass C := by
      have : 0 < A * L := by positivity
      linarith
    have h1 : mass C * (n : ℝ)⁻¹ ≤ 6 * L * ((C.count n : ℝ) * (n : ℝ)⁻¹) :=
      (mul_le_mul_of_nonneg_left hq_sub' hmc0).trans hmul
    have hninv_pos : (0 : ℝ) < (n : ℝ)⁻¹ := inv_pos.mpr (by exact_mod_cast (show 0 < n by omega))
    have h2 : mass C ≤ 6 * L * (C.count n : ℝ) := by
      have := mul_le_mul_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ n)
      have hne : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
      field_simp [hne] at this
      linarith
    have h3 : (10 ^ 6 : ℝ) * L < 6 * L * (C.count n : ℝ) := by
      calc (10 ^ 6 : ℝ) * L ≤ A * L := by gcongr; exact le_max_left _ _
        _ < mass C := hmC
        _ ≤ 6 * L * (C.count n : ℝ) := h2
    have h4 : (10 ^ 5 : ℝ) < (C.count n : ℝ) := by nlinarith
    exact_mod_cast h4
  -- Total mass > 10^6 * log N
  have htot : (10 ^ 6 : ℝ) * Real.log N < ∑ n ∈ C.toFinset, (C.count n : ℝ) / n := by
    rw [← mass_eq_sum_toFinset]
    calc (10 ^ 6 : ℝ) * Real.log N ≤ A * L := mul_le_mul (le_max_left _ _) hL_ge_log hlogN_pos.le (by linarith)
      _ < mass C := hmC
  -- Partition C.toFinset
  set U := C.toFinset
  set Strash := U.filter (fun n =>
    (n.minFac : ℝ) ≤ 200 * Real.log N ∨ n.minFac = n / n.minFac ∨ ((n / n.minFac : ℕ) : ℝ) ≤ 2 * 10 ^ 6 * Real.log N)
  set Sclean := U \ Strash
  have htrash_le : ∑ n ∈ Strash, (C.count n : ℝ) / n ≤ 22000 * Real.log N :=
    main_trash_le N C hNexp10 hlogN_big hlogN_pos hllN_ge hmem hsemi hcnt
  have hclean_mass : 978000 * Real.log N < ∑ n ∈ Sclean, (C.count n : ℝ) / n := by
    have hsp := Finset.sum_sdiff (s₁ := Strash) (s₂ := U) (f := fun n => (C.count n : ℝ) / n)
      (Finset.filter_subset _ _)
    linarith
  have hclean_prop : ∀ n ∈ Sclean,
      n ≤ N ∧ 2 ≤ n ∧ ¬ Nat.Prime n ∧
      (∃ p r : ℕ, Nat.Prime p ∧ Nat.Prime r ∧ n = p * r) ∧
      (∀ p : ℕ, Nat.Prime p → p ∣ n → C.count n < p) ∧
      10 ^ 5 < C.count n ∧
      200 * Real.log N < (n.minFac : ℝ) ∧
      n.minFac < n / n.minFac ∧
      2 * 10 ^ 6 * Real.log N < ((n / n.minFac : ℕ) : ℝ) := by
    intro n hn
    obtain ⟨hnU, hnot⟩ := Finset.mem_sdiff.mp hn
    have hnC := Multiset.mem_toFinset.mp hnU
    have hm := hmem n hnC
    have hs := hsemi n hnC
    have hdec := semiprime_minFac_decomp ⟨hm.1, hm.2.1⟩ hs
    simp only [Strash, Finset.mem_filter, hnU, true_and, not_or, not_le] at hnot
    exact ⟨hm.2.2, hm.1, hm.2.1, hs, hcnt n hnC, hcnt_lo n hnU, hnot.1,
      lt_of_le_of_ne hdec.2.2.1 hnot.2.1, hnot.2.2⟩
  -- Case 1: unbalanced (r ≥ p * (log N)^2)
  set S₁ := Sclean.filter (fun n => (n.minFac : ℝ) * Real.log N ^ 2 ≤ ((n / n.minFac : ℕ) : ℝ))
  by_cases hC1 : 1000 * Real.log N < ∑ n ∈ S₁, (C.count n : ℝ) / n
  · obtain ⟨T, hTle, hlo, hhi⟩ := exists_from_unbalanced' N hN10000 hlogN_12 (by linarith) hNexp10 hsq_ll C S₁
      ((Finset.filter_subset _ _).trans Finset.sdiff_subset)
      (fun n hn => by
        obtain ⟨hncl, hunb⟩ := Finset.mem_filter.mp hn
        have hp := hclean_prop n hncl
        exact ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2.1, hp.2.2.2.2.2.2.1, hunb⟩) hC1
    exact ⟨T, hTle, hlo, hhi⟩
  -- Remaining balanced: r < p * (log N)^2
  set Sbal := Sclean \ S₁
  have hbal_mass : 977000 * Real.log N < ∑ n ∈ Sbal, (C.count n : ℝ) / n := by
    have hsp := Finset.sum_sdiff (s₁ := S₁) (s₂ := Sclean) (f := fun n => (C.count n : ℝ) / n)
      (Finset.filter_subset _ _)
    linarith
  -- Case 2a: balanced large D ≥ exp(1000 * sqrt(log N) * log(log N))
  set kmin2a : ℕ := ⌈1000 * Real.sqrt (Real.log N) * Real.log (Real.log N) / Real.log 2⌉₊
  set S2a := Sbal.filter (fun n => kmin2a ≤ Nat.log 2 n)
  by_cases hC2a : 10000 * Real.log N < ∑ n ∈ S2a, (C.count n : ℝ) / n
  · exact main_case2a N C S2a kmin2a hN10000 hlogN_big hlogN_12 hlogN_pos hllN_ge hllN_pos rfl hC2a
      (((Finset.filter_subset _ _).trans Finset.sdiff_subset).trans Finset.sdiff_subset)
      (fun n hn => by
        obtain ⟨hnbl, _⟩ := Finset.mem_filter.mp hn
        obtain ⟨hncl, hns1⟩ := Finset.mem_sdiff.mp hnbl
        simp only [S₁, Finset.mem_filter, hncl, true_and, not_le] at hns1
        exact ⟨hclean_prop n hncl, hns1⟩)
      (fun n hn => (Finset.mem_filter.mp hn).2)
  -- Remaining: S2b := Sbal \ S2a
  set S2b := Sbal \ S2a
  have h2b_mass : 967000 * Real.log N < ∑ n ∈ S2b, (C.count n : ℝ) / n := by
    have hsp := Finset.sum_sdiff (s₁ := S2a) (s₂ := Sbal) (f := fun n => (C.count n : ℝ) / n)
      (Finset.filter_subset _ _)
    linarith
  -- Case 2b-low: c_n ≤ p / (log N)^2
  set S2bl := S2b.filter (fun n => (C.count n : ℝ) * Real.log N ^ 2 ≤ (n.minFac : ℝ))
  by_cases hC2bl : 1000 * Real.log N < ∑ n ∈ S2bl, (C.count n : ℝ) / n
  · exact main_case2bl N C S2bl hN10000 hlogN_big hlogN_12 hlogN_pos hllN_ge hllN_pos hC2bl
      ((((Finset.filter_subset _ _).trans Finset.sdiff_subset).trans Finset.sdiff_subset).trans Finset.sdiff_subset)
      (fun n hn => by
        have hnbal := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hn).1).1
        have hncl := (Finset.mem_sdiff.mp hnbal).1
        have hns1 := (Finset.mem_sdiff.mp hnbal).2
        simp only [S₁, Finset.mem_filter, hncl, true_and, not_le] at hns1
        exact ⟨hclean_prop n hncl, hns1⟩)
      (fun n hn => (Finset.mem_filter.mp hn).2)
  -- Remaining Sfinal: high-multiplicity balanced semiprimes
  set Sfinal := S2b \ S2bl
  have hfin_mass : 966000 * Real.log N < ∑ n ∈ Sfinal, (C.count n : ℝ) / n := by
    have hsp := Finset.sum_sdiff (s₁ := S2bl) (s₂ := S2b) (f := fun n => (C.count n : ℝ) / n)
      (Finset.filter_subset _ _)
    linarith
  -- Convert Sfinal to pairs Efinal = {(p, r)} with p = n.minFac, r = n / n.minFac
  set Efinal := Sfinal.image (fun n => (n.minFac, n / n.minFac))
  have hinj_fin : ∀ x ∈ Sfinal, ∀ y ∈ Sfinal, (x.minFac, x / x.minFac) = (y.minFac, y / y.minFac) → x = y := by
    intro x hx y hy heq
    have hxcl := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hx).1).1).1
    have hycl := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hy).1).1).1
    have px := hclean_prop x hxcl; have py := hclean_prop y hycl
    have dx := (semiprime_minFac_decomp ⟨px.2.1, px.2.2.1⟩ px.2.2.2.1).2.2.2
    have dy := (semiprime_minFac_decomp ⟨py.2.1, py.2.2.1⟩ py.2.2.2.1).2.2.2
    have h12 : x.minFac * (x / x.minFac) = y.minFac * (y / y.minFac) :=
      congrArg (fun p : ℕ × ℕ => p.1 * p.2) heq
    exact dx.trans (h12.trans dy.symm)
  set dMax : ℕ := Nat.log 2 ⌊Real.log N ^ 2⌋₊
  have hdMax_2 : (2 ^ dMax : ℝ) ≤ Real.log N ^ 2 := by
    have h1 : (2 ^ dMax : ℕ) ≤ ⌊Real.log N ^ 2⌋₊ := Nat.pow_log_le_self 2 (by
      have : 1 ≤ ⌊Real.log N ^ 2⌋₊ := Nat.le_floor (by push_cast; nlinarith only [hlogN_big]); omega)
    exact (by exact_mod_cast h1 : (2 ^ dMax : ℝ) ≤ ⌊Real.log N ^ 2⌋₊).trans (Nat.floor_le (by positivity))
  have hdMax_le : (dMax : ℝ) + 1 ≤ 4 * Real.log (Real.log N) := by
    have hlog2 : 0.69 < Real.log 2 := by linarith [Real.log_two_gt_d9]
    have hl := Real.log_le_log (by positivity) hdMax_2
    rw [Real.log_pow, Real.log_pow] at hl; push_cast at hl
    nlinarith only [hl, hlog2, hllN_ge]
  have hE_prop : ∀ e ∈ Efinal,
      Nat.Prime e.1 ∧ Nat.Prime e.2 ∧ e.1 < e.2 ∧ e.1 * e.2 ≤ N ∧
      10 ^ 5 < C.count (e.1 * e.2) ∧
      200 * Real.log N < (e.1 : ℝ) ∧
      2 * 10 ^ 6 * Real.log N < (e.2 : ℝ) ∧
      (e.2 : ℝ) < (e.1 : ℝ) * Real.log N ^ 2 ∧
      (e.1 : ℝ) < (C.count (e.1 * e.2) : ℝ) * Real.log N ^ 2 ∧
      2 ^ (Nat.log 2 (e.1 / C.count (e.1 * e.2))) * C.count (e.1 * e.2) < e.1 ∧
      e.1 < 2 ^ (Nat.log 2 (e.1 / C.count (e.1 * e.2)) + 1) * C.count (e.1 * e.2) ∧
      Nat.log 2 (e.1 / C.count (e.1 * e.2)) ≤ dMax := by
    intro e he
    obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp he
    obtain ⟨hn2b, hnbl⟩ := Finset.mem_sdiff.mp hn
    have hnbl' := (Finset.mem_sdiff.mp hn2b).1
    obtain ⟨hncl, hns1⟩ := Finset.mem_sdiff.mp hnbl'
    have hp := hclean_prop n hncl
    have hdec := semiprime_minFac_decomp ⟨hp.2.1, hp.2.2.1⟩ hp.2.2.2.1
    simp only [S₁, Finset.mem_filter, hncl, true_and, not_le] at hns1
    simp only [S2bl, Finset.mem_filter, hn2b, true_and, not_le] at hnbl
    have hne : n.minFac * (n / n.minFac) = n := hdec.2.2.2.symm
    have hcnt_lt : C.count n < n.minFac := hp.2.2.2.2.1 n.minFac hdec.1 (Nat.minFac_dvd n)
    have hcnt_pos : 0 < C.count n := by linarith [hp.2.2.2.2.2.1]
    set d := Nat.log 2 (n.minFac / C.count n)
    have hlo_d : 2 ^ d * C.count n < n.minFac := by
      have h1 : 2 ^ d ≤ n.minFac / C.count n := Nat.pow_log_le_self 2 (by
        have := Nat.div_pos hcnt_lt.le hcnt_pos; omega)
      have hle : 2 ^ d * C.count n ≤ n.minFac := (Nat.mul_le_mul_right _ h1).trans (Nat.div_mul_le_self _ _)
      refine lt_of_le_of_ne hle fun heq => ?_
      by_cases hd0 : d = 0
      · simp [hd0] at heq; omega
      · have h2 : 2 ∣ 2 ^ d := dvd_pow_self 2 hd0
        have h2p : 2 ∣ n.minFac := heq ▸ h2.trans (dvd_mul_right _ _)
        have hp2_eq := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hdec.1).mp h2p
        have hgt200 : (200 : ℝ) < n.minFac := by linarith only [hp.2.2.2.2.2.2.1, hlogN_big]
        have hp2R : (n.minFac : ℝ) = 2 := by exact_mod_cast hp2_eq.symm
        linarith only [hgt200, hp2R]
    have hhi_d : n.minFac < 2 ^ (d + 1) * C.count n := by
      have h1 : n.minFac / C.count n < 2 ^ (d + 1) :=
        Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) (n.minFac / C.count n)
      have h2 := Nat.div_add_mod n.minFac (C.count n)
      have h3 := Nat.mod_lt n.minFac hcnt_pos
      nlinarith only [h1, h2, h3]
    have hd_le : d ≤ dMax := by
      refine Nat.log_mono_right (Nat.le_floor ?_)
      have hdiv : ((n.minFac / C.count n : ℕ) : ℝ) ≤ (n.minFac : ℝ) / C.count n := Nat.cast_div_le
      refine hdiv.trans ?_
      rw [div_le_iff₀ (by exact_mod_cast hcnt_pos)]
      linarith only [hnbl]
    refine ⟨hdec.1, hdec.2.1, hp.2.2.2.2.2.2.2.1, hne.le.trans hp.1,
      by rw [hne]; exact hp.2.2.2.2.2.1, hp.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.2, hns1,
      by rw [hne]; exact hnbl, by rw [hne]; exact hlo_d, by rw [hne]; exact hhi_d, by rw [hne]; exact hd_le⟩
  have hE_mass : 966000 * Real.log N < ∑ e ∈ Efinal, (C.count (e.1 * e.2) : ℝ) / (e.1 * e.2) := by
    have heq : ∑ e ∈ Efinal, (C.count (e.1 * e.2) : ℝ) / (e.1 * e.2) =
        ∑ n ∈ Sfinal, (C.count n : ℝ) / n := by
      rw [Finset.sum_image hinj_fin]
      refine Finset.sum_congr rfl fun n hn => ?_
      have hncl := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hn).1).1).1
      have hp := hclean_prop n hncl
      have hdec := (semiprime_minFac_decomp ⟨hp.2.1, hp.2.2.1⟩ hp.2.2.2.1).2.2.2
      rw [← Nat.cast_mul, ← hdec]
    rwa [heq]
  -- Delete (r, d) slices with ∑_{p ∈ M_{r,d}} c_{pr}/p < 1000 * log N / log r
  set de : ℕ × ℕ → ℕ := fun e => Nat.log 2 (e.1 / C.count (e.1 * e.2))
  set Egood := Efinal.filter (fun e =>
    1000 * Real.log N / Real.log e.2 ≤
      ∑ e' ∈ Efinal.filter (fun e' => e'.2 = e.2 ∧ de e' = de e), (C.count (e'.1 * e'.2) : ℝ) / e'.1)
  have hEbad_le : ∑ e ∈ Efinal \ Egood, (C.count (e.1 * e.2) : ℝ) / (e.1 * e.2) ≤ 80000 * Real.log N :=
    main_Ebad_le N C Efinal dMax hlogN_big hlogN_pos hllN_pos hdMax_le hE_prop
  have hEgood_mass : 886000 * Real.log N < ∑ e ∈ Egood, (C.count (e.1 * e.2) : ℝ) / (e.1 * e.2) := by
    have hsp := Finset.sum_sdiff (s₁ := Egood) (s₂ := Efinal)
      (f := fun e => (C.count (e.1 * e.2) : ℝ) / (e.1 * e.2)) (Finset.filter_subset _ _)
    linarith
  have hEgood_r : ∀ r : ℕ, r ∈ Egood.image Prod.snd → ∀ d : ℕ, d ≤ dMax →
      let Mrd := Egood.filter (fun e => e.2 = r ∧ de e = d)
      Mrd.Nonempty → 1000 * Real.log N / Real.log r ≤ ∑ e ∈ Mrd, (C.count (e.1 * e.2) : ℝ) / e.1 :=
    main_hEgood_r N C Efinal Egood dMax rfl
  have hlogp_R : ∀ e ∈ Egood, ∀ R : ℕ, R < e.2 → e.2 ≤ 2 * R → Real.log R / 4 ≤ Real.log e.1 :=
    main_hlogp_R N C Efinal Egood dMax hlogN_12 hlogN_pos hE_prop (Finset.filter_subset _ _)
  -- Split Egood by r ≤ 2 * 10^5 * (log N)^6 vs r > 2 * 10^5 * (log N)^6
  set Esmall := Egood.filter (fun e => (e.2 : ℝ) ≤ 2 * 10 ^ 5 * Real.log N ^ 6)
  by_cases hEs : 1000 * Real.log N < ∑ e ∈ Esmall, (C.count (e.1 * e.2) : ℝ) / (e.1 * e.2)
  · exact main_esmall_sub N C Efinal Egood Esmall dMax hN1000 hlogN_12 hllN_ge hlogN_pos hllN_pos
      hsq_ll hdMax_le hE_prop (Finset.filter_subset _ _) hEgood_r hlogp_R rfl hEs
  · exact main_ebig_sub N C Efinal Egood Esmall dMax hN1000 hlogN_12 hllN_ge hlogN_pos
      hdMax_2 hE_prop (Finset.filter_subset _ _) hEgood_mass hEgood_r hlogp_R rfl hEs

end Erdos312H1Proof

theorem OMA.solution : OMA.R_Erdos312_erdos_312_R3_H2_R1.H1 := Erdos312H1Proof.main
