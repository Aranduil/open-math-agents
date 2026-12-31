import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R4_H2_R1_H2_R1_H2_R1
import Mathlib.Analysis.PSeries
import Mathlib.NumberTheory.LSeries.Convolution
import Mathlib.AlgebraicGeometry.EllipticCurve.LFunction
import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Formula
import Mathlib.AlgebraicGeometry.EllipticCurve.DivisionPolynomial.Basic
import Mathlib.AlgebraicGeometry.EllipticCurve.Reduction
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.Galois.Basic
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
import Mathlib.NumberTheory.RamificationInertia.Inertia
import Mathlib.NumberTheory.RamificationInertia.Ramification
import Mathlib.RingTheory.DedekindDomain.AdicValuation
import Mathlib.RingTheory.DedekindDomain.Factorization
import Mathlib.RingTheory.DiscreteValuationRing.Basic
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.Ideal.Norm.AbsNorm
import Mathlib.RingTheory.Ideal.Quotient.HasFiniteQuotients
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.RingTheory.RamificationInertia.Basic

/-
Quadratic base change of Hasse-Weil L-functions for elliptic curves over number fields:
for any quadratic extension `F / K` with `F = K(sqrt d)` and elliptic curve `E / K`,
`(E / F).LFunction = E.LFunction * T.LFunction`, where `T` is the quadratic twist
`⟨0, E.b₂ * d, 0, 8 * E.b₄ * d ^ 2, 16 * E.b₆ * d ^ 3⟩`.

Section 1 (`LocalModelTransport`) is adapted from the upstream Apache-2.0 proof
`proofs/WeierstrassCurve.Affine.Rat.weakBSD.R3.H4.R3.H2.R2.H1.lean`
(credits: @mnewlin, @kaleidoKurt, @paulogeyer).
The residue field identification for `adicCompletionIntegers` in Section 4 follows
Michael Stoll et al.'s Apache-2.0 `EllipticCurves` library.

Author: Xavier Butler (with AI research assistance).
-/

namespace QuadTwistLFunction

open WeierstrassCurve Polynomial

section LocalModelTransport

section Points
variable {F : Type*} [Field F]

private lemma origin_iff (W : WeierstrassCurve F) (C : VariableChange F) :
    ((VariableChange.mk C.u 0 C.s 0) • W).toAffine.Nonsingular 0 0 ↔
      W.toAffine.Nonsingular 0 0 := by
  rw [Affine.nonsingular_zero, Affine.nonsingular_zero]
  by_cases h : W.a₃ = 0 <;>
    simp [variableChange_a₆, variableChange_a₄, variableChange_a₃, h]

private theorem nonsingular_coord (W : WeierstrassCurve F) (C : VariableChange F) (p : F × F) :
    (C • W).toAffine.Nonsingular p.1 p.2 ↔
      W.toAffine.Nonsingular (C.u ^ 2 * p.1 + C.r)
        (C.u ^ 3 * p.2 + C.s * (C.u ^ 2 * p.1) + C.t) := by
  have h : VariableChange.mk 1 p.1 0 p.2 * C =
      VariableChange.mk C.u 0 C.s 0 *
        VariableChange.mk 1 (C.u ^ 2 * p.1 + C.r) 0
          (C.u ^ 3 * p.2 + C.s * (C.u ^ 2 * p.1) + C.t) := by
    ext <;> simp [VariableChange.mul_def] <;> ring
  rw [Affine.nonsingular_iff_variableChange, ← mul_smul, h, mul_smul, origin_iff,
    ← Affine.nonsingular_iff_variableChange]

private theorem point_card_change (W : WeierstrassCurve F) (C : VariableChange F) :
    Nat.card (C • W).toAffine.Point = Nat.card W.toAffine.Point := by
  let coord (p : F × F) : F × F :=
    (C.u ^ 2 * p.1 + C.r, C.u ^ 3 * p.2 + C.s * (C.u ^ 2 * p.1) + C.t)
  let e : (F × F) ≃ (F × F) := {
    toFun := coord
    invFun p := ((p.1 - C.r) / C.u ^ 2, (p.2 - C.s * (p.1 - C.r) - C.t) / C.u ^ 3)
    left_inv p := by ext <;> (simp [coord] <;> field_simp <;> ring)
    right_inv p := by ext <;> simp [coord] <;> field_simp <;> ring }
  apply Nat.card_congr
  exact (C • W).toAffine.nonsingularPointEquiv.trans <|
    (e.subtypeEquiv (nonsingular_coord W C)).optionCongr.trans
      W.toAffine.nonsingularPointEquiv.symm

end Points

section NodePoly
variable {R : Type*} [CommRing R]

private noncomputable def nodePoly (W : WeierstrassCurve R) : R[X] :=
  C W.c₄ * X ^ 2 + C (W.a₁ * W.c₄) * X -
    C (54 * W.b₆ - 3 * W.b₂ * W.b₄ + W.a₂ * W.c₄)

private lemma nodePoly_map {S : Type*} [CommRing S] (φ : R →+* S) (W : WeierstrassCurve R) :
    (nodePoly W).map φ = nodePoly (W.map φ) := by
  simp [nodePoly, map_ofNat]

private lemma quad_comp (a b c u s v : R) :
    C v * (C a * X ^ 2 + C b * X - C c).comp (C u * X + C s) =
    C (v * a * u ^ 2) * X ^ 2 + C (v * (2 * a * u * s + b * u)) * X -
      C (v * (c - a * s ^ 2 - b * s)) := by
  simp only [sub_comp, add_comp, mul_comp, pow_comp, C_comp, X_comp, map_mul, map_add,
    map_sub, map_pow, map_ofNat]
  ring

variable {F : Type*} [Field F]

private lemma nodePoly_change (W : WeierstrassCurve F) (V : VariableChange F) :
    nodePoly (V • W) =
      C ((V.u⁻¹ : Fˣ) : F) ^ 6 * (nodePoly W).comp (C (V.u : F) * X + C V.s) := by
  rw [← map_pow, nodePoly, nodePoly, quad_comp]
  simp only [variableChange_c₄, variableChange_a₁, variableChange_a₂, variableChange_b₂,
    variableChange_b₄, variableChange_b₆, Units.val_inv_eq_inv_val]
  congr 3
  all_goals congr 1
  all_goals field_simp <;> unfold WeierstrassCurve.c₄ <;> ring

private lemma nodePoly_splits_iff (W : WeierstrassCurve F) (V : VariableChange F) :
    (nodePoly (V • W)).Splits ↔ (nodePoly W).Splits := by
  have fw (U : WeierstrassCurve F) (C' : VariableChange F) (h : (nodePoly U).Splits) :
      (nodePoly (C' • U)).Splits := by
    rw [nodePoly_change]
    refine ((Splits.C _).pow _).mul (h.comp_of_natDegree_le_one ?_)
    compute_degree
  exact ⟨fun h ↦ by simpa using fw (V • W) V⁻¹ h, fw W V⟩

end NodePoly

section FiberPoly
variable {F : Type*} [Field F]

open scoped Classical in
private noncomputable def fiberPoly (W : WeierstrassCurve F) : ℤ[X] :=
  let q : ℤ := Nat.card F
  let a : ℤ := q + 1 - Nat.card W.toAffine.Point
  if W.Δ ≠ 0 then 1 - C a * X + C q * X ^ 2
  else if W.c₄ ≠ 0 ∧ (nodePoly W).Splits then 1 - X
  else if W.c₄ ≠ 0 then 1 + X else 1

private lemma fiberPoly_change (W : WeierstrassCurve F) (V : VariableChange F) :
    fiberPoly (V • W) = fiberPoly W := by
  classical
  simp [fiberPoly, variableChange_Δ, variableChange_c₄, nodePoly_splits_iff,
    point_card_change W V]

private lemma nonsingular_map_ringEquiv {F₁ F₂ : Type*} [Field F₁] [Field F₂]
    (e : F₁ ≃+* F₂) (W : WeierstrassCurve F₁) (p : F₁ × F₁) :
    (W.map e.toRingHom).toAffine.Nonsingular (e p.1) (e p.2) ↔
      W.toAffine.Nonsingular p.1 p.2 := by
  have heq : (W.map e.toRingHom).toAffine.Equation (e p.1) (e p.2) ↔
      W.toAffine.Equation p.1 p.2 := by
    rw [Affine.equation_iff, Affine.equation_iff]
    change e p.2 ^ 2 + e W.a₁ * e p.1 * e p.2 + e W.a₃ * e p.2 =
        e p.1 ^ 3 + e W.a₂ * e p.1 ^ 2 + e W.a₄ * e p.1 + e W.a₆ ↔ _
    have hlhs : e p.2 ^ 2 + e W.a₁ * e p.1 * e p.2 + e W.a₃ * e p.2 =
        e (p.2 ^ 2 + W.a₁ * p.1 * p.2 + W.a₃ * p.2) := by simp
    have hrhs : e p.1 ^ 3 + e W.a₂ * e p.1 ^ 2 + e W.a₄ * e p.1 + e W.a₆ =
        e (p.1 ^ 3 + W.a₂ * p.1 ^ 2 + W.a₄ * p.1 + W.a₆) := by simp
    rw [hlhs, hrhs, e.injective.eq_iff]
  have h1 : (W.map e.toRingHom).toAffine.a₁ * e p.2 ≠
        3 * e p.1 ^ 2 + 2 * (W.map e.toRingHom).toAffine.a₂ * e p.1 +
          (W.map e.toRingHom).toAffine.a₄ ↔
      W.toAffine.a₁ * p.2 ≠ 3 * p.1 ^ 2 + 2 * W.toAffine.a₂ * p.1 + W.toAffine.a₄ := by
    change e W.a₁ * e p.2 ≠ 3 * e p.1 ^ 2 + 2 * e W.a₂ * e p.1 + e W.a₄ ↔ _
    have hl : e W.a₁ * e p.2 = e (W.a₁ * p.2) := by simp
    have hr : 3 * e p.1 ^ 2 + 2 * e W.a₂ * e p.1 + e W.a₄ =
        e (3 * p.1 ^ 2 + 2 * W.a₂ * p.1 + W.a₄) := by simp [map_ofNat]
    rw [hl, hr, ne_eq, e.injective.eq_iff]
  have h2 : e p.2 ≠ -e p.2 - (W.map e.toRingHom).toAffine.a₁ * e p.1 -
        (W.map e.toRingHom).toAffine.a₃ ↔
      p.2 ≠ -p.2 - W.toAffine.a₁ * p.1 - W.toAffine.a₃ := by
    change e p.2 ≠ -e p.2 - e W.a₁ * e p.1 - e W.a₃ ↔ _
    have hr : -e p.2 - e W.a₁ * e p.1 - e W.a₃ = e (-p.2 - W.a₁ * p.1 - W.a₃) := by simp
    rw [hr, ne_eq, e.injective.eq_iff]
  rw [Affine.nonsingular_iff, Affine.nonsingular_iff, heq, h1, h2]

private lemma fiberPoly_ringEquiv {F₁ F₂ : Type*} [Field F₁] [Field F₂]
    (e : F₁ ≃+* F₂) (W : WeierstrassCurve F₁) :
    fiberPoly (W.map e.toRingHom) = fiberPoly W := by
  classical
  have hcardF : Nat.card F₂ = Nat.card F₁ := Nat.card_congr e.symm.toEquiv
  have hcardP : Nat.card (W.map e.toRingHom).toAffine.Point = Nat.card W.toAffine.Point := by
    apply Nat.card_congr
    let eprod : (F₁ × F₁) ≃ (F₂ × F₂) := e.toEquiv.prodCongr e.toEquiv
    exact ((W.map e.toRingHom).toAffine.nonsingularPointEquiv.trans <|
      (eprod.subtypeEquiv (fun p ↦ (nonsingular_map_ringEquiv e W p).symm)).symm.optionCongr.trans
        W.toAffine.nonsingularPointEquiv.symm)
  have hΔ : (W.map e.toRingHom).Δ ≠ 0 ↔ W.Δ ≠ 0 := by simp [map_Δ]
  have hc₄ : (W.map e.toRingHom).c₄ ≠ 0 ↔ W.c₄ ≠ 0 := by simp [map_c₄]
  have hsp : (nodePoly (W.map e.toRingHom)).Splits ↔ (nodePoly W).Splits := by
    rw [← nodePoly_map]
    constructor
    · intro h
      have h' := h.map e.symm.toRingHom
      have hcomp : e.symm.toRingHom.comp e.toRingHom = RingHom.id F₁ := by ext x; simp
      rwa [Polynomial.map_map, hcomp, Polynomial.map_id] at h'
    · intro h
      exact h.map e.toRingHom
  simp only [fiberPoly, hcardF, hcardP, hΔ, hc₄, hsp]

end FiberPoly

section IntegralChange
variable {F : Type*} [Field F]

private lemma r_quartic (W : WeierstrassCurve F) (V : VariableChange F) :
    V.r ^ 4 = W.b₄ * V.r ^ 2 + (2 * W.b₆ + (V.u : F) ^ 6 * (V • W).b₆) * V.r +
      (W.b₈ - (V.u : F) ^ 8 * (V • W).b₈) := by
  rw [variableChange_b₆, variableChange_b₈, Units.val_inv_eq_inv_val]
  field_simp
  ring

private lemma s_quadratic (W : WeierstrassCurve F) (V : VariableChange F) :
    V.s ^ 2 = -W.a₁ * V.s + (W.a₂ + 3 * V.r - (V.u : F) ^ 2 * (V • W).a₂) := by
  rw [variableChange_a₂, Units.val_inv_eq_inv_val]
  field_simp
  ring

private lemma t_quadratic (W : WeierstrassCurve F) (V : VariableChange F) :
    V.t ^ 2 = (-W.a₃ - V.r * W.a₁) * V.t +
      (W.a₆ + V.r * W.a₄ + V.r ^ 2 * W.a₂ + V.r ^ 3 - (V.u : F) ^ 6 * (V • W).a₆) := by
  rw [variableChange_a₆, Units.val_inv_eq_inv_val]
  field_simp
  ring

variable {R : Type*} [CommRing R] [IsIntegrallyClosed R]
  {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]

private lemma lift_quartic (x : K) (a b c : R) (h : x ^ 4 = algebraMap R K a * x ^ 2 +
    algebraMap R K b * x + algebraMap R K c) : ∃ y : R, algebraMap R K y = x := by
  refine IsIntegrallyClosed.isIntegral_iff.mp ⟨X ^ 4 - (C a * X ^ 2 + C b * X + C c),
    monic_X_pow_sub (by compute_degree; decide), ?_⟩
  simpa using sub_eq_zero.mpr h

private lemma lift_quadratic (x : K) (a b : R) (h : x ^ 2 = algebraMap R K a * x +
    algebraMap R K b) : ∃ y : R, algebraMap R K y = x := by
  refine IsIntegrallyClosed.isIntegral_iff.mp ⟨X ^ 2 - (C a * X + C b),
    monic_X_pow_sub (by compute_degree; decide), ?_⟩
  simpa using sub_eq_zero.mpr h

private theorem change_lifts (U W : WeierstrassCurve R) (V : VariableChange K) (u : Rˣ)
    (hu : algebraMap R K (u : R) = (V.u : K)) (hw : V • U⁄K = W⁄K) :
    ∃ C' : VariableChange R, C'.map (algebraMap R K) = V := by
  obtain ⟨r, hr⟩ := lift_quartic V.r U.b₄ (2 * U.b₆ + (u : R) ^ 6 * W.b₆)
    (U.b₈ - (u : R) ^ 8 * W.b₈) (by
      have h := r_quartic (U⁄K) V
      rw [hw] at h
      simpa [baseChange, hu, map_ofNat] using h)
  obtain ⟨s, hs⟩ := lift_quadratic V.s (-U.a₁) (U.a₂ + 3 * r - (u : R) ^ 2 * W.a₂) (by
    have h := s_quadratic (U⁄K) V
    rw [hw] at h
    simpa [baseChange, hu, hr, map_ofNat] using h)
  obtain ⟨t, ht⟩ := lift_quadratic V.t (-U.a₃ - r * U.a₁)
    (U.a₆ + r * U.a₄ + r ^ 2 * U.a₂ + r ^ 3 - (u : R) ^ 6 * W.a₆) (by
      have h := t_quadratic (U⁄K) V
      rw [hw] at h
      simpa [baseChange, hu, hr] using h)
  exact ⟨⟨u, r, s, t⟩, VariableChange.ext (Units.ext hu) hr hs ht⟩

end IntegralChange

section LocalTransport
open IsLocalRing IsDedekindDomain.HeightOneSpectrum
variable (R : Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]

private lemma val_lt_iff (a : R) :
    valuation K (IsDiscreteValuationRing.maximalIdeal R) (algebraMap R K a) < 1 ↔
      residue R a = 0 :=
  (valuation_lt_one_iff_mem _ _).trans (residue_eq_zero_iff a).symm

private lemma val_one_iff (a : R) :
    valuation K (IsDiscreteValuationRing.maximalIdeal R) (algebraMap R K a) = 1 ↔
      residue R a ≠ 0 :=
  (valuation_le_one (IsDiscreteValuationRing.maximalIdeal R) a).ge_iff_eq.symm.trans <|
    not_lt.symm.trans (not_congr (val_lt_iff R a))

private theorem localPolynomial_eq_fiber (W : WeierstrassCurve K) :
    W.localPolynomial R = fiberPoly ((W.minimal R).reduction R) := by
  classical
  let U := W.minimal R
  let D := U.reduction R
  have good : U.HasGoodReduction R ↔ D.Δ ≠ 0 := by
    rw [hasGoodReduction_iff, and_iff_right (inferInstance : IsMinimal R U),
      ← integralModel_Δ_eq R U, val_one_iff]
    simp [D, reduction]
  have mult : U.HasMultiplicativeReduction R ↔ D.Δ = 0 ∧ D.c₄ ≠ 0 := by
    rw [hasMultiplicativeReduction_iff, and_iff_right (inferInstance : IsMinimal R U),
      ← integralModel_Δ_eq R U, ← integralModel_c₄_eq R U, val_lt_iff, val_one_iff]
    simp [D, reduction]
  have split : U.HasSplitMultiplicativeReduction R ↔
      (D.Δ = 0 ∧ D.c₄ ≠ 0) ∧ (nodePoly D).Splits := by
    rw [hasSplitMultiplicativeReduction_iff]
    constructor
    · rintro ⟨hm, hs⟩
      refine ⟨mult.mp hm, ?_⟩
      rw [show D = (U.integralModel R).map (residue R) by rfl, ← nodePoly_map]
      exact hs
    · rintro ⟨hm, hs⟩
      refine ⟨mult.mpr hm, ?_⟩
      rw [show D = (U.integralModel R).map (residue R) by rfl, ← nodePoly_map] at hs
      exact hs
  unfold localPolynomial fiberPoly
  change (if U.HasGoodReduction R then _ else if U.HasSplitMultiplicativeReduction R then _
    else if U.HasMultiplicativeReduction R then _ else _) = _
  rw [good, split, mult]
  by_cases h : D.Δ = 0 <;> simp [h, D, U] at *

private lemma reduction_change {U V : WeierstrassCurve K} [IsMinimal R U] [IsMinimal R V]
    (C' : VariableChange R) (h : C'.map (algebraMap R K) • U = V) :
    V.reduction R = C'.map (residue R) • U.reduction R := by
  have hi : C' • U.integralModel R = V.integralModel R := by
    apply WeierstrassCurve.map_injective (IsFractionRing.injective R K)
    change (C' • U.integralModel R).map (algebraMap R K) =
      (V.integralModel R).map (algebraMap R K)
    rw [← map_variableChange]
    change C'.map (algebraMap R K) • ((U.integralModel R)⁄K) = (V.integralModel R)⁄K
    rwa [baseChange_integralModel_eq, baseChange_integralModel_eq]
  rw [reduction, reduction, map_variableChange, hi]

private lemma localPolynomial_eq_of_integral_change (W V : WeierstrassCurve K)
    (C' : VariableChange R) (h : C'.map (algebraMap R K) • W.minimal R = V.minimal R) :
    W.localPolynomial R = V.localPolynomial R := by
  rw [localPolynomial_eq_fiber, localPolynomial_eq_fiber, reduction_change R C' h,
    fiberPoly_change]

private lemma val_le_minimal (U : WeierstrassCurve K) [IsMinimal R U]
    (J : VariableChange K) [IsIntegral R (J • U)] :
    valuation K (IsDiscreteValuationRing.maximalIdeal R) (J • U).Δ ≤
      valuation K (IsDiscreteValuationRing.maximalIdeal R) U.Δ := by
  have hm := IsMinimal.val_Δ_maximal (R := R) (W := U)
  have hle : valuation_Δ_aux R (J • U) ≤ valuation_Δ_aux R ((1 : VariableChange K) • U) :=
    le_of_not_gt (fun h ↦ (maximalFor_iff_forall_gt.mp hm).2 h inferInstance)
  rw [one_smul] at hle
  change (valuation_Δ_aux R (J • U)).val ≤ (valuation_Δ_aux R U).val at hle
  simpa only [valuation_Δ_aux_eq_of_isIntegral] using hle

private lemma unit_lifts (u : Kˣ)
    (h : valuation K (IsDiscreteValuationRing.maximalIdeal R) (u : K) = 1) :
    ∃ w : Rˣ, Units.map (algebraMap R K).toMonoidHom w = u := by
  let v := valuation K (IsDiscreteValuationRing.maximalIdeal R)
  have lift (x : Kˣ) (hv : v (x : K) = 1) (hint : IsLocalization.IsInteger R (x : K)) :
      ∃ w : Rˣ, Units.map (algebraMap R K).toMonoidHom w = x := by
    obtain ⟨a, ha⟩ := hint
    rw [← ha] at hv
    have hau : IsUnit a := notMem_maximalIdeal.mp
      ((valuation_eq_one_iff_notMem (IsDiscreteValuationRing.maximalIdeal R)).mp hv)
    exact ⟨hau.unit, Units.ext (by simpa using ha)⟩
  rcases ValuationRing.isInteger_or_isInteger R (u : K) with hu | hu
  · exact lift u h hu
  · have hinv : v ((u⁻¹ : Kˣ) : K) = 1 := by simpa [v, Units.val_inv_eq_inv_val] using h
    obtain ⟨w, hw⟩ := lift u⁻¹ hinv (by simpa [Units.val_inv_eq_inv_val] using hu)
    exact ⟨w⁻¹, by rw [map_inv, hw, inv_inv]⟩

private theorem minimal_change_lifts {U W : WeierstrassCurve K} [U.IsElliptic] [IsMinimal R U]
    [IsMinimal R W] (J : VariableChange K) (hJ : J • U = W) :
    ∃ C' : VariableChange R, C'.map (algebraMap R K) = J := by
  let v := valuation K (IsDiscreteValuationRing.maximalIdeal R)
  have hJi : J⁻¹ • W = U := by rw [← hJ, inv_smul_smul]
  let : IsIntegral R (J • U) := hJ ▸ inferInstance
  let : IsIntegral R (J⁻¹ • W) := hJi ▸ inferInstance
  have hD : v (J • U).Δ = v U.Δ := le_antisymm (val_le_minimal R U J)
    (by simpa only [hJi, hJ] using val_le_minimal R W J⁻¹)
  rw [variableChange_Δ, map_mul, map_pow] at hD
  have hne : v U.Δ ≠ 0 := (map_ne_zero v).mpr U.isUnit_Δ.ne_zero
  have hp : v ((J.u⁻¹ : Kˣ) : K) ^ 12 = 1 := mul_right_cancel₀ hne (by simpa using hD)
  have hu := (pow_eq_one_iff_of_nonneg zero_le (by decide : 12 ≠ 0)).mp hp
  obtain ⟨u, hu'⟩ := unit_lifts R J.u (by simpa [Units.val_inv_eq_inv_val] using hu)
  apply change_lifts (U.integralModel R) (W.integralModel R) J u (congrArg Units.val hu')
  simpa only [baseChange_integralModel_eq] using hJ

private theorem localPolynomial_change (W : WeierstrassCurve K) [W.IsElliptic]
    (J : VariableChange K) :
    (J • W).localPolynomial R = W.localPolynomial R := by
  let D := ((J • W).exists_isMinimal R).choose * J * (W.exists_isMinimal R).choose⁻¹
  have hD : D • W.minimal R = (J • W).minimal R := by simp [D, minimal, mul_smul]
  let : (W.minimal R).IsElliptic := by unfold minimal; infer_instance
  obtain ⟨C', hC'⟩ := minimal_change_lifts R D hD
  exact (localPolynomial_eq_of_integral_change R W (J • W) C' (by rw [hC', hD])).symm

private theorem localPolynomial_eq_fiber_of_isMinimal (W : WeierstrassCurve K)
    [W.IsElliptic] [IsMinimal R W] :
    W.localPolynomial R = fiberPoly (W.reduction R) := by
  let J := (W.exists_isMinimal R).choose
  have hJ : J • W = W.minimal R := rfl
  obtain ⟨C', hC'⟩ := minimal_change_lifts R J hJ
  rw [localPolynomial_eq_fiber, reduction_change R C' (by rw [hC', hJ]), fiberPoly_change]

private theorem isMinimal_of_val_c4_eq_one (W : WeierstrassCurve K) [IsIntegral R W]
    (hc4 : valuation K (IsDiscreteValuationRing.maximalIdeal R) W.c₄ = 1) :
    IsMinimal R W := by
  let v := valuation K (IsDiscreteValuationRing.maximalIdeal R)
  refine ⟨⟨by simpa using (inferInstance : IsIntegral R W), ?_⟩⟩
  intro C hC _
  let : IsIntegral R (C • W) := hC
  have hle : v (C • W).Δ ≤ v W.Δ := by
    have hc4' : v (C • W).c₄ ≤ 1 := by
      rw [← integralModel_c₄_eq R (C • W)]
      exact valuation_le_one (IsDiscreteValuationRing.maximalIdeal R) _
    rw [variableChange_c₄, map_mul, map_pow, hc4, mul_one] at hc4'
    have hu : v ((C.u⁻¹ : Kˣ) : K) ≤ 1 := by
      by_contra hlt
      have hlt' : (1 : WithZero (Multiplicative ℤ)) < v ((C.u⁻¹ : Kˣ) : K) := lt_of_not_ge hlt
      have : (1 : WithZero (Multiplicative ℤ)) < v ((C.u⁻¹ : Kˣ) : K) ^ 4 :=
        one_lt_pow₀ hlt' (by decide)
      exact this.not_ge hc4'
    rw [variableChange_Δ, map_mul, map_pow]
    calc v ((C.u⁻¹ : Kˣ) : K) ^ 12 * v W.Δ
        ≤ 1 ^ 12 * v W.Δ := mul_le_mul_of_nonneg_right (pow_le_one₀ zero_le hu) zero_le
      _ = v W.Δ := by simp
  change (valuation_Δ_aux R (C • W)).val ≤ (valuation_Δ_aux R ((1 : VariableChange K) • W)).val
  rw [one_smul]
  simpa only [valuation_Δ_aux_eq_of_isIntegral] using hle

private theorem isMinimal_of_val_Δ_eq_one (W : WeierstrassCurve K) [IsIntegral R W]
    (hΔ : valuation K (IsDiscreteValuationRing.maximalIdeal R) W.Δ = 1) :
    IsMinimal R W := by
  let v := valuation K (IsDiscreteValuationRing.maximalIdeal R)
  refine ⟨⟨by simpa using (inferInstance : IsIntegral R W), ?_⟩⟩
  intro C hC _
  let : IsIntegral R (C • W) := hC
  have hle : v (C • W).Δ ≤ v W.Δ := by
    rw [hΔ, ← integralModel_Δ_eq R (C • W)]
    exact valuation_le_one (IsDiscreteValuationRing.maximalIdeal R) _
  change (valuation_Δ_aux R (C • W)).val ≤ (valuation_Δ_aux R ((1 : VariableChange K) • W)).val
  rw [one_smul]
  simpa only [valuation_Δ_aux_eq_of_isIntegral] using hle

end LocalTransport

section RingEquivTransport
open IsLocalRing IsDedekindDomain.HeightOneSpectrum

private lemma localPolynomial_ringEquiv
    {R₁ R₂ : Type*} [CommRing R₁] [IsDomain R₁] [IsDiscreteValuationRing R₁]
    [CommRing R₂] [IsDomain R₂] [IsDiscreteValuationRing R₂]
    {K₁ K₂ : Type*} [Field K₁] [Algebra R₁ K₁] [IsFractionRing R₁ K₁]
    [Field K₂] [Algebra R₂ K₂] [IsFractionRing R₂ K₂]
    (eR : R₁ ≃+* R₂) (eK : K₁ ≃+* K₂)
    (hcomm : ∀ r : R₁, eK (algebraMap R₁ K₁ r) = algebraMap R₂ K₂ (eR r))
    (W : WeierstrassCurve K₁) [W.IsElliptic] :
    (W.map eK.toRingHom).localPolynomial R₂ = W.localPolynomial R₁ := by
  have hcomm_symm : ∀ r : R₂, eK.symm (algebraMap R₂ K₂ r) = algebraMap R₁ K₁ (eR.symm r) := by
    intro r
    apply eK.injective
    rw [eK.apply_symm_apply, hcomm, eR.apply_symm_apply]
  have hint_iff : ∀ U : WeierstrassCurve K₁, IsIntegral R₂ (U.map eK.toRingHom) ↔ IsIntegral R₁ U := by
    intro U
    constructor
    · rintro ⟨U2, hU2⟩
      refine ⟨U2.map eR.symm.toRingHom, ?_⟩
      apply WeierstrassCurve.map_injective (f := eK.toRingHom) eK.injective
      dsimp only
      rw [hU2]
      ext <;> simp [baseChange, hcomm, eR.apply_symm_apply]
    · rintro ⟨U1, hU1⟩
      refine ⟨U1.map eR.toRingHom, ?_⟩
      rw [hU1]
      ext <;> simp [baseChange, hcomm]
  have hmax : (IsLocalRing.maximalIdeal R₁).map eR.toRingHom = IsLocalRing.maximalIdeal R₂ :=
    IsLocalRing.eq_maximalIdeal (Ideal.map_isMaximal_of_equiv eR)
  have hval : ∀ x : K₁,
      valuation K₂ (IsDiscreteValuationRing.maximalIdeal R₂) (eK x) =
        valuation K₁ (IsDiscreteValuationRing.maximalIdeal R₁) x := by
    intro x
    obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := R₁) x
    have hmap : eK (algebraMap R₁ K₁ a / algebraMap R₁ K₁ b) =
        algebraMap R₂ K₂ (eR a) / algebraMap R₂ K₂ (eR b) := by
      rw [map_div₀, hcomm, hcomm]
    rw [hmap, map_div₀, map_div₀]
    have hmem : ∀ r : R₁,
        valuation K₂ (IsDiscreteValuationRing.maximalIdeal R₂) (algebraMap R₂ K₂ (eR r)) =
          valuation K₁ (IsDiscreteValuationRing.maximalIdeal R₁) (algebraMap R₁ K₁ r) := by
      intro r
      by_cases hr : r = 0
      · simp [hr]
      obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible R₁
      obtain ⟨n, hn⟩ := IsDiscreteValuationRing.associated_pow_irreducible hr hϖ
      obtain ⟨u, hu⟩ := hn
      have hϖ2 : Irreducible (eR ϖ) := hϖ.map eR
      have hval1 : valuation K₁ (IsDiscreteValuationRing.maximalIdeal R₁) (algebraMap R₁ K₁ ϖ) =
          WithZero.coe (Multiplicative.ofAdd (-1 : ℤ)) := by
        rw [valuation_of_algebraMap]
        have hspan : (IsDiscreteValuationRing.maximalIdeal R₁).asIdeal = Ideal.span {ϖ} := by
          simpa [IsDiscreteValuationRing.maximalIdeal] using
            (IsDiscreteValuationRing.irreducible_iff_uniformizer ϖ).mp hϖ
        exact intValuation_singleton (IsDiscreteValuationRing.maximalIdeal R₁) hϖ.ne_zero hspan
      have hval2 : valuation K₂ (IsDiscreteValuationRing.maximalIdeal R₂)
          (algebraMap R₂ K₂ (eR ϖ)) =
          WithZero.coe (Multiplicative.ofAdd (-1 : ℤ)) := by
        rw [valuation_of_algebraMap]
        have hspan : (IsDiscreteValuationRing.maximalIdeal R₂).asIdeal = Ideal.span {eR ϖ} := by
          simpa [IsDiscreteValuationRing.maximalIdeal] using
            (IsDiscreteValuationRing.irreducible_iff_uniformizer (eR ϖ)).mp hϖ2
        exact intValuation_singleton (IsDiscreteValuationRing.maximalIdeal R₂) hϖ2.ne_zero hspan
      have hu1 : valuation K₁ (IsDiscreteValuationRing.maximalIdeal R₁) (algebraMap R₁ K₁ u) = 1 := by
        rw [valuation_of_algebraMap, intValuation_eq_one_iff]
        exact IsLocalRing.notMem_maximalIdeal.mpr u.isUnit
      have hu2 : valuation K₂ (IsDiscreteValuationRing.maximalIdeal R₂)
          (algebraMap R₂ K₂ (eR u)) = 1 := by
        rw [valuation_of_algebraMap, intValuation_eq_one_iff]
        exact IsLocalRing.notMem_maximalIdeal.mpr (u.isUnit.map eR.toRingHom)
      have h1 : valuation K₁ (IsDiscreteValuationRing.maximalIdeal R₁) (algebraMap R₁ K₁ r) *
          valuation K₁ (IsDiscreteValuationRing.maximalIdeal R₁) (algebraMap R₁ K₁ u) =
          (WithZero.coe (Multiplicative.ofAdd (-1 : ℤ))) ^ n := by
        rw [← map_mul, ← map_mul, hu, map_pow, map_pow, hval1]
      have h2 : valuation K₂ (IsDiscreteValuationRing.maximalIdeal R₂) (algebraMap R₂ K₂ (eR r)) *
          valuation K₂ (IsDiscreteValuationRing.maximalIdeal R₂) (algebraMap R₂ K₂ (eR u)) =
          (WithZero.coe (Multiplicative.ofAdd (-1 : ℤ))) ^ n := by
        rw [← map_mul, ← map_mul, ← map_mul, hu, map_pow, map_pow, map_pow, hval2]
      rw [hu1, mul_one] at h1
      rw [hu2, mul_one] at h2
      rw [h1, h2]
    rw [hmem a, hmem b]
  have hmin : IsMinimal R₂ ((W.minimal R₁).map eK.toRingHom) := by
    let U := W.minimal R₁
    have hU2 : IsIntegral R₂ (U.map eK.toRingHom) := (hint_iff U).mpr inferInstance
    refine ⟨⟨by simpa using hU2, ?_⟩⟩
    intro C hC _
    let C1 : VariableChange K₁ := C.map eK.symm.toRingHom
    have hC1_eq : (C1 • U).map eK.toRingHom = C • U.map eK.toRingHom := by
      rw [← map_variableChange]
      have hC1' : C1.map eK.toRingHom = C := by
        ext <;> simp [C1]
      rw [hC1']
    have hC1_int : IsIntegral R₁ (C1 • U) := (hint_iff (C1 • U)).mp (hC1_eq.symm ▸ hC)
    have hle1 : valuation K₁ (IsDiscreteValuationRing.maximalIdeal R₁) (C1 • U).Δ ≤
        valuation K₁ (IsDiscreteValuationRing.maximalIdeal R₁) U.Δ :=
      val_le_minimal R₁ U C1
    have hle2 : valuation K₂ (IsDiscreteValuationRing.maximalIdeal R₂) (C • U.map eK.toRingHom).Δ ≤
        valuation K₂ (IsDiscreteValuationRing.maximalIdeal R₂) (U.map eK.toRingHom).Δ := by
      rw [← hC1_eq, map_Δ, map_Δ]
      change valuation K₂ (IsDiscreteValuationRing.maximalIdeal R₂) (eK (C1 • U).Δ) ≤
        valuation K₂ (IsDiscreteValuationRing.maximalIdeal R₂) (eK U.Δ)
      rw [hval, hval]
      exact hle1
    let : IsIntegral R₂ (C • U.map eK.toRingHom) := hC
    change (valuation_Δ_aux R₂ (C • U.map eK.toRingHom)).val ≤
      (valuation_Δ_aux R₂ ((1 : VariableChange K₂) • U.map eK.toRingHom)).val
    rw [one_smul]
    simpa only [valuation_Δ_aux_eq_of_isIntegral] using hle2
  let U := W.minimal R₁
  let C0 : VariableChange K₁ := (W.exists_isMinimal R₁).choose
  have hW_eq : (C0.map eK.toRingHom) • (W.map eK.toRingHom) = U.map eK.toRingHom := by
    rw [map_variableChange]
    rfl
  let : (W.map eK.toRingHom).IsElliptic := by
    refine ⟨?_⟩
    rw [map_Δ]
    exact W.isUnit_Δ.map eK.toRingHom
  let : (U.map eK.toRingHom).IsElliptic := by
    rw [← hW_eq]; infer_instance
  rw [← localPolynomial_change R₂ (W.map eK.toRingHom) (C0.map eK.toRingHom), hW_eq,
    localPolynomial_eq_fiber_of_isMinimal R₂ (U.map eK.toRingHom),
    localPolynomial_eq_fiber R₁ W]
  let eRes : ResidueField R₁ ≃+* ResidueField R₂ :=
    Ideal.quotientEquiv (IsLocalRing.maximalIdeal R₁) (IsLocalRing.maximalIdeal R₂) eR hmax.symm
  have hred : (U.map eK.toRingHom).reduction R₂ = (U.reduction R₁).map eRes.toRingHom := by
    have hint_eq : (U.map eK.toRingHom).integralModel R₂ =
        (U.integralModel R₁).map eR.toRingHom := by
      apply WeierstrassCurve.map_injective (IsFractionRing.injective R₂ K₂)
      change ((U.map eK.toRingHom).integralModel R₂)⁄K₂ =
        ((U.integralModel R₁).map eR.toRingHom)⁄K₂
      rw [baseChange_integralModel_eq]
      ext
      · change eK U.a₁ = algebraMap R₂ K₂ (eR (U.integralModel R₁).a₁)
        rw [← hcomm, integralModel_a₁_eq]
      · change eK U.a₂ = algebraMap R₂ K₂ (eR (U.integralModel R₁).a₂)
        rw [← hcomm, integralModel_a₂_eq]
      · change eK U.a₃ = algebraMap R₂ K₂ (eR (U.integralModel R₁).a₃)
        rw [← hcomm, integralModel_a₃_eq]
      · change eK U.a₄ = algebraMap R₂ K₂ (eR (U.integralModel R₁).a₄)
        rw [← hcomm, integralModel_a₄_eq]
      · change eK U.a₆ = algebraMap R₂ K₂ (eR (U.integralModel R₁).a₆)
        rw [← hcomm, integralModel_a₆_eq]
    rw [reduction, reduction, hint_eq]
    ext <;> rfl
  rw [hred, fiberPoly_ringEquiv eRes]

end RingEquivTransport

end LocalModelTransport

section FiniteFieldQuadratic

private lemma finField_quad_roots {κ Λ : Type*} [Field κ] [Fintype κ] [Field Λ] [Fintype Λ]
    [Algebra κ Λ] (hcard : Fintype.card Λ = Fintype.card κ ^ 2)
    (σ : Λ ≃ₐ[κ] Λ) (hfix : ∀ x : Λ, σ x = x ↔ ∃ c : κ, algebraMap κ Λ c = x)
    (b c : κ) (hno : ∀ x : κ, x ^ 2 + b * x + c ≠ 0) :
    ∃ r : Λ, r ≠ σ r ∧ r + σ r = -algebraMap κ Λ b ∧ r * σ r = algebraMap κ Λ c ∧
      r ^ 2 + algebraMap κ Λ b * r + algebraMap κ Λ c = 0 := by
  classical
  let P : κ[X] := X ^ 2 + C b * X + C c
  have hPmon : P.Monic := by
    have : P = X ^ 2 + (C b * X + C c) := by simp [P, add_assoc]
    rw [this]
    refine monic_X_pow_add ?_
    compute_degree!
  have hPdeg : P.natDegree = 2 := by
    have : P = X ^ 2 + (C b * X + C c) := by simp [P, add_assoc]
    rw [this]
    compute_degree!
  have hP_noroot : ∀ x : κ, P.eval x ≠ 0 := by
    intro x; simpa [P, eval_add, eval_mul, eval_pow, eval_X, eval_C] using hno x
  have hPirred : Irreducible P := by
    rw [irreducible_iff]
    refine ⟨fun hu ↦ by have := natDegree_eq_zero_of_isUnit hu; omega, ?_⟩
    intro p q hpq
    have hp0 : p ≠ 0 := fun h ↦ hPmon.ne_zero (by rw [hpq, h, zero_mul])
    have hq0 : q ≠ 0 := fun h ↦ hPmon.ne_zero (by rw [hpq, h, mul_zero])
    have hdeg : p.natDegree + q.natDegree = 2 := by
      rw [← natDegree_mul hp0 hq0, ← hpq, hPdeg]
    by_cases hp1 : p.natDegree = 0
    · left
      have hpe : p = C (p.coeff 0) := eq_C_of_natDegree_eq_zero hp1
      rw [hpe]
      refine isUnit_C.mpr (isUnit_iff_ne_zero.mpr fun h0 ↦ hp0 ?_)
      rw [hpe, h0, map_zero]
    · by_cases hq1 : q.natDegree = 0
      · right
        have hqe : q = C (q.coeff 0) := eq_C_of_natDegree_eq_zero hq1
        rw [hqe]
        refine isUnit_C.mpr (isUnit_iff_ne_zero.mpr fun h0 ↦ hq0 ?_)
        rw [hqe, h0, map_zero]
      · exfalso
        have hp1' : p.natDegree = 1 := by omega
        obtain ⟨x, hx⟩ := exists_root_of_degree_eq_one (by rw [degree_eq_natDegree hp0, hp1']; rfl)
        have : P.eval x = 0 := by rw [hpq, eval_mul, hx, zero_mul]
        exact hP_noroot x this
  let : Fact (Irreducible P) := ⟨hPirred⟩
  let L := AdjoinRoot P
  let pb := AdjoinRoot.powerBasis hPmon.ne_zero
  have hfinL : Module.finrank κ L = 2 := by
    rw [pb.finrank, AdjoinRoot.powerBasis_dim, hPdeg]
  let : Module.Finite κ L := pb.finite
  let : Finite L := Module.finite_of_finite κ
  let : Fintype L := Fintype.ofFinite L
  have hcardL : Fintype.card L = Fintype.card κ ^ 2 := by
    rw [Module.card_eq_pow_finrank (K := κ) (V := L), hfinL]
  let q2 := Fintype.card κ ^ 2
  have hrootL : aeval (AdjoinRoot.root P) (X ^ q2 - X : κ[X]) = 0 := by
    simp only [map_sub, map_pow, aeval_X, sub_eq_zero]
    change AdjoinRoot.root P ^ (Fintype.card κ ^ 2) = AdjoinRoot.root P
    rw [← hcardL]
    exact FiniteField.pow_card (AdjoinRoot.root P)
  have hdvd : P ∣ (X ^ q2 - X : κ[X]) := by
    have hmin : minpoly κ (AdjoinRoot.root P) = P := by
      have := AdjoinRoot.minpoly_root hPmon.ne_zero
      simpa [hPmon.leadingCoeff] using this
    rw [← hmin]
    exact minpoly.dvd κ (AdjoinRoot.root P) hrootL
  have hsplit_big : ((X ^ q2 - X : κ[X]).map (algebraMap κ Λ)).Splits := by
    rw [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X]
    have hq2_eq : q2 = Fintype.card Λ := hcard.symm
    rw [hq2_eq]
    rw [splits_iff_card_roots]
    rw [FiniteField.roots_X_pow_card_sub_X Λ,
      FiniteField.X_pow_card_sub_X_natDegree_eq Λ Fintype.one_lt_card]
    simp
  have hsplitP : (P.map (algebraMap κ Λ)).Splits :=
    Splits.of_dvd hsplit_big (by
      rw [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, show q2 = Fintype.card Λ from hcard.symm]
      exact FiniteField.X_pow_card_sub_X_ne_zero Λ Fintype.one_lt_card)
      (Polynomial.map_dvd (algebraMap κ Λ) hdvd)
  have hdeg_map : (P.map (algebraMap κ Λ)).natDegree = 2 := by
    rw [hPmon.natDegree_map, hPdeg]
  obtain ⟨r, hr⟩ := hsplitP.exists_eval_eq_zero (by rw [degree_eq_natDegree (by intro h; simp [h] at hdeg_map), hdeg_map]; decide)
  have hr_eq : r ^ 2 + algebraMap κ Λ b * r + algebraMap κ Λ c = 0 := by
    simpa [P, eval_map, eval₂_add, eval₂_mul, eval₂_pow, eval₂_X, eval₂_C] using hr
  have hr_ne : r ≠ σ r := by
    intro heq
    obtain ⟨c0, hc0⟩ := (hfix r).mp heq.symm
    have h0 : algebraMap κ Λ (c0 ^ 2 + b * c0 + c) = 0 := by
      simp only [map_add, map_mul, map_pow, hc0]
      exact hr_eq
    exact hno c0 ((map_eq_zero_iff (algebraMap κ Λ) (algebraMap κ Λ).injective).mp h0)
  have hσr_eq : σ r ^ 2 + algebraMap κ Λ b * σ r + algebraMap κ Λ c = 0 := by
    have := congrArg σ hr_eq
    simpa [map_add, map_mul, map_pow, AlgEquiv.commutes] using this
  have hdiff : (r - σ r) * (r + σ r + algebraMap κ Λ b) = 0 := by
    linear_combination hr_eq - hσr_eq
  have hsum : r + σ r = -algebraMap κ Λ b := by
    have hne : r - σ r ≠ 0 := sub_ne_zero.mpr hr_ne
    have h0 := (mul_eq_zero.mp hdiff).resolve_left hne
    linear_combination h0
  have hprod : r * σ r = algebraMap κ Λ c := by
    linear_combination -hr_eq + r * hsum
  exact ⟨r, hr_ne, hsum, hprod, hr_eq⟩

private lemma nonsingular_of_equation_elliptic {F : Type*} [Field F]
    (W : WeierstrassCurve F) [W.IsElliptic] {x y : F} (heq : W.toAffine.Equation x y) :
    W.toAffine.Nonsingular x y := by
  let C : VariableChange F := VariableChange.mk 1 x 0 y
  have hiff : (C • W).toAffine.Nonsingular 0 0 ↔ W.toAffine.Nonsingular x y := by
    simpa [C] using nonsingular_coord W C (0, 0)
  rw [← hiff, Affine.nonsingular_zero]
  have h6 : (C • W).a₆ = 0 := by
    have h := (W.toAffine.equation_iff x y).mp heq
    simp only [C, variableChange_a₆, Units.val_one, inv_one, one_pow, one_mul]
    linear_combination -h
  refine ⟨h6, ?_⟩
  by_contra h
  have h3 : (C • W).a₃ = 0 := by
    by_contra hne; exact h (Or.inl hne)
  have h4 : (C • W).a₄ = 0 := by
    by_contra hne; exact h (Or.inr hne)
  have hΔ0 : (C • W).Δ = 0 := by
    simp [Δ, b₂, b₄, b₆, b₈, h3, h4, h6]
  have hΔne : (C • W).Δ ≠ 0 := by
    rw [variableChange_Δ]
    exact mul_ne_zero (pow_ne_zero _ (Units.ne_zero _)) W.isUnit_Δ.ne_zero
  exact hΔne hΔ0

private lemma point_card_le_two_mul_add_one {κ : Type*} [Field κ] [Fintype κ]
    (W : WeierstrassCurve κ) :
    Nat.card W.toAffine.Point ≤ 2 * Fintype.card κ + 1 := by
  classical
  let fiber (x : κ) : Finset κ := Finset.univ.filter fun y ↦ W.toAffine.Nonsingular x y
  have hfib_le (x : κ) : (fiber x).card ≤ 2 := by
    let Q : κ[X] := X ^ 2 + C (W.a₁ * x + W.a₃) * X -
      C (x ^ 3 + W.a₂ * x ^ 2 + W.a₄ * x + W.a₆)
    have hQ0 : Q ≠ 0 := by
      intro h0
      have hlc : Q.coeff 2 = 1 := by
        dsimp only [Q]
        rw [coeff_sub, coeff_add, coeff_X_pow, coeff_C_mul_X, coeff_C]
        simp
      rw [h0, coeff_zero] at hlc
      exact zero_ne_one hlc
    have hQdeg : Q.natDegree ≤ 2 := by dsimp only [Q]; compute_degree
    have hsub : fiber x ⊆ Q.roots.toFinset := by
      intro y hy
      rw [Multiset.mem_toFinset, mem_roots hQ0, IsRoot]
      have hns : W.toAffine.Nonsingular x y := (Finset.mem_filter.mp hy).2
      have heq := (W.toAffine.equation_iff x y).mp hns.1
      simp only [Q, eval_sub, eval_add, eval_mul, eval_pow, eval_X, eval_C]
      change y ^ 2 + (W.toAffine.a₁ * x + W.toAffine.a₃) * y -
        (x ^ 3 + W.toAffine.a₂ * x ^ 2 + W.toAffine.a₄ * x + W.toAffine.a₆) = 0
      linear_combination heq
    calc (fiber x).card ≤ Q.roots.toFinset.card := Finset.card_le_card hsub
      _ ≤ Q.roots.card := Multiset.toFinset_card_le _
      _ ≤ Q.natDegree := Polynomial.card_roots' Q
      _ ≤ 2 := hQdeg
  have hcard_eq : Nat.card W.toAffine.Point =
      (Finset.univ.filter fun p : κ × κ ↦ W.toAffine.Nonsingular p.1 p.2).card + 1 := by
    have e1 : W.toAffine.Point ≃ Option {xy : κ × κ // W.toAffine.Nonsingular xy.1 xy.2} :=
      W.toAffine.nonsingularPointEquiv
    rw [Nat.card_congr e1, Nat.card_eq_fintype_card,
      Fintype.card_option, Fintype.card_subtype]
  rw [hcard_eq]
  have hsum : (Finset.univ.filter fun p : κ × κ ↦ W.toAffine.Nonsingular p.1 p.2).card =
      ∑ x : κ, (fiber x).card := by
    rw [← Finset.card_sigma]
    refine Finset.card_bij (fun p _ ↦ ⟨p.1, p.2⟩) ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_sigma, Finset.mem_univ, true_and, fiber, Finset.mem_filter]
      exact (Finset.mem_filter.mp hp).2
    · intro p₁ _ p₂ _ h
      exact Prod.ext (congrArg Sigma.fst h) (by cases p₁; cases p₂; cases h; rfl)
    · intro ⟨x, y⟩ h
      refine ⟨(x, y), ?_, rfl⟩
      simp only [Finset.mem_sigma, Finset.mem_univ, true_and, fiber, Finset.mem_filter] at h
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
  rw [hsum]
  calc (∑ x : κ, (fiber x).card) + 1
      ≤ (∑ _x : κ, 2) + 1 := Nat.add_le_add_right (Finset.sum_le_sum fun x _ ↦ hfib_le x) 1
    _ = 2 * Fintype.card κ + 1 := by simp [mul_comm]

private lemma lineQuad_identity {F : Type*} [Field F] (W : WeierstrassCurve F)
    (x₀ y₁ m x : F) :
    let y := y₁ + m * (x - x₀)
    (y ^ 2 + W.a₁ * x * y + W.a₃ * y - (x ^ 3 + W.a₂ * x ^ 2 + W.a₄ * x + W.a₆)) =
      -(x - x₀) * (x ^ 2 + (x₀ + W.a₂ - m ^ 2 - W.a₁ * m) * x +
        (x₀ ^ 2 + W.a₂ * x₀ + W.a₄ - W.a₁ * y₁ - m * (2 * y₁ + W.a₃) + m ^ 2 * x₀)) +
      (y₁ ^ 2 + W.a₁ * x₀ * y₁ + W.a₃ * y₁ - (x₀ ^ 3 + W.a₂ * x₀ ^ 2 + W.a₄ * x₀ + W.a₆)) := by
  dsimp only
  ring

private lemma add_some_of_line {F : Type*} [Field F] [DecidableEq F]
    (W : WeierstrassCurve F) (x₀ y₁ m x₁ x₂ : F)
    (hQ : W.toAffine.Nonsingular x₀ y₁)
    (h1 : W.toAffine.Nonsingular x₁ (y₁ + m * (x₁ - x₀)))
    (h2 : W.toAffine.Nonsingular x₂ (y₁ + m * (x₂ - x₀)))
    (hne : x₁ ≠ x₂)
    (hsum : x₁ + x₂ = m ^ 2 + W.a₁ * m - W.a₂ - x₀) :
    Affine.Point.some x₁ (y₁ + m * (x₁ - x₀)) h1 +
      Affine.Point.some x₂ (y₁ + m * (x₂ - x₀)) h2 =
      -Affine.Point.some x₀ y₁ hQ := by
  rw [Affine.Point.add_of_X_ne' hne]
  congr 1
  have hsl : W.toAffine.slope x₁ x₂ (y₁ + m * (x₁ - x₀)) (y₁ + m * (x₂ - x₀)) = m := by
    rw [Affine.slope_of_X_ne hne]
    have hsub : x₁ - x₂ ≠ 0 := sub_ne_zero.mpr hne
    field_simp
    ring
  have hx : W.toAffine.addX x₁ x₂
      (W.toAffine.slope x₁ x₂ (y₁ + m * (x₁ - x₀)) (y₁ + m * (x₂ - x₀))) = x₀ := by
    rw [hsl, Affine.addX]
    change m ^ 2 + W.a₁ * m - W.a₂ - x₁ - x₂ = x₀
    linear_combination -hsum
  have hy : W.toAffine.negAddY x₁ x₂ (y₁ + m * (x₁ - x₀))
      (W.toAffine.slope x₁ x₂ (y₁ + m * (x₁ - x₀)) (y₁ + m * (x₂ - x₀))) = y₁ := by
    rw [Affine.negAddY, hx, hsl]
    ring
  simp only [Affine.Point.some.injEq]
  exact ⟨hx, hy⟩

private lemma exists_irred_lineQuad {κ : Type*} [Field κ] [Fintype κ] [DecidableEq κ]
    (W : WeierstrassCurve κ) [W.IsElliptic] (x₀ y₁ : κ) (hQ : W.toAffine.Nonsingular x₀ y₁)
    (h2 : ∀ P₀ : W.toAffine.Point, P₀ + P₀ ≠ -Affine.Point.some x₀ y₁ hQ) :
    ∃ m : κ, ∀ x : κ,
      x ^ 2 + (x₀ + W.a₂ - m ^ 2 - W.a₁ * m) * x +
        (x₀ ^ 2 + W.a₂ * x₀ + W.a₄ - W.a₁ * y₁ - m * (2 * y₁ + W.a₃) + m ^ 2 * x₀) ≠ 0 := by
  classical
  let Q : W.toAffine.Point := -Affine.Point.some x₀ y₁ hQ
  have hQ0 : Q ≠ 0 := neg_ne_zero.mpr (Affine.Point.some_ne_zero hQ)
  let B (m : κ) : κ := x₀ + W.a₂ - m ^ 2 - W.a₁ * m
  let C (m : κ) : κ := x₀ ^ 2 + W.a₂ * x₀ + W.a₄ - W.a₁ * y₁ -
    m * (2 * y₁ + W.a₃) + m ^ 2 * x₀
  by_contra hall
  have hroot : ∀ m : κ, ∃ x : κ, x ^ 2 + B m * x + C m = 0 := fun m ↦ by
    by_contra hnone
    exact hall ⟨m, fun x hx ↦ hnone ⟨x, hx⟩⟩
  choose xm hxm using hroot
  let xm' (m : κ) : κ := -B m - xm m
  have hxm'_eq (m : κ) : xm' m ^ 2 + B m * xm' m + C m = 0 := by
    dsimp only [xm']; linear_combination hxm m
  have hEqQ : y₁ ^ 2 + W.a₁ * x₀ * y₁ + W.a₃ * y₁ -
      (x₀ ^ 3 + W.a₂ * x₀ ^ 2 + W.a₄ * x₀ + W.a₆) = 0 := by
    have := (W.toAffine.equation_iff x₀ y₁).mp hQ.1
    change y₁ ^ 2 + W.toAffine.a₁ * x₀ * y₁ + W.toAffine.a₃ * y₁ -
      (x₀ ^ 3 + W.toAffine.a₂ * x₀ ^ 2 + W.toAffine.a₄ * x₀ + W.toAffine.a₆) = 0
    linear_combination this
  let ym (m : κ) : κ := y₁ + m * (xm m - x₀)
  let ym' (m : κ) : κ := y₁ + m * (xm' m - x₀)
  have hns_of_root (m x : κ) (hx : x ^ 2 + B m * x + C m = 0) :
      W.toAffine.Nonsingular x (y₁ + m * (x - x₀)) := by
    apply nonsingular_of_equation_elliptic W
    rw [Affine.equation_iff]
    have hid := lineQuad_identity W x₀ y₁ m x
    dsimp only at hid
    have : (y₁ + m * (x - x₀)) ^ 2 + W.a₁ * x * (y₁ + m * (x - x₀)) + W.a₃ * (y₁ + m * (x - x₀)) -
        (x ^ 3 + W.a₂ * x ^ 2 + W.a₄ * x + W.a₆) = 0 := by
      rw [hid, hEqQ, add_zero]
      change -(x - x₀) * (x ^ 2 + B m * x + C m) = 0
      rw [hx, mul_zero]
    change (y₁ + m * (x - x₀)) ^ 2 + W.a₁ * x * (y₁ + m * (x - x₀)) + W.a₃ * (y₁ + m * (x - x₀)) =
      x ^ 3 + W.a₂ * x ^ 2 + W.a₄ * x + W.a₆
    linear_combination this
  have hns1 (m : κ) : W.toAffine.Nonsingular (xm m) (ym m) := hns_of_root m (xm m) (hxm m)
  have hns2 (m : κ) : W.toAffine.Nonsingular (xm' m) (ym' m) := hns_of_root m (xm' m) (hxm'_eq m)
  have hxm_ne (m : κ) : xm m ≠ xm' m := by
    intro heq
    have h2x : 2 * xm m + B m = 0 := by dsimp only [xm'] at heq; linear_combination heq
    have hpm_eq : xm m ^ 2 + B m * xm m + C m = 0 := hxm m
    have hslope_eq : m * (2 * ym m + W.a₁ * xm m + W.a₃) =
        3 * xm m ^ 2 + 2 * W.a₂ * xm m + W.a₄ - W.a₁ * ym m := by
      dsimp only [ym, B, C] at h2x hpm_eq ⊢
      linear_combination -hpm_eq + (x₀ - xm m) * h2x
    by_cases hy0 : ym m = W.toAffine.negY (xm m) (ym m)
    · have hy0' : 2 * ym m + W.a₁ * xm m + W.a₃ = 0 := by
        rw [Affine.negY] at hy0
        change ym m = -ym m - W.a₁ * xm m - W.a₃ at hy0
        linear_combination hy0
      rw [hy0', mul_zero] at hslope_eq
      rcases (W.toAffine.nonsingular_iff (xm m) (ym m)).mp (hns1 m) with ⟨_, hdx | hdy⟩
      · apply hdx
        change W.a₁ * ym m = 3 * xm m ^ 2 + 2 * W.a₂ * xm m + W.a₄
        linear_combination hslope_eq
      · apply hdy
        change ym m = -ym m - W.a₁ * xm m - W.a₃
        linear_combination hy0'
    · have hdouble : Affine.Point.some (xm m) (ym m) (hns1 m) +
          Affine.Point.some (xm m) (ym m) (hns1 m) = Q := by
        rw [Affine.Point.add_self_of_Y_ne' hy0]
        change -Affine.Point.some _ _ _ = -Affine.Point.some x₀ y₁ hQ
        congr 1
        have hsl : W.toAffine.slope (xm m) (xm m) (ym m) (ym m) = m := by
          rw [Affine.slope_of_Y_ne rfl hy0]
          have hden : ym m - W.toAffine.negY (xm m) (ym m) ≠ 0 := sub_ne_zero.mpr hy0
          have hden' : 2 * ym m + W.a₁ * xm m + W.a₃ ≠ 0 := by
            rw [Affine.negY] at hden
            intro hz; apply hden
            change ym m - (-ym m - W.a₁ * xm m - W.a₃) = 0
            linear_combination hz
          rw [Affine.negY]
          change (3 * xm m ^ 2 + 2 * W.a₂ * xm m + W.a₄ - W.a₁ * ym m) /
            (ym m - (-ym m - W.a₁ * xm m - W.a₃)) = m
          rw [div_eq_iff (by intro hz; apply hden'; linear_combination hz)]
          linear_combination -hslope_eq
        have hx0 : W.toAffine.addX (xm m) (xm m)
            (W.toAffine.slope (xm m) (xm m) (ym m) (ym m)) = x₀ := by
          rw [hsl, Affine.addX]
          dsimp only [B] at h2x
          change m ^ 2 + W.a₁ * m - W.a₂ - xm m - xm m = x₀
          linear_combination -h2x
        have hy0'' : W.toAffine.negAddY (xm m) (xm m) (ym m)
            (W.toAffine.slope (xm m) (xm m) (ym m) (ym m)) = y₁ := by
          rw [Affine.negAddY, hx0, hsl]
          dsimp only [ym]; ring
        simp only [Affine.Point.some.injEq]
        exact ⟨hx0, hy0''⟩
      exact h2 (Affine.Point.some (xm m) (ym m) (hns1 m)) hdouble
  let P1 (m : κ) : W.toAffine.Point := Affine.Point.some (xm m) (ym m) (hns1 m)
  let P2 (m : κ) : W.toAffine.Point := Affine.Point.some (xm' m) (ym' m) (hns2 m)
  have hadd (m : κ) : P1 m + P2 m = Q :=
    add_some_of_line W x₀ y₁ m (xm m) (xm' m) hQ (hns1 m) (hns2 m) (hxm_ne m)
      (by dsimp only [xm', B]; ring)
  have hP_ne_Q (m : κ) : P1 m ≠ Q ∧ P2 m ≠ Q := by
    constructor
    · intro heq; have h0 := hadd m; rw [heq] at h0
      have : P2 m = 0 := by
        have h1 := congrArg (fun z ↦ -Q + z) h0
        simp at h1
      exact Affine.Point.some_ne_zero (hns2 m) this
    · intro heq; have h0 := hadd m; rw [heq] at h0
      have : P1 m = 0 := by
        have h1 := congrArg (fun z ↦ z + -Q) h0
        simp at h1
      exact Affine.Point.some_ne_zero (hns1 m) this
  have hslope_uniq : ∀ (m₁ m₂ x : κ),
      x ^ 2 + B m₁ * x + C m₁ = 0 →
      x ^ 2 + B m₂ * x + C m₂ = 0 →
      y₁ + m₁ * (x - x₀) = y₁ + m₂ * (x - x₀) → m₁ = m₂ := by
    intro m₁ m₂ x h1 h2 hy
    by_cases hx : x = x₀
    · rw [hx] at h1 h2
      have e1 : m₁ * (2 * y₁ + W.a₁ * x₀ + W.a₃) =
          3 * x₀ ^ 2 + 2 * W.a₂ * x₀ + W.a₄ - W.a₁ * y₁ := by
        dsimp only [B, C] at h1; linear_combination -h1
      have e2 : m₂ * (2 * y₁ + W.a₁ * x₀ + W.a₃) =
          3 * x₀ ^ 2 + 2 * W.a₂ * x₀ + W.a₄ - W.a₁ * y₁ := by
        dsimp only [B, C] at h2; linear_combination -h2
      have hden : 2 * y₁ + W.a₁ * x₀ + W.a₃ ≠ 0 := by
        intro hz
        rw [hz, mul_zero] at e1
        rcases (W.toAffine.nonsingular_iff x₀ y₁).mp hQ with ⟨_, hdx | hdy⟩
        · apply hdx
          change W.a₁ * y₁ = 3 * x₀ ^ 2 + 2 * W.a₂ * x₀ + W.a₄
          linear_combination e1
        · apply hdy
          change y₁ = -y₁ - W.a₁ * x₀ - W.a₃
          linear_combination hz
      exact mul_right_cancel₀ hden (e1.trans e2.symm)
    · have hsub : (m₁ - m₂) * (x - x₀) = 0 := by linear_combination hy
      exact sub_eq_zero.mp ((mul_eq_zero.mp hsub).resolve_right (sub_ne_zero.mpr hx))
  let f : κ × Bool → W.toAffine.Point := fun mb ↦ if mb.2 then P1 mb.1 else P2 mb.1
  have hf_inj : Function.Injective f := by
    rintro ⟨m₁, b₁⟩ ⟨m₂, b₂⟩ h
    cases b₁ <;> cases b₂
    · simp only [f, Bool.false_eq_true, ↓reduceIte, P2, Affine.Point.some.injEq] at h
      have hm : m₁ = m₂ := hslope_uniq m₁ m₂ (xm' m₁) (hxm'_eq m₁) (h.1 ▸ hxm'_eq m₂)
        (by simpa [ym', h.1] using h.2)
      simp [hm]
    · simp only [f, Bool.false_eq_true, ↓reduceIte, P1, P2, Affine.Point.some.injEq] at h
      have hm : m₁ = m₂ := hslope_uniq m₁ m₂ (xm' m₁) (hxm'_eq m₁) (h.1 ▸ hxm m₂)
        (by simpa [ym, ym', h.1] using h.2)
      subst hm
      exact absurd h.1.symm (hxm_ne m₁)
    · simp only [f, Bool.false_eq_true, ↓reduceIte, P1, P2, Affine.Point.some.injEq] at h
      have hm : m₁ = m₂ := hslope_uniq m₁ m₂ (xm m₁) (hxm m₁) (h.1 ▸ hxm'_eq m₂)
        (by simpa [ym, ym', h.1] using h.2)
      subst hm
      exact absurd h.1 (hxm_ne m₁)
    · simp only [f, ↓reduceIte, P1, Affine.Point.some.injEq] at h
      have hm : m₁ = m₂ := hslope_uniq m₁ m₂ (xm m₁) (hxm m₁) (h.1 ▸ hxm m₂)
        (by simpa [ym, h.1] using h.2)
      simp [hm]
  let eOpt : W.toAffine.Point ≃ Option {xy : κ × κ // W.toAffine.Nonsingular xy.1 xy.2} :=
    W.toAffine.nonsingularPointEquiv
  let : Fintype W.toAffine.Point := Fintype.ofEquiv _ eOpt.symm
  have hcard_range : (Finset.univ.image f).card = 2 * Fintype.card κ := by
    rw [Finset.card_image_of_injective _ hf_inj, Finset.card_univ, Fintype.card_prod,
      Fintype.card_bool, mul_comm]
  have hsub : Finset.univ.image f ⊆ (Finset.univ.erase 0).erase Q := by
    intro P hP
    obtain ⟨⟨m, b⟩, _, rfl⟩ := Finset.mem_image.mp hP
    refine Finset.mem_erase.mpr ⟨?_, Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩⟩
    · cases b
      · exact (hP_ne_Q m).2
      · exact (hP_ne_Q m).1
    · cases b
      · exact Affine.Point.some_ne_zero (hns2 m)
      · exact Affine.Point.some_ne_zero (hns1 m)
  have hge2 : 2 ≤ Fintype.card W.toAffine.Point := by
    have h01 : ({0, Q} : Finset W.toAffine.Point).card ≤ Fintype.card W.toAffine.Point :=
      Finset.card_le_univ _
    rw [Finset.card_pair hQ0.symm] at h01
    exact h01
  have hle1 : 2 * Fintype.card κ ≤ Fintype.card W.toAffine.Point - 2 := by
    calc 2 * Fintype.card κ = (Finset.univ.image f).card := hcard_range.symm
      _ ≤ ((Finset.univ.erase 0).erase Q).card := Finset.card_le_card hsub
      _ = Fintype.card W.toAffine.Point - 2 := by
        rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hQ0, Finset.mem_univ _⟩),
          Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
        omega
  have hle2 : Fintype.card W.toAffine.Point ≤ 2 * Fintype.card κ + 1 := by
    simpa only [Nat.card_eq_fintype_card] using point_card_le_two_mul_add_one W
  omega

private theorem norm_surjective_of_quadratic {κ Λ : Type*} [Field κ] [Fintype κ] [DecidableEq κ]
    [Field Λ] [Fintype Λ] [DecidableEq Λ] [Algebra κ Λ] (hcard : Fintype.card Λ = Fintype.card κ ^ 2)
    (σ : Λ ≃ₐ[κ] Λ) (hfix : ∀ x : Λ, σ x = x ↔ ∃ c : κ, algebraMap κ Λ c = x)
    (W : WeierstrassCurve κ) [W.IsElliptic] (Q : (W.toAffine.baseChange κ).Point) :
    ∃ P : (W.toAffine.baseChange Λ).Point,
      P + Affine.Point.map (W' := W.toAffine) σ.toAlgHom P =
        Affine.Point.map (W' := W.toAffine) (Algebra.ofId κ Λ) Q := by
  have hWκ : W.toAffine.baseChange κ = W.toAffine := by
    ext <;> simp [baseChange]
  by_cases h2 : ∃ P₀ : (W.toAffine.baseChange κ).Point, P₀ + P₀ = Q
  · obtain ⟨P₀, hP₀⟩ := h2
    refine ⟨Affine.Point.map (W' := W.toAffine) (Algebra.ofId κ Λ) P₀, ?_⟩
    have hσP : Affine.Point.map (W' := W.toAffine) σ.toAlgHom
        (Affine.Point.map (W' := W.toAffine) (Algebra.ofId κ Λ) P₀) =
        Affine.Point.map (W' := W.toAffine) (Algebra.ofId κ Λ) P₀ := by
      cases P₀ with
      | zero => rfl
      | some x y h =>
        rw [Affine.Point.map_some, Affine.Point.map_some]
        simp only [Affine.Point.some.injEq]
        exact ⟨σ.commutes x, σ.commutes y⟩
    rw [hσP, ← map_add, hP₀]
  have hQ0 : Q ≠ 0 := fun h0 ↦ h2 ⟨0, by simp [h0]⟩
  have hnegQ0 : -Q ≠ 0 := neg_ne_zero.mpr hQ0
  cases hQcase : -Q with
  | zero => exact absurd hQcase hnegQ0
  | some x₀ y₁ hQ =>
    have hQeq : Q = -Affine.Point.some x₀ y₁ hQ := by rw [← hQcase, neg_neg]
    have h2' : ∀ P₀ : (W.toAffine.baseChange κ).Point, P₀ + P₀ ≠ -Affine.Point.some x₀ y₁ hQ := by
      intro P₀ h; exact h2 ⟨P₀, h.trans hQeq.symm⟩
    have hQ' : W.toAffine.Nonsingular x₀ y₁ := hWκ ▸ hQ
    let Wκ : WeierstrassCurve κ := W⁄κ
    have hWκ_ell : Wκ.IsElliptic := by unfold Wκ baseChange; infer_instance
    obtain ⟨m, hm⟩ := exists_irred_lineQuad Wκ x₀ y₁ hQ h2'
    let B : κ := x₀ + Wκ.a₂ - m ^ 2 - Wκ.a₁ * m
    let C : κ := x₀ ^ 2 + Wκ.a₂ * x₀ + Wκ.a₄ - Wκ.a₁ * y₁ - m * (2 * y₁ + Wκ.a₃) + m ^ 2 * x₀
    obtain ⟨r, hr_ne, hsum, _, hr_eq⟩ := finField_quad_roots hcard σ hfix B C hm
    let i := algebraMap κ Λ
    let y : Λ := i y₁ + i m * (r - i x₀)
    have hEqQΛ : i y₁ ^ 2 + (W⁄Λ).a₁ * i x₀ * i y₁ + (W⁄Λ).a₃ * i y₁ -
        (i x₀ ^ 3 + (W⁄Λ).a₂ * i x₀ ^ 2 + (W⁄Λ).a₄ * i x₀ + (W⁄Λ).a₆) = 0 := by
      have h1 := (W.toAffine.equation_iff x₀ y₁).mp hQ'.1
      have h2 := congrArg i h1
      simp only [map_add, map_mul, map_pow] at h2
      change i y₁ ^ 2 + i W.a₁ * i x₀ * i y₁ + i W.a₃ * i y₁ -
        (i x₀ ^ 3 + i W.a₂ * i x₀ ^ 2 + i W.a₄ * i x₀ + i W.a₆) = 0
      linear_combination h2
    have hnsP : (W.toAffine.baseChange Λ).Nonsingular r y := by
      let : (W⁄Λ).IsElliptic := by unfold baseChange; infer_instance
      apply nonsingular_of_equation_elliptic (W⁄Λ)
      rw [Affine.equation_iff]
      have hid := lineQuad_identity (W⁄Λ) (i x₀) (i y₁) (i m) r
      dsimp only at hid
      have h0 : y ^ 2 + (W⁄Λ).a₁ * r * y + (W⁄Λ).a₃ * y -
          (r ^ 3 + (W⁄Λ).a₂ * r ^ 2 + (W⁄Λ).a₄ * r + (W⁄Λ).a₆) = 0 := by
        dsimp only [y]
        rw [hid, hEqQΛ, add_zero]
        have hBC : r ^ 2 + (i x₀ + (W⁄Λ).a₂ - i m ^ 2 - (W⁄Λ).a₁ * i m) * r +
            (i x₀ ^ 2 + (W⁄Λ).a₂ * i x₀ + (W⁄Λ).a₄ - (W⁄Λ).a₁ * i y₁ -
              i m * (2 * i y₁ + (W⁄Λ).a₃) + i m ^ 2 * i x₀) = 0 := by
          convert hr_eq using 1
          simp only [B, C, Wκ, i, baseChange, map_a₁, map_a₂, map_a₃, map_a₄,
            map_add, map_sub, map_mul, map_pow, map_ofNat]
          rfl
        rw [hBC, mul_zero]
      change y ^ 2 + (W⁄Λ).a₁ * r * y + (W⁄Λ).a₃ * y =
        r ^ 3 + (W⁄Λ).a₂ * r ^ 2 + (W⁄Λ).a₄ * r + (W⁄Λ).a₆
      linear_combination h0
    let P : (W.toAffine.baseChange Λ).Point := Affine.Point.some r y hnsP
    have hσy : σ y = i y₁ + i m * (σ r - i x₀) := by
      simp [y, i, map_add, map_sub, map_mul, AlgEquiv.commutes]
    have hnsσP : (W.toAffine.baseChange Λ).Nonsingular (σ r) (i y₁ + i m * (σ r - i x₀)) := by
      let : (W⁄Λ).IsElliptic := by unfold baseChange; infer_instance
      rw [← hσy]
      apply nonsingular_of_equation_elliptic (W⁄Λ)
      rw [Affine.equation_iff]
      have h1 := ((W.toAffine.baseChange Λ).equation_iff r y).mp hnsP.1
      have h2 := congrArg σ h1
      simpa [baseChange, map_a₁, map_a₂, map_a₃, map_a₄, map_a₆, AlgEquiv.commutes] using h2
    have hQΛ : (W.toAffine.baseChange Λ).Nonsingular (i x₀) (i y₁) := by
      let : (W⁄Λ).IsElliptic := by unfold baseChange; infer_instance
      apply nonsingular_of_equation_elliptic (W⁄Λ)
      rw [Affine.equation_iff]
      change i y₁ ^ 2 + (W⁄Λ).a₁ * i x₀ * i y₁ + (W⁄Λ).a₃ * i y₁ =
        i x₀ ^ 3 + (W⁄Λ).a₂ * i x₀ ^ 2 + (W⁄Λ).a₄ * i x₀ + (W⁄Λ).a₆
      linear_combination hEqQΛ
    refine ⟨P, ?_⟩
    have hmapσ : Affine.Point.map (W' := W.toAffine) σ.toAlgHom P =
        Affine.Point.some (σ r) (i y₁ + i m * (σ r - i x₀)) hnsσP := by
      dsimp only [P]
      rw [Affine.Point.map_some]
      simp only [Affine.Point.some.injEq]
      exact ⟨rfl, hσy⟩
    have hmapQ : Affine.Point.map (W' := W.toAffine) (Algebra.ofId κ Λ) Q =
        -Affine.Point.some (i x₀) (i y₁) hQΛ := by
      rw [hQeq, map_neg, Affine.Point.map_some]
      rfl
    rw [hmapσ, hmapQ]
    exact add_some_of_line (W⁄Λ) (i x₀) (i y₁) (i m) r (σ r) hQΛ hnsP hnsσP hr_ne (by
      rw [hsum]
      simp only [B, Wκ, i, baseChange, map_a₁, map_a₂, map_add, map_sub, map_mul, map_pow]
      change -(i x₀ + i W.a₂ - i m ^ 2 - i W.a₁ * i m) =
        i m ^ 2 + i W.a₁ * i m - i W.a₂ - i x₀
      ring)

private theorem card_add_antiInv_eq {κ Λ : Type*} [Field κ] [Fintype κ] [DecidableEq κ]
    [Field Λ] [Fintype Λ] [DecidableEq Λ] [Algebra κ Λ] (hcard : Fintype.card Λ = Fintype.card κ ^ 2)
    (σ : Λ ≃ₐ[κ] Λ) (hfix : ∀ x : Λ, σ x = x ↔ ∃ c : κ, algebraMap κ Λ c = x)
    (W : WeierstrassCurve κ) [W.IsElliptic] :
    Nat.card W.toAffine.Point +
      Nat.card {P : (W.toAffine.baseChange Λ).Point //
        Affine.Point.map (W' := W.toAffine) σ.toAlgHom P = -P} =
      2 * Fintype.card κ + 2 := by
  classical
  let eOpt : (W.toAffine.baseChange Λ).Point ≃ Option {xy : Λ × Λ // (W.toAffine.baseChange Λ).Nonsingular xy.1 xy.2} :=
    (W.toAffine.baseChange Λ).nonsingularPointEquiv
  let : Fintype (W.toAffine.baseChange Λ).Point := Fintype.ofEquiv _ eOpt.symm
  let eOptκ : W.toAffine.Point ≃ Option {xy : κ × κ // W.toAffine.Nonsingular xy.1 xy.2} :=
    W.toAffine.nonsingularPointEquiv
  let : Fintype W.toAffine.Point := Fintype.ofEquiv _ eOptκ.symm
  let A (x : κ) : Finset κ := Finset.univ.filter fun y ↦ W.toAffine.Nonsingular x y
  let B (x : κ) : Finset Λ := Finset.univ.filter fun y ↦
    (W.toAffine.baseChange Λ).Nonsingular (algebraMap κ Λ x) y ∧
      σ y = (W.toAffine.baseChange Λ).negY (algebraMap κ Λ x) y
  have hfiber (x : κ) : (A x).card + (B x).card = 2 := by
    let b : κ := W.a₁ * x + W.a₃
    let c : κ := -(x ^ 3 + W.a₂ * x ^ 2 + W.a₄ * x + W.a₆)
    have heqκ (y : κ) : W.toAffine.Nonsingular x y ↔ y ^ 2 + b * y + c = 0 := by
      constructor
      · intro h
        have := (W.toAffine.equation_iff x y).mp h.1
        dsimp only [b, c]
        change y ^ 2 + (W.toAffine.a₁ * x + W.toAffine.a₃) * y +
          -(x ^ 3 + W.toAffine.a₂ * x ^ 2 + W.toAffine.a₄ * x + W.toAffine.a₆) = 0
        linear_combination this
      · intro h
        apply nonsingular_of_equation_elliptic W
        rw [Affine.equation_iff]
        dsimp only [b, c] at h
        change y ^ 2 + W.a₁ * x * y + W.a₃ * y = x ^ 3 + W.a₂ * x ^ 2 + W.a₄ * x + W.a₆
        linear_combination h
    have heqΛ (y : Λ) : (W.toAffine.baseChange Λ).Nonsingular (algebraMap κ Λ x) y ↔
        y ^ 2 + algebraMap κ Λ b * y + algebraMap κ Λ c = 0 := by
      let : (W⁄Λ).IsElliptic := by unfold baseChange; infer_instance
      constructor
      · intro h
        have h1 := ((W.toAffine.baseChange Λ).equation_iff (algebraMap κ Λ x) y).mp h.1
        simp only [baseChange, map_a₁, map_a₂, map_a₃, map_a₄, map_a₆] at h1
        simp only [b, c, map_neg, map_add, map_mul, map_pow]
        change y ^ 2 + (algebraMap κ Λ W.a₁ * algebraMap κ Λ x + algebraMap κ Λ W.a₃) * y +
          -(algebraMap κ Λ x ^ 3 + algebraMap κ Λ W.a₂ * algebraMap κ Λ x ^ 2 +
            algebraMap κ Λ W.a₄ * algebraMap κ Λ x + algebraMap κ Λ W.a₆) = 0
        linear_combination h1
      · intro h
        apply nonsingular_of_equation_elliptic (W⁄Λ)
        rw [Affine.equation_iff]
        simp only [b, c, map_neg, map_add, map_mul, map_pow] at h
        change y ^ 2 + (W⁄Λ).a₁ * algebraMap κ Λ x * y + (W⁄Λ).a₃ * y =
          algebraMap κ Λ x ^ 3 + (W⁄Λ).a₂ * algebraMap κ Λ x ^ 2 +
            (W⁄Λ).a₄ * algebraMap κ Λ x + (W⁄Λ).a₆
        change y ^ 2 + (algebraMap κ Λ W.a₁ * algebraMap κ Λ x + algebraMap κ Λ W.a₃) * y +
          -(algebraMap κ Λ x ^ 3 + algebraMap κ Λ W.a₂ * algebraMap κ Λ x ^ 2 +
            algebraMap κ Λ W.a₄ * algebraMap κ Λ x + algebraMap κ Λ W.a₆) = 0 at h
        simp only [baseChange, map_a₁, map_a₂, map_a₃, map_a₄, map_a₆]
        linear_combination h
    have hnegΛ (y : Λ) : (W.toAffine.baseChange Λ).negY (algebraMap κ Λ x) y = -y - algebraMap κ Λ b := by
      simp [Affine.negY, b, baseChange, map_a₁, map_a₃]
      ring
    by_cases hhas : ∃ y₀ : κ, y₀ ^ 2 + b * y₀ + c = 0
    · obtain ⟨y₀, hy₀⟩ := hhas
      let y₁ : κ := -b - y₀
      have hfac (y : κ) : y ^ 2 + b * y + c = (y - y₀) * (y - y₁) := by
        dsimp only [y₁]; linear_combination hy₀
      have hfacΛ (y : Λ) : y ^ 2 + algebraMap κ Λ b * y + algebraMap κ Λ c =
          (y - algebraMap κ Λ y₀) * (y - algebraMap κ Λ y₁) := by
        have h0 : algebraMap κ Λ y₀ ^ 2 + algebraMap κ Λ b * algebraMap κ Λ y₀ +
            algebraMap κ Λ c = 0 := by
          have := congrArg (algebraMap κ Λ) hy₀; simpa using this
        have h1 : algebraMap κ Λ y₁ = -algebraMap κ Λ b - algebraMap κ Λ y₀ := by
          simp [y₁]
        rw [h1]; linear_combination h0
      have hA_eq : A x = {y₀, y₁} := by
        ext y
        simp only [A, Finset.mem_filter, Finset.mem_univ, true_and, heqκ, hfac, mul_eq_zero,
          sub_eq_zero, Finset.mem_insert, Finset.mem_singleton]
      by_cases hy01 : y₀ = y₁
      · have hA1 : (A x).card = 1 := by rw [hA_eq, hy01]; simp
        have hB_eq : B x = {algebraMap κ Λ y₀} := by
          ext y
          simp only [B, Finset.mem_filter, Finset.mem_univ, true_and, heqΛ, hfacΛ, hnegΛ,
            mul_eq_zero, sub_eq_zero, Finset.mem_singleton, hy01, or_self]
          constructor
          · exact fun h ↦ h.1
          · intro h; subst h
            refine ⟨rfl, ?_⟩
            rw [AlgEquiv.commutes]
            have : y₁ = -y₁ - b := by dsimp only [y₁] at hy01 ⊢; linear_combination -hy01
            have := congrArg (algebraMap κ Λ) this
            simpa using this
        rw [hA1, hB_eq, Finset.card_singleton]
      · have hA2 : (A x).card = 2 := by rw [hA_eq, Finset.card_pair hy01]
        have hB0 : B x = ∅ := by
          ext y
          simp only [B, Finset.mem_filter, Finset.mem_univ, true_and, heqΛ, hfacΛ, hnegΛ,
            mul_eq_zero, sub_eq_zero, Finset.notMem_empty, iff_false, not_and]
          rintro (rfl | rfl) hσ
          · rw [AlgEquiv.commutes] at hσ
            have h0 : algebraMap κ Λ y₀ = algebraMap κ Λ y₁ := by
              have : algebraMap κ Λ y₁ = -algebraMap κ Λ b - algebraMap κ Λ y₀ := by simp [y₁]
              linear_combination hσ - this
            exact hy01 ((algebraMap κ Λ).injective h0)
          · rw [AlgEquiv.commutes] at hσ
            have h0 : algebraMap κ Λ y₁ = algebraMap κ Λ y₀ := by
              have : algebraMap κ Λ y₁ = -algebraMap κ Λ b - algebraMap κ Λ y₀ := by simp [y₁]
              linear_combination hσ - this
            exact hy01 ((algebraMap κ Λ).injective h0).symm
        rw [hA2, hB0, Finset.card_empty]
    · have hno : ∀ y : κ, y ^ 2 + b * y + c ≠ 0 := fun y hy ↦ hhas ⟨y, hy⟩
      have hA0 : A x = ∅ := by
        ext y; simp [A, heqκ, hno]
      obtain ⟨r, hr_ne, hsum, hprod, hr_eq⟩ := finField_quad_roots hcard σ hfix b c hno
      have hfacΛ (y : Λ) : y ^ 2 + algebraMap κ Λ b * y + algebraMap κ Λ c =
          (y - r) * (y - σ r) := by
        linear_combination -hprod + y * hsum
      have hB_eq : B x = {r, σ r} := by
        ext y
        simp only [B, Finset.mem_filter, Finset.mem_univ, true_and, heqΛ, hfacΛ, hnegΛ,
          mul_eq_zero, sub_eq_zero, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · exact fun h ↦ h.1
        · rintro (rfl | rfl)
          · refine ⟨Or.inl rfl, ?_⟩; linear_combination hsum
          · refine ⟨Or.inr rfl, ?_⟩
            have hσ2 : σ (σ r) = r := by
              have hroot2 : σ (σ r) ^ 2 + algebraMap κ Λ b * σ (σ r) + algebraMap κ Λ c = 0 := by
                have := congrArg σ (congrArg σ hr_eq)
                simpa [map_add, map_mul, map_pow, AlgEquiv.commutes] using this
              rw [hfacΛ, mul_eq_zero, sub_eq_zero, sub_eq_zero] at hroot2
              rcases hroot2 with h | h
              · exact h
              · exact absurd (σ.injective h).symm hr_ne
            rw [hσ2]; linear_combination hsum
      rw [hA0, Finset.card_empty, zero_add, hB_eq, Finset.card_pair hr_ne]
  -- Now sum over `x : κ` plus `0` (in both sets)
  have hcardA : Nat.card W.toAffine.Point = (∑ x : κ, (A x).card) + 1 := by
    rw [Nat.card_congr eOptκ, Nat.card_eq_fintype_card, Fintype.card_option, Fintype.card_subtype]
    congr 1
    rw [← Finset.card_sigma]
    refine Finset.card_bij (fun p _ ↦ ⟨p.1, p.2⟩) ?_ ?_ ?_
    · intro p hp; simp only [Finset.mem_sigma, Finset.mem_univ, true_and, A, Finset.mem_filter]
      exact (Finset.mem_filter.mp hp).2
    · intro p₁ _ p₂ _ h; exact Prod.ext (congrArg Sigma.fst h) (by cases p₁; cases p₂; cases h; rfl)
    · intro ⟨x, y⟩ h; refine ⟨(x, y), ?_, rfl⟩
      simp only [Finset.mem_sigma, Finset.mem_univ, true_and, A, Finset.mem_filter] at h
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
  have hcardB : Nat.card {P : (W.toAffine.baseChange Λ).Point //
      Affine.Point.map (W' := W.toAffine) σ.toAlgHom P = -P} = (∑ x : κ, (B x).card) + 1 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    let S : Finset (W.toAffine.baseChange Λ).Point := Finset.univ.filter fun P ↦
      Affine.Point.map (W' := W.toAffine) σ.toAlgHom P = -P
    have h0mem : (0 : (W.toAffine.baseChange Λ).Point) ∈ S := by
      simp [S]
    have hSerase : S.card = (S.erase 0).card + 1 := (Finset.card_erase_add_one h0mem).symm
    change S.card = _
    rw [hSerase]
    congr 1
    rw [← Finset.card_sigma]
    refine Finset.card_bij
      (fun (xy : (x : κ) × Λ) hxy ↦
        Affine.Point.some (algebraMap κ Λ xy.1) xy.2
          (Finset.mem_filter.mp (Finset.mem_sigma.mp hxy).2).2.1)
      ?_ ?_ ?_ |>.symm
    · intro ⟨x, y⟩ hxy
      have hmem := (Finset.mem_filter.mp (Finset.mem_sigma.mp hxy).2).2
      refine Finset.mem_erase.mpr ⟨Affine.Point.some_ne_zero hmem.1,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
      rw [Affine.Point.map_some, Affine.Point.neg_some]
      simp only [Affine.Point.some.injEq]
      exact ⟨σ.commutes x, hmem.2⟩
    · intro ⟨x₁, y₁⟩ _ ⟨x₂, y₂⟩ _ h
      simp only [Affine.Point.some.injEq] at h
      have hx : x₁ = x₂ := (algebraMap κ Λ).injective h.1
      subst hx; simp [h.2]
    · intro P hP
      have hP0 : P ≠ 0 := (Finset.mem_erase.mp hP).1
      have hPσ : Affine.Point.map (W' := W.toAffine) σ.toAlgHom P = -P :=
        (Finset.mem_filter.mp (Finset.mem_erase.mp hP).2).2
      cases P with
      | zero => exact absurd rfl hP0
      | some X Y hXY =>
        rw [Affine.Point.map_some, Affine.Point.neg_some, Affine.Point.some.injEq] at hPσ
        obtain ⟨x, hx⟩ := (hfix X).mp hPσ.1
        subst hx
        refine ⟨⟨x, Y⟩, Finset.mem_sigma.mpr ⟨Finset.mem_univ _,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hXY, hPσ.2⟩⟩, rfl⟩
  rw [hcardA, hcardB]
  have htot : (∑ x : κ, (A x).card) + (∑ x : κ, (B x).card) = 2 * Fintype.card κ := by
    rw [← Finset.sum_add_distrib]
    simp only [hfiber, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]
  omega

private theorem card_quadratic_eq_mul_antiInv {κ Λ : Type*} [Field κ] [Fintype κ] [DecidableEq κ]
    [Field Λ] [Fintype Λ] [DecidableEq Λ] [Algebra κ Λ] (hcard : Fintype.card Λ = Fintype.card κ ^ 2)
    (σ : Λ ≃ₐ[κ] Λ) (hσ2 : ∀ z : Λ, σ (σ z) = z)
    (hfix : ∀ x : Λ, σ x = x ↔ ∃ c : κ, algebraMap κ Λ c = x)
    (W : WeierstrassCurve κ) [W.IsElliptic] :
    Nat.card (W.toAffine.baseChange Λ).Point =
      Nat.card W.toAffine.Point *
        Nat.card {P : (W.toAffine.baseChange Λ).Point //
          Affine.Point.map (W' := W.toAffine) σ.toAlgHom P = -P} := by
  let N : (W.toAffine.baseChange Λ).Point →+ (W.toAffine.baseChange Λ).Point :=
    AddMonoidHom.id _ + Affine.Point.map (W' := W.toAffine) σ.toAlgHom
  have hker : ∀ P, P ∈ N.ker ↔ Affine.Point.map (W' := W.toAffine) σ.toAlgHom P = -P := by
    intro P
    simp only [AddMonoidHom.mem_ker, N, AddMonoidHom.add_apply, AddMonoidHom.id_apply,
      add_eq_zero_iff_eq_neg']
  have hrange : ∀ R, R ∈ N.range ↔
      ∃ Q : (W.toAffine.baseChange κ).Point, Affine.Point.map (W' := W.toAffine) (Algebra.ofId κ Λ) Q = R := by
    intro R
    constructor
    · rintro ⟨P, rfl⟩
      have hσR : Affine.Point.map (W' := W.toAffine) σ.toAlgHom (N P) = N P := by
        simp only [N, AddMonoidHom.add_apply, AddMonoidHom.id_apply, map_add]
        have hσ2P : Affine.Point.map (W' := W.toAffine) σ.toAlgHom
            (Affine.Point.map (W' := W.toAffine) σ.toAlgHom P) = P := by
          cases P with
          | zero => rfl
          | some x y h =>
            rw [Affine.Point.map_some, Affine.Point.map_some]
            simp only [Affine.Point.some.injEq]
            exact ⟨hσ2 x, hσ2 y⟩
        rw [hσ2P, add_comm]
      cases hNR : N P with
      | zero => exact ⟨0, rfl⟩
      | some X Y hXY =>
        rw [hNR, Affine.Point.map_some, Affine.Point.some.injEq] at hσR
        obtain ⟨x, rfl⟩ := (hfix X).mp hσR.1
        obtain ⟨y, rfl⟩ := (hfix Y).mp hσR.2
        have hxy : (W.toAffine.baseChange κ).Nonsingular x y := by
          have hWκ : W.toAffine.baseChange κ = W.toAffine := by ext <;> simp [baseChange]
          rw [hWκ]
          apply nonsingular_of_equation_elliptic W
          rw [Affine.equation_iff]
          have h1 := ((W.toAffine.baseChange Λ).equation_iff (algebraMap κ Λ x) (algebraMap κ Λ y)).mp hXY.1
          apply (algebraMap κ Λ).injective
          simpa [baseChange, map_a₁, map_a₂, map_a₃, map_a₄, map_a₆] using h1
        refine ⟨Affine.Point.some x y hxy, ?_⟩
        rw [Affine.Point.map_some]; rfl
    · rintro ⟨Q, rfl⟩
      exact norm_surjective_of_quadratic hcard σ hfix W Q
  have hWκ : W.toAffine.baseChange κ = W.toAffine := by ext <;> simp [baseChange]
  have hcard_range : Nat.card N.range = Nat.card W.toAffine.Point := by
    let f : (W.toAffine.baseChange κ).Point → N.range :=
      fun Q ↦ ⟨Affine.Point.map (W' := W.toAffine) (Algebra.ofId κ Λ) Q, (hrange _).mpr ⟨Q, rfl⟩⟩
    have hf_bij : Function.Bijective f := by
      refine ⟨?_, ?_⟩
      · intro Q₁ Q₂ h
        have h' : Affine.Point.map (W' := W.toAffine) (Algebra.ofId κ Λ) Q₁ =
            Affine.Point.map (W' := W.toAffine) (Algebra.ofId κ Λ) Q₂ := congrArg Subtype.val h
        exact Affine.Point.map_injective (W' := W.toAffine) (Algebra.ofId κ Λ) h'
      · rintro ⟨R, hR⟩
        obtain ⟨Q, rfl⟩ := (hrange R).mp hR
        exact ⟨Q, rfl⟩
    rw [← Nat.card_congr (Equiv.ofBijective f hf_bij), hWκ]
  have hcard_ker : Nat.card N.ker =
      Nat.card {P : (W.toAffine.baseChange Λ).Point //
        Affine.Point.map (W' := W.toAffine) σ.toAlgHom P = -P} :=
    Nat.card_congr (Equiv.subtypeEquivRight hker)
  have hquot : Nat.card (W.toAffine.baseChange Λ).Point = Nat.card N.range * Nat.card N.ker := by
    have e1 := QuotientAddGroup.quotientKerEquivRange N
    have h2 : Nat.card (W.toAffine.baseChange Λ).Point =
        Nat.card ((W.toAffine.baseChange Λ).Point ⧸ N.ker) * Nat.card N.ker := by
      simpa using AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup N.ker
    rw [h2, Nat.card_congr e1.toEquiv]
  rw [hquot, hcard_range, hcard_ker]

private lemma inert_good_poly_mul (q nE nT nΛ : ℤ)
    (hsum : nE + nT = 2 * q + 2) (hmul : nΛ = nE * nT) :
    let aE : ℤ := q + 1 - nE
    let aT : ℤ := q + 1 - nT
    let aΛ : ℤ := q ^ 2 + 1 - nΛ
    (1 - C aE * X + C q * X ^ 2) * (1 - C aT * X + C q * X ^ 2) =
      1 - C aΛ * X ^ 2 + C (q ^ 2) * X ^ 4 := by
  dsimp only
  have haT : q + 1 - nT = -(q + 1 - nE) := by linarith
  have haΛ : q ^ 2 + 1 - nΛ = (q + 1 - nE) ^ 2 - 2 * q := by
    have hnT : nT = 2 * q + 2 - nE := by linarith
    rw [hmul, hnT]; ring
  rw [haT, haΛ]
  simp only [map_neg, map_sub, map_pow, map_mul, map_ofNat]
  ring

end FiniteFieldQuadratic

section TwistAndDescent

/-- The quadratic twist `T = ⟨0, E.b₂ * d, 0, 8 * E.b₄ * d^2, 16 * E.b₆ * d^3⟩` of `E` by `d`. -/
private def quadTwist {K : Type*} [CommRing K] (E : WeierstrassCurve K) (d : K) :
    WeierstrassCurve K :=
  ⟨0, E.b₂ * d, 0, 8 * E.b₄ * d ^ 2, 16 * E.b₆ * d ^ 3⟩

private lemma quadTwist_map {K L : Type*} [CommRing K] [CommRing L] (f : K →+* L)
    (E : WeierstrassCurve K) (d : K) :
    (quadTwist E d).map f = quadTwist (E.map f) (f d) := by
  ext <;> simp [quadTwist, map_b₂, map_b₄, map_b₆, map_ofNat]

private lemma quadTwist_Δ {K : Type*} [CommRing K] (E : WeierstrassCurve K) (d : K) :
    (quadTwist E d).Δ = 2 ^ 12 * d ^ 6 * E.Δ := by
  simp only [quadTwist, Δ, b₂, b₄, b₆, b₈]
  ring

private lemma quadTwist_c₄ {K : Type*} [CommRing K] (E : WeierstrassCurve K) (d : K) :
    (quadTwist E d).c₄ = 2 ^ 4 * d ^ 2 * E.c₄ := by
  simp only [quadTwist, c₄, b₂, b₄]
  ring

private lemma quadTwist_c₆ {K : Type*} [CommRing K] (E : WeierstrassCurve K) (d : K) :
    (quadTwist E d).c₆ = 2 ^ 6 * d ^ 3 * E.c₆ := by
  simp only [quadTwist, c₆, b₂, b₄, b₆]
  ring

private lemma quadTwist_isElliptic {K : Type*} [Field K] [CharZero K]
    (E : WeierstrassCurve K) [E.IsElliptic] {d : K} (hd : d ≠ 0) :
    (quadTwist E d).IsElliptic := by
  refine ⟨?_⟩
  rw [quadTwist_Δ]
  exact (isUnit_iff_ne_zero.mpr (mul_ne_zero (pow_ne_zero _ (by norm_num))
    (pow_ne_zero _ hd))).mul E.isUnit_Δ

/-- Negation change of variables `[-1]` on any Weierstrass curve. -/
private def negChange {R : Type*} [CommRing R] (W : WeierstrassCurve R) : VariableChange R :=
  ⟨-1, 0, -W.a₁, -W.a₃⟩

private lemma negChange_smul {R : Type*} [CommRing R] (W : WeierstrassCurve R) :
    negChange W • W = W := by
  ext <;> simp [negChange, variableChange_a₁, variableChange_a₂, variableChange_a₃,
    variableChange_a₄, variableChange_a₆] <;> ring

private lemma variableChange_map_mul {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (C₁ C₂ : VariableChange R) :
    (C₁ * C₂).map f = C₁.map f * C₂.map f := by
  ext <;> simp [VariableChange.mul_def]

private lemma variableChange_map_one {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) :
    (1 : VariableChange R).map f = 1 := by
  ext <;> simp [VariableChange.one_def]

private lemma variableChange_map_inv {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (C : VariableChange R) :
    C⁻¹.map f = (C.map f)⁻¹ :=
  (inv_eq_of_mul_eq_one_left (by rw [← variableChange_map_mul, inv_mul_cancel, variableChange_map_one])).symm

private lemma negChange_sq {R : Type*} [CommRing R] (W : WeierstrassCurve R) :
    negChange W * negChange W = 1 := by
  ext
  · simp [negChange, VariableChange.mul_def, VariableChange.one_def]
  · simp [negChange, VariableChange.mul_def, VariableChange.one_def]
  · simp [negChange, VariableChange.mul_def, VariableChange.one_def]
  · simp [negChange, VariableChange.mul_def, VariableChange.one_def]; ring

/-- Explicit variable change taking `E⁄L` to `(quadTwist E d)⁄L` over `L` containing `δ` with
`δ ^ 2 = algebraMap K L d`. -/
private noncomputable def twistChange {K L : Type*} [Field K] [Field L] [CharZero L]
    [Algebra K L] (E : WeierstrassCurve K) (δ : L) (hδ : δ ≠ 0) : VariableChange L :=
  ⟨Units.mk0 (2 * δ)⁻¹ (inv_ne_zero (mul_ne_zero (by norm_num) hδ)),
    0, -algebraMap K L E.a₁ / 2, -algebraMap K L E.a₃ / 2⟩

private lemma twistChange_smul {K L : Type*} [Field K] [Field L] [CharZero L]
    [Algebra K L] (E : WeierstrassCurve K) {d : K} {δ : L} (hδ : δ ≠ 0)
    (hδ2 : δ ^ 2 = algebraMap K L d) :
    twistChange E δ hδ • (E⁄L) = (quadTwist E d)⁄L := by
  have h2 : (2 : L) ≠ 0 := by norm_num
  have hδ6 : δ ^ 6 = algebraMap K L d ^ 3 := by
    calc δ ^ 6 = (δ ^ 2) ^ 3 := by ring
      _ = algebraMap K L d ^ 3 := by rw [hδ2]
  have hδ4 : δ ^ 4 = algebraMap K L d ^ 2 := by
    calc δ ^ 4 = (δ ^ 2) ^ 2 := by ring
      _ = algebraMap K L d ^ 2 := by rw [hδ2]
  ext
  · simp only [twistChange, variableChange_a₁, baseChange, map_a₁, quadTwist,
      Units.val_inv_eq_inv_val, Units.val_mk0, inv_inv, map_zero]
    field_simp; ring
  · simp only [twistChange, variableChange_a₂, baseChange, map_a₁, map_a₂, quadTwist, b₂,
      Units.val_inv_eq_inv_val, Units.val_mk0, inv_inv, map_mul, map_add, map_pow, map_ofNat]
    rw [← hδ2]; field_simp; ring
  · simp only [twistChange, variableChange_a₃, baseChange, map_a₁, map_a₃, quadTwist,
      Units.val_inv_eq_inv_val, Units.val_mk0, inv_inv, map_zero]
    field_simp; ring
  · simp only [twistChange, variableChange_a₄, baseChange, map_a₁, map_a₂, map_a₃, map_a₄,
      quadTwist, b₄, Units.val_inv_eq_inv_val, Units.val_mk0, inv_inv, map_mul, map_add,
      map_pow, map_ofNat]
    rw [← hδ4]; field_simp; ring
  · simp only [twistChange, variableChange_a₆, baseChange, map_a₁, map_a₂, map_a₃, map_a₄,
      map_a₆, quadTwist, b₆, Units.val_inv_eq_inv_val, Units.val_mk0, inv_inv, map_mul, map_add,
      map_pow, map_ofNat]
    rw [← hδ6]; field_simp; ring

private lemma twistChange_neg {K L : Type*} [Field K] [Field L] [CharZero L]
    [Algebra K L] (E : WeierstrassCurve K) {δ : L} (hδ : δ ≠ 0) :
    twistChange E (-δ) (neg_ne_zero.mpr hδ) =
      VariableChange.mk (-1) 0 0 0 * twistChange E δ hδ := by
  ext <;> simp [twistChange, VariableChange.mul_def]

private lemma negChange_conj {F : Type*} [Field F] (W : WeierstrassCurve F)
    (C : VariableChange F) :
    C * negChange W * C⁻¹ = negChange (C • W) := by
  have hinv : C⁻¹ = ⟨C.u⁻¹, -(C.u⁻¹ : Fˣ) ^ 2 * C.r, -(C.u⁻¹ : Fˣ) * C.s,
      (C.u⁻¹ : Fˣ) ^ 3 * (C.r * C.s - C.t)⟩ := by
    apply inv_eq_of_mul_eq_one_right
    ext <;> simp [VariableChange.mul_def, VariableChange.one_def] <;> ring
  ext
  · simp [negChange, VariableChange.mul_def, hinv]
  · simp [negChange, VariableChange.mul_def, hinv]; ring
  · simp [negChange, VariableChange.mul_def, hinv, variableChange_a₁]
    ring
  · simp [negChange, VariableChange.mul_def, hinv, variableChange_a₁, variableChange_a₃]
    ring

/-- A change of variables `J : VariableChange Λ` between `V⁄Λ` and `U⁄Λ` over a quadratic extension
`Λ / κ` satisfying `σ(J) * J⁻¹ = negChange (U⁄Λ)` identifies `V(κ)` with `{P ∈ U(Λ) | σ(P) = -P}`. -/
private theorem card_twist_eq_card_antiInv {κ Λ : Type*} [Field κ] [Fintype κ] [DecidableEq κ]
    [Field Λ] [Fintype Λ] [DecidableEq Λ] [Algebra κ Λ]
    (σ : Λ ≃ₐ[κ] Λ) (hfix : ∀ x : Λ, σ x = x ↔ ∃ c : κ, algebraMap κ Λ c = x)
    (U V : WeierstrassCurve κ) [U.IsElliptic] [V.IsElliptic]
    (J : VariableChange Λ) (hJV : J • (V⁄Λ) = U⁄Λ)
    (hJσ : J.map σ.toRingHom * J⁻¹ = negChange (U⁄Λ)) :
    Nat.card V.toAffine.Point =
      Nat.card {P : (U.toAffine.baseChange Λ).Point //
        Affine.Point.map (W' := U.toAffine) σ.toAlgHom P = -P} := by
  have hσJ : J.map σ.toRingHom = negChange (U⁄Λ) * J := by
    rw [← hJσ, mul_assoc, inv_mul_cancel, mul_one]
  let φ : Λ × Λ → Λ × Λ := fun p ↦
    ((J.u⁻¹ : Λˣ) ^ 2 * (p.1 - J.r),
      (J.u⁻¹ : Λˣ) ^ 3 * (p.2 - J.s * (p.1 - J.r) - J.t))
  let ψ : Λ × Λ → Λ × Λ := fun q ↦
    ((J.u : Λ) ^ 2 * q.1 + J.r,
      (J.u : Λ) ^ 3 * q.2 + J.s * ((J.u : Λ) ^ 2 * q.1) + J.t)
  have hu_mul : (J.u : Λ) * ((J.u⁻¹ : Λˣ) : Λ) = 1 := Units.mul_inv _
  have hu_mul' : ((J.u⁻¹ : Λˣ) : Λ) * (J.u : Λ) = 1 := Units.inv_mul _
  have hφψ : ∀ q, φ (ψ q) = q := by
    intro ⟨x, y⟩
    have h2 : ((J.u⁻¹ : Λˣ) : Λ) ^ 2 * (J.u : Λ) ^ 2 = 1 := by
      calc ((J.u⁻¹ : Λˣ) : Λ) ^ 2 * (J.u : Λ) ^ 2 = (((J.u⁻¹ : Λˣ) : Λ) * (J.u : Λ)) ^ 2 := by ring
        _ = 1 := by rw [hu_mul', one_pow]
    have h3 : ((J.u⁻¹ : Λˣ) : Λ) ^ 3 * (J.u : Λ) ^ 3 = 1 := by
      calc ((J.u⁻¹ : Λˣ) : Λ) ^ 3 * (J.u : Λ) ^ 3 = (((J.u⁻¹ : Λˣ) : Λ) * (J.u : Λ)) ^ 3 := by ring
        _ = 1 := by rw [hu_mul', one_pow]
    ext
    · simp only [φ, ψ]; linear_combination x * h2
    · simp only [φ, ψ]; linear_combination y * h3
  have hψφ : ∀ p, ψ (φ p) = p := by
    intro ⟨x, y⟩
    have h2 : (J.u : Λ) ^ 2 * ((J.u⁻¹ : Λˣ) : Λ) ^ 2 = 1 := by
      calc (J.u : Λ) ^ 2 * ((J.u⁻¹ : Λˣ) : Λ) ^ 2 = ((J.u : Λ) * ((J.u⁻¹ : Λˣ) : Λ)) ^ 2 := by ring
        _ = 1 := by rw [hu_mul, one_pow]
    have h3 : (J.u : Λ) ^ 3 * ((J.u⁻¹ : Λˣ) : Λ) ^ 3 = 1 := by
      calc (J.u : Λ) ^ 3 * ((J.u⁻¹ : Λˣ) : Λ) ^ 3 = ((J.u : Λ) * ((J.u⁻¹ : Λˣ) : Λ)) ^ 3 := by ring
        _ = 1 := by rw [hu_mul, one_pow]
    ext
    · simp only [φ, ψ]; linear_combination (x - J.r) * h2
    · simp only [φ, ψ]
      linear_combination (y - J.s * (x - J.r) - J.t) * h3 + J.s * (x - J.r) * h2
  have hns_iff : ∀ q : Λ × Λ, (U.toAffine.baseChange Λ).Nonsingular q.1 q.2 ↔
      (V.toAffine.baseChange Λ).Nonsingular (ψ q).1 (ψ q).2 := by
    intro q
    have h1 := nonsingular_coord (V⁄Λ) J q
    rw [hJV] at h1
    exact h1
  have hns_φ : ∀ p : Λ × Λ, (V.toAffine.baseChange Λ).Nonsingular p.1 p.2 ↔
      (U.toAffine.baseChange Λ).Nonsingular (φ p).1 (φ p).2 := by
    intro p
    rw [hns_iff (φ p), hψφ p]
  have hσ_u : σ (J.u : Λ) = -(J.u : Λ) := by
    have := congrArg (fun V : VariableChange Λ ↦ (V.u : Λ)) hσJ
    simpa [VariableChange.mul_def, negChange] using this
  have hσ_r : σ J.r = J.r := by
    have := congrArg VariableChange.r hσJ
    simpa [VariableChange.mul_def, negChange] using this
  have hσ_s : σ J.s = -(U⁄Λ).a₁ * (J.u : Λ) + J.s := by
    have := congrArg VariableChange.s hσJ
    simp only [VariableChange.map_s, VariableChange.mul_def, negChange] at this
    change σ J.s = (J.u : Λ) * -(U⁄Λ).a₁ + J.s at this
    linear_combination this
  have hσ_t : σ J.t = -(U⁄Λ).a₃ * (J.u : Λ) ^ 3 + J.t := by
    have := congrArg VariableChange.t hσJ
    simp only [VariableChange.map_t, VariableChange.mul_def, negChange,
      zero_mul, add_zero] at this
    change σ J.t = -(U⁄Λ).a₃ * (J.u : Λ) ^ 3 + J.t at this
    linear_combination this
  have hσ_φ (p : Λ × Λ) (hp : σ p.1 = p.1 ∧ σ p.2 = p.2) :
      σ (φ p).1 = (φ p).1 ∧ σ (φ p).2 = (U.toAffine.baseChange Λ).negY (φ p).1 (φ p).2 := by
    have hu_inv : σ ((J.u⁻¹ : Λˣ) : Λ) = -((J.u⁻¹ : Λˣ) : Λ) := by
      have : σ ((J.u⁻¹ : Λˣ) : Λ) * σ (J.u : Λ) = 1 := by
        rw [← map_mul, hu_mul', map_one]
      rw [hσ_u] at this
      have hu0 : (J.u : Λ) ≠ 0 := Units.ne_zero _
      apply mul_right_cancel₀ hu0
      linear_combination -this + hu_mul'
    constructor
    · simp only [φ, map_mul, map_pow, map_sub, hu_inv, hσ_r, hp.1]
      ring
    · simp only [φ, Affine.negY, map_mul, map_pow, map_sub, hu_inv, hσ_r, hσ_s, hσ_t, hp.1, hp.2]
      have h1 : ((J.u⁻¹ : Λˣ) : Λ) ^ 3 * (J.u : Λ) = ((J.u⁻¹ : Λˣ) : Λ) ^ 2 := by
        calc ((J.u⁻¹ : Λˣ) : Λ) ^ 3 * (J.u : Λ)
            = ((J.u⁻¹ : Λˣ) : Λ) ^ 2 * (((J.u⁻¹ : Λˣ) : Λ) * (J.u : Λ)) := by ring
          _ = ((J.u⁻¹ : Λˣ) : Λ) ^ 2 := by rw [hu_mul', mul_one]
      have h3 : ((J.u⁻¹ : Λˣ) : Λ) ^ 3 * (J.u : Λ) ^ 3 = 1 := by
        calc ((J.u⁻¹ : Λˣ) : Λ) ^ 3 * (J.u : Λ) ^ 3
            = (((J.u⁻¹ : Λˣ) : Λ) * (J.u : Λ)) ^ 3 := by ring
          _ = 1 := by rw [hu_mul', one_pow]
      have ha1 : (U.toAffine.baseChange Λ).a₁ = (U⁄Λ).a₁ := rfl
      have ha3 : (U.toAffine.baseChange Λ).a₃ = (U⁄Λ).a₃ := rfl
      rw [ha1, ha3]
      linear_combination -(U⁄Λ).a₁ * (p.1 - J.r) * h1 - (U⁄Λ).a₃ * h3
  have hσ_ψ (q : Λ × Λ) (hq : σ q.1 = q.1 ∧ σ q.2 = (U.toAffine.baseChange Λ).negY q.1 q.2) :
      σ (ψ q).1 = (ψ q).1 ∧ σ (ψ q).2 = (ψ q).2 := by
    constructor
    · simp only [ψ, map_add, map_mul, map_pow, hσ_u, hσ_r, hq.1]; ring
    · simp only [ψ, map_add, map_mul, map_pow, hσ_u, hσ_s, hσ_t, hq.1, hq.2, Affine.negY]
      have ha1 : (U.toAffine.baseChange Λ).a₁ = (U⁄Λ).a₁ := rfl
      have ha3 : (U.toAffine.baseChange Λ).a₃ = (U⁄Λ).a₃ := rfl
      rw [ha1, ha3]
      ring
  -- Build the bijection between `V.toAffine.Point` and `{P ∈ U(Λ) | σ P = -P}`!
  let toFun : V.toAffine.Point → {P : (U.toAffine.baseChange Λ).Point //
      Affine.Point.map (W' := U.toAffine) σ.toAlgHom P = -P} := fun P ↦
    match P with
    | Affine.Point.zero => ⟨0, by simp⟩
    | Affine.Point.some x y hxy =>
      let p : Λ × Λ := (algebraMap κ Λ x, algebraMap κ Λ y)
      have hpV : (V.toAffine.baseChange Λ).Nonsingular p.1 p.2 := by
        let : (V⁄Λ).IsElliptic := by unfold baseChange; infer_instance
        apply nonsingular_of_equation_elliptic (V⁄Λ)
        rw [Affine.equation_iff]
        have h1 := (V.toAffine.equation_iff x y).mp hxy.1
        have h2 := congrArg (algebraMap κ Λ) h1
        simpa [p, baseChange, map_a₁, map_a₂, map_a₃, map_a₄, map_a₆] using h2
      have hpU : (U.toAffine.baseChange Λ).Nonsingular (φ p).1 (φ p).2 := (hns_φ p).mp hpV
      ⟨Affine.Point.some (φ p).1 (φ p).2 hpU, by
        rw [Affine.Point.map_some, Affine.Point.neg_some, Affine.Point.some.injEq]
        exact hσ_φ p ⟨σ.commutes x, σ.commutes y⟩⟩
  have hbij : Function.Bijective toFun := by
    refine ⟨?_, ?_⟩
    · intro P₁ P₂ h
      cases P₁ with
      | zero =>
        cases P₂ with
        | zero => rfl
        | some x₂ y₂ h₂ => exact absurd (congrArg Subtype.val h) (Affine.Point.some_ne_zero _).symm
      | some x₁ y₁ h₁ =>
        cases P₂ with
        | zero => exact absurd (congrArg Subtype.val h) (Affine.Point.some_ne_zero _)
        | some x₂ y₂ h₂ =>
          have hval := congrArg Subtype.val h
          simp only [toFun, Affine.Point.some.injEq] at hval
          have hpeq : (algebraMap κ Λ x₁, algebraMap κ Λ y₁) =
              (algebraMap κ Λ x₂, algebraMap κ Λ y₂) := by
            have h1 := congrArg ψ (Prod.ext hval.1 hval.2)
            rwa [hψφ, hψφ] at h1
          have hx : x₁ = x₂ := (algebraMap κ Λ).injective (congrArg Prod.fst hpeq)
          have hy : y₁ = y₂ := (algebraMap κ Λ).injective (congrArg Prod.snd hpeq)
          subst hx; subst hy; rfl
    · rintro ⟨Q, hQ⟩
      cases Q with
      | zero => exact ⟨Affine.Point.zero, rfl⟩
      | some X Y hXY =>
        rw [Affine.Point.map_some, Affine.Point.neg_some, Affine.Point.some.injEq] at hQ
        have hψσ := hσ_ψ (X, Y) hQ
        obtain ⟨x, hx⟩ := (hfix (ψ (X, Y)).1).mp hψσ.1
        obtain ⟨y, hy⟩ := (hfix (ψ (X, Y)).2).mp hψσ.2
        have hnsV : V.toAffine.Nonsingular x y := by
          have hVΛ := (hns_iff (X, Y)).mp hXY
          rw [← hx, ← hy] at hVΛ
          apply nonsingular_of_equation_elliptic V
          rw [Affine.equation_iff]
          have h1 := ((V.toAffine.baseChange Λ).equation_iff (algebraMap κ Λ x)
            (algebraMap κ Λ y)).mp hVΛ.1
          apply (algebraMap κ Λ).injective
          simpa [baseChange, map_a₁, map_a₂, map_a₃, map_a₄, map_a₆] using h1
        refine ⟨Affine.Point.some x y hnsV, Subtype.ext ?_⟩
        simp only [toFun]
        have hφeq : φ (algebraMap κ Λ x, algebraMap κ Λ y) = (X, Y) := by
          rw [hx, hy, hφψ]
        simp only [Affine.Point.some.injEq]
        exact ⟨congrArg Prod.fst hφeq, congrArg Prod.snd hφeq⟩
  exact Nat.card_congr (Equiv.ofBijective toFun hbij)

/-- General unramified Galois descent of minimal Weierstrass models: if `L / K` is a finite
Galois extension of fraction fields of DVRs `R_w / R_v` with the same value group (`e = 1`) and
surjective trace on `R_w`, then any minimal model `C • (W⁄L)` over `R_w` differs by an `R_w`-unit
change from a model `C₀ • W` defined over `K`. -/
private theorem unramified_descent
    {Rv Rw : Type*} [CommRing Rv] [IsDomain Rv] [IsDiscreteValuationRing Rv]
    [CommRing Rw] [IsDomain Rw] [IsDiscreteValuationRing Rw]
    {Kv L : Type*} [Field Kv] [Algebra Rv Kv] [IsFractionRing Rv Kv]
    [Field L] [Algebra Rw L] [IsFractionRing Rw L]
    [Algebra Kv L] [FiniteDimensional Kv L] [IsGalois Kv L]
    (hgal_int : ∀ (g : L ≃ₐ[Kv] L) (r : Rw), ∃ r' : Rw, algebraMap Rw L r' = g (algebraMap Rw L r))
    (htr : ∃ θ : Rw, ∑ g : L ≃ₐ[Kv] L, g (algebraMap Rw L θ) = 1)
    (W : WeierstrassCurve Kv) [W.IsElliptic]
    (C : VariableChange L) [IsMinimal Rw (C • (W⁄L))]
    (hCu : ∃ (a : Kv) (u : Rwˣ), (C.u : L) = algebraMap Kv L a * algebraMap Rw L u) :
    ∃ (C₀ : VariableChange Kv) (U : VariableChange Rw),
      C₀.map (algebraMap Kv L) = U.map (algebraMap Rw L) * C := by
  classical
  -- Step 1: Adjust `C` on the left by an `Rw`-unit scale so `C.u ∈ Kvˣ`.
  obtain ⟨a0, u0, hu0⟩ := hCu
  have ha0 : a0 ≠ 0 := fun h ↦ Units.ne_zero C.u (by rw [hu0, h, map_zero, zero_mul])
  let U0 : VariableChange Rw := ⟨u0⁻¹, 0, 0, 0⟩
  let C1 : VariableChange L := U0.map (algebraMap Rw L) * C
  have hC1_u : (C1.u : L) = algebraMap Kv L a0 := by
    simp only [C1, U0, VariableChange.mul_def, VariableChange.map_u, Units.val_mul,
      Units.coe_map, MonoidHom.coe_coe, hu0]
    rw [← mul_assoc, mul_comm (algebraMap Rw L (u0⁻¹ : Rwˣ)), mul_assoc,
      ← map_mul, Units.inv_mul, map_one, mul_one]
  -- `W1 := C1 • (W⁄L)` is still minimal over `Rw`.
  let W' := C • (W⁄L)
  let W1 := C1 • (W⁄L)
  have hW1_eq : W1 = U0.map (algebraMap Rw L) • W' := by
    simp only [W1, W', C1, mul_smul]
  have hW1_min : IsMinimal Rw W1 := by
    have hW1_int : IsIntegral Rw W1 := by
      refine ⟨U0 • W'.integralModel Rw, ?_⟩
      rw [hW1_eq]
      have h1 : (U0 • W'.integralModel Rw)⁄L = U0.map (algebraMap Rw L) • ((W'.integralModel Rw)⁄L) := by
        rw [baseChange, ← map_variableChange]; rfl
      rw [h1, baseChange_integralModel_eq]
    refine ⟨⟨by simpa using hW1_int, ?_⟩⟩
    intro J hJ _
    have hJU_int : IsIntegral Rw ((J * U0.map (algebraMap Rw L)) • W') := by
      rwa [mul_smul, ← hW1_eq]
    have hle := val_le_minimal Rw W' (J * U0.map (algebraMap Rw L))
    have hΔ1 : (IsDiscreteValuationRing.maximalIdeal Rw).valuation L W1.Δ =
        (IsDiscreteValuationRing.maximalIdeal Rw).valuation L W'.Δ := by
      rw [hW1_eq, variableChange_Δ, map_mul, map_pow]
      have hu1 : (IsDiscreteValuationRing.maximalIdeal Rw).valuation L
          (((U0.map (algebraMap Rw L)).u⁻¹ : Lˣ) : L) = 1 := by
        change (IsDiscreteValuationRing.maximalIdeal Rw).valuation L (algebraMap Rw L (u0 : Rw)) = 1
        rw [IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap,
          IsDedekindDomain.HeightOneSpectrum.intValuation_eq_one_iff]
        exact IsLocalRing.notMem_maximalIdeal.mpr u0.isUnit
      rw [hu1, one_pow, one_mul]
    rw [mul_smul, ← hW1_eq] at hle
    rw [← hΔ1] at hle
    let : IsIntegral Rw (J • W1) := hJ
    change (valuation_Δ_aux Rw (J • W1)).val ≤ (valuation_Δ_aux Rw ((1 : VariableChange L) • W1)).val
    rw [one_smul]
    simpa only [valuation_Δ_aux_eq_of_isIntegral] using hle
  -- Step 2: For every `g : Gal(L/Kv)`, `D g := g(C1) * C1⁻¹` is an `Rw`-integral change with `u = 1`.
  have hgW1_min : ∀ g : L ≃ₐ[Kv] L, IsMinimal Rw (W1.map g.toRingHom) := by
    intro g
    let gR_fun : Rw → Rw := fun r ↦ (hgal_int g r).choose
    have hgR_spec : ∀ r : Rw, algebraMap Rw L (gR_fun r) = g (algebraMap Rw L r) :=
      fun r ↦ (hgal_int g r).choose_spec
    let gR : Rw ≃+* Rw := {
      toFun := gR_fun
      invFun := fun r ↦ (hgal_int g.symm r).choose
      left_inv := fun r ↦ IsFractionRing.injective Rw L (by
        rw [(hgal_int g.symm _).choose_spec, hgR_spec, g.symm_apply_apply])
      right_inv := fun r ↦ IsFractionRing.injective Rw L (by
        rw [hgR_spec, (hgal_int g.symm _).choose_spec, g.apply_symm_apply])
      map_mul' := fun x y ↦ IsFractionRing.injective Rw L (by
        rw [hgR_spec, map_mul, map_mul, ← hgR_spec, ← hgR_spec, ← map_mul])
      map_add' := fun x y ↦ IsFractionRing.injective Rw L (by
        rw [hgR_spec, map_add, map_add, ← hgR_spec, ← hgR_spec, ← map_add]) }
    have hint_g : ∀ U : WeierstrassCurve L, IsIntegral Rw (U.map g.toRingHom) ↔ IsIntegral Rw U := by
      intro U
      constructor
      · rintro ⟨U2, hU2⟩
        refine ⟨U2.map gR.symm.toRingHom, ?_⟩
        apply WeierstrassCurve.map_injective (f := g.toRingHom) g.injective
        dsimp only
        rw [hU2]
        ext <;> simp [baseChange, gR, (hgal_int g.symm _).choose_spec]
      · rintro ⟨U1, hU1⟩
        refine ⟨U1.map gR.toRingHom, ?_⟩
        rw [hU1]
        ext <;> simp [baseChange, gR, hgR_spec]
    have hval_g : ∀ x : L,
        (IsDiscreteValuationRing.maximalIdeal Rw).valuation L (g x) =
          (IsDiscreteValuationRing.maximalIdeal Rw).valuation L x := by
      intro x
      obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := Rw) x
      rw [map_div₀, ← hgR_spec a, ← hgR_spec b, map_div₀, map_div₀]
      have hmem : ∀ r : Rw,
          (IsDiscreteValuationRing.maximalIdeal Rw).valuation L (algebraMap Rw L (gR r)) =
            (IsDiscreteValuationRing.maximalIdeal Rw).valuation L (algebraMap Rw L r) := by
        intro r
        by_cases hr : r = 0
        · simp [hr]
        obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible Rw
        obtain ⟨n, u, hu⟩ := IsDiscreteValuationRing.associated_pow_irreducible hr hϖ
        have hϖ2 : Irreducible (gR ϖ) := hϖ.map gR
        have hv1 : (IsDiscreteValuationRing.maximalIdeal Rw).valuation L (algebraMap Rw L ϖ) =
            WithZero.coe (Multiplicative.ofAdd (-1 : ℤ)) := by
          rw [IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap]
          exact IsDedekindDomain.HeightOneSpectrum.intValuation_singleton _ hϖ.ne_zero
            (by simpa [IsDiscreteValuationRing.maximalIdeal] using
              (IsDiscreteValuationRing.irreducible_iff_uniformizer ϖ).mp hϖ)
        have hv2 : (IsDiscreteValuationRing.maximalIdeal Rw).valuation L (algebraMap Rw L (gR ϖ)) =
            WithZero.coe (Multiplicative.ofAdd (-1 : ℤ)) := by
          rw [IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap]
          exact IsDedekindDomain.HeightOneSpectrum.intValuation_singleton _ hϖ2.ne_zero
            (by simpa [IsDiscreteValuationRing.maximalIdeal] using
              (IsDiscreteValuationRing.irreducible_iff_uniformizer (gR ϖ)).mp hϖ2)
        have hu1 : (IsDiscreteValuationRing.maximalIdeal Rw).valuation L (algebraMap Rw L u) = 1 := by
          rw [IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap,
            IsDedekindDomain.HeightOneSpectrum.intValuation_eq_one_iff]
          exact IsLocalRing.notMem_maximalIdeal.mpr u.isUnit
        have hu2 : (IsDiscreteValuationRing.maximalIdeal Rw).valuation L
            (algebraMap Rw L (gR u)) = 1 := by
          rw [IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap,
            IsDedekindDomain.HeightOneSpectrum.intValuation_eq_one_iff]
          exact IsLocalRing.notMem_maximalIdeal.mpr (u.isUnit.map gR.toRingHom)
        have h1 : (IsDiscreteValuationRing.maximalIdeal Rw).valuation L (algebraMap Rw L r) *
            (IsDiscreteValuationRing.maximalIdeal Rw).valuation L (algebraMap Rw L u) =
            (WithZero.coe (Multiplicative.ofAdd (-1 : ℤ))) ^ n := by
          rw [← map_mul, ← map_mul, hu, map_pow, map_pow, hv1]
        have h2 : (IsDiscreteValuationRing.maximalIdeal Rw).valuation L (algebraMap Rw L (gR r)) *
            (IsDiscreteValuationRing.maximalIdeal Rw).valuation L (algebraMap Rw L (gR u)) =
            (WithZero.coe (Multiplicative.ofAdd (-1 : ℤ))) ^ n := by
          rw [← map_mul, ← map_mul, ← map_mul, hu, map_pow, map_pow, map_pow, hv2]
        rw [hu1, mul_one] at h1; rw [hu2, mul_one] at h2; rw [h1, h2]
      exact congrArg₂ (· / ·) (hmem a) (hmem b)
    have hU2 : IsIntegral Rw (W1.map g.toRingHom) := (hint_g W1).mpr inferInstance
    refine ⟨⟨by simpa using hU2, ?_⟩⟩
    intro J hJ _
    let J1 : VariableChange L := J.map g.symm.toRingHom
    have hJ1_eq : (J1 • W1).map g.toRingHom = J • W1.map g.toRingHom := by
      rw [← map_variableChange]
      have : J1.map g.toRingHom = J := by ext <;> simp [J1]
      rw [this]
    have hJ1_int : IsIntegral Rw (J1 • W1) := (hint_g (J1 • W1)).mp (hJ1_eq.symm ▸ hJ)
    have hle1 := val_le_minimal Rw W1 J1
    have hle2 : (IsDiscreteValuationRing.maximalIdeal Rw).valuation L (J • W1.map g.toRingHom).Δ ≤
        (IsDiscreteValuationRing.maximalIdeal Rw).valuation L (W1.map g.toRingHom).Δ := by
      rw [← hJ1_eq, map_Δ, map_Δ]
      change (IsDiscreteValuationRing.maximalIdeal Rw).valuation L (g (J1 • W1).Δ) ≤
        (IsDiscreteValuationRing.maximalIdeal Rw).valuation L (g W1.Δ)
      rw [hval_g, hval_g]; exact hle1
    let : IsIntegral Rw (J • W1.map g.toRingHom) := hJ
    change (valuation_Δ_aux Rw (J • W1.map g.toRingHom)).val ≤
      (valuation_Δ_aux Rw ((1 : VariableChange L) • W1.map g.toRingHom)).val
    rw [one_smul]
    simpa only [valuation_Δ_aux_eq_of_isIntegral] using hle2
  let D (g : L ≃ₐ[Kv] L) : VariableChange L := C1.map g.toRingHom * C1⁻¹
  have hD_smul (g : L ≃ₐ[Kv] L) : D g • W1 = W1.map g.toRingHom := by
    have hW_fix : (W⁄L).map g.toRingHom = W⁄L := by
      ext <;> simp [baseChange, AlgEquiv.commutes]
    simp only [D, W1, mul_smul, inv_smul_smul, ← map_variableChange, hW_fix]
  have hD_u (g : L ≃ₐ[Kv] L) : (D g).u = 1 := by
    apply Units.ext
    have hC1_inv : ((C1⁻¹).u : L) = (algebraMap Kv L a0)⁻¹ := by
      have h1 : ((C1⁻¹).u : L) * (C1.u : L) = 1 := by
        have h := congrArg (fun V : VariableChange L ↦ (V.u : L)) (inv_mul_cancel C1)
        simpa only [VariableChange.mul_def, VariableChange.one_def, Units.val_mul, Units.val_one] using h
      rw [hC1_u] at h1
      exact eq_inv_of_mul_eq_one_left h1
    simp only [D, VariableChange.mul_def, VariableChange.map_u, Units.val_mul, Units.val_one,
      Units.coe_map, MonoidHom.coe_coe, hC1_u, hC1_inv]
    change g (algebraMap Kv L a0) * (algebraMap Kv L a0)⁻¹ = 1
    rw [g.commutes, mul_inv_cancel₀ (by simpa using ha0)]
  have hD_lifts (g : L ≃ₐ[Kv] L) : ∃ D' : VariableChange Rw, D'.map (algebraMap Rw L) = D g := by
    have hW1_ell : W1.IsElliptic := by
      refine ⟨?_⟩
      dsimp only [W1]
      rw [variableChange_Δ]
      let : (W⁄L).IsElliptic := by unfold baseChange; infer_instance
      exact ((C1.u⁻¹ ^ 12).isUnit).mul (W⁄L).isUnit_Δ
    let : W1.IsElliptic := hW1_ell
    let : IsMinimal Rw (W1.map g.toRingHom) := hgW1_min g
    exact minimal_change_lifts Rw (D g) (hD_smul g)
  -- Step 3: Hilbert 90 averaging for `r` and `s`, then for `t`!
  obtain ⟨θ, hθ⟩ := htr
  have hD_cocycle (g h : L ≃ₐ[Kv] L) : D (g * h) = (D h).map g.toRingHom * D g := by
    simp only [D]
    have hmap_mul : (C1.map h.toRingHom * C1⁻¹).map g.toRingHom =
        C1.map (g * h).toRingHom * (C1⁻¹).map g.toRingHom := by
      rw [variableChange_map_mul]
      congr 1
    rw [hmap_mul, variableChange_map_inv, mul_assoc, inv_mul_cancel_left]
  have hDr_int (g : L ≃ₐ[Kv] L) : ∃ r : Rw, algebraMap Rw L r = (D g).r := by
    obtain ⟨D', hD'⟩ := hD_lifts g
    exact ⟨D'.r, by rw [← hD']; rfl⟩
  have hDs_int (g : L ≃ₐ[Kv] L) : ∃ s : Rw, algebraMap Rw L s = (D g).s := by
    obtain ⟨D', hD'⟩ := hD_lifts g
    exact ⟨D'.s, by rw [← hD']; rfl⟩
  have hDr_coc (g h : L ≃ₐ[Kv] L) : (D (g * h)).r = g (D h).r + (D g).r := by
    have := congrArg VariableChange.r (hD_cocycle g h)
    simpa [VariableChange.mul_def, hD_u] using this
  have hDs_coc (g h : L ≃ₐ[Kv] L) : (D (g * h)).s = g (D h).s + (D g).s := by
    have := congrArg VariableChange.s (hD_cocycle g h)
    simpa [VariableChange.mul_def, hD_u] using this
  let r1_R : Rw := ∑ h : L ≃ₐ[Kv] L, (hgal_int h θ).choose * (hDr_int h).choose
  let s1_R : Rw := ∑ h : L ≃ₐ[Kv] L, (hgal_int h θ).choose * (hDs_int h).choose
  let U1 : VariableChange Rw := ⟨1, r1_R, s1_R, 0⟩
  let C2 : VariableChange L := U1.map (algebraMap Rw L) * C1
  have hr1_fix (g : L ≃ₐ[Kv] L) : g (algebraMap Rw L r1_R) + (D g).r = algebraMap Rw L r1_R := by
    have hr1_val : algebraMap Rw L r1_R = ∑ h : L ≃ₐ[Kv] L, h (algebraMap Rw L θ) * (D h).r := by
      simp only [r1_R, map_sum, map_mul]
      apply Finset.sum_congr rfl; intro h _
      rw [(hgal_int h θ).choose_spec, (hDr_int h).choose_spec]
    rw [hr1_val, map_sum]
    have hsum1 : ∑ h : L ≃ₐ[Kv] L, g (h (algebraMap Rw L θ) * (D h).r) =
        ∑ h : L ≃ₐ[Kv] L, (g * h) (algebraMap Rw L θ) * ((D (g * h)).r - (D g).r) := by
      apply Finset.sum_congr rfl; intro h _
      rw [map_mul, hDr_coc g h, add_sub_cancel_right]; rfl
    rw [hsum1]
    have hsum2 : ∑ h : L ≃ₐ[Kv] L, (g * h) (algebraMap Rw L θ) * ((D (g * h)).r - (D g).r) =
        ∑ k : L ≃ₐ[Kv] L, k (algebraMap Rw L θ) * ((D k).r - (D g).r) :=
      Fintype.sum_equiv (Equiv.mulLeft g) _ _ fun _ ↦ rfl
    rw [hsum2]
    have hsum3 : ∑ k : L ≃ₐ[Kv] L, k (algebraMap Rw L θ) * ((D k).r - (D g).r) =
        (∑ k : L ≃ₐ[Kv] L, k (algebraMap Rw L θ) * (D k).r) -
          (∑ k : L ≃ₐ[Kv] L, k (algebraMap Rw L θ)) * (D g).r := by
      simp only [mul_sub, Finset.sum_sub_distrib, Finset.sum_mul]
    rw [hsum3, hθ, one_mul]
    ring
  have hs1_fix (g : L ≃ₐ[Kv] L) : g (algebraMap Rw L s1_R) + (D g).s = algebraMap Rw L s1_R := by
    have hs1_val : algebraMap Rw L s1_R = ∑ h : L ≃ₐ[Kv] L, h (algebraMap Rw L θ) * (D h).s := by
      simp only [s1_R, map_sum, map_mul]
      apply Finset.sum_congr rfl; intro h _
      rw [(hgal_int h θ).choose_spec, (hDs_int h).choose_spec]
    rw [hs1_val, map_sum]
    have hsum1 : ∑ h : L ≃ₐ[Kv] L, g (h (algebraMap Rw L θ) * (D h).s) =
        ∑ h : L ≃ₐ[Kv] L, (g * h) (algebraMap Rw L θ) * ((D (g * h)).s - (D g).s) := by
      apply Finset.sum_congr rfl; intro h _
      rw [map_mul, hDs_coc g h, add_sub_cancel_right]; rfl
    rw [hsum1]
    have hsum2 : ∑ h : L ≃ₐ[Kv] L, (g * h) (algebraMap Rw L θ) * ((D (g * h)).s - (D g).s) =
        ∑ k : L ≃ₐ[Kv] L, k (algebraMap Rw L θ) * ((D k).s - (D g).s) :=
      Fintype.sum_equiv (Equiv.mulLeft g) _ _ fun _ ↦ rfl
    rw [hsum2]
    have hsum3 : ∑ k : L ≃ₐ[Kv] L, k (algebraMap Rw L θ) * ((D k).s - (D g).s) =
        (∑ k : L ≃ₐ[Kv] L, k (algebraMap Rw L θ) * (D k).s) -
          (∑ k : L ≃ₐ[Kv] L, k (algebraMap Rw L θ)) * (D g).s := by
      simp only [mul_sub, Finset.sum_sub_distrib, Finset.sum_mul]
    rw [hsum3, hθ, one_mul]
    ring
  -- Now `D2 g := g(C2) * C2⁻¹` has `u = 1, r = 0, s = 0` and `t ∈ Rw`!
  let D2 (g : L ≃ₐ[Kv] L) : VariableChange L := C2.map g.toRingHom * C2⁻¹
  have hD2_eq (g : L ≃ₐ[Kv] L) :
      D2 g = (U1.map (algebraMap Rw L)).map g.toRingHom * D g * (U1.map (algebraMap Rw L))⁻¹ := by
    simp only [D2, C2, D, variableChange_map_mul, mul_inv_rev, mul_assoc]
  have hU1_inv : (U1.map (algebraMap Rw L))⁻¹ =
      ⟨1, -algebraMap Rw L r1_R, -algebraMap Rw L s1_R,
        algebraMap Rw L r1_R * algebraMap Rw L s1_R⟩ := by
    apply inv_eq_of_mul_eq_one_right
    ext <;> simp [U1, VariableChange.mul_def, VariableChange.one_def]
  have hD2_u (g : L ≃ₐ[Kv] L) : (D2 g).u = 1 := by
    rw [hD2_eq, hU1_inv]; apply Units.ext
    simp [U1, VariableChange.mul_def, hD_u]
  have hD2_r (g : L ≃ₐ[Kv] L) : (D2 g).r = 0 := by
    rw [hD2_eq, hU1_inv]
    simp only [U1, VariableChange.mul_def, VariableChange.map_u, VariableChange.map_r, hD_u,
      Units.val_one, one_pow, one_mul, mul_one]
    change g (algebraMap Rw L r1_R) + (D g).r + -algebraMap Rw L r1_R = 0
    linear_combination hr1_fix g
  have hD2_s (g : L ≃ₐ[Kv] L) : (D2 g).s = 0 := by
    rw [hD2_eq, hU1_inv]
    simp only [U1, VariableChange.mul_def, VariableChange.map_u, VariableChange.map_s, hD_u,
      Units.val_one, one_mul, mul_one]
    change g (algebraMap Rw L s1_R) + (D g).s + -algebraMap Rw L s1_R = 0
    linear_combination hs1_fix g
  have hD2_t_int (g : L ≃ₐ[Kv] L) : ∃ t : Rw, algebraMap Rw L t = (D2 g).t := by
    obtain ⟨D', hD'⟩ := hD_lifts g
    obtain ⟨r', hr'⟩ := hgal_int g r1_R
    obtain ⟨s', hs'⟩ := hgal_int g s1_R
    let U1g : VariableChange Rw := ⟨1, r', s', 0⟩
    let D2' : VariableChange Rw := U1g * D' * U1⁻¹
    refine ⟨D2'.t, ?_⟩
    have hmap : D2'.map (algebraMap Rw L) = D2 g := by
      rw [hD2_eq]
      simp only [D2', variableChange_map_mul, variableChange_map_inv, hD']
      congr 2
      ext <;> simp [U1g, U1, hr', hs']
    rw [← hmap]; rfl
  have hD2_coc (g h : L ≃ₐ[Kv] L) : (D2 (g * h)).t = g (D2 h).t + (D2 g).t := by
    have hc : D2 (g * h) = (D2 h).map g.toRingHom * D2 g := by
      simp only [D2]
      have hmap_mul : (C2.map h.toRingHom * C2⁻¹).map g.toRingHom =
          C2.map (g * h).toRingHom * (C2⁻¹).map g.toRingHom := by
        rw [variableChange_map_mul]; congr 1
      rw [hmap_mul, variableChange_map_inv, mul_assoc, inv_mul_cancel_left]
    have := congrArg VariableChange.t hc
    simpa [VariableChange.mul_def, hD2_u, hD2_r, hD2_s] using this
  let t1_R : Rw := ∑ h : L ≃ₐ[Kv] L, (hgal_int h θ).choose * (hD2_t_int h).choose
  let U2 : VariableChange Rw := ⟨1, 0, 0, t1_R⟩
  let C3 : VariableChange L := U2.map (algebraMap Rw L) * C2
  have ht1_fix (g : L ≃ₐ[Kv] L) : g (algebraMap Rw L t1_R) + (D2 g).t = algebraMap Rw L t1_R := by
    have ht1_val : algebraMap Rw L t1_R = ∑ h : L ≃ₐ[Kv] L, h (algebraMap Rw L θ) * (D2 h).t := by
      simp only [t1_R, map_sum, map_mul]
      apply Finset.sum_congr rfl; intro h _
      rw [(hgal_int h θ).choose_spec, (hD2_t_int h).choose_spec]
    rw [ht1_val, map_sum]
    have hsum1 : ∑ h : L ≃ₐ[Kv] L, g (h (algebraMap Rw L θ) * (D2 h).t) =
        ∑ h : L ≃ₐ[Kv] L, (g * h) (algebraMap Rw L θ) * ((D2 (g * h)).t - (D2 g).t) := by
      apply Finset.sum_congr rfl; intro h _
      rw [map_mul, hD2_coc g h, add_sub_cancel_right]; rfl
    rw [hsum1]
    have hsum2 : ∑ h : L ≃ₐ[Kv] L, (g * h) (algebraMap Rw L θ) * ((D2 (g * h)).t - (D2 g).t) =
        ∑ k : L ≃ₐ[Kv] L, k (algebraMap Rw L θ) * ((D2 k).t - (D2 g).t) :=
      Fintype.sum_equiv (Equiv.mulLeft g) _ _ fun _ ↦ rfl
    rw [hsum2]
    have hsum3 : ∑ k : L ≃ₐ[Kv] L, k (algebraMap Rw L θ) * ((D2 k).t - (D2 g).t) =
        (∑ k : L ≃ₐ[Kv] L, k (algebraMap Rw L θ) * (D2 k).t) -
          (∑ k : L ≃ₐ[Kv] L, k (algebraMap Rw L θ)) * (D2 g).t := by
      simp only [mul_sub, Finset.sum_sub_distrib, Finset.sum_mul]
    rw [hsum3, hθ, one_mul]
    ring
  -- Now `g(C3) = C3` for all `g : Gal(L/Kv)`!
  have hC3_fix (g : L ≃ₐ[Kv] L) : C3.map g.toRingHom = C3 := by
    have hU2_inv : (U2.map (algebraMap Rw L))⁻¹ = ⟨1, 0, 0, -algebraMap Rw L t1_R⟩ := by
      apply inv_eq_of_mul_eq_one_right
      ext <;> simp [U2, VariableChange.mul_def, VariableChange.one_def]
    have hD3 : C3.map g.toRingHom * C3⁻¹ = 1 := by
      have heq : C3.map g.toRingHom * C3⁻¹ =
          (U2.map (algebraMap Rw L)).map g.toRingHom * D2 g * (U2.map (algebraMap Rw L))⁻¹ := by
        simp only [C3, D2, variableChange_map_mul, mul_inv_rev, mul_assoc]
      rw [heq, hU2_inv]
      ext
      · simp [U2, VariableChange.mul_def, VariableChange.one_def, hD2_u]
      · simp [U2, VariableChange.mul_def, VariableChange.one_def, hD2_u, hD2_r]
      · simp [U2, VariableChange.mul_def, VariableChange.one_def, hD2_u, hD2_s]
      · simp only [U2, VariableChange.mul_def, VariableChange.one_def, VariableChange.map_u,
          VariableChange.map_r, VariableChange.map_s, VariableChange.map_t, hD2_u, hD2_r, hD2_s,
          Units.val_one, one_pow, one_mul, mul_one, mul_zero, add_zero]
        change g (algebraMap Rw L t1_R) + (D2 g).t + -algebraMap Rw L t1_R = 0
        linear_combination ht1_fix g
    calc C3.map g.toRingHom = C3.map g.toRingHom * C3⁻¹ * C3 := by rw [mul_assoc, inv_mul_cancel, mul_one]
      _ = C3 := by rw [hD3, one_mul]
  -- By Galois theory, every entry of `C3` lies in `Kv`!
  have hmemK (x : L) (hx : ∀ g : L ≃ₐ[Kv] L, g x = x) : ∃ y : Kv, algebraMap Kv L y = x := by
    have hmem : x ∈ IntermediateField.fixedField (⊤ : Subgroup (L ≃ₐ[Kv] L)) := fun ⟨g, _⟩ ↦ hx g
    rw [IsGalois.fixedField_top] at hmem
    exact IntermediateField.mem_bot.mp hmem
  obtain ⟨uK, huK⟩ := hmemK (C3.u : L) fun g ↦ by
    have := congrArg (fun V : VariableChange L ↦ (V.u : L)) (hC3_fix g); simpa using this
  obtain ⟨rK, hrK⟩ := hmemK C3.r fun g ↦ by
    have := congrArg VariableChange.r (hC3_fix g); simpa using this
  obtain ⟨sK, hsK⟩ := hmemK C3.s fun g ↦ by
    have := congrArg VariableChange.s (hC3_fix g); simpa using this
  obtain ⟨tK, htK⟩ := hmemK C3.t fun g ↦ by
    have := congrArg VariableChange.t (hC3_fix g); simpa using this
  have huK0 : uK ≠ 0 := fun h0 ↦ Units.ne_zero C3.u (by rw [← huK, h0, map_zero])
  refine ⟨⟨Units.mk0 uK huK0, rK, sK, tK⟩, U2 * U1 * U0, ?_⟩
  have hC3_eq : C3 = (U2 * U1 * U0).map (algebraMap Rw L) * C := by
    simp only [C3, C2, C1, variableChange_map_mul, mul_assoc]
  rw [← hC3_eq]
  ext
  · simp [huK]
  · simp [hrK]
  · simp [hsK]
  · simp [htK]

end TwistAndDescent

section PotentialMultiplicative

/-- Explicit variable change putting any Weierstrass curve over a characteristic-zero field into
the short Weierstrass form `⟨0, 0, 0, -27 * W.c₄, -54 * W.c₆⟩`. -/
private noncomputable def toShortChange {K : Type*} [Field K] [CharZero K]
    (W : WeierstrassCurve K) : VariableChange K :=
  ⟨Units.mk0 (6 : K)⁻¹ (inv_ne_zero (by norm_num)),
    -W.b₂ / 12, -W.a₁ / 2, (W.a₁ * W.b₂ - 12 * W.a₃) / 24⟩

private lemma toShortChange_smul {K : Type*} [Field K] [CharZero K]
    (W : WeierstrassCurve K) :
    toShortChange W • W = ⟨0, 0, 0, -27 * W.c₄, -54 * W.c₆⟩ := by
  ext
  · simp only [toShortChange, variableChange_a₁, Units.val_inv_eq_inv_val, Units.val_mk0, inv_inv]
    ring
  · simp only [toShortChange, variableChange_a₂, b₂, Units.val_inv_eq_inv_val, Units.val_mk0,
      inv_inv]
    ring
  · simp only [toShortChange, variableChange_a₃, Units.val_inv_eq_inv_val, Units.val_mk0, inv_inv]
    ring
  · simp only [toShortChange, variableChange_a₄, c₄, b₂, b₄, Units.val_inv_eq_inv_val,
      Units.val_mk0, inv_inv]
    ring
  · simp only [toShortChange, variableChange_a₆, c₆, b₂, b₄, b₆, Units.val_inv_eq_inv_val,
      Units.val_mk0, inv_inv]
    ring

private lemma exists_variableChange_of_c4_c6 {K : Type*} [Field K] [CharZero K]
    (W₁ W₂ : WeierstrassCurve K) (u : Kˣ)
    (hc4 : W₂.c₄ = (u : K) ^ 4 * W₁.c₄) (hc6 : W₂.c₆ = (u : K) ^ 6 * W₁.c₆) :
    ∃ C : VariableChange K, C • W₁ = W₂ := by
  refine ⟨(toShortChange W₂)⁻¹ * ⟨u⁻¹, 0, 0, 0⟩ * toShortChange W₁, ?_⟩
  rw [mul_smul, mul_smul, toShortChange_smul, inv_smul_eq_iff, toShortChange_smul]
  ext
  · simp [variableChange_a₁]
  · simp [variableChange_a₂]
  · simp [variableChange_a₃]
  · simp only [variableChange_a₄, hc4, inv_inv]
    ring
  · simp only [variableChange_a₆, hc6, inv_inv]
    ring

/-- The unramified square-class subgroup of `Kvˣ`: elements `γ` whose square class contains a
unit of the form `a ^ 2 + 4 * b` with `a, b ∈ Rv`. Works uniformly in all residue characteristics
including `2` and `3`. -/
private def IsUnramifiedSquareClass (Rv : Type*) [CommRing Rv] {Kv : Type*} [Field Kv]
    [Algebra Rv Kv] (γ : Kv) : Prop :=
  ∃ (c : Kv) (a b : Rv), c ≠ 0 ∧ c ^ 2 * γ = algebraMap Rv Kv (a ^ 2 + 4 * b) ∧
    IsUnit (a ^ 2 + 4 * b)

private lemma isUnramifiedSquareClass_of_isSquare {Rv Kv : Type*} [CommRing Rv] [Field Kv]
    [Algebra Rv Kv] {γ : Kv} (hγ : γ ≠ 0) (hsq : IsSquare γ) :
    IsUnramifiedSquareClass Rv γ := by
  obtain ⟨δ, rfl⟩ := hsq
  have hδ : δ ≠ 0 := fun h ↦ hγ (by simp [h])
  refine ⟨δ⁻¹, 1, 0, inv_ne_zero hδ, ?_, by simp⟩
  simp only [one_pow, mul_zero, add_zero, map_one]
  field_simp

private lemma isUnramifiedSquareClass_mul {Rv Kv : Type*} [CommRing Rv] [Field Kv]
    [Algebra Rv Kv] {γ₁ γ₂ : Kv}
    (h₁ : IsUnramifiedSquareClass Rv γ₁) (h₂ : IsUnramifiedSquareClass Rv γ₂) :
    IsUnramifiedSquareClass Rv (γ₁ * γ₂) := by
  obtain ⟨c₁, a₁, b₁, hc₁, heq₁, hu₁⟩ := h₁
  obtain ⟨c₂, a₂, b₂, hc₂, heq₂, hu₂⟩ := h₂
  have hid : (a₁ * a₂) ^ 2 + 4 * (a₁ ^ 2 * b₂ + a₂ ^ 2 * b₁ + 4 * b₁ * b₂) =
      (a₁ ^ 2 + 4 * b₁) * (a₂ ^ 2 + 4 * b₂) := by ring
  refine ⟨c₁ * c₂, a₁ * a₂, a₁ ^ 2 * b₂ + a₂ ^ 2 * b₁ + 4 * b₁ * b₂, mul_ne_zero hc₁ hc₂, ?_, ?_⟩
  · rw [hid, map_mul, ← heq₁, ← heq₂]; ring
  · rw [hid]; exact hu₁.mul hu₂

private lemma isUnramifiedSquareClass_inv {Rv Kv : Type*} [CommRing Rv] [Field Kv]
    [Algebra Rv Kv] {γ : Kv} (h : IsUnramifiedSquareClass Rv γ) :
    IsUnramifiedSquareClass Rv γ⁻¹ := by
  obtain ⟨c, a, b, hc, heq, hu⟩ := h
  have hγ : γ ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at heq
    have hu0 : IsUnit (algebraMap Rv Kv (a ^ 2 + 4 * b)) := hu.map (algebraMap Rv Kv)
    rw [← heq] at hu0
    exact not_isUnit_zero hu0
  refine ⟨c * γ, a, b, mul_ne_zero hc hγ, ?_, hu⟩
  rw [← heq]; field_simp

private lemma isUnramifiedSquareClass_mul_sq {Rv Kv : Type*} [CommRing Rv] [Field Kv]
    [Algebra Rv Kv] {γ c : Kv} (hc : c ≠ 0) :
    IsUnramifiedSquareClass Rv (c ^ 2 * γ) ↔ IsUnramifiedSquareClass Rv γ := by
  constructor
  · rintro ⟨d, a, b, hd, heq, hu⟩
    exact ⟨d * c, a, b, mul_ne_zero hd hc, by rw [← heq]; ring, hu⟩
  · rintro ⟨d, a, b, hd, heq, hu⟩
    exact ⟨d * c⁻¹, a, b, mul_ne_zero hd (inv_ne_zero hc), by rw [← heq]; field_simp, hu⟩

/-- Clean unit extraction from `IsUnit (x ^ 2)`. -/
private lemma isUnit_of_sq_isUnit {R : Type*} [CommRing R] {x : R} (h : IsUnit (x ^ 2)) :
    IsUnit x := by
  rw [sq] at h
  exact isUnit_of_mul_isUnit_left h

/-- In a DVR `R` with fraction field `K`, any element `x ∈ K` with `v(x) ≤ 1` lies in `R`. -/
private lemma exists_algebraMap_of_val_le_one
    {R K : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [Field K] [Algebra R K] [IsFractionRing R K] {x : K}
    (hx : (IsDiscreteValuationRing.maximalIdeal R).valuation K x ≤ 1) :
    ∃ r : R, algebraMap R K r = x := by
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := R) x
  by_cases ha : a = 0
  · exact ⟨0, by simp [ha]⟩
  have hb0 : b ≠ 0 := nonZeroDivisors.ne_zero hb
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible R
  obtain ⟨m, ua, hua⟩ := IsDiscreteValuationRing.associated_pow_irreducible ha hϖ
  obtain ⟨n, ub, hub⟩ := IsDiscreteValuationRing.associated_pow_irreducible hb0 hϖ
  have hval_pow (r : R) (k : ℕ) (u : Rˣ) (hr : Associated (ϖ ^ k) r) :
      (IsDiscreteValuationRing.maximalIdeal R).valuation K (algebraMap R K r) =
        (WithZero.coe (Multiplicative.ofAdd (-1 : ℤ))) ^ k := by
    obtain ⟨u', hu'⟩ := hr
    have hϖv : (IsDiscreteValuationRing.maximalIdeal R).valuation K (algebraMap R K ϖ) =
        WithZero.coe (Multiplicative.ofAdd (-1 : ℤ)) := by
      rw [IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap]
      exact IsDedekindDomain.HeightOneSpectrum.intValuation_singleton _ hϖ.ne_zero
        (by simpa [IsDiscreteValuationRing.maximalIdeal] using
          (IsDiscreteValuationRing.irreducible_iff_uniformizer ϖ).mp hϖ)
    have huv : (IsDiscreteValuationRing.maximalIdeal R).valuation K (algebraMap R K u') = 1 := by
      rw [IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap,
        IsDedekindDomain.HeightOneSpectrum.intValuation_eq_one_iff]
      exact IsLocalRing.notMem_maximalIdeal.mpr u'.isUnit
    rw [← hu', map_mul, map_pow, map_mul, map_pow, hϖv, huv, mul_one]
  have hvm : (IsDiscreteValuationRing.maximalIdeal R).valuation K (algebraMap R K a) =
      (WithZero.coe (Multiplicative.ofAdd (-1 : ℤ))) ^ m :=
    hval_pow a m ua ⟨ua⁻¹, by
      have : ϖ ^ m * (ua⁻¹ : Rˣ) = a * (ua : R) * (ua⁻¹ : Rˣ) := by rw [← hua]
      simpa [mul_assoc] using this⟩
  have hvn : (IsDiscreteValuationRing.maximalIdeal R).valuation K (algebraMap R K b) =
      (WithZero.coe (Multiplicative.ofAdd (-1 : ℤ))) ^ n :=
    hval_pow b n ub ⟨ub⁻¹, by
      have : ϖ ^ n * (ub⁻¹ : Rˣ) = b * (ub : R) * (ub⁻¹ : Rˣ) := by rw [← hub]
      simpa [mul_assoc] using this⟩
  rw [map_div₀, hvm, hvn] at hx
  have hle : n ≤ m := by
    have hle1 : (WithZero.coe (Multiplicative.ofAdd (-1 : ℤ))) ^ m ≤
        (WithZero.coe (Multiplicative.ofAdd (-1 : ℤ))) ^ n := by
      have hpos : (0 : WithZero (Multiplicative ℤ)) <
          (WithZero.coe (Multiplicative.ofAdd (-1 : ℤ))) ^ n := by
        rw [← WithZero.coe_pow]; exact WithZero.zero_lt_coe _
      exact (div_le_one₀ hpos).mp hx
    rw [← WithZero.coe_pow, ← WithZero.coe_pow, WithZero.coe_le_coe,
      ← ofAdd_nsmul, ← ofAdd_nsmul, Multiplicative.ofAdd_le] at hle1
    have hle2 : -(m : ℤ) ≤ -(n : ℤ) := by simpa [nsmul_eq_mul] using hle1
    omega
  refine ⟨ϖ ^ (m - n) * (ub : R) * (ua⁻¹ : Rˣ), ?_⟩
  have hmul : algebraMap R K b * algebraMap R K (ϖ ^ (m - n) * (ub : R) * (ua⁻¹ : Rˣ)) =
      algebraMap R K a := by
    rw [← map_mul]; congr 1
    have h1 : b * (ϖ ^ (m - n) * (ub : R) * (ua⁻¹ : Rˣ)) =
        (b * (ub : R)) * ϖ ^ (m - n) * (ua⁻¹ : Rˣ) := by ring
    rw [h1, hub, ← pow_add, Nat.add_sub_of_le hle, ← hua, mul_assoc, Units.mul_inv, mul_one]
  have hbK : algebraMap R K b ≠ 0 := by
    intro h0; exact hb0 (IsFractionRing.injective R K (by simpa using h0))
  rw [eq_div_iff hbK, mul_comm]; exact hmul

/-- Any Henselian DVR (in fact, any local ring where `w^2 + w = z` is solvable for `z ∈ 𝔪`)
makes every `1 + 4 * z` (`z ∈ 𝔪`) a square unit. Works in all residue characteristics,
including `2`. -/
private lemma isSquare_one_add_four_mul' {Rv : Type*} [CommRing Rv] [IsLocalRing Rv]
    (hhensel : ∀ z : Rv, z ∈ IsLocalRing.maximalIdeal Rv → ∃ w : Rv, w ^ 2 + w = z)
    {z : Rv} (hz : z ∈ IsLocalRing.maximalIdeal Rv) :
    ∃ s : Rvˣ, (s : Rv) ^ 2 = 1 + 4 * z := by
  obtain ⟨w, hw⟩ := hhensel z hz
  have hsq : (1 + 2 * w) ^ 2 = 1 + 4 * z := by linear_combination 4 * hw
  have hu1 : IsUnit (1 + 4 * z) := by
    rw [← IsLocalRing.notMem_maximalIdeal]
    intro hmem
    have h4z : 4 * z ∈ IsLocalRing.maximalIdeal Rv := Ideal.mul_mem_left _ 4 hz
    have h1 : (1 : Rv) ∈ IsLocalRing.maximalIdeal Rv := by
      simpa using Ideal.sub_mem _ hmem h4z
    exact IsLocalRing.notMem_maximalIdeal.mpr isUnit_one h1
  exact ⟨(isUnit_of_sq_isUnit (hsq ▸ hu1)).unit, hsq⟩

/-- Exact discriminant identity for `nodePoly`: `(a₁ c₄)² + 4 c₄ (54 b₆ - 3 b₂ b₄ + a₂ c₄) = -c₄ c₆`. -/
private lemma nodePoly_disc_identity {R : Type*} [CommRing R] (W : WeierstrassCurve R) :
    (W.a₁ * W.c₄) ^ 2 + 4 * (W.c₄ * (54 * W.b₆ - 3 * W.b₂ * W.b₄ + W.a₂ * W.c₄)) =
      -(W.c₄ * W.c₆) := by
  simp only [c₄, c₆, b₂, b₄, b₆]
  ring

/-- Universal identity `c₄³ - c₆² = 1728 Δ`. -/
private lemma c4_cube_sub_c6_sq {R : Type*} [CommRing R] (W : WeierstrassCurve R) :
    W.c₄ ^ 3 - W.c₆ ^ 2 = 1728 * W.Δ := by
  simp only [c₄, c₆, Δ, b₂, b₄, b₆, b₈]
  ring

/-- Exact local Euler polynomial classification for ALL curves with `v(Δ) < v(c₄³)`
(i.e. non-integral `j`-invariant, potential multiplicative reduction), valid in ALL residue
characteristics including `2` and `3`. -/
private theorem localPolynomial_of_val_j_gt_one
    {Rv Kv : Type*} [CommRing Rv] [IsDomain Rv] [IsDiscreteValuationRing Rv]
    [Field Kv] [CharZero Kv] [Algebra Rv Kv] [IsFractionRing Rv Kv]
    (hhensel : ∀ z : Rv, z ∈ IsLocalRing.maximalIdeal Rv → ∃ w : Rv, w ^ 2 + w = z)
    (E : WeierstrassCurve Kv) [E.IsElliptic]
    (hj : (IsDiscreteValuationRing.maximalIdeal Rv).valuation Kv E.Δ <
      (IsDiscreteValuationRing.maximalIdeal Rv).valuation Kv (E.c₄ ^ 3)) :
    let γ := -E.c₆ / E.c₄
    γ ≠ 0 ∧
      (IsSquare γ → E.localPolynomial Rv = 1 - X) ∧
      (¬ IsSquare γ → IsUnramifiedSquareClass Rv γ → E.localPolynomial Rv = 1 + X) ∧
      (¬ IsUnramifiedSquareClass Rv γ → E.localPolynomial Rv = 1) := by
  classical
  set v := (IsDiscreteValuationRing.maximalIdeal Rv).valuation Kv
  have hΔ0 : E.Δ ≠ 0 := E.isUnit_Δ.ne_zero
  have hvΔ_pos : 0 < v E.Δ := zero_lt_iff.mpr ((Valuation.ne_zero_iff v).mpr hΔ0)
  have hc4_0 : E.c₄ ≠ 0 := by
    intro h0
    rw [h0, zero_pow (by norm_num), map_zero] at hj
    exact not_lt_of_ge zero_le (hvΔ_pos.trans hj)
  have hv1728 : v (1728 : Kv) ≤ 1 := by
    have h1728 : (1728 : Kv) = algebraMap Rv Kv (1728 : Rv) := by rw [map_ofNat]
    rw [h1728, IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap]
    exact IsDedekindDomain.HeightOneSpectrum.intValuation_le_one _ _
  have hv1728Δ : v (1728 * E.Δ) < v (E.c₄ ^ 3) := by
    rw [map_mul]
    calc v 1728 * v E.Δ ≤ 1 * v E.Δ := mul_le_mul_of_nonneg_right hv1728 zero_le
      _ = v E.Δ := one_mul _
      _ < v (E.c₄ ^ 3) := hj
  have hvc6_sq : v (E.c₆ ^ 2) = v (E.c₄ ^ 3) := by
    have heq : E.c₆ ^ 2 = E.c₄ ^ 3 - 1728 * E.Δ := by linear_combination -c4_cube_sub_c6_sq E
    rw [heq, Valuation.map_sub_eq_of_lt_left _ hv1728Δ]
  have hc6_0 : E.c₆ ≠ 0 := by
    intro h0
    rw [h0, zero_pow (by norm_num), map_zero] at hvc6_sq
    exact ne_of_gt (hvΔ_pos.trans hj) hvc6_sq.symm
  have hγ0 : -E.c₆ / E.c₄ ≠ 0 := div_ne_zero (neg_ne_zero.mpr hc6_0) hc4_0
  -- Define `t = E.Δ / E.c₆²`, which satisfies `v(t) < 1` (hence `t ∈ 𝔪_v`) and `1 + 1728 t = c₄³/c₆²`.
  have hvt_lt : v (E.Δ / E.c₆ ^ 2) < 1 := by
    rw [map_div₀, hvc6_sq]
    exact (div_lt_one₀ (hvΔ_pos.trans hj)).mpr hj
  have ht_le : v (E.Δ / E.c₆ ^ 2) ≤ 1 := le_of_lt hvt_lt
  obtain ⟨tR, htR⟩ := exists_algebraMap_of_val_le_one ht_le
  have htR_mem : tR ∈ IsLocalRing.maximalIdeal Rv := by
    change tR ∈ (IsDiscreteValuationRing.maximalIdeal Rv).asIdeal
    rw [← IsDedekindDomain.HeightOneSpectrum.intValuation_lt_one_iff_mem
      (IsDiscreteValuationRing.maximalIdeal Rv),
      ← IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap (K := Kv)]
    change v (algebraMap Rv Kv tR) < 1
    rw [htR]
    exact hvt_lt
  have h1_1728t : (1 : Kv) + 1728 * algebraMap Rv Kv tR = E.c₄ ^ 3 / E.c₆ ^ 2 := by
    rw [htR]
    have hc6_sq0 : E.c₆ ^ 2 ≠ 0 := pow_ne_zero 2 hc6_0
    field_simp
    linear_combination -c4_cube_sub_c6_sq E
  -- Helper: from any `(c, a, b)` witnessing `IsUnramifiedSquareClass Rv γ`, build the minimal
  -- integral model `W_{a,b} = ⟨a, b, 0, -36 u² tR, -u³ tR⟩` isomorphic to `E`!
  have hmodel (c : Kv) (a b : Rv) (hc : c ≠ 0)
      (heq : c ^ 2 * (-E.c₆ / E.c₄) = algebraMap Rv Kv (a ^ 2 + 4 * b))
      (hu : IsUnit (a ^ 2 + 4 * b)) :
      let u := a ^ 2 + 4 * b
      let Wab : WeierstrassCurve Rv := ⟨a, b, 0, -36 * u ^ 2 * tR, -u ^ 3 * tR⟩
      E.localPolynomial Rv = fiberPoly (Wab.map (IsLocalRing.residue Rv)) := by
    intro u Wab
    have hWab_c4_R : Wab.c₄ = u ^ 2 * (1 + 1728 * tR) := by
      simp only [Wab, c₄, b₂, b₄, u]; ring
    have hWab_c6_R : Wab.c₆ = -u ^ 3 * (1 + 1728 * tR) := by
      simp only [Wab, c₆, b₂, b₄, b₆, u]; ring
    have hWab_c4 : (Wab⁄Kv).c₄ = c ^ 4 * E.c₄ := by
      have h1 : (Wab⁄Kv).c₄ = (algebraMap Rv Kv u) ^ 2 * (1 + 1728 * algebraMap Rv Kv tR) := by
        rw [baseChange, map_c₄, hWab_c4_R]; simp [map_ofNat]
      rw [h1, h1_1728t, ← heq]
      field_simp
    have hWab_c6 : (Wab⁄Kv).c₆ = c ^ 6 * E.c₆ := by
      have h1 : (Wab⁄Kv).c₆ = -(algebraMap Rv Kv u) ^ 3 * (1 + 1728 * algebraMap Rv Kv tR) := by
        rw [baseChange, map_c₆, hWab_c6_R]; simp [map_ofNat]
      rw [h1, h1_1728t, ← heq]
      field_simp
    obtain ⟨C, hC⟩ := exists_variableChange_of_c4_c6 E (Wab⁄Kv) (Units.mk0 c hc)
      (by simpa using hWab_c4) (by simpa using hWab_c6)
    have hWab_ell : (Wab⁄Kv).IsElliptic := by
      rw [← hC]; infer_instance
    have hWab_int : IsIntegral Rv (Wab⁄Kv) := ⟨Wab, rfl⟩
    have hv_c4 : v (Wab⁄Kv).c₄ = 1 := by
      have h1 : (Wab⁄Kv).c₄ = algebraMap Rv Kv (u ^ 2 * (1 + 1728 * tR)) := by
        rw [baseChange, map_c₄, hWab_c4_R]
      rw [h1, IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap,
        IsDedekindDomain.HeightOneSpectrum.intValuation_eq_one_iff]
      apply IsLocalRing.notMem_maximalIdeal.mpr
      refine (hu.pow 2).mul ?_
      rw [← IsLocalRing.notMem_maximalIdeal]
      intro hmem
      have h1728t : 1728 * tR ∈ IsLocalRing.maximalIdeal Rv := Ideal.mul_mem_left _ 1728 htR_mem
      exact IsLocalRing.notMem_maximalIdeal.mpr (isUnit_one (M := Rv))
        (by simpa using Ideal.sub_mem _ hmem h1728t)
    let : (Wab⁄Kv).IsElliptic := hWab_ell
    let : IsIntegral Rv (Wab⁄Kv) := hWab_int
    have hWab_min : IsMinimal Rv (Wab⁄Kv) := isMinimal_of_val_c4_eq_one Rv (Wab⁄Kv) hv_c4
    rw [← localPolynomial_change Rv E C, hC]
    have hloc := localPolynomial_eq_fiber_of_isMinimal Rv (Wab⁄Kv)
    have hred : (Wab⁄Kv).reduction Rv = Wab.map (IsLocalRing.residue Rv) := by
      have hint_eq : (Wab⁄Kv).integralModel Rv = Wab := by
        apply WeierstrassCurve.map_injective (f := algebraMap Rv Kv) (IsFractionRing.injective Rv Kv)
        exact baseChange_integralModel_eq Rv (Wab⁄Kv)
      change ((Wab⁄Kv).integralModel Rv).map (IsLocalRing.residue Rv) = _
      rw [hint_eq]
    rwa [hred] at hloc
  refine ⟨hγ0, ?_, ?_, ?_⟩
  · -- Case A: `IsSquare γ` → `localPolynomial = 1 - X`
    intro hsq
    obtain ⟨δ, hδ_eq⟩ := hsq
    have hδ : δ ≠ 0 := fun h ↦ hγ0 (by rw [hδ_eq, h, mul_zero])
    have heq : δ⁻¹ ^ 2 * (-E.c₆ / E.c₄) = algebraMap Rv Kv (1 ^ 2 + 4 * 0) := by
      rw [hδ_eq]; simp only [one_pow, mul_zero, add_zero, map_one]; field_simp
    have hfp := hmodel δ⁻¹ 1 0 (inv_ne_zero hδ) heq (by simp)
    rw [hfp]
    set π := IsLocalRing.residue Rv
    have ht0 : π tR = 0 := (IsLocalRing.residue_eq_zero_iff _).mpr htR_mem
    set Wbar : WeierstrassCurve (IsLocalRing.ResidueField Rv) :=
      (⟨1, 0, 0, -36 * (1 ^ 2 + 4 * 0) ^ 2 * tR, -(1 ^ 2 + 4 * 0) ^ 3 * tR⟩ : WeierstrassCurve Rv).map π
    have hWbar : Wbar = ⟨1, 0, 0, 0, 0⟩ := by
      ext <;> simp [Wbar, ht0]
    rw [hWbar]
    have hΔ0' : (⟨1, 0, 0, 0, 0⟩ : WeierstrassCurve (IsLocalRing.ResidueField Rv)).Δ = 0 := by
      simp [Δ, b₂, b₄, b₆, b₈]
    have hc4_1 : (⟨1, 0, 0, 0, 0⟩ : WeierstrassCurve (IsLocalRing.ResidueField Rv)).c₄ = 1 := by
      simp [c₄, b₂, b₄]
    have hnp : nodePoly (⟨1, 0, 0, 0, 0⟩ : WeierstrassCurve (IsLocalRing.ResidueField Rv)) =
        X * (X + 1) := by
      simp [nodePoly, c₄, b₂, b₄, b₆]
      ring
    have hsp : (nodePoly (⟨1, 0, 0, 0, 0⟩ : WeierstrassCurve (IsLocalRing.ResidueField Rv))).Splits := by
      rw [hnp]
      exact (Polynomial.Splits.X).mul (Polynomial.Splits.X_add_C _)
    simp [fiberPoly, hΔ0', hc4_1, hsp]
  · -- Case B: `¬ IsSquare γ` and `IsUnramifiedSquareClass Rv γ` → `localPolynomial = 1 + X`
    intro hnsq hunr
    obtain ⟨c, a, b, hc, heq, hu⟩ := hunr
    have hfp := hmodel c a b hc heq hu
    rw [hfp]
    set π := IsLocalRing.residue Rv
    have ht0 : π tR = 0 := (IsLocalRing.residue_eq_zero_iff _).mpr htR_mem
    set u := a ^ 2 + 4 * b
    set Wbar : WeierstrassCurve (IsLocalRing.ResidueField Rv) :=
      (⟨a, b, 0, -36 * u ^ 2 * tR, -u ^ 3 * tR⟩ : WeierstrassCurve Rv).map π
    have hWbar : Wbar = ⟨π a, π b, 0, 0, 0⟩ := by
      ext <;> simp [Wbar, ht0]
    rw [hWbar]
    have hΔ0' : (⟨π a, π b, 0, 0, 0⟩ : WeierstrassCurve (IsLocalRing.ResidueField Rv)).Δ = 0 := by
      simp [Δ, b₂, b₄, b₆, b₈]
    have hu_bar : π a ^ 2 + 4 * π b ≠ 0 := by
      have : π a ^ 2 + 4 * π b = π u := by simp [u, map_ofNat]
      rw [this]
      exact (hu.map π).ne_zero
    have hc4_ne : (⟨π a, π b, 0, 0, 0⟩ : WeierstrassCurve (IsLocalRing.ResidueField Rv)).c₄ ≠ 0 := by
      have : (⟨π a, π b, 0, 0, 0⟩ : WeierstrassCurve (IsLocalRing.ResidueField Rv)).c₄ =
          (π a ^ 2 + 4 * π b) ^ 2 := by simp [c₄, b₂, b₄]
      rw [this]
      exact pow_ne_zero 2 hu_bar
    have hnot_sp : ¬ (nodePoly (⟨π a, π b, 0, 0, 0⟩ :
        WeierstrassCurve (IsLocalRing.ResidueField Rv))).Splits := by
      intro hsp
      have hnp : nodePoly (⟨π a, π b, 0, 0, 0⟩ : WeierstrassCurve (IsLocalRing.ResidueField Rv)) =
          C ((π a ^ 2 + 4 * π b) ^ 2) * (X ^ 2 + C (π a) * X - C (π b)) := by
        simp only [nodePoly, c₄, b₂, b₄, b₆, mul_zero, zero_pow (by norm_num : 2 ≠ 0), add_zero,
          sub_zero, Polynomial.C_0, map_add, map_mul, map_pow, map_ofNat]
        ring
      rw [hnp] at hsp
      have hq_sp : (X ^ 2 + C (π a) * X - C (π b)).Splits := by
        have h1 : C ((π a ^ 2 + 4 * π b) ^ 2)⁻¹ *
            (C ((π a ^ 2 + 4 * π b) ^ 2) * (X ^ 2 + C (π a) * X - C (π b))) =
            X ^ 2 + C (π a) * X - C (π b) := by
          rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ (pow_ne_zero 2 hu_bar), map_one, one_mul]
        rw [← h1]
        exact (Polynomial.Splits.C _).mul hsp
      have hdeg : (X ^ 2 + C (π a) * X - C (π b)).natDegree = 2 := by compute_degree!
      have hdeg_ne : (X ^ 2 + C (π a) * X - C (π b)).degree ≠ 0 := by
        rw [Polynomial.degree_eq_natDegree (by intro h0; rw [h0] at hdeg; norm_num at hdeg), hdeg]
        decide
      obtain ⟨rbar, hrbar⟩ := Polynomial.Splits.exists_eval_eq_zero hq_sp hdeg_ne
      obtain ⟨r, rfl⟩ := IsLocalRing.residue_surjective rbar
      have hmem : r ^ 2 + a * r - b ∈ IsLocalRing.maximalIdeal Rv := by
        rw [← IsLocalRing.residue_eq_zero_iff]
        simpa [Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
          Polynomial.eval_X, Polynomial.eval_C] using hrbar
      let z : Rv := hu.unit⁻¹ * (r ^ 2 + a * r - b)
      have hz : z ∈ IsLocalRing.maximalIdeal Rv := Ideal.mul_mem_left _ _ hmem
      obtain ⟨s, hs⟩ := isSquare_one_add_four_mul' hhensel hz
      have hsq_u : (2 * r + a) ^ 2 = u * (s : Rv) ^ 2 := by
        rw [hs]
        have huz : u * z = r ^ 2 + a * r - b := by
          dsimp only [z]
          have h1 : u * (hu.unit⁻¹ : Rvˣ) = 1 := Units.mul_inv hu.unit
          rw [← mul_assoc, h1, one_mul]
        linear_combination 4 * huz.symm
      have hs0 : algebraMap Rv Kv (s : Rv) ≠ 0 := (s.isUnit.map (algebraMap Rv Kv)).ne_zero
      apply hnsq
      refine ⟨algebraMap Rv Kv (2 * r + a) / (c * algebraMap Rv Kv (s : Rv)), ?_⟩
      have hsq_K : (algebraMap Rv Kv (2 * r + a)) ^ 2 =
          algebraMap Rv Kv u * (algebraMap Rv Kv (s : Rv)) ^ 2 := by
        rw [← map_pow, hsq_u, map_mul, map_pow]
      have heq' : algebraMap Rv Kv u = c ^ 2 * (-E.c₆ / E.c₄) := heq.symm
      rw [heq'] at hsq_K
      have hdiv : (algebraMap Rv Kv (2 * r + a) / (c * algebraMap Rv Kv (s : Rv))) ^ 2 =
          -E.c₆ / E.c₄ := by
        rw [div_pow, div_eq_iff (pow_ne_zero 2 (mul_ne_zero hc hs0))]
        linear_combination hsq_K
      rw [← sq, hdiv]
    simp [fiberPoly, hΔ0', hc4_ne, hnot_sp]
  · -- Case C: `¬ IsUnramifiedSquareClass Rv γ` → `localPolynomial = 1`
    intro hnot_unr
    set W := E.minimal Rv
    have hloc := localPolynomial_eq_fiber Rv E
    rw [hloc]
    -- `W` has `W.c₄^3 / W.Δ = E.c₄^3 / E.Δ`, so `v(W.Δ) < v(W.c₄^3) ≤ 1`, hence `W̄.Δ = 0`.
    let C : VariableChange Kv := (E.exists_isMinimal Rv).choose
    have hC : C • E = W := rfl
    have hvWΔ_lt : v W.Δ < v (W.c₄ ^ 3) := by
      rw [← hC, variableChange_Δ, variableChange_c₄, mul_pow, map_mul, map_mul, map_pow, map_pow,
        map_pow]
      have hpow : (v ((C.u⁻¹ : Kvˣ) : Kv)) ^ 12 = ((v ((C.u⁻¹ : Kvˣ) : Kv)) ^ 4) ^ 3 := by
        rw [← pow_mul]
      have hpos : 0 < ((v ((C.u⁻¹ : Kvˣ) : Kv)) ^ 4) ^ 3 :=
        pow_pos (pow_pos (zero_lt_iff.mpr ((Valuation.ne_zero_iff v).mpr (Units.ne_zero _))) 4) 3
      rw [hpow]
      exact mul_lt_mul_of_pos_left hj hpos
    set WR := W.integralModel Rv
    have hWR_eq : WR⁄Kv = W := baseChange_integralModel_eq Rv W
    have hvWc4_le : v (W.c₄ ^ 3) ≤ 1 := by
      rw [← hWR_eq, baseChange, map_c₄, ← map_pow,
        IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap]
      exact IsDedekindDomain.HeightOneSpectrum.intValuation_le_one _ _
    have hΔbar : (W.reduction Rv).Δ = 0 := by
      change (WR.map (IsLocalRing.residue Rv)).Δ = 0
      rw [map_Δ, IsLocalRing.residue_eq_zero_iff]
      change WR.Δ ∈ (IsDiscreteValuationRing.maximalIdeal Rv).asIdeal
      rw [← IsDedekindDomain.HeightOneSpectrum.intValuation_lt_one_iff_mem
          (IsDiscreteValuationRing.maximalIdeal Rv),
        ← IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap (K := Kv)]
      have : algebraMap Rv Kv WR.Δ = W.Δ := by
        rw [← hWR_eq]; simp [baseChange, map_Δ]
      change v (algebraMap Rv Kv WR.Δ) < 1
      rw [this]
      exact lt_of_lt_of_le hvWΔ_lt hvWc4_le
    -- If `(W.reduction Rv).c₄ ≠ 0`, then `WR.c₄` and `WR.c₆` are units in `Rv`, and `nodePoly_disc_identity`
    -- yields `IsUnramifiedSquareClass Rv γ`, contradicting `hnot_unr`!
    have hc4bar : (W.reduction Rv).c₄ = 0 := by
      by_contra hc4ne
      have hu_c4 : IsUnit WR.c₄ := by
        rw [← IsLocalRing.notMem_maximalIdeal, ← IsLocalRing.residue_eq_zero_iff]
        change (WR.map (IsLocalRing.residue Rv)).c₄ ≠ 0 at hc4ne
        rwa [map_c₄] at hc4ne
      have hΔ_mem : WR.Δ ∈ IsLocalRing.maximalIdeal Rv := by
        rw [← IsLocalRing.residue_eq_zero_iff]
        change (WR.map (IsLocalRing.residue Rv)).Δ = 0 at hΔbar
        rwa [map_Δ] at hΔbar
      have hu_c6_sq : IsUnit (WR.c₆ ^ 2) := by
        have heq : WR.c₆ ^ 2 = WR.c₄ ^ 3 - 1728 * WR.Δ := by
          linear_combination -c4_cube_sub_c6_sq WR
        rw [heq, ← IsLocalRing.notMem_maximalIdeal]
        intro hmem
        have h1728 : 1728 * WR.Δ ∈ IsLocalRing.maximalIdeal Rv := Ideal.mul_mem_left _ 1728 hΔ_mem
        have hc4_3 : WR.c₄ ^ 3 ∈ IsLocalRing.maximalIdeal Rv := by
          simpa using Ideal.add_mem _ hmem h1728
        exact IsLocalRing.notMem_maximalIdeal.mpr (hu_c4.pow 3) hc4_3
      have hu_c6 : IsUnit WR.c₆ := isUnit_of_sq_isUnit hu_c6_sq
      have hu_prod : IsUnit (-(WR.c₄ * WR.c₆)) := (hu_c4.mul hu_c6).neg
      let a : Rv := WR.a₁ * WR.c₄
      let b : Rv := WR.c₄ * (54 * WR.b₆ - 3 * WR.b₂ * WR.b₄ + WR.a₂ * WR.c₄)
      have hab : a ^ 2 + 4 * b = -(WR.c₄ * WR.c₆) := nodePoly_disc_identity WR
      apply hnot_unr
      refine ⟨(C.u⁻¹ : Kvˣ) * algebraMap Rv Kv WR.c₄, a, b,
        mul_ne_zero (Units.ne_zero _) (hu_c4.map (algebraMap Rv Kv)).ne_zero, ?_, hab ▸ hu_prod⟩
      rw [hab]
      have hWc4 : algebraMap Rv Kv WR.c₄ = ((C.u⁻¹ : Kvˣ) : Kv) ^ 4 * E.c₄ := by
        have h1 : algebraMap Rv Kv WR.c₄ = W.c₄ := by rw [← hWR_eq]; simp [baseChange, map_c₄]
        rw [h1, ← hC, variableChange_c₄]
      have hWc6 : algebraMap Rv Kv WR.c₆ = ((C.u⁻¹ : Kvˣ) : Kv) ^ 6 * E.c₆ := by
        have h1 : algebraMap Rv Kv WR.c₆ = W.c₆ := by rw [← hWR_eq]; simp [baseChange, map_c₆]
        rw [h1, ← hC, variableChange_c₆]
      rw [map_neg, map_mul, hWc4, hWc6]
      field_simp
    change fiberPoly (W.reduction Rv) = 1
    simp [fiberPoly, hΔbar, hc4bar]

end PotentialMultiplicative

section HenselAndLocalBaseChange

/-- Polynomial second-order Taylor remainder over any commutative ring:
`f(a + h) = f(a) + f'(a) * h + h^2 * q`. -/
private lemma polynomial_taylor_sq {R : Type*} [CommRing R] (f : R[X]) (a h : R) :
    ∃ q : R, f.eval (a + h) = f.eval a + f.derivative.eval a * h + h ^ 2 * q := by
  induction f using Polynomial.induction_on' with
  | add p₁ p₂ ih₁ ih₂ =>
    obtain ⟨q₁, hq₁⟩ := ih₁
    obtain ⟨q₂, hq₂⟩ := ih₂
    refine ⟨q₁ + q₂, ?_⟩
    simp only [Polynomial.eval_add, Polynomial.derivative_add, hq₁, hq₂]
    ring
  | monomial n c =>
    have hpow : ∀ m : ℕ, ∃ q : R, (a + h) ^ m = a ^ m + (m : R) * a ^ (m - 1) * h + h ^ 2 * q := by
      intro m
      induction m with
      | zero => exact ⟨0, by simp⟩
      | succ k ih =>
        obtain ⟨q, hq⟩ := ih
        cases k with
        | zero => exact ⟨0, by simp⟩
        | succ j =>
          refine ⟨q * (a + h) + ((j + 1 : ℕ) : R) * a ^ j, ?_⟩
          rw [pow_succ, hq]
          push_cast
          ring
    obtain ⟨q, hq⟩ := hpow n
    refine ⟨c * q, ?_⟩
    simp only [Polynomial.eval_monomial, Polynomial.derivative_monomial, hq]
    ring

/-- Uniqueness of a simple Hensel lift in any local ring. -/
private lemma hensel_simple_root_unique {R : Type*} [CommRing R] [IsLocalRing R]
    (f : R[X]) {a b : R} (ha : f.eval a = 0) (hb : f.eval b = 0)
    (hab : b - a ∈ IsLocalRing.maximalIdeal R)
    (hf' : IsUnit (f.derivative.eval a)) :
    b = a := by
  obtain ⟨q, hq⟩ := polynomial_taylor_sq f a (b - a)
  rw [add_sub_cancel, ha, hb, zero_add] at hq
  have hfac : (b - a) * (f.derivative.eval a + (b - a) * q) = 0 := by
    linear_combination -hq
  have hu : IsUnit (f.derivative.eval a + (b - a) * q) := by
    rw [← IsLocalRing.notMem_maximalIdeal]
    intro hmem
    have h1 : (b - a) * q ∈ IsLocalRing.maximalIdeal R := Ideal.mul_mem_right q _ hab
    exact IsLocalRing.notMem_maximalIdeal.mpr hf' (by simpa using Ideal.sub_mem _ hmem h1)
  have hba0 : b - a = 0 := by
    have h2 := congrArg (fun x : R ↦ x * (hu.unit⁻¹ : Rˣ)) hfac
    have h3 : (f.derivative.eval a + (b - a) * q) * (hu.unit⁻¹ : Rˣ) = 1 := Units.mul_inv hu.unit
    rw [mul_assoc, h3, mul_one, zero_mul] at h2
    exact h2
  exact sub_eq_zero.mp hba0

/-- Newton iteration in any `𝔪`-adically complete local ring: given `f(a₀) ∈ 𝔪` and
`IsUnit (f'(a₀))`, there is a root `a` of `f` with `a - a₀ ∈ 𝔪`. -/
private theorem hensel_simple_root {R : Type*} [CommRing R] [IsLocalRing R]
    (hcomplete : ∀ (u : ℕ → R),
      (∀ n, u (n + 1) - u n ∈ (IsLocalRing.maximalIdeal R) ^ n) →
        ∃ x : R, ∀ n, x - u n ∈ (IsLocalRing.maximalIdeal R) ^ n)
    (hhaus : ∀ x : R, (∀ n, x ∈ (IsLocalRing.maximalIdeal R) ^ n) → x = 0)
    (f : R[X]) (a₀ : R) (ha₀ : f.eval a₀ ∈ IsLocalRing.maximalIdeal R)
    (hf' : IsUnit (f.derivative.eval a₀)) :
    ∃ a : R, f.eval a = 0 ∧ a - a₀ ∈ IsLocalRing.maximalIdeal R := by
  classical
  set 𝔪 := IsLocalRing.maximalIdeal R
  have hstep : ∀ (n : ℕ) (a : R), a - a₀ ∈ 𝔪 → f.eval a ∈ 𝔪 ^ (n + 1) →
      ∃ b : R, b - a ∈ 𝔪 ^ (n + 1) ∧ f.eval b ∈ 𝔪 ^ (n + 2) := by
    intro n a ha hfa
    have hfa' : IsUnit (f.derivative.eval a) := by
      obtain ⟨q, hq⟩ := polynomial_taylor_sq f.derivative a₀ (a - a₀)
      rw [add_sub_cancel] at hq
      rw [hq, ← IsLocalRing.notMem_maximalIdeal]
      intro hmem
      have hdiff : f.derivative.derivative.eval a₀ * (a - a₀) + (a - a₀) ^ 2 * q ∈ 𝔪 := by
        apply Ideal.add_mem
        · exact Ideal.mul_mem_left _ _ ha
        · rw [sq]; exact Ideal.mul_mem_right _ _ (Ideal.mul_mem_left _ _ ha)
      have hsum := Ideal.sub_mem _ hmem hdiff
      have heq : f.derivative.eval a₀ + f.derivative.derivative.eval a₀ * (a - a₀) +
          (a - a₀) ^ 2 * q - (f.derivative.derivative.eval a₀ * (a - a₀) + (a - a₀) ^ 2 * q) =
          f.derivative.eval a₀ := by ring
      rw [heq] at hsum
      exact IsLocalRing.notMem_maximalIdeal.mpr hf' hsum
    let h : R := -((hfa'.unit⁻¹ : Rˣ) * f.eval a)
    refine ⟨a + h, ?_, ?_⟩
    · simp only [add_sub_cancel_left, h]
      exact Submodule.neg_mem _ (Ideal.mul_mem_left _ _ hfa)
    · obtain ⟨q, hq⟩ := polynomial_taylor_sq f a h
      rw [hq]
      have hcancel : f.eval a + f.derivative.eval a * h = 0 := by
        dsimp only [h]
        have h1 : f.derivative.eval a * (hfa'.unit⁻¹ : Rˣ) = 1 := Units.mul_inv hfa'.unit
        rw [mul_neg, ← mul_assoc, h1, one_mul, add_neg_cancel]
      rw [hcancel, zero_add]
      have hh_mem : h ∈ 𝔪 ^ (n + 1) := Submodule.neg_mem _ (Ideal.mul_mem_left _ _ hfa)
      have hh2 : h ^ 2 ∈ 𝔪 ^ (n + 1 + (n + 1)) := by
        rw [sq, pow_add]; exact Ideal.mul_mem_mul hh_mem hh_mem
      have hle : 𝔪 ^ (n + 1 + (n + 1)) ≤ 𝔪 ^ (n + 2) :=
        Ideal.pow_le_pow_right (by omega)
      exact Ideal.mul_mem_right q _ (hle hh2)
  -- Build the Cauchy sequence inductively via dependent recursion.
  let seq : (n : ℕ) → {a : R // a - a₀ ∈ 𝔪 ∧ f.eval a ∈ 𝔪 ^ (n + 1)} :=
    Nat.rec ⟨a₀, by simp, by simpa using ha₀⟩ fun n prev ↦
      let hnext := hstep n prev.1 prev.2.1 prev.2.2
      ⟨hnext.choose,
        by
          have h1 : hnext.choose - prev.1 ∈ 𝔪 :=
            Ideal.pow_le_self (Nat.succ_ne_zero n) hnext.choose_spec.1
          have := Ideal.add_mem _ h1 prev.2.1
          simpa [sub_add_sub_cancel] using this,
        hnext.choose_spec.2⟩
  have hseq_diff (n : ℕ) : (seq (n + 1)).1 - (seq n).1 ∈ 𝔪 ^ n := by
    have h1 : (seq (n + 1)).1 - (seq n).1 ∈ 𝔪 ^ (n + 1) :=
      (hstep n (seq n).1 (seq n).2.1 (seq n).2.2).choose_spec.1
    exact Ideal.pow_le_pow_right (Nat.le_succ n) h1
  obtain ⟨a, ha⟩ := hcomplete (fun n ↦ (seq n).1) hseq_diff
  refine ⟨a, hhaus _ fun n ↦ ?_, ?_⟩
  · cases n with
    | zero => simp
    | succ k =>
      obtain ⟨q, hq⟩ := polynomial_taylor_sq f (seq k).1 (a - (seq k).1)
      rw [add_sub_cancel] at hq
      rw [hq]
      have h1 : f.eval (seq k).1 ∈ 𝔪 ^ (k + 1) := (seq k).2.2
      have h2 : a - (seq k).1 ∈ 𝔪 ^ (k + 1) := by
        have := ha (k + 1)
        have hdiff : (seq (k + 1)).1 - (seq k).1 ∈ 𝔪 ^ (k + 1) :=
          (hstep k (seq k).1 (seq k).2.1 (seq k).2.2).choose_spec.1
        have hsum := Ideal.add_mem _ this hdiff
        simpa [sub_add_sub_cancel] using hsum
      refine Ideal.add_mem _ (Ideal.add_mem _ h1 (Ideal.mul_mem_left _ _ h2)) ?_
      rw [sq]; exact Ideal.mul_mem_right _ _ (Ideal.mul_mem_left _ _ h2)
  · have h1 : a - (seq 1).1 ∈ 𝔪 := by simpa using ha 1
    have h2 : (seq 1).1 - a₀ ∈ 𝔪 := (seq 1).2.1
    simpa [sub_add_sub_cancel] using Ideal.add_mem _ h1 h2

/-- A DVR is `𝔪`-adically Hausdorff (Krull intersection for DVRs). -/
private lemma dvr_hausdorff {R : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    {x : R} (hx : ∀ n : ℕ, x ∈ (IsLocalRing.maximalIdeal R) ^ n) : x = 0 := by
  by_contra hx0
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible R
  obtain ⟨k, u, hu⟩ := IsDiscreteValuationRing.associated_pow_irreducible hx0 hϖ
  have hmax : IsLocalRing.maximalIdeal R = Ideal.span {ϖ} :=
    (IsDiscreteValuationRing.irreducible_iff_uniformizer ϖ).mp hϖ
  have hmem : x ∈ Ideal.span {ϖ ^ (k + 1)} := by
    have := hx (k + 1)
    rwa [hmax, Ideal.span_singleton_pow] at this
  obtain ⟨r, hr⟩ := Ideal.mem_span_singleton.mp hmem
  have hmul : ϖ ^ k = ϖ ^ (k + 1) * (r * (u : R)) := by
    rw [← hu, hr]; ring
  have hϖk : ϖ ^ k ≠ 0 := pow_ne_zero k hϖ.ne_zero
  have h1 : 1 = ϖ * (r * (u : R)) := by
    apply mul_left_cancel₀ hϖk
    rw [mul_one, ← mul_assoc, ← pow_succ]
    exact hmul
  exact hϖ.not_isUnit (isUnit_iff_exists_inv.mpr ⟨r * (u : R), h1.symm⟩)

/-- Specialization of `hensel_simple_root` to `w^2 + w = z` for `z ∈ 𝔪`. -/
private lemma hensel_artin_schreier {R : Type*} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R]
    (hcomplete : ∀ (u : ℕ → R),
      (∀ n, u (n + 1) - u n ∈ (IsLocalRing.maximalIdeal R) ^ n) →
        ∃ x : R, ∀ n, x - u n ∈ (IsLocalRing.maximalIdeal R) ^ n)
    (z : R) (hz : z ∈ IsLocalRing.maximalIdeal R) :
    ∃ w : R, w ^ 2 + w = z := by
  let f : R[X] := X ^ 2 + X - C z
  have hf0 : f.eval 0 ∈ IsLocalRing.maximalIdeal R := by
    simpa [f] using Submodule.neg_mem _ hz
  have hf' : IsUnit (f.derivative.eval 0) := by
    have hd : f.derivative = C (2 : R) * X + 1 := by
      simp [f, Polynomial.derivative_sub, Polynomial.derivative_add, Polynomial.derivative_pow,
        Polynomial.derivative_X, Polynomial.derivative_C]
    rw [hd]; simp
  obtain ⟨w, hw, _⟩ := hensel_simple_root hcomplete (fun _ hx ↦ dvr_hausdorff hx) f 0 hf0 hf'
  refine ⟨w, ?_⟩
  simp only [f, Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X,
    Polynomial.eval_C] at hw
  exact sub_eq_zero.mp hw

/-- In a quadratic extension `L = Kv(δ)` (`δ² = d`, `¬ IsSquare d`), `γ ∈ Kv` becomes a square
in `L` if and only if `γ` or `d * γ` is a square in `Kv`. -/
private lemma isSquare_in_quad_ext {Kv L : Type*} [Field Kv] [Field L] [CharZero L]
    [Algebra Kv L] {d : Kv} (hnd : ¬ IsSquare d) {δ : L} (hδ2 : δ ^ 2 = algebraMap Kv L d)
    (hspan : ∀ z : L, ∃ x y : Kv, z = algebraMap Kv L x + algebraMap Kv L y * δ)
    (γ : Kv) :
    IsSquare (algebraMap Kv L γ) ↔ IsSquare γ ∨ IsSquare (d * γ) := by
  constructor
  · rintro ⟨z, hz⟩
    obtain ⟨x, y, rfl⟩ := hspan z
    have hsq : algebraMap Kv L γ =
        algebraMap Kv L (x ^ 2 + y ^ 2 * d) + algebraMap Kv L (2 * x * y) * δ := by
      simp only [hz, map_add, map_mul, map_pow, map_ofNat, ← hδ2]
      ring
    have h2xy : 2 * x * y = 0 := by
      by_contra hne
      have hδ_in_K : δ = algebraMap Kv L ((γ - (x ^ 2 + y ^ 2 * d)) / (2 * x * y)) := by
        have hneL : algebraMap Kv L (2 * x * y) ≠ 0 := by
          intro h0; exact hne ((algebraMap Kv L).injective (by simpa using h0))
        rw [map_div₀, map_sub, eq_div_iff hneL, mul_comm]
        linear_combination -hsq
      apply hnd
      refine ⟨(γ - (x ^ 2 + y ^ 2 * d)) / (2 * x * y), ?_⟩
      apply (algebraMap Kv L).injective
      rw [map_mul, ← sq, ← hδ_in_K, hδ2]
    have h2 : (2 : Kv) ≠ 0 := by
      intro h0
      have : (2 : L) = 0 := by rw [← map_ofNat (algebraMap Kv L) 2, h0, map_zero]
      norm_num at this
    rcases mul_eq_zero.mp h2xy with h2x | hy0
    · have hx0 : x = 0 := (mul_eq_zero.mp h2x).resolve_left h2
      right
      refine ⟨y * d, ?_⟩
      rw [hx0, zero_pow (by norm_num), zero_add, mul_zero, zero_mul, map_zero, zero_mul,
        add_zero] at hsq
      have hγ_eq : γ = y ^ 2 * d := (algebraMap Kv L).injective hsq
      rw [hγ_eq]; ring
    · left
      refine ⟨x, ?_⟩
      rw [hy0, zero_pow (by norm_num), zero_mul, add_zero, mul_zero, map_zero, zero_mul,
        add_zero] at hsq
      have hγ_eq : γ = x ^ 2 := (algebraMap Kv L).injective hsq
      rw [hγ_eq, sq]
  · rintro (⟨c, rfl⟩ | ⟨c, hc⟩)
    · exact ⟨algebraMap Kv L c, by rw [map_mul]⟩
    · have hd0 : d ≠ 0 := fun h ↦ hnd ⟨0, by simp [h]⟩
      have hδ0 : δ ≠ 0 := fun h ↦ hd0 ((algebraMap Kv L).injective (by
        rw [← hδ2, h, zero_pow (by norm_num), map_zero]))
      refine ⟨algebraMap Kv L c / δ, ?_⟩
      rw [div_mul_div_comm, ← map_mul, ← hc, map_mul, ← sq, hδ2,
        mul_div_cancel_left₀ _ ((map_ne_zero (algebraMap Kv L)).mpr hd0)]

/-- Helper: in any quadratic extension `L / Kv` with `IsGalois Kv L` and `σ ≠ 1`,
every `z : L` has the form `x + y * δ` for `δ` with `σ δ = -δ`, `δ ≠ 0`. -/
private lemma quad_span_of_galois {Kv L : Type*} [Field Kv] [Field L] [CharZero L]
    [Algebra Kv L] [FiniteDimensional Kv L] [IsGalois Kv L]
    (hdeg : Module.finrank Kv L = 2)
    (σ : L ≃ₐ[Kv] L) (hσ : σ ≠ 1) {δ : L} (hδ0 : δ ≠ 0) (hσδ : σ δ = -δ) :
    ∀ z : L, ∃ x y : Kv, z = algebraMap Kv L x + algebraMap Kv L y * δ := by
  classical
  have hgal_eq : ∀ g : L ≃ₐ[Kv] L, g = 1 ∨ g = σ := by
    have hcard : Fintype.card (L ≃ₐ[Kv] L) = 2 := by
      rw [← Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank, hdeg]
    have hfin : ({1, σ} : Finset (L ≃ₐ[Kv] L)) = Finset.univ := by
      apply Finset.eq_univ_of_card
      rw [Finset.card_pair hσ.symm, hcard]
    intro g
    have : g ∈ ({1, σ} : Finset (L ≃ₐ[Kv] L)) := by rw [hfin]; exact Finset.mem_univ g
    simpa using this
  have hfix : ∀ w : L, σ w = w → ∃ c : Kv, algebraMap Kv L c = w := by
    intro w hw
    have hmem : w ∈ IntermediateField.fixedField (⊤ : Subgroup (L ≃ₐ[Kv] L)) := by
      rintro ⟨g, _⟩
      rcases hgal_eq g with rfl | rfl
      · rfl
      · exact hw
    rw [IsGalois.fixedField_top] at hmem
    exact IntermediateField.mem_bot.mp hmem
  have hσ2 : σ (σ δ) = δ := by rw [hσδ, map_neg, hσδ, neg_neg]
  have hσ_inv : ∀ w : L, σ (σ w) = w := by
    rcases hgal_eq (σ * σ) with h1 | h2
    · intro w; have := congrArg (fun g : L ≃ₐ[Kv] L ↦ g w) h1; simpa using this
    · exfalso; apply hσ; exact mul_left_cancel (a := σ) (by simpa using h2)
  intro z
  obtain ⟨x, hx⟩ := hfix ((z + σ z) / 2) (by
    rw [map_div₀, map_add, hσ_inv, map_ofNat, add_comm])
  obtain ⟨y, hy⟩ := hfix ((z - σ z) / (2 * δ)) (by
    rw [map_div₀, map_sub, hσ_inv, map_mul, map_ofNat, hσδ]
    field_simp; ring)
  refine ⟨x, y, ?_⟩
  rw [hx, hy]
  have h2 : (2 : L) ≠ 0 := by norm_num
  field_simp; ring

/-- Over a finite field `κ`, every monic quadratic `X² + a X - b` has a root in any quadratic
extension `Λ` (`|Λ| = |κ|²`). -/
private lemma finField_quad_has_root {κ Λ : Type*} [Field κ] [Fintype κ] [Field Λ] [Fintype Λ]
    (f : κ →+* Λ) (hcard : Fintype.card Λ = Fintype.card κ ^ 2) (a b : κ) :
    ∃ r : Λ, r ^ 2 + f a * r - f b = 0 := by
  classical
  by_cases hrt : ∃ t : κ, t ^ 2 + a * t - b = 0
  · obtain ⟨t, ht⟩ := hrt
    exact ⟨f t, by have := congrArg f ht; simpa using this⟩
  · let P : κ[X] := X ^ 2 + C a * X + C (-b)
    have hPmon : P.Monic := by
      have : P = X ^ 2 + (C a * X + C (-b)) := by simp [P, add_assoc]
      rw [this]; exact Polynomial.monic_X_pow_add (by compute_degree!)
    have hPdeg : P.natDegree = 2 := by
      have : P = X ^ 2 + (C a * X + C (-b)) := by simp [P, add_assoc]
      rw [this]; compute_degree!
    have hPirred : Irreducible P := by
      rw [irreducible_iff]
      refine ⟨fun hu ↦ by have := Polynomial.natDegree_eq_zero_of_isUnit hu; omega, ?_⟩
      intro p q hpq
      have hp0 : p ≠ 0 := fun h ↦ hPmon.ne_zero (by rw [hpq, h, zero_mul])
      have hq0 : q ≠ 0 := fun h ↦ hPmon.ne_zero (by rw [hpq, h, mul_zero])
      have hdeg' : p.natDegree + q.natDegree = 2 := by
        rw [← Polynomial.natDegree_mul hp0 hq0, ← hpq, hPdeg]
      by_cases hp1 : p.natDegree = 0
      · left
        have hpe : p = C (p.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hp1
        rw [hpe]
        exact Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr fun h0 ↦ hp0 (by rw [hpe, h0, map_zero]))
      · by_cases hq1 : q.natDegree = 0
        · right
          have hqe : q = C (q.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hq1
          rw [hqe]
          exact Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr fun h0 ↦ hq0 (by rw [hqe, h0, map_zero]))
        · exfalso
          have hp1' : p.natDegree = 1 := by omega
          obtain ⟨t, ht⟩ := Polynomial.exists_root_of_degree_eq_one
            (by rw [Polynomial.degree_eq_natDegree hp0, hp1']; rfl)
          have hPt : P.eval t = 0 := by rw [hpq, Polynomial.eval_mul, ht, zero_mul]
          apply hrt; refine ⟨t, ?_⟩
          simp only [P, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
            Polynomial.eval_X, Polynomial.eval_C] at hPt
          linear_combination hPt
    let : Fact (Irreducible P) := ⟨hPirred⟩
    let K' := AdjoinRoot P
    let pb := AdjoinRoot.powerBasis hPmon.ne_zero
    have hfinL : Module.finrank κ K' = 2 := by
      rw [pb.finrank, AdjoinRoot.powerBasis_dim, hPdeg]
    let : Module.Finite κ K' := pb.finite
    let : Finite K' := Module.finite_of_finite κ
    let : Fintype K' := Fintype.ofFinite K'
    have hK'_card : Fintype.card K' = Fintype.card κ ^ 2 := by
      rw [Module.card_eq_pow_finrank (K := κ) (V := K'), hfinL]
    let q2 := Fintype.card κ ^ 2
    have hrootK' : Polynomial.aeval (AdjoinRoot.root P) (X ^ q2 - X : κ[X]) = 0 := by
      simp only [map_sub, map_pow, Polynomial.aeval_X, sub_eq_zero]
      change AdjoinRoot.root P ^ (Fintype.card κ ^ 2) = AdjoinRoot.root P
      rw [← hK'_card]
      exact FiniteField.pow_card (AdjoinRoot.root P)
    have hdiv : P ∣ (X ^ q2 - X : κ[X]) := by
      have hmin : minpoly κ (AdjoinRoot.root P) = P := by
        have := AdjoinRoot.minpoly_root hPmon.ne_zero
        simpa [hPmon.leadingCoeff] using this
      rw [← hmin]
      exact minpoly.dvd κ (AdjoinRoot.root P) hrootK'
    have hsp_full : ((X ^ q2 - X : κ[X]).map f).Splits := by
      rw [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X,
        show q2 = Fintype.card Λ from hcard.symm,
        Polynomial.splits_iff_card_roots,
        FiniteField.roots_X_pow_card_sub_X Λ,
        FiniteField.X_pow_card_sub_X_natDegree_eq Λ Fintype.one_lt_card]
      simp
    have hsp_P : (P.map f).Splits := Polynomial.Splits.of_dvd hsp_full
      (by
        rw [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X,
          show q2 = Fintype.card Λ from hcard.symm]
        exact FiniteField.X_pow_card_sub_X_ne_zero Λ Fintype.one_lt_card)
      (Polynomial.map_dvd f hdiv)
    have hdeg_map : (P.map f).natDegree = 2 := by
      rw [hPmon.natDegree_map, hPdeg]
    have hdeg_ne : (P.map f).degree ≠ 0 := by
      rw [Polynomial.degree_eq_natDegree (by intro h0; rw [h0] at hdeg_map; norm_num at hdeg_map),
        hdeg_map]
      decide
    obtain ⟨r, hr⟩ := Polynomial.Splits.exists_eval_eq_zero hsp_P hdeg_ne
    refine ⟨r, ?_⟩
    simp only [P, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_C,
      Polynomial.map_X, map_neg, Polynomial.map_neg, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_neg] at hr
    linear_combination hr

/-- Local quadratic base change for `v(E.j) > 1` in the INERT case (`e = 1, f = 2`). -/
private theorem localPoly_inert_potMult
    {Rv Rw : Type*} [CommRing Rv] [IsDomain Rv] [IsDiscreteValuationRing Rv]
    [CommRing Rw] [IsDomain Rw] [IsDiscreteValuationRing Rw]
    {Kv L : Type*} [Field Kv] [CharZero Kv] [Algebra Rv Kv] [IsFractionRing Rv Kv]
    [Field L] [CharZero L] [Algebra Rw L] [IsFractionRing Rw L]
    [Algebra Rv Rw] [Algebra Kv L] [Algebra Rv L] [IsScalarTower Rv Rw L] [IsScalarTower Rv Kv L]
    [FiniteDimensional Kv L] [IsGalois Kv L]
    [Fintype (IsLocalRing.ResidueField Rv)] [Fintype (IsLocalRing.ResidueField Rw)]
    (hdeg : Module.finrank Kv L = 2)
    (hres_card : Fintype.card (IsLocalRing.ResidueField Rw) =
      Fintype.card (IsLocalRing.ResidueField Rv) ^ 2)
    (hcomplete_v : ∀ (u : ℕ → Rv),
      (∀ n, u (n + 1) - u n ∈ (IsLocalRing.maximalIdeal Rv) ^ n) →
        ∃ x : Rv, ∀ n, x - u n ∈ (IsLocalRing.maximalIdeal Rv) ^ n)
    (hcomplete_w : ∀ (u : ℕ → Rw),
      (∀ n, u (n + 1) - u n ∈ (IsLocalRing.maximalIdeal Rw) ^ n) →
        ∃ x : Rw, ∀ n, x - u n ∈ (IsLocalRing.maximalIdeal Rw) ^ n)
    (hval_eq : ∀ x : Kv,
      (IsDiscreteValuationRing.maximalIdeal Rw).valuation L (algebraMap Kv L x) =
        (IsDiscreteValuationRing.maximalIdeal Rv).valuation Kv x)
    (hgal_int : ∀ (g : L ≃ₐ[Kv] L) (r : Rw), ∃ r' : Rw, algebraMap Rw L r' = g (algebraMap Rw L r))
    (he1 : ∀ x : L, x ≠ 0 → ∃ (a : Kv) (u : Rwˣ), x = algebraMap Kv L a * algebraMap Rw L u)
    (htr : ∃ θ : Rw, ∑ g : L ≃ₐ[Kv] L, g (algebraMap Rw L θ) = 1)
    (σ : L ≃ₐ[Kv] L) (hσ : σ ≠ 1)
    {d : Kv} (hnd : ¬ IsSquare d) {δ : L} (hδ2 : δ ^ 2 = algebraMap Kv L d)
    (hσδ : σ δ = -δ)
    (E : WeierstrassCurve Kv) [E.IsElliptic]
    (hj : (IsDiscreteValuationRing.maximalIdeal Rv).valuation Kv E.Δ <
      (IsDiscreteValuationRing.maximalIdeal Rv).valuation Kv (E.c₄ ^ 3)) :
    ((E⁄L).localPolynomial Rw).comp (X ^ 2) =
      E.localPolynomial Rv * (quadTwist E d).localPolynomial Rv := by
  classical
  have hd0 : d ≠ 0 := fun h ↦ hnd ⟨0, by simp [h]⟩
  have hδ0 : δ ≠ 0 := fun h ↦ hd0 ((algebraMap Kv L).injective (by
    rw [← hδ2, h, zero_pow (by norm_num), map_zero]))
  have hspan := quad_span_of_galois hdeg σ hσ hδ0 hσδ
  have hhensel_v := hensel_artin_schreier hcomplete_v
  have hhensel_w := hensel_artin_schreier hcomplete_w
  -- Establish `E`, `T = quadTwist E d`, and `E⁄L` all satisfy `v(Δ) < v(c₄^3)`.
  let T := quadTwist E d
  let : T.IsElliptic := quadTwist_isElliptic E hd0
  let : (E⁄L).IsElliptic := by unfold baseChange; infer_instance
  have hjT : (IsDiscreteValuationRing.maximalIdeal Rv).valuation Kv T.Δ <
      (IsDiscreteValuationRing.maximalIdeal Rv).valuation Kv (T.c₄ ^ 3) := by
    have hΔT : T.Δ = (2 ^ 12 * d ^ 6) * E.Δ := quadTwist_Δ E d
    have hc4T : T.c₄ ^ 3 = (2 ^ 12 * d ^ 6) * E.c₄ ^ 3 := by rw [quadTwist_c₄]; ring
    rw [hΔT, hc4T,
      Valuation.map_mul _ (2 ^ 12 * d ^ 6) E.Δ,
      Valuation.map_mul _ (2 ^ 12 * d ^ 6) (E.c₄ ^ 3)]
    have hpos : 0 < (IsDiscreteValuationRing.maximalIdeal Rv).valuation Kv (2 ^ 12 * d ^ 6) :=
      zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr (mul_ne_zero (by norm_num) (pow_ne_zero 6 hd0)))
    exact mul_lt_mul_of_pos_left hj hpos
  have hjL : (IsDiscreteValuationRing.maximalIdeal Rw).valuation L (E⁄L).Δ <
      (IsDiscreteValuationRing.maximalIdeal Rw).valuation L ((E⁄L).c₄ ^ 3) := by
    rw [baseChange, map_Δ, map_c₄, ← map_pow, hval_eq, hval_eq]
    exact hj
  have hE := localPolynomial_of_val_j_gt_one hhensel_v E hj
  have hT := localPolynomial_of_val_j_gt_one hhensel_v T hjT
  have hL := localPolynomial_of_val_j_gt_one hhensel_w (E⁄L) hjL
  set γ := -E.c₆ / E.c₄
  have hγT : -T.c₆ / T.c₄ = 4 * d * γ := by
    simp only [T, quadTwist_c₄, quadTwist_c₆, γ]
    have hc4_0 : E.c₄ ≠ 0 := by
      intro h0
      have h0' : -E.c₆ / E.c₄ = 0 := by rw [h0, div_zero]
      exact hE.1 h0'
    field_simp; ring
  have hγL : -(E⁄L).c₆ / (E⁄L).c₄ = algebraMap Kv L γ := by
    simp only [γ, baseChange, map_c₄, map_c₆, map_div₀, map_neg]
  -- Helper: `IsSquare (4 * d * γ) ↔ IsSquare (d * γ)` and `IsUnramifiedSquareClass Rv (4 * d * γ) ↔ ...`
  have hsq4 : IsSquare (4 * d * γ) ↔ IsSquare (d * γ) := by
    constructor
    · rintro ⟨c, hc⟩
      refine ⟨c / 2, ?_⟩
      have h2 : (2 : Kv) ≠ 0 := by norm_num
      rw [← sq, div_pow, eq_div_iff (pow_ne_zero 2 h2)]
      linear_combination hc
    · rintro ⟨c, hc⟩
      refine ⟨2 * c, ?_⟩
      rw [show 4 * d * γ = 4 * (d * γ) by ring, hc]; ring
  have hunr4 : IsUnramifiedSquareClass Rv (4 * d * γ) ↔ IsUnramifiedSquareClass Rv (d * γ) := by
    have h4 : (4 : Kv) * d * γ = (2 : Kv) ^ 2 * (d * γ) := by ring
    rw [h4]
    exact isUnramifiedSquareClass_mul_sq (by norm_num : (2 : Kv) ≠ 0)
  -- Key Fact 1: `IsUnramifiedSquareClass Rv d` (from `f = 2`!).
  -- Since `|Rw / 𝔪_w| = |Rv / 𝔪_v|^2 > |Rv / 𝔪_v|`, there is `α ∈ Rw` with `ᾱ ∉ im(Rv / 𝔪_v)`.
  have hunr_d : IsUnramifiedSquareClass Rv d := by
    have hlocal : IsLocalHom (algebraMap Rv Rw) := by
      refine ⟨fun x hx ↦ ?_⟩
      rw [← IsLocalRing.notMem_maximalIdeal]
      intro hmem
      have hv1 : (IsDiscreteValuationRing.maximalIdeal Rv).valuation Kv (algebraMap Rv Kv x) < 1 := by
        rw [IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap,
          IsDedekindDomain.HeightOneSpectrum.intValuation_lt_one_iff_mem]
        exact hmem
      have hv2 : (IsDiscreteValuationRing.maximalIdeal Rw).valuation L
          (algebraMap Rw L (algebraMap Rv Rw x)) = 1 := by
        rw [IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap,
          IsDedekindDomain.HeightOneSpectrum.intValuation_eq_one_iff]
        exact IsLocalRing.notMem_maximalIdeal.mpr hx
      rw [← IsScalarTower.algebraMap_apply Rv Rw L, IsScalarTower.algebraMap_apply Rv Kv L,
        hval_eq] at hv2
      exact (ne_of_lt hv1) hv2
    let f_res : IsLocalRing.ResidueField Rv →+* IsLocalRing.ResidueField Rw :=
      IsLocalRing.ResidueField.map (algebraMap Rv Rw)
    have hnot_surj : ¬ Function.Surjective f_res := by
      intro hsurj
      have hle := Fintype.card_le_of_surjective f_res hsurj
      rw [hres_card] at hle
      have hq1 : 1 < Fintype.card (IsLocalRing.ResidueField Rv) := Fintype.one_lt_card
      nlinarith
    have hex_res : ∃ β : IsLocalRing.ResidueField Rw, ∀ x, f_res x ≠ β := by
      by_contra hall
      apply hnot_surj
      intro β
      by_contra hnone
      exact hall ⟨β, fun x hx ↦ hnone ⟨x, hx⟩⟩
    obtain ⟨β, hβ⟩ := hex_res
    obtain ⟨α, rfl⟩ := IsLocalRing.residue_surjective β
    obtain ⟨σα, hσα⟩ := hgal_int σ α
    -- `σ` fixes `Kv` and acts on `Rw`; show `σα - α` is a unit in `Rw` (otherwise `σα ≡ α (mod 𝔪_w)`
    -- and wait: `α + σα` and `α * σα` lie in `Rv`!).
    have hσ_inv : ∀ w : L, σ (σ w) = w := by
      have hcard : Fintype.card (L ≃ₐ[Kv] L) = 2 := by
        rw [← Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank, hdeg]
      have hfin : ({1, σ} : Finset (L ≃ₐ[Kv] L)) = Finset.univ := by
        apply Finset.eq_univ_of_card
        rw [Finset.card_pair hσ.symm, hcard]
      have hmem : σ * σ ∈ ({1, σ} : Finset (L ≃ₐ[Kv] L)) := by rw [hfin]; exact Finset.mem_univ _
      rcases (by simpa using hmem : σ * σ = 1 ∨ σ * σ = σ) with h1 | h2
      · intro w; have := congrArg (fun g : L ≃ₐ[Kv] L ↦ g w) h1; simpa using this
      · exfalso; apply hσ; exact mul_left_cancel (a := σ) (by simpa using h2)
    have hfix : ∀ w : L, σ w = w → ∃ c : Kv, algebraMap Kv L c = w := by
      intro w hw
      have hcard : Fintype.card (L ≃ₐ[Kv] L) = 2 := by
        rw [← Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank, hdeg]
      have hfin : ({1, σ} : Finset (L ≃ₐ[Kv] L)) = Finset.univ := by
        apply Finset.eq_univ_of_card
        rw [Finset.card_pair hσ.symm, hcard]
      have hmem : w ∈ IntermediateField.fixedField (⊤ : Subgroup (L ≃ₐ[Kv] L)) := by
        rintro ⟨g, _⟩
        have hg : g ∈ ({1, σ} : Finset (L ≃ₐ[Kv] L)) := by rw [hfin]; exact Finset.mem_univ _
        rcases (by simpa using hg : g = 1 ∨ g = σ) with rfl | rfl
        · rfl
        · exact hw
      rw [IsGalois.fixedField_top] at hmem
      exact IntermediateField.mem_bot.mp hmem
    -- `tr := α + σα` and `nm := α * σα` lie in `Rv`!
    obtain ⟨trK, htrK⟩ := hfix (algebraMap Rw L α + σ (algebraMap Rw L α)) (by
      rw [map_add, hσ_inv, add_comm])
    obtain ⟨nmK, hnmK⟩ := hfix (algebraMap Rw L α * σ (algebraMap Rw L α)) (by
      rw [map_mul, hσ_inv, mul_comm])
    have hval_le_Rv (x : Kv) (r : Rw) (hxr : algebraMap Kv L x = algebraMap Rw L r) :
        ∃ a : Rv, algebraMap Rv Kv a = x := by
      apply exists_algebraMap_of_val_le_one (R := Rv) (K := Kv)
      rw [← hval_eq, hxr, IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap]
      exact IsDedekindDomain.HeightOneSpectrum.intValuation_le_one _ _
    obtain ⟨a, ha⟩ := hval_le_Rv trK (α + σα) (by rw [htrK, map_add, hσα])
    obtain ⟨b0, hb0⟩ := hval_le_Rv nmK (α * σα) (by rw [hnmK, map_mul, hσα])
    -- Now `(α - σα)^2 = (α + σα)^2 - 4 (α * σα) = a^2 + 4 * (-b0)`!
    have hdiff_sq : (algebraMap Rw L (α - σα)) ^ 2 = algebraMap Kv L (algebraMap Rv Kv (a ^ 2 + 4 * (-b0))) := by
      rw [map_sub, hσα, map_add, map_pow, map_mul, map_neg, map_ofNat, map_add, map_pow,
        map_mul, map_neg, map_ofNat, ha, hb0, htrK, hnmK]
      ring
    -- Show `α - σα` is a UNIT in `Rw`!
    -- Wait: if `α - σα ∈ 𝔪_w`, then `α` satisfies `X^2 - ā X + b̄0 = (X - ᾱ)^2` in `κ_w[X]`,
    -- wait: could `char κ_v = 2` and `ā = 0`? In a finite field of char 2, every element is a square,
    -- so `ᾱ^2 = b̄0 ∈ κ_v` implies `ᾱ ∈ κ_v`, contradicting `hβ`!!
    have hunit_diff : IsUnit (α - σα) := by
      rw [← IsLocalRing.notMem_maximalIdeal]
      intro hmem
      set πw := IsLocalRing.residue Rw
      set πv := IsLocalRing.residue Rv
      have hσα_res : πw σα = πw α := by
        have h0 : πw (α - σα) = 0 := (IsLocalRing.residue_eq_zero_iff _).mpr hmem
        rw [map_sub, sub_eq_zero] at h0
        exact h0.symm
      have hf_res_eq : ∀ r : Rv, f_res (πv r) = πw (algebraMap Rv Rw r) := fun r ↦
        IsLocalRing.ResidueField.map_residue (algebraMap Rv Rw) r
      have ha_rw : algebraMap Rv Rw a = α + σα := by
        apply IsFractionRing.injective Rw L
        rw [← IsScalarTower.algebraMap_apply Rv Rw L, IsScalarTower.algebraMap_apply Rv Kv L,
          ha, htrK, map_add, hσα]
      have hb_rw : algebraMap Rv Rw b0 = α * σα := by
        apply IsFractionRing.injective Rw L
        rw [← IsScalarTower.algebraMap_apply Rv Rw L, IsScalarTower.algebraMap_apply Rv Kv L,
          hb0, hnmK, map_mul, hσα]
      have h2α : f_res (πv a) = 2 * πw α := by
        rw [hf_res_eq, ha_rw, map_add, hσα_res]; ring
      have hα2 : f_res (πv b0) = πw α ^ 2 := by
        rw [hf_res_eq, hb_rw, map_mul, hσα_res, sq]
      by_cases h2 : (2 : IsLocalRing.ResidueField Rv) = 0
      · -- Characteristic 2: Frobenius `x ↦ x^2` is surjective on finite field `κ_v`!
        have hsq_surj : Function.Surjective (fun x : IsLocalRing.ResidueField Rv ↦ x ^ 2) := by
          apply Finite.injective_iff_surjective.mp
          intro x y hxy
          dsimp only at hxy
          have hsub : (x - y) ^ 2 = 0 := by
            have : (x - y) ^ 2 = x ^ 2 - y ^ 2 - 2 * x * y + 2 * y ^ 2 := by ring
            rw [this, h2, zero_mul, zero_mul, zero_mul, sub_zero, add_zero, hxy, sub_self]
          exact sub_eq_zero.mp (eq_zero_of_pow_eq_zero hsub)
        obtain ⟨x, hx⟩ := hsq_surj (πv b0)
        dsimp only at hx
        have h2w : (2 : IsLocalRing.ResidueField Rw) = 0 := by
          rw [← map_ofNat f_res 2, h2, map_zero]
        have hdiff0 : (f_res x - πw α) ^ 2 = 0 := by
          have : (f_res x - πw α) ^ 2 = f_res x ^ 2 - πw α ^ 2 - 2 * f_res x * πw α +
              2 * πw α ^ 2 := by ring
          rw [this, h2w, zero_mul, zero_mul, zero_mul, sub_zero, add_zero, ← map_pow, hx, hα2,
            sub_self]
        exact hβ x (sub_eq_zero.mp (eq_zero_of_pow_eq_zero hdiff0))
      · -- Characteristic ≠ 2: `πw α = f_res (πv a / 2)`!
        apply hβ (πv a / 2)
        rw [map_div₀, map_ofNat, h2α]
        have h2w : (2 : IsLocalRing.ResidueField Rw) ≠ 0 := by
          intro h0; exact h2 (f_res.injective (by rw [map_ofNat, map_zero]; exact h0))
        field_simp
    have hu_ab : IsUnit (a ^ 2 + 4 * (-b0)) := by
      apply hlocal.1
      have heq_rw : algebraMap Rv Rw (a ^ 2 + 4 * (-b0)) = (α - σα) ^ 2 := by
        apply IsFractionRing.injective Rw L
        rw [← IsScalarTower.algebraMap_apply Rv Rw L, IsScalarTower.algebraMap_apply Rv Kv L,
          ← hdiff_sq, map_pow]
      rw [heq_rw]
      exact hunit_diff.pow 2
    -- Since `σ (α - σα) = -(α - σα)` and `σ δ = -δ`, `c := (α - σα) / δ ∈ Kvˣ`!
    obtain ⟨c, hc⟩ := hfix (algebraMap Rw L (α - σα) / δ) (by
      rw [map_div₀, map_sub, hσα, map_sub, hσ_inv, hσδ]; field_simp; ring)
    have hc0 : c ≠ 0 := by
      intro h0
      rw [h0, map_zero] at hc
      have hdiff0 : algebraMap Rw L (α - σα) = 0 := (div_eq_zero_iff.mp hc.symm).resolve_right hδ0
      exact hunit_diff.ne_zero (IsFractionRing.injective Rw L (by simpa using hdiff0))
    refine ⟨c, a, -b0, hc0, ?_, hu_ab⟩
    apply (algebraMap Kv L).injective
    rw [map_mul, map_pow, hc, ← hδ2, div_pow, div_mul_cancel₀ _ (pow_ne_zero 2 hδ0), hdiff_sq]
  -- Key Fact 2: `IsUnramifiedSquareClass Rv γ → IsSquare (algebraMap Kv L γ)` (hence `IsSquare γ ∨ IsSquare (d * γ)`).
  have hunr_to_sqL (x : Kv) (hx : IsUnramifiedSquareClass Rv x) :
      IsSquare (algebraMap Kv L x) := by
    obtain ⟨c, a, b, hc, heq, hu⟩ := hx
    set πw := IsLocalRing.residue Rw
    set πv := IsLocalRing.residue Rv
    have hlocal : IsLocalHom (algebraMap Rv Rw) := by
      refine ⟨fun r hr ↦ ?_⟩
      rw [← IsLocalRing.notMem_maximalIdeal]
      intro hmem
      have hv1 : (IsDiscreteValuationRing.maximalIdeal Rv).valuation Kv (algebraMap Rv Kv r) < 1 := by
        rw [IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap,
          IsDedekindDomain.HeightOneSpectrum.intValuation_lt_one_iff_mem]
        exact hmem
      have hv2 : (IsDiscreteValuationRing.maximalIdeal Rw).valuation L
          (algebraMap Rw L (algebraMap Rv Rw r)) = 1 := by
        rw [IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap,
          IsDedekindDomain.HeightOneSpectrum.intValuation_eq_one_iff]
        exact IsLocalRing.notMem_maximalIdeal.mpr hr
      rw [← IsScalarTower.algebraMap_apply Rv Rw L, IsScalarTower.algebraMap_apply Rv Kv L,
        hval_eq] at hv2
      exact (ne_of_lt hv1) hv2
    let f_res : IsLocalRing.ResidueField Rv →+* IsLocalRing.ResidueField Rw :=
      IsLocalRing.ResidueField.map (algebraMap Rv Rw)
    obtain ⟨rbar, hrbar⟩ := finField_quad_has_root f_res hres_card (πv a) (πv b)
    obtain ⟨r, rfl⟩ := IsLocalRing.residue_surjective rbar
    have hmem : r ^ 2 + algebraMap Rv Rw a * r - algebraMap Rv Rw b ∈
        IsLocalRing.maximalIdeal Rw := by
      rw [← IsLocalRing.residue_eq_zero_iff]
      have ha_res : πw (algebraMap Rv Rw a) = f_res (πv a) :=
        IsLocalRing.ResidueField.map_residue (algebraMap Rv Rw) a |>.symm
      have hb_res : πw (algebraMap Rv Rw b) = f_res (πv b) :=
        IsLocalRing.ResidueField.map_residue (algebraMap Rv Rw) b |>.symm
      change πw (r ^ 2 + algebraMap Rv Rw a * r - algebraMap Rv Rw b) = 0
      rw [map_sub, map_add, map_pow, map_mul, ha_res, hb_res]
      exact hrbar
    let u_w : Rw := algebraMap Rv Rw (a ^ 2 + 4 * b)
    have hu_w : IsUnit u_w := hu.map (algebraMap Rv Rw)
    let z : Rw := hu_w.unit⁻¹ * (r ^ 2 + algebraMap Rv Rw a * r - algebraMap Rv Rw b)
    have hz : z ∈ IsLocalRing.maximalIdeal Rw := Ideal.mul_mem_left _ _ hmem
    obtain ⟨s, hs⟩ := isSquare_one_add_four_mul' hhensel_w hz
    have hsq_u : (2 * r + algebraMap Rv Rw a) ^ 2 = u_w * (s : Rw) ^ 2 := by
      rw [hs]
      have huz : u_w * z = r ^ 2 + algebraMap Rv Rw a * r - algebraMap Rv Rw b := by
        dsimp only [z]
        have h1 : u_w * (hu_w.unit⁻¹ : Rwˣ) = 1 := Units.mul_inv hu_w.unit
        rw [← mul_assoc, h1, one_mul]
      have hu_def : u_w = (algebraMap Rv Rw a) ^ 2 + 4 * algebraMap Rv Rw b := by
        simp [u_w, map_ofNat]
      linear_combination 4 * huz.symm - hu_def
    have hs0 : algebraMap Rw L (s : Rw) ≠ 0 := (s.isUnit.map (algebraMap Rw L)).ne_zero
    have hcL : algebraMap Kv L c ≠ 0 := (map_ne_zero (algebraMap Kv L)).mpr hc
    refine ⟨algebraMap Rw L (2 * r + algebraMap Rv Rw a) / (algebraMap Kv L c * algebraMap Rw L (s : Rw)), ?_⟩
    have hsq_L : (algebraMap Rw L (2 * r + algebraMap Rv Rw a)) ^ 2 =
        algebraMap Kv L (c ^ 2 * x) * (algebraMap Rw L (s : Rw)) ^ 2 := by
      rw [← map_pow, hsq_u, map_mul, map_pow]
      congr 1
      rw [heq, ← IsScalarTower.algebraMap_apply Rv Kv L, IsScalarTower.algebraMap_apply Rv Rw L]
    rw [← sq, div_pow, eq_div_iff (pow_ne_zero 2 (mul_ne_zero hcL hs0))]
    rw [map_mul, map_pow] at hsq_L
    linear_combination -hsq_L
  -- Now finish all 3 cases for `γ = -E.c₆ / E.c₄`!
  by_cases hsq : IsSquare γ
  · -- Case 1: `γ` is a square in `Kv` → `E` split mult (`1-X`), `T` non-split mult (`1+X`), `E⁄L` split mult (`1-X`).
    have hPE : E.localPolynomial Rv = 1 - X := hE.2.1 hsq
    have hsqL : IsSquare (-(E⁄L).c₆ / (E⁄L).c₄) := by
      rw [hγL]; obtain ⟨c, hc⟩ := hsq; exact ⟨algebraMap Kv L c, by rw [hc, map_mul]⟩
    have hPL : (E⁄L).localPolynomial Rw = 1 - X := hL.2.1 hsqL
    have hnsqT : ¬ IsSquare (-T.c₆ / T.c₄) := by
      rw [hγT, hsq4]
      intro hdg
      apply hnd
      obtain ⟨c, hc⟩ := hsq
      obtain ⟨c', hc'⟩ := hdg
      have hc0 : c ≠ 0 := fun h ↦ hE.1 (by rw [hc, h, mul_zero])
      refine ⟨c' / c, ?_⟩
      rw [← sq, div_pow, eq_div_iff (pow_ne_zero 2 hc0)]
      have : d * (c * c) = c' * c' := by rw [← hc, hc']
      linear_combination this
    have hunrT : IsUnramifiedSquareClass Rv (-T.c₆ / T.c₄) := by
      rw [hγT, hunr4]
      exact isUnramifiedSquareClass_mul hunr_d (isUnramifiedSquareClass_of_isSquare hE.1 hsq)
    have hPT : T.localPolynomial Rv = 1 + X := hT.2.2.1 hnsqT hunrT
    rw [hPL, hPE, hPT]
    simp only [Polynomial.sub_comp, Polynomial.one_comp, Polynomial.X_comp]
    ring
  · by_cases hunr : IsUnramifiedSquareClass Rv γ
    · -- Case 2: `γ` is unramified non-square in `Kv` → `d * γ` is a square in `Kv`!
      have hsqL : IsSquare (algebraMap Kv L γ) := hunr_to_sqL γ hunr
      have hdg_sq : IsSquare (d * γ) :=
        ((isSquare_in_quad_ext hnd hδ2 hspan γ).mp hsqL).resolve_left hsq
      have hPE : E.localPolynomial Rv = 1 + X := hE.2.2.1 hsq hunr
      have hPT : T.localPolynomial Rv = 1 - X := hT.2.1 (by rwa [hγT, hsq4])
      have hPL : (E⁄L).localPolynomial Rw = 1 - X := hL.2.1 (by rwa [hγL])
      rw [hPL, hPE, hPT]
      simp only [Polynomial.sub_comp, Polynomial.one_comp, Polynomial.X_comp]
      ring
    · -- Case 3: `γ` is ramified in `Kv` → ALL THREE are additive (`1.comp (X^2) = 1 * 1`)!
      have hPE : E.localPolynomial Rv = 1 := hE.2.2.2 hunr
      have hnot_unrT : ¬ IsUnramifiedSquareClass Rv (-T.c₆ / T.c₄) := by
        rw [hγT, hunr4]
        intro hdg
        apply hunr
        have hinv := isUnramifiedSquareClass_inv hunr_d
        have hmul := isUnramifiedSquareClass_mul hinv hdg
        rwa [← mul_assoc, inv_mul_cancel₀ hd0, one_mul] at hmul
      have hPT : T.localPolynomial Rv = 1 := hT.2.2.2 hnot_unrT
      -- By `unramified_descent`, `E⁄L` CANNOT have multiplicative reduction over `Rw`!
      have hnot_unrL : ¬ IsUnramifiedSquareClass Rw (-(E⁄L).c₆ / (E⁄L).c₄) := by
        intro hunrL
        -- If `IsUnramifiedSquareClass Rw γ_L`, then `E⁄L` is multiplicative (so `(E⁄L).minimal Rw` has `v_w(c₄) = 1`).
        -- Wait: `unramified_descent` gives `C₀ : VariableChange Kv` and `U : VariableChange Rw` with
        -- `C₀ = U * C`, so `C₀ • E` is `Rv`-integral with `v_v((C₀ • E).c₄) = 1`, contradicting `hPE = 1`!
        let C : VariableChange L := ((E⁄L).exists_isMinimal Rw).choose
        have hminC : IsMinimal Rw (C • (E⁄L)) := ((E⁄L).exists_isMinimal Rw).choose_spec
        obtain ⟨C₀, U, hC₀⟩ := unramified_descent (Rv := Rv) (Rw := Rw) hgal_int htr E C
          (he1 C.u (Units.ne_zero _))
        -- `W0 := C₀ • E` satisfies `W0⁄L = U • (C • (E⁄L))`!
        have hW0_eq : (C₀ • E)⁄L = U.map (algebraMap Rw L) • (C • (E⁄L)) := by
          rw [baseChange, ← map_variableChange, hC₀, mul_smul]; rfl
        have hW0_int : IsIntegral Rv (C₀ • E) := by
          have hL_int : IsIntegral Rw ((C₀ • E)⁄L) := by
            rw [hW0_eq]
            refine ⟨U • (C • (E⁄L)).integralModel Rw, ?_⟩
            symm
            change (U • (C • (E⁄L)).integralModel Rw).map (algebraMap Rw L) = _
            rw [← map_variableChange]
            exact congrArg (U.map (algebraMap Rw L) • ·) (baseChange_integralModel_eq Rw (C • (E⁄L)))
          obtain ⟨W_Rw, hW_Rw⟩ := hL_int
          have hcoeff (x : Kv) (r : Rw) (hxr : algebraMap Kv L x = algebraMap Rw L r) :
              ∃ a : Rv, algebraMap Rv Kv a = x := by
            apply exists_algebraMap_of_val_le_one (R := Rv) (K := Kv)
            rw [← hval_eq, hxr, IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap]
            exact IsDedekindDomain.HeightOneSpectrum.intValuation_le_one _ _
          obtain ⟨a1, ha1⟩ := hcoeff (C₀ • E).a₁ W_Rw.a₁ (by
            have := congrArg WeierstrassCurve.a₁ hW_Rw; simpa [baseChange] using this)
          obtain ⟨a2, ha2⟩ := hcoeff (C₀ • E).a₂ W_Rw.a₂ (by
            have := congrArg WeierstrassCurve.a₂ hW_Rw; simpa [baseChange] using this)
          obtain ⟨a3, ha3⟩ := hcoeff (C₀ • E).a₃ W_Rw.a₃ (by
            have := congrArg WeierstrassCurve.a₃ hW_Rw; simpa [baseChange] using this)
          obtain ⟨a4, ha4⟩ := hcoeff (C₀ • E).a₄ W_Rw.a₄ (by
            have := congrArg WeierstrassCurve.a₄ hW_Rw; simpa [baseChange] using this)
          obtain ⟨a6, ha6⟩ := hcoeff (C₀ • E).a₆ W_Rw.a₆ (by
            have := congrArg WeierstrassCurve.a₆ hW_Rw; simpa [baseChange] using this)
          exact ⟨⟨a1, a2, a3, a4, a6⟩, by ext <;> simp [baseChange, ha1, ha2, ha3, ha4, ha6]⟩
        -- And `v_w((C • (E⁄L)).c₄) = 1` (because `E⁄L` is NOT additive: `localPolynomial = 1 - X` or `1 + X`)!
        have hPL_ne1 : (E⁄L).localPolynomial Rw ≠ 1 := by
          by_cases hsqL' : IsSquare (-(E⁄L).c₆ / (E⁄L).c₄)
          · rw [hL.2.1 hsqL']; intro h; have := congrArg (fun p : ℤ[X] ↦ p.coeff 1) h; simp at this
          · rw [hL.2.2.1 hsqL' hunrL]; intro h; have := congrArg (fun p : ℤ[X] ↦ p.coeff 1) h; simp at this
        have hc4_w_ne0 : ((C • (E⁄L)).reduction Rw).c₄ ≠ 0 := by
          intro hc4_0
          apply hPL_ne1
          rw [localPolynomial_eq_fiber Rw (E⁄L)]
          change fiberPoly ((C • (E⁄L)).reduction Rw) = 1
          have hΔ_0 : ((C • (E⁄L)).reduction Rw).Δ = 0 := by
            set WR := (C • (E⁄L)).integralModel Rw
            have hWR : WR⁄L = C • (E⁄L) := baseChange_integralModel_eq Rw (C • (E⁄L))
            change (WR.map (IsLocalRing.residue Rw)).Δ = 0
            rw [map_Δ, IsLocalRing.residue_eq_zero_iff]
            change WR.Δ ∈ (IsDiscreteValuationRing.maximalIdeal Rw).asIdeal
            rw [← IsDedekindDomain.HeightOneSpectrum.intValuation_lt_one_iff_mem,
              ← IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap (K := L)]
            have hΔ_eq : algebraMap Rw L WR.Δ = (C • (E⁄L)).Δ := by rw [← hWR]; simp [baseChange, map_Δ]
            change (IsDiscreteValuationRing.maximalIdeal Rw).valuation L (algebraMap Rw L WR.Δ) < 1
            rw [hΔ_eq]
            have hvc4_le : (IsDiscreteValuationRing.maximalIdeal Rw).valuation L ((C • (E⁄L)).c₄ ^ 3) ≤ 1 := by
              rw [← hWR, baseChange, map_c₄, ← map_pow,
                IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap]
              exact IsDedekindDomain.HeightOneSpectrum.intValuation_le_one _ _
            have hvΔ_lt : (IsDiscreteValuationRing.maximalIdeal Rw).valuation L (C • (E⁄L)).Δ <
                (IsDiscreteValuationRing.maximalIdeal Rw).valuation L ((C • (E⁄L)).c₄ ^ 3) := by
              rw [variableChange_Δ, variableChange_c₄, mul_pow, map_mul, map_mul, map_pow, map_pow,
                map_pow]
              have hpow : ((IsDiscreteValuationRing.maximalIdeal Rw).valuation L ((C.u⁻¹ : Lˣ) : L)) ^ 12 =
                  (((IsDiscreteValuationRing.maximalIdeal Rw).valuation L ((C.u⁻¹ : Lˣ) : L)) ^ 4) ^ 3 := by
                rw [← pow_mul]
              have hpos : 0 < (((IsDiscreteValuationRing.maximalIdeal Rw).valuation L ((C.u⁻¹ : Lˣ) : L)) ^ 4) ^ 3 :=
                pow_pos (pow_pos (zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr (Units.ne_zero _))) 4) 3
              rw [hpow]
              exact mul_lt_mul_of_pos_left hjL hpos
            exact lt_of_lt_of_le hvΔ_lt hvc4_le
          simp [fiberPoly, hΔ_0, hc4_0]
        -- Hence `v_v((C₀ • E).c₄) = v_w(((C₀ • E)⁄L).c₄) = v_w((C • (E⁄L)).c₄) = 1`!
        have hv_c4_v : (IsDiscreteValuationRing.maximalIdeal Rv).valuation Kv (C₀ • E).c₄ = 1 := by
          rw [← hval_eq]
          have h1 : algebraMap Kv L (C₀ • E).c₄ = ((C₀ • E)⁄L).c₄ := by simp [baseChange, map_c₄]
          rw [h1, hW0_eq, variableChange_c₄, map_mul, map_pow]
          have huU : (IsDiscreteValuationRing.maximalIdeal Rw).valuation L
              (((U.map (algebraMap Rw L)).u⁻¹ : Lˣ) : L) = 1 := by
            change (IsDiscreteValuationRing.maximalIdeal Rw).valuation L (algebraMap Rw L (U.u⁻¹ : Rwˣ)) = 1
            rw [IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap,
              IsDedekindDomain.HeightOneSpectrum.intValuation_eq_one_iff]
            exact IsLocalRing.notMem_maximalIdeal.mpr U.u⁻¹.isUnit
          rw [huU, one_pow, one_mul]
          set WR := (C • (E⁄L)).integralModel Rw
          have hWR : WR⁄L = C • (E⁄L) := baseChange_integralModel_eq Rw (C • (E⁄L))
          rw [← hWR, baseChange, map_c₄,
            IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap,
            IsDedekindDomain.HeightOneSpectrum.intValuation_eq_one_iff]
          change (WR.map (IsLocalRing.residue Rw)).c₄ ≠ 0 at hc4_w_ne0
          rw [map_c₄, ne_eq, IsLocalRing.residue_eq_zero_iff] at hc4_w_ne0
          exact hc4_w_ne0
        -- So `C₀ • E` is minimal over `Rv` with `c₄` a unit, hence `E.localPolynomial Rv ≠ 1`, contradiction!
        let : (C₀ • E).IsElliptic := inferInstance
        let : IsIntegral Rv (C₀ • E) := hW0_int
        have hW0_min : IsMinimal Rv (C₀ • E) := isMinimal_of_val_c4_eq_one Rv (C₀ • E) hv_c4_v
        have hPE_eq : E.localPolynomial Rv = fiberPoly ((C₀ • E).reduction Rv) := by
          rw [← localPolynomial_change Rv E C₀, localPolynomial_eq_fiber_of_isMinimal Rv (C₀ • E)]
        have hc4_v_ne0 : ((C₀ • E).reduction Rv).c₄ ≠ 0 := by
          set WR0 := (C₀ • E).integralModel Rv
          have hWR0 : WR0⁄Kv = C₀ • E := baseChange_integralModel_eq Rv (C₀ • E)
          change (WR0.map (IsLocalRing.residue Rv)).c₄ ≠ 0
          rw [map_c₄, ne_eq, IsLocalRing.residue_eq_zero_iff]
          change WR0.c₄ ∉ (IsDiscreteValuationRing.maximalIdeal Rv).asIdeal
          rw [← IsDedekindDomain.HeightOneSpectrum.intValuation_eq_one_iff,
            ← IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap (K := Kv)]
          have : algebraMap Rv Kv WR0.c₄ = (C₀ • E).c₄ := by rw [← hWR0]; simp [baseChange, map_c₄]
          change (IsDiscreteValuationRing.maximalIdeal Rv).valuation Kv (algebraMap Rv Kv WR0.c₄) = 1
          rw [this]; exact hv_c4_v
        rw [hPE] at hPE_eq
        simp only [fiberPoly] at hPE_eq
        by_cases hΔv : ((C₀ • E).reduction Rv).Δ = 0
        · by_cases hspv : (nodePoly ((C₀ • E).reduction Rv)).Splits
          · simp only [hΔv, ne_eq, not_true_eq_false, ↓reduceIte, hc4_v_ne0, not_false_eq_true,
              hspv, and_self] at hPE_eq
            have h1 := congrArg (fun p : ℤ[X] ↦ p.coeff 1) hPE_eq
            simp at h1; omega
          · simp only [hΔv, ne_eq, not_true_eq_false, ↓reduceIte, hc4_v_ne0, not_false_eq_true,
              hspv, and_false] at hPE_eq
            have h1 := congrArg (fun p : ℤ[X] ↦ p.coeff 1) hPE_eq
            simp at h1
        · simp only [hΔv, ne_eq, not_false_eq_true, ↓reduceIte] at hPE_eq
          have hcoeff2 := congrArg (fun p : ℤ[X] ↦ p.coeff 2) hPE_eq
          rw [Polynomial.coeff_one, if_neg (by norm_num), Polynomial.coeff_add,
            Polynomial.coeff_sub, Polynomial.coeff_one, if_neg (by norm_num),
            Polynomial.coeff_C_mul, Polynomial.coeff_X, if_neg (by norm_num),
            Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, if_pos rfl] at hcoeff2
          have hcard_pos : (0 : ℤ) < Nat.card (IsLocalRing.ResidueField Rv) := by
            rw [Nat.card_eq_fintype_card]; exact_mod_cast Fintype.card_pos
          linarith
      have hPL : (E⁄L).localPolynomial Rw = 1 := hL.2.2.2 hnot_unrL
      rw [hPL, hPE, hPT]
      simp

/-- Local quadratic base change for `v(E.j) > 1` in the RAMIFIED case (`e = 2, f = 1`). -/
private theorem localPoly_ramified_potMult
    {Rv Rw : Type*} [CommRing Rv] [IsDomain Rv] [IsDiscreteValuationRing Rv]
    [CommRing Rw] [IsDomain Rw] [IsDiscreteValuationRing Rw]
    {Kv L : Type*} [Field Kv] [CharZero Kv] [Algebra Rv Kv] [IsFractionRing Rv Kv]
    [Field L] [CharZero L] [Algebra Rw L] [IsFractionRing Rw L]
    [Algebra Rv Rw] [Algebra Kv L] [Algebra Rv L] [IsScalarTower Rv Rw L] [IsScalarTower Rv Kv L]
    [FiniteDimensional Kv L] [IsGalois Kv L]
    (hdeg : Module.finrank Kv L = 2)
    (hf1 : ∀ r : Rw, ∃ a : Rv, r - algebraMap Rv Rw a ∈ IsLocalRing.maximalIdeal Rw)
    (hcomplete_v : ∀ (u : ℕ → Rv),
      (∀ n, u (n + 1) - u n ∈ (IsLocalRing.maximalIdeal Rv) ^ n) →
        ∃ x : Rv, ∀ n, x - u n ∈ (IsLocalRing.maximalIdeal Rv) ^ n)
    (hcomplete_w : ∀ (u : ℕ → Rw),
      (∀ n, u (n + 1) - u n ∈ (IsLocalRing.maximalIdeal Rw) ^ n) →
        ∃ x : Rw, ∀ n, x - u n ∈ (IsLocalRing.maximalIdeal Rw) ^ n)
    (hval_sq : ∀ x : Kv,
      (IsDiscreteValuationRing.maximalIdeal Rw).valuation L (algebraMap Kv L x) =
        ((IsDiscreteValuationRing.maximalIdeal Rv).valuation Kv x) ^ 2)
    (σ : L ≃ₐ[Kv] L) (hσ : σ ≠ 1)
    {d : Kv} (hnd : ¬ IsSquare d) {δ : L} (hδ2 : δ ^ 2 = algebraMap Kv L d)
    (hσδ : σ δ = -δ)
    (E : WeierstrassCurve Kv) [E.IsElliptic]
    (hj : (IsDiscreteValuationRing.maximalIdeal Rv).valuation Kv E.Δ <
      (IsDiscreteValuationRing.maximalIdeal Rv).valuation Kv (E.c₄ ^ 3)) :
    (E⁄L).localPolynomial Rw =
      E.localPolynomial Rv * (quadTwist E d).localPolynomial Rv := by
  classical
  have hd0 : d ≠ 0 := fun h ↦ hnd ⟨0, by simp [h]⟩
  have hδ0 : δ ≠ 0 := fun h ↦ hd0 ((algebraMap Kv L).injective (by
    rw [← hδ2, h, zero_pow (by norm_num), map_zero]))
  have hspan := quad_span_of_galois hdeg σ hσ hδ0 hσδ
  have hhensel_v := hensel_artin_schreier hcomplete_v
  have hhensel_w := hensel_artin_schreier hcomplete_w
  have hlocal : IsLocalHom (algebraMap Rv Rw) := by
    refine ⟨fun x hx ↦ ?_⟩
    rw [← IsLocalRing.notMem_maximalIdeal]
    intro hmem
    have hv1 : (IsDiscreteValuationRing.maximalIdeal Rv).valuation Kv (algebraMap Rv Kv x) < 1 := by
      rw [IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap,
        IsDedekindDomain.HeightOneSpectrum.intValuation_lt_one_iff_mem]
      exact hmem
    have hv2 : (IsDiscreteValuationRing.maximalIdeal Rw).valuation L
        (algebraMap Rw L (algebraMap Rv Rw x)) = 1 := by
      rw [IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap,
        IsDedekindDomain.HeightOneSpectrum.intValuation_eq_one_iff]
      exact IsLocalRing.notMem_maximalIdeal.mpr hx
    rw [← IsScalarTower.algebraMap_apply Rv Rw L, IsScalarTower.algebraMap_apply Rv Kv L,
      hval_sq] at hv2
    have hlt2 : ((IsDiscreteValuationRing.maximalIdeal Rv).valuation Kv (algebraMap Rv Kv x)) ^ 2 < 1 := by
      rw [sq]
      calc _ ≤ 1 * (IsDiscreteValuationRing.maximalIdeal Rv).valuation Kv (algebraMap Rv Kv x) :=
            mul_le_mul_of_nonneg_right (le_of_lt hv1) zero_le
        _ = _ := one_mul _
        _ < 1 := hv1
    exact (ne_of_lt hlt2) hv2
  let T := quadTwist E d
  let : T.IsElliptic := quadTwist_isElliptic E hd0
  let : (E⁄L).IsElliptic := by unfold baseChange; infer_instance
  have hjT : (IsDiscreteValuationRing.maximalIdeal Rv).valuation Kv T.Δ <
      (IsDiscreteValuationRing.maximalIdeal Rv).valuation Kv (T.c₄ ^ 3) := by
    have hΔT : T.Δ = (2 ^ 12 * d ^ 6) * E.Δ := quadTwist_Δ E d
    have hc4T : T.c₄ ^ 3 = (2 ^ 12 * d ^ 6) * E.c₄ ^ 3 := by rw [quadTwist_c₄]; ring
    rw [hΔT, hc4T,
      Valuation.map_mul _ (2 ^ 12 * d ^ 6) E.Δ,
      Valuation.map_mul _ (2 ^ 12 * d ^ 6) (E.c₄ ^ 3)]
    have hpos : 0 < (IsDiscreteValuationRing.maximalIdeal Rv).valuation Kv (2 ^ 12 * d ^ 6) :=
      zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr (mul_ne_zero (by norm_num) (pow_ne_zero 6 hd0)))
    exact mul_lt_mul_of_pos_left hj hpos
  have hjL : (IsDiscreteValuationRing.maximalIdeal Rw).valuation L (E⁄L).Δ <
      (IsDiscreteValuationRing.maximalIdeal Rw).valuation L ((E⁄L).c₄ ^ 3) := by
    rw [baseChange, map_Δ, map_c₄, ← map_pow, hval_sq, hval_sq, sq, sq]
    exact mul_lt_mul'' hj hj zero_le zero_le
  have hE := localPolynomial_of_val_j_gt_one hhensel_v E hj
  have hT := localPolynomial_of_val_j_gt_one hhensel_v T hjT
  have hL := localPolynomial_of_val_j_gt_one hhensel_w (E⁄L) hjL
  set γ := -E.c₆ / E.c₄
  have hγT : -T.c₆ / T.c₄ = 4 * d * γ := by
    simp only [T, quadTwist_c₄, quadTwist_c₆, γ]
    have hc4_0 : E.c₄ ≠ 0 := by
      intro h0
      have h0' : -E.c₆ / E.c₄ = 0 := by rw [h0, div_zero]
      exact hE.1 h0'
    field_simp; ring
  have hγL : -(E⁄L).c₆ / (E⁄L).c₄ = algebraMap Kv L γ := by
    simp only [γ, baseChange, map_c₄, map_c₆, map_div₀, map_neg]
  have hsq4 : IsSquare (4 * d * γ) ↔ IsSquare (d * γ) := by
    constructor
    · rintro ⟨c, hc⟩; refine ⟨c / 2, ?_⟩
      have h2 : (2 : Kv) ≠ 0 := by norm_num
      rw [← sq, div_pow, eq_div_iff (pow_ne_zero 2 h2)]
      linear_combination hc
    · rintro ⟨c, hc⟩; refine ⟨2 * c, ?_⟩
      rw [show 4 * d * γ = 4 * (d * γ) by ring, hc]; ring
  have hunr4 : IsUnramifiedSquareClass Rv (4 * d * γ) ↔ IsUnramifiedSquareClass Rv (d * γ) := by
    have h4 : (4 : Kv) * d * γ = (2 : Kv) ^ 2 * (d * γ) := by ring
    rw [h4]; exact isUnramifiedSquareClass_mul_sq (by norm_num : (2 : Kv) ≠ 0)
  -- Helper: lifting `IsUnramifiedSquareClass Rv` to `Rw`.
  have hunr_lift (x : Kv) (hx : IsUnramifiedSquareClass Rv x) :
      IsUnramifiedSquareClass Rw (algebraMap Kv L x) := by
    obtain ⟨c, a, b, hc, heq, hu⟩ := hx
    refine ⟨algebraMap Kv L c, algebraMap Rv Rw a, algebraMap Rv Rw b,
      (map_ne_zero (algebraMap Kv L)).mpr hc, ?_, ?_⟩
    · rw [← map_pow, ← map_mul, heq, ← IsScalarTower.algebraMap_apply Rv Kv L,
        IsScalarTower.algebraMap_apply Rv Rw L]
      simp [map_ofNat]
    · have : (algebraMap Rv Rw a) ^ 2 + 4 * algebraMap Rv Rw b = algebraMap Rv Rw (a ^ 2 + 4 * b) := by
        simp [map_ofNat]
      rw [this]; exact hu.map (algebraMap Rv Rw)
  -- Key Fact 1: `¬ IsUnramifiedSquareClass Rv d` (from `f = 1`!).
  have hnot_unr_d : ¬ IsUnramifiedSquareClass Rv d := by
    rintro ⟨c, a, b, hc, heq, hu⟩
    -- `r_L := (c * δ - a) / 2` satisfies `r_L^2 + a * r_L - b = 0`, so `v_w(r_L) ≤ 1`, hence `r_L ∈ Rw`!
    let rL : L := (algebraMap Kv L c * δ - algebraMap Rv L a) / 2
    have hrL_eq : rL ^ 2 + algebraMap Rv L a * rL - algebraMap Rv L b = 0 := by
      have h2 : (2 : L) ≠ 0 := by norm_num
      have hsq_cδ : (algebraMap Kv L c * δ) ^ 2 = algebraMap Rv L (a ^ 2 + 4 * b) := by
        rw [mul_pow, hδ2, ← map_pow, ← map_mul, heq, ← IsScalarTower.algebraMap_apply Rv Kv L]
      dsimp only [rL]
      rw [map_add, map_pow, map_mul, map_ofNat] at hsq_cδ
      field_simp
      linear_combination hsq_cδ
    have hrL_val : (IsDiscreteValuationRing.maximalIdeal Rw).valuation L rL ≤ 1 := by
      by_contra hgt
      have hgt1 : 1 < (IsDiscreteValuationRing.maximalIdeal Rw).valuation L rL := lt_of_not_ge hgt
      have ha_le : (IsDiscreteValuationRing.maximalIdeal Rw).valuation L (algebraMap Rv L a) ≤ 1 := by
        rw [IsScalarTower.algebraMap_apply Rv Rw L,
          IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap]
        exact IsDedekindDomain.HeightOneSpectrum.intValuation_le_one _ _
      have hb_le : (IsDiscreteValuationRing.maximalIdeal Rw).valuation L (algebraMap Rv L b) ≤ 1 := by
        rw [IsScalarTower.algebraMap_apply Rv Rw L,
          IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap]
        exact IsDedekindDomain.HeightOneSpectrum.intValuation_le_one _ _
      have hlt_ar : (IsDiscreteValuationRing.maximalIdeal Rw).valuation L (algebraMap Rv L a * rL) <
          (IsDiscreteValuationRing.maximalIdeal Rw).valuation L (rL ^ 2) := by
        rw [map_mul, sq, map_mul]
        calc _ ≤ 1 * (IsDiscreteValuationRing.maximalIdeal Rw).valuation L rL :=
              mul_le_mul_of_nonneg_right ha_le zero_le
          _ = _ := one_mul _
          _ < _ := by
              have hpos : 0 < (IsDiscreteValuationRing.maximalIdeal Rw).valuation L rL :=
                lt_of_le_of_lt zero_le hgt1
              simpa [one_mul] using mul_lt_mul_of_pos_right hgt1 hpos
      have hlt_b : (IsDiscreteValuationRing.maximalIdeal Rw).valuation L (algebraMap Rv L b) <
          (IsDiscreteValuationRing.maximalIdeal Rw).valuation L (rL ^ 2) := by
        have hlt_r2 : 1 < (IsDiscreteValuationRing.maximalIdeal Rw).valuation L (rL ^ 2) := by
          rw [sq, map_mul]
          calc (1 : WithZero (Multiplicative ℤ)) < _ := hgt1
            _ = 1 * _ := (one_mul _).symm
            _ < _ := mul_lt_mul_of_pos_right hgt1 (lt_of_le_of_lt zero_le hgt1)
        exact lt_of_le_of_lt hb_le hlt_r2
      have hlt_sum : (IsDiscreteValuationRing.maximalIdeal Rw).valuation L
          (algebraMap Rv L a * rL - algebraMap Rv L b) <
          (IsDiscreteValuationRing.maximalIdeal Rw).valuation L (rL ^ 2) :=
        lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt hlt_ar hlt_b)
      have h0 : (IsDiscreteValuationRing.maximalIdeal Rw).valuation L (rL ^ 2) = 0 := by
        have heq0 : rL ^ 2 = -(algebraMap Rv L a * rL - algebraMap Rv L b) := by
          linear_combination hrL_eq
        have hval_eq' : (IsDiscreteValuationRing.maximalIdeal Rw).valuation L (rL ^ 2) =
            (IsDiscreteValuationRing.maximalIdeal Rw).valuation L
              (algebraMap Rv L a * rL - algebraMap Rv L b) := by
          rw [heq0, Valuation.map_neg]
        exact absurd hval_eq' (ne_of_gt hlt_sum)
      have hr2_pos : 0 < (IsDiscreteValuationRing.maximalIdeal Rw).valuation L (rL ^ 2) :=
        lt_trans (lt_of_le_of_lt zero_le hgt1) (by
          rw [sq, map_mul]; simpa [one_mul] using mul_lt_mul_of_pos_right hgt1
            (lt_of_le_of_lt zero_le hgt1))
      exact ne_of_gt hr2_pos h0
    obtain ⟨rRw, hrRw⟩ := exists_algebraMap_of_val_le_one hrL_val
    obtain ⟨r0, hr0⟩ := hf1 rRw
    -- `r0^2 + a * r0 - b ∈ 𝔪_v`!
    have hmem_v : r0 ^ 2 + a * r0 - b ∈ IsLocalRing.maximalIdeal Rv := by
      have hmem_w : algebraMap Rv Rw (r0 ^ 2 + a * r0 - b) ∈ IsLocalRing.maximalIdeal Rw := by
        have hzero : rRw ^ 2 + algebraMap Rv Rw a * rRw - algebraMap Rv Rw b = 0 := by
          apply IsFractionRing.injective Rw L
          rw [map_zero, map_sub, map_add, map_pow, map_mul, hrRw,
            ← IsScalarTower.algebraMap_apply Rv Rw L, ← IsScalarTower.algebraMap_apply Rv Rw L]
          exact hrL_eq
        have hdiff : algebraMap Rv Rw (r0 ^ 2 + a * r0 - b) =
            -(rRw - algebraMap Rv Rw r0) * (rRw + algebraMap Rv Rw r0 + algebraMap Rv Rw a) := by
          simp only [map_sub, map_add, map_pow, map_mul]
          linear_combination hzero
        rw [hdiff]
        exact Ideal.mul_mem_right _ _ (Submodule.neg_mem _ hr0)
      by_contra hnot
      have hu_v : IsUnit (r0 ^ 2 + a * r0 - b) := IsLocalRing.notMem_maximalIdeal.mp hnot
      exact IsLocalRing.notMem_maximalIdeal.mpr (hu_v.map (algebraMap Rv Rw)) hmem_w
    -- Lift to `IsSquare d` via `hhensel_v`!
    let z : Rv := hu.unit⁻¹ * (r0 ^ 2 + a * r0 - b)
    have hz : z ∈ IsLocalRing.maximalIdeal Rv := Ideal.mul_mem_left _ _ hmem_v
    obtain ⟨s, hs⟩ := isSquare_one_add_four_mul' hhensel_v hz
    have hsq_u : (2 * r0 + a) ^ 2 = (a ^ 2 + 4 * b) * (s : Rv) ^ 2 := by
      rw [hs]
      have huz : (a ^ 2 + 4 * b) * z = r0 ^ 2 + a * r0 - b := by
        dsimp only [z]
        have h1 : (a ^ 2 + 4 * b) * (hu.unit⁻¹ : Rvˣ) = 1 := Units.mul_inv hu.unit
        rw [← mul_assoc, h1, one_mul]
      linear_combination 4 * huz.symm
    have hs0 : algebraMap Rv Kv (s : Rv) ≠ 0 := (s.isUnit.map (algebraMap Rv Kv)).ne_zero
    apply hnd
    refine ⟨algebraMap Rv Kv (2 * r0 + a) / (c * algebraMap Rv Kv (s : Rv)), ?_⟩
    have hsq_K : (algebraMap Rv Kv (2 * r0 + a)) ^ 2 =
        c ^ 2 * d * (algebraMap Rv Kv (s : Rv)) ^ 2 := by
      rw [← map_pow, hsq_u, map_mul, map_pow, ← heq]
    rw [← sq, div_pow, eq_div_iff (pow_ne_zero 2 (mul_ne_zero hc hs0))]
    linear_combination -hsq_K
  -- Key Fact 2: `IsUnramifiedSquareClass Rw (algebraMap Kv L γ) → IsUnramifiedSquareClass Rv γ ∨ IsUnramifiedSquareClass Rv (d * γ)`!
  -- Proved via the universal identity `(2 b₀)^2 + a₀^2 (2 b₀) - (2 a₀^2 b₀ + 4 b₀^2) = 0`!
  have hunr_descend (hunrL : IsUnramifiedSquareClass Rw (algebraMap Kv L γ)) :
      IsUnramifiedSquareClass Rv γ ∨ IsUnramifiedSquareClass Rv (d * γ) := by
    obtain ⟨c, a, b, hc, heq, hu⟩ := hunrL
    obtain ⟨a0, ha0⟩ := hf1 a
    obtain ⟨b0, hb0⟩ := hf1 b
    have hu0 : IsUnit (a0 ^ 2 + 4 * b0) := by
      apply hlocal.1
      rw [← IsLocalRing.notMem_maximalIdeal]
      intro hmem
      have hdiff : (a ^ 2 + 4 * b) - algebraMap Rv Rw (a0 ^ 2 + 4 * b0) ∈
          IsLocalRing.maximalIdeal Rw := by
        have hid : (a ^ 2 + 4 * b) - algebraMap Rv Rw (a0 ^ 2 + 4 * b0) =
            (a - algebraMap Rv Rw a0) * (a + algebraMap Rv Rw a0) +
              4 * (b - algebraMap Rv Rw b0) := by
          simp only [map_add, map_pow, map_mul, map_ofNat]; ring
        rw [hid]
        exact Ideal.add_mem _ (Ideal.mul_mem_right _ _ ha0) (Ideal.mul_mem_left _ 4 hb0)
      have hsum := Ideal.add_mem _ hdiff hmem
      rw [sub_add_cancel] at hsum
      exact IsLocalRing.notMem_maximalIdeal.mpr hu hsum
    -- Consider `u * u₀ = A^2 + 4 * B` in `Rw`, where `A = a * a₀`, `B = a^2 b₀ + a₀^2 b + 4 b b₀`.
    let a0w : Rw := algebraMap Rv Rw a0
    let b0w : Rw := algebraMap Rv Rw b0
    let A : Rw := a * a0w
    let B : Rw := a ^ 2 * b0w + a0w ^ 2 * b + 4 * b * b0w
    let u_prod : Rw := (a ^ 2 + 4 * b) * (a0w ^ 2 + 4 * b0w)
    have hAB : A ^ 2 + 4 * B = u_prod := by dsimp only [A, B, u_prod]; ring
    have hu_prod : IsUnit u_prod := by
      refine hu.mul ?_
      have : a0w ^ 2 + 4 * b0w = algebraMap Rv Rw (a0 ^ 2 + 4 * b0) := by
        simp [a0w, b0w, map_ofNat]
      rw [this]; exact hu0.map (algebraMap Rv Rw)
    -- `r := 2 * b0w` is a root of `T^2 + A * T - B` mod `𝔪_w`!!
    let r : Rw := 2 * b0w
    have hmem_r : r ^ 2 + A * r - B ∈ IsLocalRing.maximalIdeal Rw := by
      have hid : r ^ 2 + A * r - B =
          (a - a0w) * (2 * a0w * b0w - (a + a0w) * b0w) -
            (b - b0w) * (a0w ^ 2 + 4 * b0w) := by
        dsimp only [r, A, B]; ring
      rw [hid]
      exact Ideal.sub_mem _ (Ideal.mul_mem_right _ _ ha0) (Ideal.mul_mem_right _ _ hb0)
    let z : Rw := hu_prod.unit⁻¹ * (r ^ 2 + A * r - B)
    have hz : z ∈ IsLocalRing.maximalIdeal Rw := Ideal.mul_mem_left _ _ hmem_r
    obtain ⟨s, hs⟩ := isSquare_one_add_four_mul' hhensel_w hz
    have hsq_prod : (2 * r + A) ^ 2 = u_prod * (s : Rw) ^ 2 := by
      rw [hs]
      have huz : u_prod * z = r ^ 2 + A * r - B := by
        dsimp only [z]
        have h1 : u_prod * (hu_prod.unit⁻¹ : Rwˣ) = 1 := Units.mul_inv hu_prod.unit
        rw [← mul_assoc, h1, one_mul]
      linear_combination 4 * huz.symm + hAB * (1 + 4 * z)
    -- Therefore `γ * (a0^2 + 4 b0)` is a square in `L`!
    have hs0 : algebraMap Rw L (s : Rw) ≠ 0 := (s.isUnit.map (algebraMap Rw L)).ne_zero
    have hsq_γu0 : IsSquare (algebraMap Kv L (γ * algebraMap Rv Kv (a0 ^ 2 + 4 * b0))) := by
      refine ⟨algebraMap Rw L (2 * r + A) / (c * algebraMap Rw L (s : Rw)), ?_⟩
      have hsq_L : (algebraMap Rw L (2 * r + A)) ^ 2 =
          c ^ 2 * algebraMap Kv L (γ * algebraMap Rv Kv (a0 ^ 2 + 4 * b0)) *
            (algebraMap Rw L (s : Rw)) ^ 2 := by
        rw [← map_pow, hsq_prod, map_mul, map_pow]
        congr 1
        dsimp only [u_prod]
        rw [map_mul, ← heq, map_mul]
        have hu0_L : algebraMap Rw L (a0w ^ 2 + 4 * b0w) =
            algebraMap Kv L (algebraMap Rv Kv (a0 ^ 2 + 4 * b0)) := by
          rw [← IsScalarTower.algebraMap_apply Rv Kv L, IsScalarTower.algebraMap_apply Rv Rw L]
          simp [a0w, b0w, map_ofNat]
        rw [hu0_L]; ring
      rw [← sq, div_pow, eq_div_iff (pow_ne_zero 2 (mul_ne_zero hc hs0))]
      linear_combination -hsq_L
    have hunr_u0 : IsUnramifiedSquareClass Rv (algebraMap Rv Kv (a0 ^ 2 + 4 * b0)) :=
      ⟨1, a0, b0, one_ne_zero, by simp, hu0⟩
    have hunr_u0_inv := isUnramifiedSquareClass_inv hunr_u0
    have hu0K : algebraMap Rv Kv (a0 ^ 2 + 4 * b0) ≠ 0 := (hu0.map (algebraMap Rv Kv)).ne_zero
    rcases (isSquare_in_quad_ext hnd hδ2 hspan _).mp hsq_γu0 with h1 | h2
    · left
      have h1' : IsUnramifiedSquareClass Rv (γ * algebraMap Rv Kv (a0 ^ 2 + 4 * b0)) :=
        isUnramifiedSquareClass_of_isSquare (mul_ne_zero hE.1 hu0K) h1
      have hmul := isUnramifiedSquareClass_mul h1' hunr_u0_inv
      rwa [mul_assoc, mul_inv_cancel₀ hu0K, mul_one] at hmul
    · right
      have h2' : IsUnramifiedSquareClass Rv (d * (γ * algebraMap Rv Kv (a0 ^ 2 + 4 * b0))) :=
        isUnramifiedSquareClass_of_isSquare (mul_ne_zero hd0 (mul_ne_zero hE.1 hu0K)) h2
      have hmul := isUnramifiedSquareClass_mul h2' hunr_u0_inv
      rwa [mul_assoc, mul_assoc, mul_inv_cancel₀ hu0K, mul_one] at hmul
  -- Now close all 3 cases cleanly!
  by_cases hsq : IsSquare γ
  · have hPE : E.localPolynomial Rv = 1 - X := hE.2.1 hsq
    have hPL : (E⁄L).localPolynomial Rw = 1 - X := hL.2.1 (by
      rw [hγL]; exact (isSquare_in_quad_ext hnd hδ2 hspan γ).mpr (Or.inl hsq))
    have hnot_unrT : ¬ IsUnramifiedSquareClass Rv (-T.c₆ / T.c₄) := by
      rw [hγT, hunr4]
      intro hdg
      apply hnot_unr_d
      have hinv := isUnramifiedSquareClass_inv
        (isUnramifiedSquareClass_of_isSquare (Rv := Rv) hE.1 hsq)
      have hmul := isUnramifiedSquareClass_mul hdg hinv
      rwa [mul_assoc, mul_inv_cancel₀ hE.1, mul_one] at hmul
    have hPT : T.localPolynomial Rv = 1 := hT.2.2.2 hnot_unrT
    rw [hPL, hPE, hPT, mul_one]
  · by_cases hunr : IsUnramifiedSquareClass Rv γ
    · have hPE : E.localPolynomial Rv = 1 + X := hE.2.2.1 hsq hunr
      have hnot_unrT : ¬ IsUnramifiedSquareClass Rv (-T.c₆ / T.c₄) := by
        rw [hγT, hunr4]
        intro hdg
        apply hnot_unr_d
        have hmul := isUnramifiedSquareClass_mul hdg (isUnramifiedSquareClass_inv hunr)
        rwa [mul_assoc, mul_inv_cancel₀ hE.1, mul_one] at hmul
      have hPT : T.localPolynomial Rv = 1 := hT.2.2.2 hnot_unrT
      have hnsqL : ¬ IsSquare (-(E⁄L).c₆ / (E⁄L).c₄) := by
        rw [hγL, isSquare_in_quad_ext hnd hδ2 hspan γ]
        rintro (h1 | h2)
        · exact hsq h1
        · exact hnot_unrT (by
            rw [hγT, hunr4]
            exact isUnramifiedSquareClass_of_isSquare (mul_ne_zero hd0 hE.1) h2)
      have hPL : (E⁄L).localPolynomial Rw = 1 + X := hL.2.2.1 hnsqL (by rw [hγL]; exact hunr_lift γ hunr)
      rw [hPL, hPE, hPT, mul_one]
    · have hPE : E.localPolynomial Rv = 1 := hE.2.2.2 hunr
      by_cases hdg_sq : IsSquare (d * γ)
      · have hPT : T.localPolynomial Rv = 1 - X := hT.2.1 (by rwa [hγT, hsq4])
        have hPL : (E⁄L).localPolynomial Rw = 1 - X := hL.2.1 (by
          rw [hγL]; exact (isSquare_in_quad_ext hnd hδ2 hspan γ).mpr (Or.inr hdg_sq))
        rw [hPL, hPE, hPT, one_mul]
      · by_cases hdg_unr : IsUnramifiedSquareClass Rv (d * γ)
        · have hPT : T.localPolynomial Rv = 1 + X := hT.2.2.1 (by rwa [hγT, hsq4]) (by rwa [hγT, hunr4])
          have hnsqL : ¬ IsSquare (-(E⁄L).c₆ / (E⁄L).c₄) := by
            rw [hγL, isSquare_in_quad_ext hnd hδ2 hspan γ]
            exact not_or.mpr ⟨hsq, hdg_sq⟩
          have hunrL : IsUnramifiedSquareClass Rw (-(E⁄L).c₆ / (E⁄L).c₄) := by
            rw [hγL]
            have h1 := hunr_lift (d * γ) hdg_unr
            rw [map_mul, ← hδ2] at h1
            exact (isUnramifiedSquareClass_mul_sq hδ0).mp h1
          have hPL : (E⁄L).localPolynomial Rw = 1 + X := hL.2.2.1 hnsqL hunrL
          rw [hPL, hPE, hPT, one_mul]
        · have hPT : T.localPolynomial Rv = 1 := hT.2.2.2 (by rwa [hγT, hunr4])
          have hnot_unrL : ¬ IsUnramifiedSquareClass Rw (-(E⁄L).c₆ / (E⁄L).c₄) := by
            rw [hγL]
            intro h
            rcases hunr_descend h with h1 | h2
            · exact hunr h1
            · exact hdg_unr h2
          have hPL : (E⁄L).localPolynomial Rw = 1 := hL.2.2.2 hnot_unrL
          rw [hPL, hPE, hPT, one_mul]

end HenselAndLocalBaseChange

section PotentialGoodAndRamified

/-- For a curve `W` with integral `j`-invariant (`v(W.c₄^3) ≤ v(W.Δ)`), multiplicative reduction
is impossible: `W` has either good reduction (minimal model `C • W` with `v((C • W).Δ) = 1`)
or additive reduction (`W.localPolynomial R = 1`). -/
private lemma localPolynomial_eq_one_of_potGood_not_good
    {R K : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [Field K] [Algebra R K] [IsFractionRing R K]
    (W : WeierstrassCurve K) [W.IsElliptic]
    (hj : (IsDiscreteValuationRing.maximalIdeal R).valuation K (W.c₄ ^ 3) ≤
      (IsDiscreteValuationRing.maximalIdeal R).valuation K W.Δ)
    (hng : ∀ C : VariableChange K, IsIntegral R (C • W) →
      (IsDiscreteValuationRing.maximalIdeal R).valuation K (C • W).Δ < 1) :
    W.localPolynomial R = 1 := by
  classical
  set v := (IsDiscreteValuationRing.maximalIdeal R).valuation K
  rw [localPolynomial_eq_fiber R W]
  set M := W.minimal R
  let C : VariableChange K := (W.exists_isMinimal R).choose
  have hC : C • W = M := rfl
  have hM_int : IsIntegral R M := inferInstance
  have hvMΔ_lt : v M.Δ < 1 := hng C hM_int
  have hvMc4_le : v (M.c₄ ^ 3) ≤ v M.Δ := by
    rw [← hC, variableChange_Δ, variableChange_c₄, mul_pow,
      Valuation.map_mul v _ (W.c₄ ^ 3), Valuation.map_mul v _ W.Δ]
    have hpow : v (((C.u⁻¹ : Kˣ) : K) ^ 4) ^ 3 = v (((C.u⁻¹ : Kˣ) : K) ^ 12) := by
      rw [map_pow, map_pow, ← pow_mul]
    rw [map_pow, hpow]
    exact mul_le_mul_of_nonneg_left hj zero_le
  set MR := M.integralModel R
  have hMR : MR⁄K = M := baseChange_integralModel_eq R M
  have hΔbar : (M.reduction R).Δ = 0 := by
    change (MR.map (IsLocalRing.residue R)).Δ = 0
    rw [map_Δ, IsLocalRing.residue_eq_zero_iff]
    change MR.Δ ∈ (IsDiscreteValuationRing.maximalIdeal R).asIdeal
    rw [← IsDedekindDomain.HeightOneSpectrum.intValuation_lt_one_iff_mem,
      ← IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap (K := K)]
    have : algebraMap R K MR.Δ = M.Δ := by rw [← hMR]; simp [baseChange, map_Δ]
    change v (algebraMap R K MR.Δ) < 1
    rw [this]; exact hvMΔ_lt
  have hc4bar : (M.reduction R).c₄ = 0 := by
    change (MR.map (IsLocalRing.residue R)).c₄ = 0
    rw [map_c₄, IsLocalRing.residue_eq_zero_iff]
    change MR.c₄ ∈ (IsDiscreteValuationRing.maximalIdeal R).asIdeal
    rw [← IsDedekindDomain.HeightOneSpectrum.intValuation_lt_one_iff_mem,
      ← IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap (K := K)]
    have h1 : algebraMap R K MR.c₄ = M.c₄ := by rw [← hMR]; simp [baseChange, map_c₄]
    change v (algebraMap R K MR.c₄) < 1
    rw [h1]
    have hc4_3 : v (M.c₄ ^ 3) < 1 := lt_of_le_of_lt hvMc4_le hvMΔ_lt
    rw [map_pow] at hc4_3
    by_contra hge
    have hge1 : 1 ≤ v M.c₄ := le_of_not_gt hge
    have h3 : 1 ≤ v M.c₄ ^ 3 := one_le_pow₀ hge1
    exact not_lt_of_ge h3 hc4_3
  change fiberPoly (M.reduction R) = 1
  simp [fiberPoly, hΔbar, hc4bar]

/-- If `C • W` is `R`-integral with `v((C • W).Δ) = 1`, then `C • W` is minimal with good
reduction, and `W.localPolynomial R = 1 - C a * X + C q * X ^ 2`. -/
private lemma localPolynomial_of_good_model
    {R K : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [Field K] [Algebra R K] [IsFractionRing R K]
    (W : WeierstrassCurve K) [W.IsElliptic]
    (V : VariableChange K) [IsIntegral R (V • W)]
    (hvΔ : (IsDiscreteValuationRing.maximalIdeal R).valuation K (V • W).Δ = 1) :
    let : IsMinimal R (V • W) := isMinimal_of_val_Δ_eq_one R (V • W) hvΔ
    let Wbar := (V • W).reduction R
    Wbar.Δ ≠ 0 ∧
      W.localPolynomial R =
        1 - C ((Nat.card (IsLocalRing.ResidueField R) : ℤ) + 1 -
          (Nat.card Wbar.toAffine.Point : ℤ)) * X +
          C (Nat.card (IsLocalRing.ResidueField R) : ℤ) * X ^ 2 := by
  classical
  let : IsMinimal R (V • W) := isMinimal_of_val_Δ_eq_one R (V • W) hvΔ
  have hΔne : ((V • W).reduction R).Δ ≠ 0 := by
    set WR := (V • W).integralModel R
    have hWR : WR⁄K = V • W := baseChange_integralModel_eq R (V • W)
    change (WR.map (IsLocalRing.residue R)).Δ ≠ 0
    rw [map_Δ, ne_eq, IsLocalRing.residue_eq_zero_iff]
    change WR.Δ ∉ (IsDiscreteValuationRing.maximalIdeal R).asIdeal
    rw [← IsDedekindDomain.HeightOneSpectrum.intValuation_eq_one_iff,
      ← IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap (K := K)]
    have : algebraMap R K WR.Δ = (V • W).Δ := by rw [← hWR]; simp [baseChange, map_Δ]
    change (IsDiscreteValuationRing.maximalIdeal R).valuation K (algebraMap R K WR.Δ) = 1
    rw [this]; exact hvΔ
  refine ⟨hΔne, ?_⟩
  rw [← localPolynomial_change R W V, localPolynomial_eq_fiber_of_isMinimal R (V • W)]
  simp [fiberPoly, hΔne]

/-- Local quadratic base change for `v(E.j) ≤ 1` (potential good reduction) in the INERT case
(`e = 1, f = 2`), valid in ALL residue characteristics including `2` and `3`. -/
private theorem localPoly_inert_potGood
    {Rv Rw : Type*} [CommRing Rv] [IsDomain Rv] [IsDiscreteValuationRing Rv]
    [CommRing Rw] [IsDomain Rw] [IsDiscreteValuationRing Rw]
    {Kv L : Type*} [Field Kv] [CharZero Kv] [Algebra Rv Kv] [IsFractionRing Rv Kv]
    [Field L] [CharZero L] [Algebra Rw L] [IsFractionRing Rw L]
    [Algebra Rv Rw] [Algebra Kv L] [Algebra Rv L] [IsScalarTower Rv Rw L] [IsScalarTower Rv Kv L]
    [FiniteDimensional Kv L] [IsGalois Kv L]
    [Fintype (IsLocalRing.ResidueField Rv)] [Fintype (IsLocalRing.ResidueField Rw)]
    (hdeg : Module.finrank Kv L = 2)
    (hres_card : Fintype.card (IsLocalRing.ResidueField Rw) =
      Fintype.card (IsLocalRing.ResidueField Rv) ^ 2)
    (hval_eq : ∀ x : Kv,
      (IsDiscreteValuationRing.maximalIdeal Rw).valuation L (algebraMap Kv L x) =
        (IsDiscreteValuationRing.maximalIdeal Rv).valuation Kv x)
    (hgal_int : ∀ (g : L ≃ₐ[Kv] L) (r : Rw), ∃ r' : Rw, algebraMap Rw L r' = g (algebraMap Rw L r))
    (he1 : ∀ x : L, x ≠ 0 → ∃ (a : Kv) (u : Rwˣ), x = algebraMap Kv L a * algebraMap Rw L u)
    (htr : ∃ θ : Rw, ∑ g : L ≃ₐ[Kv] L, g (algebraMap Rw L θ) = 1)
    (σ : L ≃ₐ[Kv] L) (hσ : σ ≠ 1)
    {d : Kv} (hnd : ¬ IsSquare d) {δ : L} (hδ2 : δ ^ 2 = algebraMap Kv L d)
    (hσδ : σ δ = -δ)
    (E : WeierstrassCurve Kv) [E.IsElliptic]
    (hj : (IsDiscreteValuationRing.maximalIdeal Rv).valuation Kv (E.c₄ ^ 3) ≤
      (IsDiscreteValuationRing.maximalIdeal Rv).valuation Kv E.Δ) :
    ((E⁄L).localPolynomial Rw).comp (X ^ 2) =
      E.localPolynomial Rv * (quadTwist E d).localPolynomial Rv := by
  classical
  have hd0 : d ≠ 0 := fun h ↦ hnd ⟨0, by simp [h]⟩
  have hδ0 : δ ≠ 0 := fun h ↦ hd0 ((algebraMap Kv L).injective (by
    rw [← hδ2, h, zero_pow (by norm_num), map_zero]))
  let T := quadTwist E d
  let : T.IsElliptic := quadTwist_isElliptic E hd0
  let : (E⁄L).IsElliptic := by unfold baseChange; infer_instance
  let : (T⁄L).IsElliptic := by unfold baseChange; infer_instance
  have hjT : (IsDiscreteValuationRing.maximalIdeal Rv).valuation Kv (T.c₄ ^ 3) ≤
      (IsDiscreteValuationRing.maximalIdeal Rv).valuation Kv T.Δ := by
    have hΔT : T.Δ = (2 ^ 12 * d ^ 6) * E.Δ := quadTwist_Δ E d
    have hc4T : T.c₄ ^ 3 = (2 ^ 12 * d ^ 6) * E.c₄ ^ 3 := by rw [quadTwist_c₄]; ring
    rw [hΔT, hc4T,
      Valuation.map_mul _ (2 ^ 12 * d ^ 6) (E.c₄ ^ 3),
      Valuation.map_mul _ (2 ^ 12 * d ^ 6) E.Δ]
    exact mul_le_mul_of_nonneg_left hj zero_le
  have hjL : (IsDiscreteValuationRing.maximalIdeal Rw).valuation L ((E⁄L).c₄ ^ 3) ≤
      (IsDiscreteValuationRing.maximalIdeal Rw).valuation L (E⁄L).Δ := by
    rw [baseChange, map_Δ, map_c₄, ← map_pow, hval_eq, hval_eq]
    exact hj
  -- Helper: descent of a good model over `Rw` to a good model over `Rv` via `unramified_descent`!
  have hdescend_good (W : WeierstrassCurve Kv) [W.IsElliptic]
      (C : VariableChange L) (hC_int : IsIntegral Rw (C • (W⁄L)))
      (hC_Δ : (IsDiscreteValuationRing.maximalIdeal Rw).valuation L (C • (W⁄L)).Δ = 1) :
      ∃ C₀ : VariableChange Kv, IsIntegral Rv (C₀ • W) ∧
        (IsDiscreteValuationRing.maximalIdeal Rv).valuation Kv (C₀ • W).Δ = 1 := by
    let : (W⁄L).IsElliptic := by unfold baseChange; infer_instance
    let : IsIntegral Rw (C • (W⁄L)) := hC_int
    have hC_min : IsMinimal Rw (C • (W⁄L)) := isMinimal_of_val_Δ_eq_one Rw (C • (W⁄L)) hC_Δ
    obtain ⟨C₀, U, hC₀⟩ := unramified_descent (Rv := Rv) (Rw := Rw) hgal_int htr W C
      (he1 C.u (Units.ne_zero _))
    have hW0_eq : (C₀ • W)⁄L = U.map (algebraMap Rw L) • (C • (W⁄L)) := by
      rw [baseChange, ← map_variableChange, hC₀, mul_smul]; rfl
    have hW0_int : IsIntegral Rv (C₀ • W) := by
      have hL_int : IsIntegral Rw ((C₀ • W)⁄L) := by
        rw [hW0_eq]
        refine ⟨U • (C • (W⁄L)).integralModel Rw, ?_⟩
        symm
        change (U • (C • (W⁄L)).integralModel Rw).map (algebraMap Rw L) = _
        rw [← map_variableChange]
        exact congrArg (U.map (algebraMap Rw L) • ·) (baseChange_integralModel_eq Rw (C • (W⁄L)))
      obtain ⟨W_Rw, hW_Rw⟩ := hL_int
      have hcoeff (x : Kv) (r : Rw) (hxr : algebraMap Kv L x = algebraMap Rw L r) :
          ∃ a : Rv, algebraMap Rv Kv a = x := by
        apply exists_algebraMap_of_val_le_one (R := Rv) (K := Kv)
        rw [← hval_eq, hxr, IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap]
        exact IsDedekindDomain.HeightOneSpectrum.intValuation_le_one _ _
      obtain ⟨a1, ha1⟩ := hcoeff (C₀ • W).a₁ W_Rw.a₁ (by
        have := congrArg WeierstrassCurve.a₁ hW_Rw; simpa [baseChange] using this)
      obtain ⟨a2, ha2⟩ := hcoeff (C₀ • W).a₂ W_Rw.a₂ (by
        have := congrArg WeierstrassCurve.a₂ hW_Rw; simpa [baseChange] using this)
      obtain ⟨a3, ha3⟩ := hcoeff (C₀ • W).a₃ W_Rw.a₃ (by
        have := congrArg WeierstrassCurve.a₃ hW_Rw; simpa [baseChange] using this)
      obtain ⟨a4, ha4⟩ := hcoeff (C₀ • W).a₄ W_Rw.a₄ (by
        have := congrArg WeierstrassCurve.a₄ hW_Rw; simpa [baseChange] using this)
      obtain ⟨a6, ha6⟩ := hcoeff (C₀ • W).a₆ W_Rw.a₆ (by
        have := congrArg WeierstrassCurve.a₆ hW_Rw; simpa [baseChange] using this)
      exact ⟨⟨a1, a2, a3, a4, a6⟩, by ext <;> simp [baseChange, ha1, ha2, ha3, ha4, ha6]⟩
    have hvΔ0 : (IsDiscreteValuationRing.maximalIdeal Rv).valuation Kv (C₀ • W).Δ = 1 := by
      rw [← hval_eq]
      have h1 : algebraMap Kv L (C₀ • W).Δ = ((C₀ • W)⁄L).Δ := by simp [baseChange, map_Δ]
      rw [h1, hW0_eq, variableChange_Δ, map_mul, map_pow, hC_Δ, mul_one]
      have huU : (IsDiscreteValuationRing.maximalIdeal Rw).valuation L
          (((U.map (algebraMap Rw L)).u⁻¹ : Lˣ) : L) = 1 := by
        change (IsDiscreteValuationRing.maximalIdeal Rw).valuation L (algebraMap Rw L (U.u⁻¹ : Rwˣ)) = 1
        rw [IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap,
          IsDedekindDomain.HeightOneSpectrum.intValuation_eq_one_iff]
        exact IsLocalRing.notMem_maximalIdeal.mpr U.u⁻¹.isUnit
      rw [huU, one_pow]
    exact ⟨C₀, hW0_int, hvΔ0⟩
  -- Split on whether `E⁄L` has a good model over `Rw`!
  by_cases hgood : ∃ C : VariableChange L, IsIntegral Rw (C • (E⁄L)) ∧
      (IsDiscreteValuationRing.maximalIdeal Rw).valuation L (C • (E⁄L)).Δ = 1
  · -- GOOD REDUCTION CASE: both `E` and `T` have good models over `Rv`!
    obtain ⟨C_L, hCL_int, hCL_Δ⟩ := hgood
    obtain ⟨C_E, hCE_int, hCE_Δ⟩ := hdescend_good E C_L hCL_int hCL_Δ
    have hT_L_good : IsIntegral Rw ((C_L * (twistChange E δ hδ0)⁻¹) • (T⁄L)) ∧
        (IsDiscreteValuationRing.maximalIdeal Rw).valuation L
          ((C_L * (twistChange E δ hδ0)⁻¹) • (T⁄L)).Δ = 1 := by
      have heq : (C_L * (twistChange E δ hδ0)⁻¹) • (T⁄L) = C_L • (E⁄L) := by
        rw [mul_smul, ← twistChange_smul E hδ0 hδ2, inv_smul_smul]
      rw [heq]; exact ⟨hCL_int, hCL_Δ⟩
    obtain ⟨C_T, hCT_int, hCT_Δ⟩ := hdescend_good T (C_L * (twistChange E δ hδ0)⁻¹)
      hT_L_good.1 hT_L_good.2
    let : IsIntegral Rv (C_E • E) := hCE_int
    let : IsIntegral Rv (C_T • T) := hCT_int
    have hPE := localPolynomial_of_good_model E C_E hCE_Δ
    have hPT := localPolynomial_of_good_model T C_T hCT_Δ
    -- Base-change `C_E • E` to `L` to get a good minimal model of `E⁄L` over `Rw`!
    set WE_R := (C_E • E).integralModel Rv
    set WT_R := (C_T • T).integralModel Rv
    have hWE_R : WE_R⁄Kv = C_E • E := baseChange_integralModel_eq Rv (C_E • E)
    have hWT_R : WT_R⁄Kv = C_T • T := baseChange_integralModel_eq Rv (C_T • T)
    have hWE_L_int : IsIntegral Rw ((C_E.map (algebraMap Kv L)) • (E⁄L)) := by
      refine ⟨WE_R.map (algebraMap Rv Rw), ?_⟩
      have h1 : (WE_R.map (algebraMap Rv Rw))⁄L = (WE_R⁄Kv)⁄L := by
        ext <;> simp [baseChange, ← IsScalarTower.algebraMap_apply Rv Rw L,
          IsScalarTower.algebraMap_apply Rv Kv L]
      rw [h1, hWE_R, baseChange, baseChange, map_variableChange]
    have hWT_L_int : IsIntegral Rw ((C_T.map (algebraMap Kv L)) • (T⁄L)) := by
      refine ⟨WT_R.map (algebraMap Rv Rw), ?_⟩
      have h1 : (WT_R.map (algebraMap Rv Rw))⁄L = (WT_R⁄Kv)⁄L := by
        ext <;> simp [baseChange, ← IsScalarTower.algebraMap_apply Rv Rw L,
          IsScalarTower.algebraMap_apply Rv Kv L]
      rw [h1, hWT_R, baseChange, baseChange, map_variableChange]
    have hWE_L_Δ : (IsDiscreteValuationRing.maximalIdeal Rw).valuation L
        ((C_E.map (algebraMap Kv L)) • (E⁄L)).Δ = 1 := by
      have h1 : (C_E.map (algebraMap Kv L)) • (E⁄L) = (C_E • E)⁄L := by
        rw [baseChange, baseChange, map_variableChange]
      rw [h1, baseChange, map_Δ, hval_eq, hCE_Δ]
    have hWT_L_Δ : (IsDiscreteValuationRing.maximalIdeal Rw).valuation L
        ((C_T.map (algebraMap Kv L)) • (T⁄L)).Δ = 1 := by
      have h1 : (C_T.map (algebraMap Kv L)) • (T⁄L) = (C_T • T)⁄L := by
        rw [baseChange, baseChange, map_variableChange]
      rw [h1, baseChange, map_Δ, hval_eq, hCT_Δ]
    let : IsIntegral Rw ((C_E.map (algebraMap Kv L)) • (E⁄L)) := hWE_L_int
    let : IsIntegral Rw ((C_T.map (algebraMap Kv L)) • (T⁄L)) := hWT_L_int
    have hPL := localPolynomial_of_good_model (E⁄L) (C_E.map (algebraMap Kv L)) hWE_L_Δ
    -- Build the residue field algebra `κ_v →+* κ_w` and automorphism `σ_res : κ_w ≃ₐ[κ_v] κ_w`!
    have hlocal : IsLocalHom (algebraMap Rv Rw) := by
      refine ⟨fun x hx ↦ ?_⟩
      rw [← IsLocalRing.notMem_maximalIdeal]
      intro hmem
      have hv1 : (IsDiscreteValuationRing.maximalIdeal Rv).valuation Kv (algebraMap Rv Kv x) < 1 := by
        rw [IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap,
          IsDedekindDomain.HeightOneSpectrum.intValuation_lt_one_iff_mem]
        exact hmem
      have hv2 : (IsDiscreteValuationRing.maximalIdeal Rw).valuation L
          (algebraMap Rw L (algebraMap Rv Rw x)) = 1 := by
        rw [IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap,
          IsDedekindDomain.HeightOneSpectrum.intValuation_eq_one_iff]
        exact IsLocalRing.notMem_maximalIdeal.mpr hx
      rw [← IsScalarTower.algebraMap_apply Rv Rw L, IsScalarTower.algebraMap_apply Rv Kv L,
        hval_eq] at hv2
      exact (ne_of_lt hv1) hv2
    let f_res : IsLocalRing.ResidueField Rv →+* IsLocalRing.ResidueField Rw :=
      IsLocalRing.ResidueField.map (algebraMap Rv Rw)
    let : Algebra (IsLocalRing.ResidueField Rv) (IsLocalRing.ResidueField Rw) := f_res.toAlgebra
    -- Induce `σR : Rw ≃+* Rw` and `σ_res : κ_w ≃ₐ[κ_v] κ_w`!
    let σR : Rw ≃+* Rw := {
      toFun := fun r ↦ (hgal_int σ r).choose
      invFun := fun r ↦ (hgal_int σ.symm r).choose
      left_inv := fun r ↦ IsFractionRing.injective Rw L (by
        rw [(hgal_int σ.symm _).choose_spec, (hgal_int σ _).choose_spec, σ.symm_apply_apply])
      right_inv := fun r ↦ IsFractionRing.injective Rw L (by
        rw [(hgal_int σ _).choose_spec, (hgal_int σ.symm _).choose_spec, σ.apply_symm_apply])
      map_mul' := fun x y ↦ IsFractionRing.injective Rw L (by
        have hxy := (hgal_int σ (x * y)).choose_spec
        have hx := (hgal_int σ x).choose_spec
        have hy := (hgal_int σ y).choose_spec
        rw [hxy, map_mul, map_mul, map_mul, hx, hy])
      map_add' := fun x y ↦ IsFractionRing.injective Rw L (by
        have hxy := (hgal_int σ (x + y)).choose_spec
        have hx := (hgal_int σ x).choose_spec
        have hy := (hgal_int σ y).choose_spec
        rw [hxy, map_add, map_add, map_add, hx, hy]) }
    have hσR_spec : ∀ r : Rw, algebraMap Rw L (σR r) = σ (algebraMap Rw L r) :=
      fun r ↦ (hgal_int σ r).choose_spec
    have hσR_local : IsLocalHom σR.toRingHom := by
      refine ⟨fun r hr ↦ ?_⟩
      have h1 : IsUnit (σR.symm (σR r)) := hr.map σR.symm.toRingHom
      simpa using h1
    have hσR_inv_local : IsLocalHom σR.symm.toRingHom := by
      refine ⟨fun r hr ↦ ?_⟩
      have h1 : IsUnit (σR (σR.symm r)) := hr.map σR.toRingHom
      simpa using h1
    let σ_res_hom : IsLocalRing.ResidueField Rw →+* IsLocalRing.ResidueField Rw :=
      IsLocalRing.ResidueField.map σR.toRingHom
    let σ_res_inv : IsLocalRing.ResidueField Rw →+* IsLocalRing.ResidueField Rw :=
      IsLocalRing.ResidueField.map σR.symm.toRingHom
    have hσ_res_comm : ∀ c : IsLocalRing.ResidueField Rv, σ_res_hom (f_res c) = f_res c := by
      intro c
      obtain ⟨a, rfl⟩ := IsLocalRing.residue_surjective c
      rw [IsLocalRing.ResidueField.map_residue, IsLocalRing.ResidueField.map_residue]
      congr 1
      apply IsFractionRing.injective Rw L
      change algebraMap Rw L (σR (algebraMap Rv Rw a)) = _
      rw [hσR_spec, ← IsScalarTower.algebraMap_apply Rv Rw L, IsScalarTower.algebraMap_apply Rv Kv L,
        σ.commutes]
    let σ_res : IsLocalRing.ResidueField Rw ≃ₐ[IsLocalRing.ResidueField Rv]
        IsLocalRing.ResidueField Rw := {
      toFun := σ_res_hom
      invFun := σ_res_inv
      left_inv := fun x ↦ by
        obtain ⟨r, rfl⟩ := IsLocalRing.residue_surjective x
        rw [IsLocalRing.ResidueField.map_residue, IsLocalRing.ResidueField.map_residue]
        simp
      right_inv := fun x ↦ by
        obtain ⟨r, rfl⟩ := IsLocalRing.residue_surjective x
        rw [IsLocalRing.ResidueField.map_residue, IsLocalRing.ResidueField.map_residue]
        simp
      map_mul' := σ_res_hom.map_mul
      map_add' := σ_res_hom.map_add
      commutes' := hσ_res_comm }
    -- Show `∀ x, σ_res x = x ↔ ∃ c, algebraMap κ_v κ_w c = x`!
    have hfix_res : ∀ x : IsLocalRing.ResidueField Rw,
        σ_res x = x ↔ ∃ c : IsLocalRing.ResidueField Rv,
          algebraMap (IsLocalRing.ResidueField Rv) (IsLocalRing.ResidueField Rw) c = x := by
      intro x
      constructor
      · intro hx
        by_contra hnot
        -- Exactly as in `localPoly_inert_potMult`: if `x ∉ im(f_res)` and `σ_res x = x`, contradiction!
        obtain ⟨α, rfl⟩ := IsLocalRing.residue_surjective x
        have hσ_inv : ∀ w : L, σ (σ w) = w := by
          have hcard : Fintype.card (L ≃ₐ[Kv] L) = 2 := by
            rw [← Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank, hdeg]
          have hfin : ({1, σ} : Finset (L ≃ₐ[Kv] L)) = Finset.univ := by
            apply Finset.eq_univ_of_card; rw [Finset.card_pair hσ.symm, hcard]
          have hmem : σ * σ ∈ ({1, σ} : Finset (L ≃ₐ[Kv] L)) := by rw [hfin]; exact Finset.mem_univ _
          rcases (by simpa using hmem : σ * σ = 1 ∨ σ * σ = σ) with h1 | h2
          · intro w; have := congrArg (fun g : L ≃ₐ[Kv] L ↦ g w) h1; simpa using this
          · exfalso; apply hσ; exact mul_left_cancel (a := σ) (by simpa using h2)
        have hfixL : ∀ w : L, σ w = w → ∃ c : Kv, algebraMap Kv L c = w := by
          intro w hw
          have hcard : Fintype.card (L ≃ₐ[Kv] L) = 2 := by
            rw [← Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank, hdeg]
          have hfin : ({1, σ} : Finset (L ≃ₐ[Kv] L)) = Finset.univ := by
            apply Finset.eq_univ_of_card; rw [Finset.card_pair hσ.symm, hcard]
          have hmem : w ∈ IntermediateField.fixedField (⊤ : Subgroup (L ≃ₐ[Kv] L)) := by
            rintro ⟨g, _⟩
            have hg : g ∈ ({1, σ} : Finset (L ≃ₐ[Kv] L)) := by rw [hfin]; exact Finset.mem_univ _
            rcases (by simpa using hg : g = 1 ∨ g = σ) with rfl | rfl
            · rfl
            · exact hw
          rw [IsGalois.fixedField_top] at hmem
          exact IntermediateField.mem_bot.mp hmem
        obtain ⟨trK, htrK⟩ := hfixL (algebraMap Rw L α + σ (algebraMap Rw L α)) (by
          rw [map_add, hσ_inv, add_comm])
        obtain ⟨nmK, hnmK⟩ := hfixL (algebraMap Rw L α * σ (algebraMap Rw L α)) (by
          rw [map_mul, hσ_inv, mul_comm])
        have hval_le_Rv (y : Kv) (r : Rw) (hyr : algebraMap Kv L y = algebraMap Rw L r) :
            ∃ a : Rv, algebraMap Rv Kv a = y := by
          apply exists_algebraMap_of_val_le_one (R := Rv) (K := Kv)
          rw [← hval_eq, hyr, IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap]
          exact IsDedekindDomain.HeightOneSpectrum.intValuation_le_one _ _
        obtain ⟨a, ha⟩ := hval_le_Rv trK (α + σR α) (by rw [htrK, map_add, hσR_spec])
        obtain ⟨b0, hb0⟩ := hval_le_Rv nmK (α * σR α) (by rw [hnmK, map_mul, hσR_spec])
        have hσα_res : IsLocalRing.residue Rw (σR α) = IsLocalRing.residue Rw α := by
          have h1 : σ_res (IsLocalRing.residue Rw α) = IsLocalRing.residue Rw (σR α) :=
            IsLocalRing.ResidueField.map_residue σR.toRingHom α
          rw [← h1, hx]
        have ha_rw : algebraMap Rv Rw a = α + σR α := by
          apply IsFractionRing.injective Rw L
          rw [← IsScalarTower.algebraMap_apply Rv Rw L, IsScalarTower.algebraMap_apply Rv Kv L,
            ha, htrK, map_add, hσR_spec]
        have hb_rw : algebraMap Rv Rw b0 = α * σR α := by
          apply IsFractionRing.injective Rw L
          rw [← IsScalarTower.algebraMap_apply Rv Rw L, IsScalarTower.algebraMap_apply Rv Kv L,
            hb0, hnmK, map_mul, hσR_spec]
        have h2α : f_res (IsLocalRing.residue Rv a) = 2 * IsLocalRing.residue Rw α := by
          rw [IsLocalRing.ResidueField.map_residue, ha_rw, map_add, hσα_res]; ring
        have hα2 : f_res (IsLocalRing.residue Rv b0) = IsLocalRing.residue Rw α ^ 2 := by
          rw [IsLocalRing.ResidueField.map_residue, hb_rw, map_mul, hσα_res, sq]
        by_cases h2 : (2 : IsLocalRing.ResidueField Rv) = 0
        · have hsq_surj : Function.Surjective (fun y : IsLocalRing.ResidueField Rv ↦ y ^ 2) := by
            apply Finite.injective_iff_surjective.mp
            intro y₁ y₂ hy; dsimp only at hy
            have hsub : (y₁ - y₂) ^ 2 = 0 := by
              have : (y₁ - y₂) ^ 2 = y₁ ^ 2 - y₂ ^ 2 - 2 * y₁ * y₂ + 2 * y₂ ^ 2 := by ring
              rw [this, h2, zero_mul, zero_mul, zero_mul, sub_zero, add_zero, hy, sub_self]
            exact sub_eq_zero.mp (eq_zero_of_pow_eq_zero hsub)
          obtain ⟨y, hy⟩ := hsq_surj (IsLocalRing.residue Rv b0)
          dsimp only at hy
          have h2w : (2 : IsLocalRing.ResidueField Rw) = 0 := by
            rw [← map_ofNat f_res 2, h2, map_zero]
          have hdiff0 : (f_res y - IsLocalRing.residue Rw α) ^ 2 = 0 := by
            have : (f_res y - IsLocalRing.residue Rw α) ^ 2 = f_res y ^ 2 -
                IsLocalRing.residue Rw α ^ 2 - 2 * f_res y * IsLocalRing.residue Rw α +
                2 * IsLocalRing.residue Rw α ^ 2 := by ring
            rw [this, h2w, zero_mul, zero_mul, zero_mul, sub_zero, add_zero, ← map_pow, hy,
              hα2, sub_self]
          exact hnot ⟨y, sub_eq_zero.mp (eq_zero_of_pow_eq_zero hdiff0)⟩
        · apply hnot; refine ⟨IsLocalRing.residue Rv a / 2, ?_⟩
          change f_res (IsLocalRing.residue Rv a / 2) = IsLocalRing.residue Rw α
          rw [map_div₀, map_ofNat, h2α]
          have h2w : (2 : IsLocalRing.ResidueField Rw) ≠ 0 := fun h0 ↦
            h2 (f_res.injective (by rw [map_ofNat, map_zero]; exact h0))
          field_simp
      · rintro ⟨c, rfl⟩
        exact σ_res.commutes c
    -- Now lift `J := C_E * (twistChange E δ)⁻¹ * C_T⁻¹` to `Rw`, reduce to `κ_w`, and apply
    -- `card_twist_eq_card_antiInv` + Section 2!
    let J : VariableChange L :=
      C_E.map (algebraMap Kv L) * (twistChange E δ hδ0)⁻¹ * (C_T.map (algebraMap Kv L))⁻¹
    have hJ_smul : J • ((C_T.map (algebraMap Kv L)) • (T⁄L)) =
        (C_E.map (algebraMap Kv L)) • (E⁄L) := by
      simp only [J, mul_smul, inv_smul_smul]
      rw [← twistChange_smul E hδ0 hδ2, inv_smul_smul]
    have hW_E_min : IsMinimal Rw ((C_E.map (algebraMap Kv L)) • (E⁄L)) :=
      isMinimal_of_val_Δ_eq_one Rw _ hWE_L_Δ
    have hW_T_min : IsMinimal Rw ((C_T.map (algebraMap Kv L)) • (T⁄L)) :=
      isMinimal_of_val_Δ_eq_one Rw _ hWT_L_Δ
    let : ((C_T.map (algebraMap Kv L)) • (T⁄L)).IsElliptic := inferInstance
    obtain ⟨J_R, hJ_R⟩ := minimal_change_lifts Rw J hJ_smul
    -- Check `σ(J) * J⁻¹ = negChange ((C_E • E)⁄L)`!
    have hσJ : J.map σ.toRingHom * J⁻¹ = negChange ((C_E.map (algebraMap Kv L)) • (E⁄L)) := by
      have hmap_CE : (C_E.map (algebraMap Kv L)).map σ.toRingHom = C_E.map (algebraMap Kv L) := by
        ext
        · change σ (algebraMap Kv L (C_E.u : Kv)) = algebraMap Kv L (C_E.u : Kv)
          exact σ.commutes _
        · change σ (algebraMap Kv L C_E.r) = algebraMap Kv L C_E.r; exact σ.commutes _
        · change σ (algebraMap Kv L C_E.s) = algebraMap Kv L C_E.s; exact σ.commutes _
        · change σ (algebraMap Kv L C_E.t) = algebraMap Kv L C_E.t; exact σ.commutes _
      have hmap_CT : (C_T.map (algebraMap Kv L)).map σ.toRingHom = C_T.map (algebraMap Kv L) := by
        ext
        · change σ (algebraMap Kv L (C_T.u : Kv)) = algebraMap Kv L (C_T.u : Kv)
          exact σ.commutes _
        · change σ (algebraMap Kv L C_T.r) = algebraMap Kv L C_T.r; exact σ.commutes _
        · change σ (algebraMap Kv L C_T.s) = algebraMap Kv L C_T.s; exact σ.commutes _
        · change σ (algebraMap Kv L C_T.t) = algebraMap Kv L C_T.t; exact σ.commutes _
      have hmap_tw : (twistChange E δ hδ0).map σ.toRingHom =
          VariableChange.mk (-1) 0 0 0 * twistChange E δ hδ0 := by
        rw [← twistChange_neg E hδ0]
        ext
        · change σ (2 * δ)⁻¹ = (2 * -δ)⁻¹
          rw [map_inv₀, map_mul, map_ofNat, hσδ]
        · change σ 0 = 0; exact map_zero _
        · change σ (-algebraMap Kv L E.a₁ / 2) = -algebraMap Kv L E.a₁ / 2
          rw [map_div₀, map_neg, map_ofNat, σ.commutes]
        · change σ (-algebraMap Kv L E.a₃ / 2) = -algebraMap Kv L E.a₃ / 2
          rw [map_div₀, map_neg, map_ofNat, σ.commutes]
      have hnegT : (VariableChange.mk (-1) 0 0 0 : VariableChange L) = negChange (T⁄L) := by
        ext <;> simp [negChange, T, quadTwist, baseChange]
      have hnegT_inv : (negChange (T⁄L))⁻¹ = negChange (T⁄L) :=
        inv_eq_of_mul_eq_one_left (negChange_sq (T⁄L))
      calc J.map σ.toRingHom * J⁻¹
          = (C_E.map (algebraMap Kv L) * ((twistChange E δ hδ0)⁻¹).map σ.toRingHom *
              (C_T.map (algebraMap Kv L))⁻¹) *
              (C_T.map (algebraMap Kv L) * twistChange E δ hδ0 * (C_E.map (algebraMap Kv L))⁻¹) := by
            simp only [J, variableChange_map_mul, variableChange_map_inv, hmap_CE, hmap_CT,
              mul_inv_rev, inv_inv, mul_assoc]
        _ = C_E.map (algebraMap Kv L) *
              ((twistChange E δ hδ0)⁻¹ * (negChange (T⁄L))⁻¹ * twistChange E δ hδ0) *
              (C_E.map (algebraMap Kv L))⁻¹ := by
            rw [variableChange_map_inv, hmap_tw, hnegT, mul_inv_rev]
            group
        _ = C_E.map (algebraMap Kv L) *
              ((twistChange E δ hδ0)⁻¹ * negChange (T⁄L) * ((twistChange E δ hδ0)⁻¹)⁻¹) *
              (C_E.map (algebraMap Kv L))⁻¹ := by
            rw [hnegT_inv, inv_inv]
        _ = C_E.map (algebraMap Kv L) * negChange ((twistChange E δ hδ0)⁻¹ • (T⁄L)) *
              (C_E.map (algebraMap Kv L))⁻¹ := by
            rw [negChange_conj]
        _ = C_E.map (algebraMap Kv L) * negChange (E⁄L) * (C_E.map (algebraMap Kv L))⁻¹ := by
            rw [← twistChange_smul E hδ0 hδ2, inv_smul_smul]
        _ = negChange ((C_E.map (algebraMap Kv L)) • (E⁄L)) := negChange_conj _ _
    -- Reduce `J_R`, `WE_R`, `WT_R` mod `𝔪_w` and match with `(C_E • E).reduction Rv`, `(C_T • T).reduction Rv`!
    let : IsMinimal Rv (C_E • E) := isMinimal_of_val_Δ_eq_one Rv (C_E • E) hCE_Δ
    let : IsMinimal Rv (C_T • T) := isMinimal_of_val_Δ_eq_one Rv (C_T • T) hCT_Δ
    set U_bar := (C_E • E).reduction Rv
    set V_bar := (C_T • T).reduction Rv
    have hU_eq : U_bar = WE_R.map (IsLocalRing.residue Rv) := rfl
    have hV_eq : V_bar = WT_R.map (IsLocalRing.residue Rv) := rfl
    have hU_ell : U_bar.IsElliptic := ⟨isUnit_iff_ne_zero.mpr hPE.1⟩
    have hV_ell : V_bar.IsElliptic := ⟨isUnit_iff_ne_zero.mpr hPT.1⟩
    let : U_bar.IsElliptic := hU_ell
    let : V_bar.IsElliptic := hV_ell
    -- `(C_E.map ... • (E⁄L)).reduction Rw = U_bar⁄κ_w`!
    have hWE_L_int_eq : ((C_E.map (algebraMap Kv L)) • (E⁄L)).integralModel Rw =
        WE_R.map (algebraMap Rv Rw) := by
      apply WeierstrassCurve.map_injective (f := algebraMap Rw L) (IsFractionRing.injective Rw L)
      dsimp only
      rw [show (((C_E.map (algebraMap Kv L)) • (E⁄L)).integralModel Rw).map (algebraMap Rw L) =
          (C_E.map (algebraMap Kv L)) • (E⁄L) from baseChange_integralModel_eq Rw _]
      have h1 : (WE_R.map (algebraMap Rv Rw)).map (algebraMap Rw L) = (WE_R⁄Kv)⁄L := by
        ext <;> simp [baseChange, ← IsScalarTower.algebraMap_apply Rv Rw L,
          IsScalarTower.algebraMap_apply Rv Kv L]
      rw [h1, hWE_R, baseChange, baseChange, map_variableChange]
    have hWT_L_int_eq : ((C_T.map (algebraMap Kv L)) • (T⁄L)).integralModel Rw =
        WT_R.map (algebraMap Rv Rw) := by
      apply WeierstrassCurve.map_injective (f := algebraMap Rw L) (IsFractionRing.injective Rw L)
      dsimp only
      rw [show (((C_T.map (algebraMap Kv L)) • (T⁄L)).integralModel Rw).map (algebraMap Rw L) =
          (C_T.map (algebraMap Kv L)) • (T⁄L) from baseChange_integralModel_eq Rw _]
      have h1 : (WT_R.map (algebraMap Rv Rw)).map (algebraMap Rw L) = (WT_R⁄Kv)⁄L := by
        ext <;> simp [baseChange, ← IsScalarTower.algebraMap_apply Rv Rw L,
          IsScalarTower.algebraMap_apply Rv Kv L]
      rw [h1, hWT_R, baseChange, baseChange, map_variableChange]
    have hred_E_L : ((C_E.map (algebraMap Kv L)) • (E⁄L)).reduction Rw =
        U_bar⁄(IsLocalRing.ResidueField Rw) := by
      change (((C_E.map (algebraMap Kv L)) • (E⁄L)).integralModel Rw).map (IsLocalRing.residue Rw) =
        (WE_R.map (IsLocalRing.residue Rv)).map f_res
      rw [hWE_L_int_eq]
      ext <;> simp [f_res, IsLocalRing.ResidueField.map_residue]
    have hred_T_L : ((C_T.map (algebraMap Kv L)) • (T⁄L)).reduction Rw =
        V_bar⁄(IsLocalRing.ResidueField Rw) := by
      change (((C_T.map (algebraMap Kv L)) • (T⁄L)).integralModel Rw).map (IsLocalRing.residue Rw) =
        (WT_R.map (IsLocalRing.residue Rv)).map f_res
      rw [hWT_L_int_eq]
      ext <;> simp [f_res, IsLocalRing.ResidueField.map_residue]
    let J_bar : VariableChange (IsLocalRing.ResidueField Rw) := J_R.map (IsLocalRing.residue Rw)
    have hJ_bar_smul : J_bar • (V_bar⁄(IsLocalRing.ResidueField Rw)) =
        U_bar⁄(IsLocalRing.ResidueField Rw) := by
      rw [← hred_E_L, ← hred_T_L]
      exact (reduction_change Rw J_R (hJ_R.symm ▸ hJ_smul)).symm
    have hJ_bar_σ : J_bar.map σ_res.toRingHom * J_bar⁻¹ =
        negChange (U_bar⁄(IsLocalRing.ResidueField Rw)) := by
      have hlift_eq : J_R.map σR.toRingHom * J_R⁻¹ = negChange (WE_R.map (algebraMap Rv Rw)) := by
        have hinj : Function.Injective (fun V : VariableChange Rw ↦ V.map (algebraMap Rw L)) := by
          intro A B hAB
          ext
          · exact IsFractionRing.injective Rw L (by
              have := congrArg (fun X : VariableChange L ↦ (X.u : L)) hAB; simpa using this)
          · exact IsFractionRing.injective Rw L (by
              have := congrArg VariableChange.r hAB; simpa using this)
          · exact IsFractionRing.injective Rw L (by
              have := congrArg VariableChange.s hAB; simpa using this)
          · exact IsFractionRing.injective Rw L (by
              have := congrArg VariableChange.t hAB; simpa using this)
        apply hinj
        dsimp only
        rw [variableChange_map_mul, variableChange_map_inv, hJ_R]
        have hmap_σ : (J_R.map σR.toRingHom).map (algebraMap Rw L) = J.map σ.toRingHom := by
          rw [← hJ_R]
          ext <;> simp [hσR_spec]
        rw [hmap_σ, hσJ, ← hWE_L_int_eq]
        have hW_eq : (((C_E.map (algebraMap Kv L)) • (E⁄L)).integralModel Rw).map (algebraMap Rw L) =
            (C_E.map (algebraMap Kv L)) • (E⁄L) :=
          baseChange_integralModel_eq Rw ((C_E.map (algebraMap Kv L)) • (E⁄L))
        ext
        · simp [negChange]
        · simp [negChange]
        · simp only [VariableChange.map_s, negChange, map_neg, neg_inj]
          exact (congrArg WeierstrassCurve.a₁ hW_eq).symm
        · simp only [VariableChange.map_t, negChange, map_neg, neg_inj]
          exact (congrArg WeierstrassCurve.a₃ hW_eq).symm
      have hres_map := congrArg (fun V : VariableChange Rw ↦ V.map (IsLocalRing.residue Rw)) hlift_eq
      rw [variableChange_map_mul, variableChange_map_inv] at hres_map
      have h1 : (J_R.map σR.toRingHom).map (IsLocalRing.residue Rw) = J_bar.map σ_res.toRingHom := by
        ext
        · change IsLocalRing.residue Rw (σR (J_R.u : Rw)) = σ_res (IsLocalRing.residue Rw (J_R.u : Rw))
          exact (IsLocalRing.ResidueField.map_residue σR.toRingHom _).symm
        · exact (IsLocalRing.ResidueField.map_residue σR.toRingHom _).symm
        · exact (IsLocalRing.ResidueField.map_residue σR.toRingHom _).symm
        · exact (IsLocalRing.ResidueField.map_residue σR.toRingHom _).symm
      have h2 : (negChange (WE_R.map (algebraMap Rv Rw))).map (IsLocalRing.residue Rw) =
          negChange (U_bar⁄(IsLocalRing.ResidueField Rw)) := by
        have hU_red : (WE_R.map (algebraMap Rv Rw)).map (IsLocalRing.residue Rw) =
            U_bar⁄(IsLocalRing.ResidueField Rw) := by
          rw [← hWE_L_int_eq]; exact hred_E_L
        ext
        · simp [negChange]
        · simp [negChange]
        · simp only [VariableChange.map_s, negChange, map_neg, neg_inj]
          exact congrArg WeierstrassCurve.a₁ hU_red
        · simp only [VariableChange.map_t, negChange, map_neg, neg_inj]
          exact congrArg WeierstrassCurve.a₃ hU_red
      rwa [h1, h2] at hres_map
    -- Apply `card_twist_eq_card_antiInv` + Section 2 (`card_add_antiInv_eq`, `card_quadratic_eq_mul_antiInv`, `inert_good_poly_mul`)!
    have hσ_res2 : ∀ z : IsLocalRing.ResidueField Rw, σ_res (σ_res z) = z := by
      have hσ_inv : ∀ w : L, σ (σ w) = w := by
        have hcard : Fintype.card (L ≃ₐ[Kv] L) = 2 := by
          rw [← Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank, hdeg]
        have hfin : ({1, σ} : Finset (L ≃ₐ[Kv] L)) = Finset.univ := by
          apply Finset.eq_univ_of_card; rw [Finset.card_pair hσ.symm, hcard]
        have hmem : σ * σ ∈ ({1, σ} : Finset (L ≃ₐ[Kv] L)) := by rw [hfin]; exact Finset.mem_univ _
        rcases (by simpa using hmem : σ * σ = 1 ∨ σ * σ = σ) with h1 | h2
        · intro w; have := congrArg (fun g : L ≃ₐ[Kv] L ↦ g w) h1; simpa using this
        · exfalso; apply hσ; exact mul_left_cancel (a := σ) (by simpa using h2)
      intro z
      obtain ⟨r, rfl⟩ := IsLocalRing.residue_surjective z
      change σ_res_hom (σ_res_hom (IsLocalRing.residue Rw r)) = IsLocalRing.residue Rw r
      rw [IsLocalRing.ResidueField.map_residue, IsLocalRing.ResidueField.map_residue]
      congr 1
      apply IsFractionRing.injective Rw L
      change algebraMap Rw L (σR (σR r)) = algebraMap Rw L r
      rw [hσR_spec, hσR_spec, hσ_inv]
    have hcard_V := card_twist_eq_card_antiInv σ_res hfix_res U_bar V_bar J_bar hJ_bar_smul hJ_bar_σ
    have hcard_sum := card_add_antiInv_eq hres_card σ_res hfix_res U_bar
    have hcard_mul := card_quadratic_eq_mul_antiInv hres_card σ_res hσ_res2 hfix_res U_bar
    have hpoly := inert_good_poly_mul (q := Fintype.card (IsLocalRing.ResidueField Rv))
      (nE := Nat.card U_bar.toAffine.Point)
      (nT := Nat.card V_bar.toAffine.Point)
      (nΛ := Nat.card (U_bar.toAffine.baseChange (IsLocalRing.ResidueField Rw)).Point)
      (by rw [hcard_V]; exact_mod_cast hcard_sum)
      (by rw [hcard_V]; exact_mod_cast hcard_mul)
    rw [hPE.2, hPT.2, hPL.2, hred_E_L]
    have hq_v : Nat.card (IsLocalRing.ResidueField Rv) = Fintype.card (IsLocalRing.ResidueField Rv) :=
      Nat.card_eq_fintype_card
    have hq_w : Nat.card (IsLocalRing.ResidueField Rw) = Fintype.card (IsLocalRing.ResidueField Rw) :=
      Nat.card_eq_fintype_card
    have hq_w_sq : (Nat.card (IsLocalRing.ResidueField Rw) : ℤ) =
        (Fintype.card (IsLocalRing.ResidueField Rv) : ℤ) ^ 2 := by
      rw [hq_w, hres_card]; push_cast; rfl
    rw [hq_v, hq_w_sq]
    have hU_bc : (U_bar⁄(IsLocalRing.ResidueField Rw)).toAffine =
        U_bar.toAffine.baseChange (IsLocalRing.ResidueField Rw) := rfl
    rw [hU_bc]
    have hcomp : (1 - C ((Fintype.card (IsLocalRing.ResidueField Rv) : ℤ) ^ 2 + 1 -
        (Nat.card (U_bar.toAffine.baseChange (IsLocalRing.ResidueField Rw)).Point : ℤ)) * X +
        C ((Fintype.card (IsLocalRing.ResidueField Rv) : ℤ) ^ 2) * X ^ 2).comp (X ^ 2) =
        1 - C ((Fintype.card (IsLocalRing.ResidueField Rv) : ℤ) ^ 2 + 1 -
          (Nat.card (U_bar.toAffine.baseChange (IsLocalRing.ResidueField Rw)).Point : ℤ)) * X ^ 2 +
        C ((Fintype.card (IsLocalRing.ResidueField Rv) : ℤ) ^ 2) * X ^ 4 := by
      simp only [Polynomial.add_comp, Polynomial.sub_comp, Polynomial.mul_comp, Polynomial.one_comp,
        Polynomial.C_comp, Polynomial.X_comp, Polynomial.pow_comp]
      ring
    rw [hcomp, hpoly]
  · -- ADDITIVE REDUCTION CASE: `E⁄L`, `E`, `T` ALL have `localPolynomial = 1`!
    have hngL : ∀ C : VariableChange L, IsIntegral Rw (C • (E⁄L)) →
        (IsDiscreteValuationRing.maximalIdeal Rw).valuation L (C • (E⁄L)).Δ < 1 := by
      intro C hC_int
      have hle : (IsDiscreteValuationRing.maximalIdeal Rw).valuation L (C • (E⁄L)).Δ ≤ 1 := by
        obtain ⟨W_Rw, hW_Rw⟩ := hC_int
        rw [hW_Rw, baseChange, map_Δ,
          IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap]
        exact IsDedekindDomain.HeightOneSpectrum.intValuation_le_one _ _
      exact lt_of_le_of_ne hle fun heq ↦ hgood ⟨C, hC_int, heq⟩
    have hngE : ∀ C : VariableChange Kv, IsIntegral Rv (C • E) →
        (IsDiscreteValuationRing.maximalIdeal Rv).valuation Kv (C • E).Δ < 1 := by
      intro C hC_int
      have hle : (IsDiscreteValuationRing.maximalIdeal Rv).valuation Kv (C • E).Δ ≤ 1 := by
        obtain ⟨W_Rv, hW_Rv⟩ := hC_int
        rw [hW_Rv, baseChange, map_Δ,
          IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap]
        exact IsDedekindDomain.HeightOneSpectrum.intValuation_le_one _ _
      refine lt_of_le_of_ne hle fun heq ↦ hgood ⟨C.map (algebraMap Kv L), ?_, ?_⟩
      · obtain ⟨W_Rv, hW_Rv⟩ := hC_int
        refine ⟨W_Rv.map (algebraMap Rv Rw), ?_⟩
        have h1 : (W_Rv.map (algebraMap Rv Rw))⁄L = (W_Rv⁄Kv)⁄L := by
          ext <;> simp [baseChange, ← IsScalarTower.algebraMap_apply Rv Rw L,
            IsScalarTower.algebraMap_apply Rv Kv L]
        rw [h1, ← hW_Rv, baseChange, baseChange, map_variableChange]
      · have h1 : (C.map (algebraMap Kv L)) • (E⁄L) = (C • E)⁄L := by
          rw [baseChange, baseChange, map_variableChange]
        rw [h1, baseChange, map_Δ, hval_eq, heq]
    have hngT : ∀ C : VariableChange Kv, IsIntegral Rv (C • T) →
        (IsDiscreteValuationRing.maximalIdeal Rv).valuation Kv (C • T).Δ < 1 := by
      intro C hC_int
      have hle : (IsDiscreteValuationRing.maximalIdeal Rv).valuation Kv (C • T).Δ ≤ 1 := by
        obtain ⟨W_Rv, hW_Rv⟩ := hC_int
        rw [hW_Rv, baseChange, map_Δ,
          IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap]
        exact IsDedekindDomain.HeightOneSpectrum.intValuation_le_one _ _
      refine lt_of_le_of_ne hle fun heq ↦ hgood ⟨C.map (algebraMap Kv L) * twistChange E δ hδ0, ?_, ?_⟩
      · obtain ⟨W_Rv, hW_Rv⟩ := hC_int
        refine ⟨W_Rv.map (algebraMap Rv Rw), ?_⟩
        have h1 : (W_Rv.map (algebraMap Rv Rw))⁄L = (W_Rv⁄Kv)⁄L := by
          ext <;> simp [baseChange, ← IsScalarTower.algebraMap_apply Rv Rw L,
            IsScalarTower.algebraMap_apply Rv Kv L]
        rw [h1, ← hW_Rv, mul_smul, twistChange_smul E hδ0 hδ2, baseChange, baseChange,
          map_variableChange]
      · have h1 : (C.map (algebraMap Kv L) * twistChange E δ hδ0) • (E⁄L) = (C • T)⁄L := by
          rw [mul_smul, twistChange_smul E hδ0 hδ2, baseChange, baseChange, map_variableChange]
        rw [h1, baseChange, map_Δ, hval_eq, heq]
    rw [localPolynomial_eq_one_of_potGood_not_good (E⁄L) hjL hngL,
      localPolynomial_eq_one_of_potGood_not_good E hj hngE,
      localPolynomial_eq_one_of_potGood_not_good T hjT hngT]
    simp

/-- Universal 15-line proof that at ANY ramified prime (`e = 2, f = 1`), `E` and `quadTwist E d`
CANNOT both have good reduction over `Rv` (works in ALL residue characteristics including `2`!). -/
private lemma not_both_good_ramified
    {Rv Rw : Type*} [CommRing Rv] [IsDomain Rv] [IsDiscreteValuationRing Rv]
    [CommRing Rw] [IsDomain Rw] [IsDiscreteValuationRing Rw]
    {Kv L : Type*} [Field Kv] [CharZero Kv] [Algebra Rv Kv] [IsFractionRing Rv Kv]
    [Field L] [CharZero L] [Algebra Rw L] [IsFractionRing Rw L]
    [Algebra Rv Rw] [Algebra Kv L] [Algebra Rv L] [IsScalarTower Rv Rw L] [IsScalarTower Rv Kv L]
    (hf1 : ∀ r : Rw, ∃ a : Rv, r - algebraMap Rv Rw a ∈ IsLocalRing.maximalIdeal Rw)
    (hval_sq : ∀ x : Kv,
      (IsDiscreteValuationRing.maximalIdeal Rw).valuation L (algebraMap Kv L x) =
        ((IsDiscreteValuationRing.maximalIdeal Rv).valuation Kv x) ^ 2)
    (hgal_int : ∀ (g : L ≃ₐ[Kv] L) (r : Rw), ∃ r' : Rw, algebraMap Rw L r' = g (algebraMap Rw L r))
    (σ : L ≃ₐ[Kv] L)
    {d : Kv} (hd0 : d ≠ 0) {δ : L} (hδ0 : δ ≠ 0) (hδ2 : δ ^ 2 = algebraMap Kv L d)
    (hσδ : σ δ = -δ)
    (E : WeierstrassCurve Kv) [E.IsElliptic]
    (C_E : VariableChange Kv) [IsIntegral Rv (C_E • E)]
    (hCE_Δ : (IsDiscreteValuationRing.maximalIdeal Rv).valuation Kv (C_E • E).Δ = 1)
    (C_T : VariableChange Kv) [IsIntegral Rv (C_T • quadTwist E d)]
    (hCT_Δ : (IsDiscreteValuationRing.maximalIdeal Rv).valuation Kv (C_T • quadTwist E d).Δ = 1) :
    False := by
  classical
  let T := quadTwist E d
  let : T.IsElliptic := quadTwist_isElliptic E hd0
  let : (E⁄L).IsElliptic := by unfold baseChange; infer_instance
  let : (T⁄L).IsElliptic := by unfold baseChange; infer_instance
  set WE_R := (C_E • E).integralModel Rv
  set WT_R := (C_T • T).integralModel Rv
  have hWE_R : WE_R⁄Kv = C_E • E := baseChange_integralModel_eq Rv (C_E • E)
  have hWT_R : WT_R⁄Kv = C_T • T := baseChange_integralModel_eq Rv (C_T • T)
  have hWE_L_int : IsIntegral Rw ((C_E.map (algebraMap Kv L)) • (E⁄L)) := by
    refine ⟨WE_R.map (algebraMap Rv Rw), ?_⟩
    have h1 : (WE_R.map (algebraMap Rv Rw))⁄L = (WE_R⁄Kv)⁄L := by
      ext <;> simp [baseChange, ← IsScalarTower.algebraMap_apply Rv Rw L,
        IsScalarTower.algebraMap_apply Rv Kv L]
    rw [h1, hWE_R, baseChange, baseChange, map_variableChange]
  have hWT_L_int : IsIntegral Rw ((C_T.map (algebraMap Kv L)) • (T⁄L)) := by
    refine ⟨WT_R.map (algebraMap Rv Rw), ?_⟩
    have h1 : (WT_R.map (algebraMap Rv Rw))⁄L = (WT_R⁄Kv)⁄L := by
      ext <;> simp [baseChange, ← IsScalarTower.algebraMap_apply Rv Rw L,
        IsScalarTower.algebraMap_apply Rv Kv L]
    rw [h1, hWT_R, baseChange, baseChange, map_variableChange]
  have hWE_L_Δ : (IsDiscreteValuationRing.maximalIdeal Rw).valuation L
      ((C_E.map (algebraMap Kv L)) • (E⁄L)).Δ = 1 := by
    have h1 : (C_E.map (algebraMap Kv L)) • (E⁄L) = (C_E • E)⁄L := by
      rw [baseChange, baseChange, map_variableChange]
    rw [h1, baseChange, map_Δ, hval_sq, hCE_Δ, one_pow]
  have hWT_L_Δ : (IsDiscreteValuationRing.maximalIdeal Rw).valuation L
      ((C_T.map (algebraMap Kv L)) • (T⁄L)).Δ = 1 := by
    have h1 : (C_T.map (algebraMap Kv L)) • (T⁄L) = (C_T • T)⁄L := by
      rw [baseChange, baseChange, map_variableChange]
    rw [h1, baseChange, map_Δ, hval_sq, hCT_Δ, one_pow]
  let : IsIntegral Rw ((C_E.map (algebraMap Kv L)) • (E⁄L)) := hWE_L_int
  let : IsIntegral Rw ((C_T.map (algebraMap Kv L)) • (T⁄L)) := hWT_L_int
  have hWE_min : IsMinimal Rw ((C_E.map (algebraMap Kv L)) • (E⁄L)) :=
    isMinimal_of_val_Δ_eq_one Rw _ hWE_L_Δ
  have hWT_min : IsMinimal Rw ((C_T.map (algebraMap Kv L)) • (T⁄L)) :=
    isMinimal_of_val_Δ_eq_one Rw _ hWT_L_Δ
  let J : VariableChange L :=
    C_T.map (algebraMap Kv L) * twistChange E δ hδ0 * (C_E.map (algebraMap Kv L))⁻¹
  have hJ_smul : J • ((C_E.map (algebraMap Kv L)) • (E⁄L)) =
      (C_T.map (algebraMap Kv L)) • (T⁄L) := by
    simp only [J, mul_smul, inv_smul_smul]
    rw [twistChange_smul E hδ0 hδ2]
  let : ((C_E.map (algebraMap Kv L)) • (E⁄L)).IsElliptic := inferInstance
  obtain ⟨J_R, hJ_R⟩ := minimal_change_lifts Rw J hJ_smul
  have hσJ : J.map σ.toRingHom * J⁻¹ = negChange ((C_T.map (algebraMap Kv L)) • (T⁄L)) := by
    have hmap_CE : (C_E.map (algebraMap Kv L)).map σ.toRingHom = C_E.map (algebraMap Kv L) := by
      ext
      · change σ (algebraMap Kv L (C_E.u : Kv)) = algebraMap Kv L (C_E.u : Kv); exact σ.commutes _
      · change σ (algebraMap Kv L C_E.r) = algebraMap Kv L C_E.r; exact σ.commutes _
      · change σ (algebraMap Kv L C_E.s) = algebraMap Kv L C_E.s; exact σ.commutes _
      · change σ (algebraMap Kv L C_E.t) = algebraMap Kv L C_E.t; exact σ.commutes _
    have hmap_CT : (C_T.map (algebraMap Kv L)).map σ.toRingHom = C_T.map (algebraMap Kv L) := by
      ext
      · change σ (algebraMap Kv L (C_T.u : Kv)) = algebraMap Kv L (C_T.u : Kv); exact σ.commutes _
      · change σ (algebraMap Kv L C_T.r) = algebraMap Kv L C_T.r; exact σ.commutes _
      · change σ (algebraMap Kv L C_T.s) = algebraMap Kv L C_T.s; exact σ.commutes _
      · change σ (algebraMap Kv L C_T.t) = algebraMap Kv L C_T.t; exact σ.commutes _
    have hmap_tw : (twistChange E δ hδ0).map σ.toRingHom =
        VariableChange.mk (-1) 0 0 0 * twistChange E δ hδ0 := by
      rw [← twistChange_neg E hδ0]
      ext
      · change σ (2 * δ)⁻¹ = (2 * -δ)⁻¹
        rw [map_inv₀, map_mul, map_ofNat, hσδ]
      · change σ 0 = 0; exact map_zero _
      · change σ (-algebraMap Kv L E.a₁ / 2) = -algebraMap Kv L E.a₁ / 2
        rw [map_div₀, map_neg, map_ofNat, σ.commutes]
      · change σ (-algebraMap Kv L E.a₃ / 2) = -algebraMap Kv L E.a₃ / 2
        rw [map_div₀, map_neg, map_ofNat, σ.commutes]
    have hnegT : (VariableChange.mk (-1) 0 0 0 : VariableChange L) = negChange (T⁄L) := by
      ext <;> simp [negChange, T, quadTwist, baseChange]
    calc J.map σ.toRingHom * J⁻¹
        = (C_T.map (algebraMap Kv L) * (negChange (T⁄L) * twistChange E δ hδ0) *
            (C_E.map (algebraMap Kv L))⁻¹) *
            (C_E.map (algebraMap Kv L) * (twistChange E δ hδ0)⁻¹ * (C_T.map (algebraMap Kv L))⁻¹) := by
          simp only [J, variableChange_map_mul, variableChange_map_inv, hmap_CE, hmap_CT,
            hmap_tw, hnegT, mul_inv_rev, inv_inv, mul_assoc]
      _ = C_T.map (algebraMap Kv L) * negChange (T⁄L) * (C_T.map (algebraMap Kv L))⁻¹ := by
          group
      _ = negChange ((C_T.map (algebraMap Kv L)) • (T⁄L)) := negChange_conj _ _
  -- Since `f = 1`, `σ` acts trivially on `Rw / 𝔪_w`, so reducing `σ(J_R) * J_R⁻¹ = negChange WT_Rw`
  -- mod `𝔪_w` yields `1 = negChange W̄_T`!
  let σR_fun : Rw → Rw := fun r ↦ (hgal_int σ r).choose
  have hσR_spec : ∀ r : Rw, algebraMap Rw L (σR_fun r) = σ (algebraMap Rw L r) :=
    fun r ↦ (hgal_int σ r).choose_spec
  have hσR_triv : ∀ r : Rw, IsLocalRing.residue Rw (σR_fun r) = IsLocalRing.residue Rw r := by
    intro r
    obtain ⟨a, ha⟩ := hf1 r
    have hmem : σR_fun r - r ∈ IsLocalRing.maximalIdeal Rw := by
      have hσ_a : σR_fun (algebraMap Rv Rw a) = algebraMap Rv Rw a := by
        apply IsFractionRing.injective Rw L
        rw [hσR_spec, ← IsScalarTower.algebraMap_apply Rv Rw L,
          IsScalarTower.algebraMap_apply Rv Kv L, σ.commutes]
      have hσ_diff : algebraMap Rw L (σR_fun r - algebraMap Rv Rw a) =
          σ (algebraMap Rw L (r - algebraMap Rv Rw a)) := by
        rw [map_sub, map_sub, map_sub, hσR_spec, ← IsScalarTower.algebraMap_apply Rv Rw L,
          IsScalarTower.algebraMap_apply Rv Kv L, σ.commutes]
      have hσ_mem : σR_fun r - algebraMap Rv Rw a ∈ IsLocalRing.maximalIdeal Rw := by
        -- `v_w(σ(x)) = v_w(x)` because `σ` preserves `Rw`!
        by_contra hnot
        have hu : IsUnit (σR_fun r - algebraMap Rv Rw a) := IsLocalRing.notMem_maximalIdeal.mp hnot
        obtain ⟨inv_r, hinv_r⟩ := hgal_int σ.symm (hu.unit⁻¹ : Rwˣ)
        have hmul : (r - algebraMap Rv Rw a) * inv_r = 1 := by
          apply IsFractionRing.injective Rw L
          rw [map_mul, hinv_r, map_one]
          have h1 := congrArg σ.symm hσ_diff
          rw [σ.symm_apply_apply] at h1
          rw [← h1, ← map_mul, ← map_mul]
          have h2 : (σR_fun r - algebraMap Rv Rw a) * (hu.unit⁻¹ : Rwˣ) = 1 := Units.mul_inv hu.unit
          rw [h2, map_one, map_one]
        exact IsLocalRing.notMem_maximalIdeal.mpr (isUnit_iff_exists_inv.mpr ⟨inv_r, hmul⟩) ha
      have hsub := Ideal.sub_mem _ hσ_mem ha
      simpa using hsub
    have h0 := (IsLocalRing.residue_eq_zero_iff _).mpr hmem
    rw [map_sub, sub_eq_zero] at h0
    exact h0
  let σR : Rw →+* Rw := {
    toFun := σR_fun
    map_one' := IsFractionRing.injective Rw L (by rw [hσR_spec, map_one, map_one])
    map_mul' := fun x y ↦ IsFractionRing.injective Rw L (by
      rw [hσR_spec, map_mul, map_mul, ← hσR_spec, ← hσR_spec, ← map_mul])
    map_zero' := IsFractionRing.injective Rw L (by rw [hσR_spec, map_zero, map_zero])
    map_add' := fun x y ↦ IsFractionRing.injective Rw L (by
      rw [hσR_spec, map_add, map_add, ← hσR_spec, ← hσR_spec, ← map_add]) }
  have hlift_eq : J_R.map σR * J_R⁻¹ = negChange (WT_R.map (algebraMap Rv Rw)) := by
    have hinj : Function.Injective (fun V : VariableChange Rw ↦ V.map (algebraMap Rw L)) := by
      intro A B hAB
      ext
      · exact IsFractionRing.injective Rw L (by
          have := congrArg (fun X : VariableChange L ↦ (X.u : L)) hAB; simpa using this)
      · exact IsFractionRing.injective Rw L (by
          have := congrArg VariableChange.r hAB; simpa using this)
      · exact IsFractionRing.injective Rw L (by
          have := congrArg VariableChange.s hAB; simpa using this)
      · exact IsFractionRing.injective Rw L (by
          have := congrArg VariableChange.t hAB; simpa using this)
    apply hinj
    dsimp only
    rw [variableChange_map_mul, variableChange_map_inv, hJ_R]
    have hmap_σ : (J_R.map σR).map (algebraMap Rw L) = J.map σ.toRingHom := by
      rw [← hJ_R]; ext <;> simp [σR, hσR_spec]
    rw [hmap_σ, hσJ]
    have hWT_L_eq : (WT_R.map (algebraMap Rv Rw))⁄L = (C_T.map (algebraMap Kv L)) • (T⁄L) := by
      have h1 : (WT_R.map (algebraMap Rv Rw))⁄L = (WT_R⁄Kv)⁄L := by
        ext <;> simp [baseChange, ← IsScalarTower.algebraMap_apply Rv Rw L,
          IsScalarTower.algebraMap_apply Rv Kv L]
      rw [h1, hWT_R, baseChange, baseChange, map_variableChange]
    ext
    · simp [negChange]
    · simp [negChange]
    · simp only [VariableChange.map_s, negChange, map_neg, neg_inj]
      exact (congrArg WeierstrassCurve.a₁ hWT_L_eq).symm
    · simp only [VariableChange.map_t, negChange, map_neg, neg_inj]
      exact (congrArg WeierstrassCurve.a₃ hWT_L_eq).symm
  have hres := congrArg (fun V : VariableChange Rw ↦ V.map (IsLocalRing.residue Rw)) hlift_eq
  rw [variableChange_map_mul, variableChange_map_inv] at hres
  have hJ_triv : (J_R.map σR).map (IsLocalRing.residue Rw) = J_R.map (IsLocalRing.residue Rw) := by
    ext <;> simp [σR, hσR_triv]
  rw [hJ_triv, mul_inv_cancel] at hres
  set Wbar := (WT_R.map (algebraMap Rv Rw)).map (IsLocalRing.residue Rw)
  have hneg_eq : (1 : VariableChange (IsLocalRing.ResidueField Rw)) = negChange Wbar := by
    rw [hres]; ext <;> simp [negChange, Wbar]
  -- Extract `1 = -1` (char 2), `Wbar.a₁ = 0`, `Wbar.a₃ = 0`!
  have h2_zero : (2 : IsLocalRing.ResidueField Rw) = 0 := by
    have hu := congrArg (fun V : VariableChange (IsLocalRing.ResidueField Rw) ↦ (V.u : IsLocalRing.ResidueField Rw)) hneg_eq
    simp only [VariableChange.one_def, negChange, Units.val_one, Units.val_neg] at hu
    linear_combination hu
  have ha1_zero : Wbar.a₁ = 0 := by
    have hs := congrArg VariableChange.s hneg_eq
    simp only [VariableChange.one_def, negChange] at hs
    exact neg_eq_zero.mp hs.symm
  have ha3_zero : Wbar.a₃ = 0 := by
    have ht := congrArg VariableChange.t hneg_eq
    simp only [VariableChange.one_def, negChange] at ht
    exact neg_eq_zero.mp ht.symm
  -- In characteristic 2 with `a₁ = 0` and `a₃ = 0`, `Wbar.Δ = 0`!
  have hΔ_zero : Wbar.Δ = 0 := by
    simp only [Δ, b₂, b₄, b₆, b₈, ha1_zero, ha3_zero]
    linear_combination (-(4 * Wbar.a₂ * Wbar.a₆ - Wbar.a₄ ^ 2) * (8 * Wbar.a₂ ^ 2) -
      32 * Wbar.a₄ ^ 3 - 216 * Wbar.a₆ ^ 2 + 144 * Wbar.a₂ * Wbar.a₄ * Wbar.a₆) * h2_zero
  -- Contradiction: `Wbar.Δ ≠ 0` because `v_w(WT_Rw.Δ) = 1`!
  have hΔ_ne : Wbar.Δ ≠ 0 := by
    change ((WT_R.map (algebraMap Rv Rw)).map (IsLocalRing.residue Rw)).Δ ≠ 0
    rw [map_Δ, ne_eq, IsLocalRing.residue_eq_zero_iff]
    change (WT_R.map (algebraMap Rv Rw)).Δ ∉ (IsDiscreteValuationRing.maximalIdeal Rw).asIdeal
    rw [← IsDedekindDomain.HeightOneSpectrum.intValuation_eq_one_iff,
      ← IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap (K := L)]
    have h1 : algebraMap Rw L (WT_R.map (algebraMap Rv Rw)).Δ =
        ((C_T.map (algebraMap Kv L)) • (T⁄L)).Δ := by
      have hWT_L_eq : (WT_R.map (algebraMap Rv Rw))⁄L = (C_T.map (algebraMap Kv L)) • (T⁄L) := by
        have h2 : (WT_R.map (algebraMap Rv Rw))⁄L = (WT_R⁄Kv)⁄L := by
          ext <;> simp [baseChange, ← IsScalarTower.algebraMap_apply Rv Rw L,
            IsScalarTower.algebraMap_apply Rv Kv L]
        rw [h2, hWT_R, baseChange, baseChange, map_variableChange]
      rw [← hWT_L_eq]; simp [baseChange, map_Δ]
    change (IsDiscreteValuationRing.maximalIdeal Rw).valuation L
      (algebraMap Rw L (WT_R.map (algebraMap Rv Rw)).Δ) = 1
    rw [h1]; exact hWT_L_Δ
  exact hΔ_ne hΔ_zero

/-- In characteristic 2, every order-2 automorphism of a smooth Weierstrass curve is either `1`
or `negChange W`. -/
private lemma order_two_aut_char2 {κ : Type*} [Field κ] (h2 : (2 : κ) = 0)
    (W : WeierstrassCurve κ)
    (D : VariableChange κ) (hD2 : D * D = 1) (hDW : D • W = W) :
    D = 1 ∨ D = negChange W := by
  have hu1 : D.u = 1 := by
    apply Units.ext
    have hsq : (D.u : κ) ^ 2 = 1 := by
      have := congrArg (fun V : VariableChange κ ↦ (V.u : κ)) hD2
      simpa [VariableChange.mul_def, VariableChange.one_def, sq] using this
    have hsub : ((D.u : κ) - 1) ^ 2 = 0 := by
      linear_combination hsq - (D.u : κ) * h2 + h2
    exact sub_eq_zero.mp (eq_zero_of_pow_eq_zero hsub)
  have ha2 := congrArg WeierstrassCurve.a₂ hDW
  have ha3 := congrArg WeierstrassCurve.a₃ hDW
  have ha4 := congrArg WeierstrassCurve.a₄ hDW
  have ha6 := congrArg WeierstrassCurve.a₆ hDW
  simp only [variableChange_a₂, variableChange_a₃, variableChange_a₄, variableChange_a₆,
    hu1, inv_one, Units.val_one, one_pow, one_mul] at ha2 ha3 ha4 ha6
  have hr_eq : D.r = D.s ^ 2 + W.a₁ * D.s := by
    linear_combination ha2 - D.r * h2
  have ha1r : W.a₁ * D.r = 0 := by
    linear_combination ha3 - D.t * h2
  by_cases ha1 : W.a₁ = 0
  · -- Supersingular case (`a₁ = 0`, `a₃ ≠ 0`): `(D * D).t = D.r * D.s = D.s ^ 3 = 0`!
    have hDt : D.r * D.s = 0 := by
      have := congrArg VariableChange.t hD2
      simp only [VariableChange.mul_def, VariableChange.one_def, hu1, Units.val_one, one_pow,
        one_mul] at this
      linear_combination this - D.t * h2
    have hs3 : D.s ^ 3 = 0 := by
      rw [hr_eq, ha1, zero_mul, add_zero] at hDt
      linear_combination hDt
    have hs0 : D.s = 0 := eq_zero_of_pow_eq_zero hs3
    have hr0 : D.r = 0 := by rw [hr_eq, ha1, hs0]; ring
    have ht_quad : D.t * (D.t + W.a₃) = 0 := by
      rw [hr0] at ha6
      linear_combination -ha6
    rcases mul_eq_zero.mp ht_quad with ht0 | hta3
    · left; ext <;> simp [VariableChange.one_def, hu1, hr0, hs0, ht0]
    · right
      have ht_eq : D.t = -W.a₃ := eq_neg_of_add_eq_zero_left hta3
      ext
      · change (D.u : κ) = -1; rw [hu1, Units.val_one]; linear_combination h2
      · simp [negChange, hr0]
      · simp [negChange, ha1, hs0]
      · simp [negChange, ht_eq]
  · -- Ordinary case (`a₁ ≠ 0`): `r = 0`, `s ∈ {0, a₁}`, `t` uniquely determined!
    have hr0 : D.r = 0 := (mul_eq_zero.mp ha1r).resolve_left ha1
    have hs_quad : D.s * (D.s + W.a₁) = 0 := by
      rw [hr0] at hr_eq
      linear_combination -hr_eq
    have ha4' : W.a₁ * D.t = -W.a₃ * D.s := by
      rw [hr0] at ha4
      linear_combination -ha4 - D.s * D.t * h2
    rcases mul_eq_zero.mp hs_quad with hs0 | hsa1
    · have ht0 : D.t = 0 := (mul_eq_zero.mp (by rw [hs0, mul_zero] at ha4'; exact ha4')).resolve_left ha1
      left; ext <;> simp [VariableChange.one_def, hu1, hr0, hs0, ht0]
    · have hs_eq : D.s = -W.a₁ := eq_neg_of_add_eq_zero_left hsa1
      have ht_eq : D.t = -W.a₃ := by
        apply mul_left_cancel₀ ha1
        rw [ha4', hs_eq]; linear_combination W.a₁ * W.a₃ * h2
      right
      ext
      · change (D.u : κ) = -1; rw [hu1, Units.val_one]; linear_combination h2
      · simp [negChange, hr0]
      · simp [negChange, hs_eq]
      · simp [negChange, ht_eq]

/-- The 3-division polynomial `ψ₃(W) = 3 X⁴ + b₂ X³ + 3 b₄ X² + 3 b₆ X + b₈`. -/
private noncomputable def psi3 {R : Type*} [CommRing R] (W : WeierstrassCurve R) : R[X] :=
  C 3 * X ^ 4 + C W.b₂ * X ^ 3 + C (3 * W.b₄) * X ^ 2 + C (3 * W.b₆) * X + C W.b₈

private lemma psi3_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (W : WeierstrassCurve R) :
    (psi3 W).map f = psi3 (W.map f) := by
  simp [psi3, map_b₂, map_b₄, map_b₆, map_b₈, map_ofNat]

/-- Exact covariance of `ψ₃` under any Weierstrass variable change `V : VariableChange F`! -/
private lemma psi3_variableChange {F : Type*} [Field F] (W : WeierstrassCurve F)
    (V : VariableChange F) (x : F) :
    (psi3 (V • W)).eval x = ((V.u⁻¹ : Fˣ) : F) ^ 8 * (psi3 W).eval ((V.u : F) ^ 2 * x + V.r) := by
  simp only [psi3, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_C, Polynomial.eval_X, variableChange_b₂, variableChange_b₄,
    variableChange_b₆, variableChange_b₈, Units.val_inv_eq_inv_val]
  have hu0 : (V.u : F) ≠ 0 := Units.ne_zero _
  field_simp
  ring

/-- In characteristic 2, at every root `x` of `psi3 W` (with `W.Δ ≠ 0`), we have
`W.a₁ * x + W.a₃ ≠ 0` AND `(psi3 W).derivative.eval x = (W.a₁ * x + W.a₃) ^ 2 ≠ 0`! -/
private lemma psi3_char2_simple {κ : Type*} [Field κ] (h2 : (2 : κ) = 0)
    (W : WeierstrassCurve κ) (hΔ : W.Δ ≠ 0) {x : κ} (hx : (psi3 W).eval x = 0) :
    W.a₁ * x + W.a₃ ≠ 0 ∧ (psi3 W).derivative.eval x ≠ 0 := by
  have hderiv : (psi3 W).derivative.eval x = (W.a₁ * x + W.a₃) ^ 2 := by
    have hd : (psi3 W).derivative =
        C 12 * X ^ 3 + C (3 * W.b₂) * X ^ 2 + C (6 * W.b₄) * X + C (3 * W.b₆) := by
      simp only [psi3, Polynomial.derivative_add, Polynomial.derivative_mul, Polynomial.derivative_C,
        Polynomial.derivative_pow, Polynomial.derivative_X, zero_mul, zero_add, add_zero, mul_one,
        Nat.cast_ofNat]
      simp only [map_mul, map_ofNat]
      ring
    rw [hd]
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C,
      Polynomial.eval_X, b₂, b₄, b₆]
    linear_combination (6 * x ^ 3 + (W.a₁ ^ 2 + 6 * W.a₂) * x ^ 2 +
      (6 * W.a₄ + 3 * W.a₁ * W.a₃) * x + (W.a₃ ^ 2 + 6 * W.a₆) - W.a₁ * W.a₃ * x) * h2
  have hne : W.a₁ * x + W.a₃ ≠ 0 := by
    intro h0
    by_cases ha1 : W.a₁ = 0
    · have ha3 : W.a₃ = 0 := by simpa [ha1] using h0
      apply hΔ
      simp only [Δ, b₂, b₄, b₆, b₈, ha1, ha3]
      linear_combination (-(4 * W.a₂ * W.a₆ - W.a₄ ^ 2) * (8 * W.a₂ ^ 2) -
        32 * W.a₄ ^ 3 - 216 * W.a₆ ^ 2 + 144 * W.a₂ * W.a₄ * W.a₆) * h2
    · -- `a₁ * x = -a₃`, and `a₁⁴ * ψ₃(x) ≡ Δ (mod 2)`!
      have ha1x : W.a₁ * x = -W.a₃ := eq_neg_of_add_eq_zero_left h0
      simp only [psi3, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
        Polynomial.eval_C, Polynomial.eval_X] at hx
      apply hΔ
      have hkey : W.a₁ ^ 4 * (3 * x ^ 4 + W.b₂ * x ^ 3 + 3 * W.b₄ * x ^ 2 + 3 * W.b₆ * x + W.b₈) =
          3 * (W.a₁ * x) ^ 4 + W.b₂ * W.a₁ * (W.a₁ * x) ^ 3 + 3 * W.b₄ * W.a₁ ^ 2 * (W.a₁ * x) ^ 2 +
            3 * W.b₆ * W.a₁ ^ 3 * (W.a₁ * x) + W.a₁ ^ 4 * W.b₈ := by ring
      rw [hx, mul_zero, ha1x] at hkey
      have hb2 : W.b₂ = W.a₁ ^ 2 := by simp only [b₂]; linear_combination 2 * W.a₂ * h2
      have hb4 : W.b₄ = W.a₁ * W.a₃ := by simp only [b₄]; linear_combination W.a₄ * h2
      have hb6 : W.b₆ = W.a₃ ^ 2 := by simp only [b₆]; linear_combination 2 * W.a₆ * h2
      rw [hb2, hb4, hb6] at hkey
      simp only [Δ, hb2, hb4, hb6]
      linear_combination hkey +
        (-4 * (W.a₁ * W.a₃) ^ 3 - 12 * W.a₃ ^ 4 + 4 * W.a₁ ^ 3 * W.a₃ ^ 3) * h2
  exact ⟨hne, by rw [hderiv]; exact pow_ne_zero 2 hne⟩

/-- Any monic polynomial `g` over a complete DVR `R` whose reduction `ḡ` over `ResidueField R`
is irreducible produces an unramified complete DVR `S = AdjoinRoot g` with uniformizer `ϖ`,
residue field `AdjoinRoot ḡ`, and coordinatewise completeness. -/
private theorem unramified_adjoinRoot_dvr
    {R : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    (hcomplete : ∀ (u : ℕ → R),
      (∀ n, u (n + 1) - u n ∈ (IsLocalRing.maximalIdeal R) ^ n) →
        ∃ x : R, ∀ n, x - u n ∈ (IsLocalRing.maximalIdeal R) ^ n)
    (g : R[X]) (hg_mon : g.Monic)
    (hg_irred : Irreducible (g.map (IsLocalRing.residue R))) :
    let S := AdjoinRoot g
    ∃ (_ : IsDomain S) (_ : IsDiscreteValuationRing S),
      (∀ (ϖ : R), Irreducible ϖ →
        IsLocalRing.maximalIdeal S = Ideal.span {algebraMap R S ϖ} ∧
        ∀ n : ℕ, (IsLocalRing.maximalIdeal S) ^ n = Ideal.span {algebraMap R S (ϖ ^ n)}) ∧
      (∀ (u : ℕ → S),
        (∀ n, u (n + 1) - u n ∈ (IsLocalRing.maximalIdeal S) ^ n) →
          ∃ x : S, ∀ n, x - u n ∈ (IsLocalRing.maximalIdeal S) ^ n) ∧
      Nonempty (IsLocalRing.ResidueField S ≃+* AdjoinRoot (g.map (IsLocalRing.residue R))) := by
  classical
  set S := AdjoinRoot g
  set gbar := g.map (IsLocalRing.residue R)
  let : Fact (Irreducible gbar) := ⟨hg_irred⟩
  set κ := IsLocalRing.ResidueField R
  set κ_ext := AdjoinRoot gbar
  let pb := AdjoinRoot.powerBasis' hg_mon
  have hg_deg : gbar.natDegree = g.natDegree := hg_mon.natDegree_map (IsLocalRing.residue R)
  have hg_pos : 0 < g.natDegree := by
    by_contra h0
    have hdeg0 : gbar.natDegree = 0 := by rw [hg_deg]; omega
    have hmon_bar : gbar.Monic := hg_mon.map (IsLocalRing.residue R)
    have h1 : gbar = 1 := Polynomial.eq_one_of_monic_natDegree_zero hmon_bar hdeg0
    exact hg_irred.not_isUnit (h1 ▸ isUnit_one)
  let pb_bar := AdjoinRoot.powerBasis (hg_mon.map (IsLocalRing.residue R)).ne_zero
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible R
  have hmaxR : IsLocalRing.maximalIdeal R = Ideal.span {ϖ} :=
    (IsDiscreteValuationRing.irreducible_iff_uniformizer ϖ).mp hϖ
  let ϖS : S := algebraMap R S ϖ
  -- Define the residue map `πS : S →+* κ_ext` sending `r ↦ residue R r` and `root g ↦ root gbar`!
  let πS : S →+* κ_ext :=
    AdjoinRoot.lift ((AdjoinRoot.of gbar).comp (IsLocalRing.residue R)) (AdjoinRoot.root gbar) (by
      rw [← Polynomial.eval₂_map]
      exact AdjoinRoot.eval₂_root gbar)
  have hπS_alg (r : R) : πS (algebraMap R S r) = AdjoinRoot.of gbar (IsLocalRing.residue R r) :=
    AdjoinRoot.lift_of _
  have hπS_root : πS (AdjoinRoot.root g) = AdjoinRoot.root gbar := AdjoinRoot.lift_root _
  have hπS_surj : Function.Surjective πS := by
    intro y
    obtain ⟨p, rfl⟩ := AdjoinRoot.mk_surjective y
    let pR : R[X] := ∑ i ∈ Finset.range (p.natDegree + 1),
      C (IsLocalRing.residue_surjective (p.coeff i)).choose * X ^ i
    refine ⟨AdjoinRoot.mk g pR, ?_⟩
    have hpR_map : pR.map (IsLocalRing.residue R) = p := by
      ext i
      rw [Polynomial.coeff_map]
      simp only [pR, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow,
        Finset.sum_ite_eq, Finset.mem_range]
      split_ifs with hi
      · exact (IsLocalRing.residue_surjective (p.coeff i)).choose_spec
      · rw [map_zero]; exact (Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)).symm
    change πS (AdjoinRoot.mk g pR) = AdjoinRoot.mk gbar p
    have hcomp : πS.comp (AdjoinRoot.mk g) =
        (AdjoinRoot.mk gbar).comp (Polynomial.mapRingHom (IsLocalRing.residue R)) := by
      apply Polynomial.ringHom_ext
      · intro r
        change πS (AdjoinRoot.mk g (C r)) =
          AdjoinRoot.mk gbar ((C r).map (IsLocalRing.residue R))
        rw [AdjoinRoot.mk_C, Polynomial.map_C, AdjoinRoot.mk_C]
        exact hπS_alg r
      · change πS (AdjoinRoot.mk g X) = AdjoinRoot.mk gbar (X.map (IsLocalRing.residue R))
        rw [AdjoinRoot.mk_X, Polynomial.map_X, AdjoinRoot.mk_X]
        exact hπS_root
    have := RingHom.congr_fun hcomp pR
    simpa [hpR_map] using this
  -- Coordinate representation via `pb : PowerBasis R S`!
  have hker_πS : ∀ z : S, πS z = 0 ↔ ∀ i : Fin pb.dim, pb.basis.repr z i ∈ IsLocalRing.maximalIdeal R := by
    intro z
    have hsum : z = ∑ i : Fin pb.dim, pb.basis.repr z i • pb.basis i :=
      (pb.basis.sum_repr z).symm
    have hπ_sum : πS z = ∑ i : Fin pb.dim,
        IsLocalRing.residue R (pb.basis.repr z i) • (AdjoinRoot.root gbar) ^ (i : ℕ) := by
      conv_lhs => rw [hsum]
      rw [map_sum]
      apply Finset.sum_congr rfl; intro i _
      rw [Algebra.smul_def, map_mul, hπS_alg, pb.basis_eq_pow, AdjoinRoot.powerBasis'_gen,
        map_pow, hπS_root, Algebra.smul_def]
      rfl
    have hdim_eq : pb.dim = pb_bar.dim := by
      rw [AdjoinRoot.powerBasis'_dim, AdjoinRoot.powerBasis_dim, hg_deg]
    rw [hπ_sum]
    constructor
    · intro h0 i
      rw [← IsLocalRing.residue_eq_zero_iff]
      let i' : Fin pb_bar.dim := ⟨i.1, hdim_eq ▸ i.2⟩
      have hlin : (∑ j : Fin pb_bar.dim,
          IsLocalRing.residue R (pb.basis.repr z ⟨j.1, hdim_eq.symm ▸ j.2⟩) • pb_bar.basis j) = 0 := by
        rw [← h0]
        refine Fintype.sum_equiv (finCongr hdim_eq.symm) _ _ fun j ↦ ?_
        rw [pb_bar.basis_eq_pow]; rfl
      have hcoord := congrArg (fun v ↦ pb_bar.basis.repr v i') hlin
      simp only [map_sum, map_smul, Finsupp.coe_finsetSum, Finsupp.coe_smul, Finset.sum_apply,
        Pi.smul_apply, Module.Basis.repr_self, Finsupp.single_apply, smul_eq_mul, mul_ite, mul_one,
        mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, map_zero, Finsupp.coe_zero,
        Pi.zero_apply] at hcoord
      exact hcoord
    · intro hall
      apply Finset.sum_eq_zero; intro i _
      rw [(IsLocalRing.residue_eq_zero_iff _).mpr (hall i), zero_smul]
  -- Coordinatewise divisibility by `ϖS ^ n`: `z ∈ Ideal.span {ϖS ^ n} ↔ ∀ i, repr z i ∈ 𝔪_R ^ n`!
  have hpow_iff (n : ℕ) (z : S) :
      z ∈ Ideal.span {ϖS ^ n} ↔ ∀ i : Fin pb.dim, pb.basis.repr z i ∈ (IsLocalRing.maximalIdeal R) ^ n := by
    rw [Ideal.mem_span_singleton, hmaxR, Ideal.span_singleton_pow]
    constructor
    · rintro ⟨w, rfl⟩ i
      rw [Ideal.mem_span_singleton]
      have h1 : ϖS ^ n * w = (ϖ ^ n) • w := by rw [Algebra.smul_def, map_pow]
      rw [h1, map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
      exact ⟨pb.basis.repr w i, rfl⟩
    · intro hall
      let w : S := ∑ i : Fin pb.dim, (Ideal.mem_span_singleton.mp (hall i)).choose • pb.basis i
      refine ⟨w, ?_⟩
      have h1 : ϖS ^ n * w = (ϖ ^ n) • w := by rw [Algebra.smul_def, map_pow]
      rw [h1, Finset.smul_sum]
      conv_lhs => rw [← pb.basis.sum_repr z]
      apply Finset.sum_congr rfl; intro i _
      rw [smul_smul, ← (Ideal.mem_span_singleton.mp (hall i)).choose_spec]
  -- `S` is `ϖS`-adically complete (coordinatewise from `hcomplete`!)
  have hS_comp : ∀ (u : ℕ → S), (∀ n, u (n + 1) - u n ∈ Ideal.span {ϖS ^ n}) →
      ∃ x : S, ∀ n, x - u n ∈ Ideal.span {ϖS ^ n} := by
    intro u hu
    have hcoord (i : Fin pb.dim) : ∃ c : R,
        ∀ n, c - pb.basis.repr (u n) i ∈ (IsLocalRing.maximalIdeal R) ^ n := by
      apply hcomplete (fun n ↦ pb.basis.repr (u n) i)
      intro n
      have h1 := (hpow_iff n (u (n + 1) - u n)).mp (hu n) i
      rwa [map_sub, Finsupp.coe_sub, Pi.sub_apply] at h1
    refine ⟨∑ i : Fin pb.dim, (hcoord i).choose • pb.basis i, fun n ↦ (hpow_iff n _).mpr fun i ↦ ?_⟩
    rw [map_sub, map_sum]
    simp only [map_smul, Finsupp.coe_sub, Finsupp.coe_finsetSum, Finsupp.coe_smul, Pi.sub_apply,
      Finset.sum_apply, Pi.smul_apply, Module.Basis.repr_self, Finsupp.single_apply, smul_eq_mul,
      mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    exact (hcoord i).choose_spec n
  -- `S` is `ϖS`-adically separated (`⋂_n (ϖS^n) = 0`)!
  have hS_haus (z : S) (hz : ∀ n, z ∈ Ideal.span {ϖS ^ n}) : z = 0 := by
    rw [← pb.basis.sum_repr z]
    apply Finset.sum_eq_zero; intro i _
    have h0 : pb.basis.repr z i = 0 := dvr_hausdorff fun n ↦ (hpow_iff n z).mp (hz n) i
    rw [h0, zero_smul]
  -- `ϖS` is a non-zero-divisor in `S`!
  have hϖS_nzd (z : S) (hz : ϖS * z = 0) : z = 0 := by
    rw [← pb.basis.sum_repr z]
    apply Finset.sum_eq_zero; intro i _
    have h1 : ϖ • z = 0 := by rwa [Algebra.smul_def]
    have h2 : ϖ * pb.basis.repr z i = 0 := by
      have := congrArg (fun v : S ↦ pb.basis.repr v i) h1
      simpa [map_smul] using this
    rw [(mul_eq_zero.mp h2).resolve_left hϖ.ne_zero, zero_smul]
  -- Every `z : S` with `πS z ≠ 0` is a UNIT in `S` (geometric series via `hS_comp`!)
  have hunit_of_πS_ne (z : S) (hz : πS z ≠ 0) : IsUnit z := by
    obtain ⟨v0, hv0⟩ := hπS_surj (πS z)⁻¹
    have ht_ker : πS (1 - z * v0) = 0 := by rw [map_sub, map_one, map_mul, hv0, mul_inv_cancel₀ hz, sub_self]
    have ht_mem : 1 - z * v0 ∈ Ideal.span {ϖS ^ 1} := by
      rw [hpow_iff 1, pow_one]; exact (hker_πS _).mp ht_ker
    obtain ⟨t, ht⟩ := Ideal.mem_span_singleton.mp ht_mem
    rw [pow_one] at ht
    let seq : ℕ → S := fun n ↦ ∑ k ∈ Finset.range n, (ϖS * t) ^ k
    have hseq : ∀ n, seq (n + 1) - seq n ∈ Ideal.span {ϖS ^ n} := by
      intro n
      have hdiff : seq (n + 1) - seq n = (ϖS * t) ^ n := by
        simp [seq, Finset.sum_range_succ]
      rw [hdiff, mul_pow, Ideal.mem_span_singleton]
      exact ⟨t ^ n, rfl⟩
    obtain ⟨w, hw⟩ := hS_comp seq hseq
    have hprod : (1 - ϖS * t) * w = 1 := by
      apply sub_eq_zero.mp
      apply hS_haus; intro n
      have htel : (1 - ϖS * t) * seq n = 1 - (ϖS * t) ^ n := by
        induction n with
        | zero => simp [seq]
        | succ k ih =>
          rw [show seq (k + 1) = seq k + (ϖS * t) ^ k by simp [seq, Finset.sum_range_succ],
            mul_add, ih]; ring
      have hdecomp : (1 - ϖS * t) * w - 1 = (1 - ϖS * t) * (w - seq n) - (ϖS * t) ^ n := by
        linear_combination htel
      rw [hdecomp]
      apply Ideal.sub_mem
      · exact Ideal.mul_mem_left _ _ (hw n)
      · rw [mul_pow, Ideal.mem_span_singleton]; exact ⟨t ^ n, rfl⟩
    have hzv : z * (v0 * w) = 1 := by
      have h1 : z * v0 = 1 - ϖS * t := by linear_combination -ht
      rw [← mul_assoc, h1, hprod]
    exact isUnit_iff_exists_inv.mpr ⟨v0 * w, hzv⟩
  -- Every nonzero `z : S` factors as `ϖS ^ k * u` with `IsUnit u`!
  have hfactor : ∀ z : S, z ≠ 0 → ∃ (k : ℕ) (u : S), IsUnit u ∧ z = ϖS ^ k * u := by
    intro z hz
    have hex : ∃ n : ℕ, z ∉ Ideal.span {ϖS ^ n} := by
      by_contra hall
      exact hz (hS_haus z fun n ↦ by by_contra hn; exact hall ⟨n, hn⟩)
    let k := Nat.find hex - 1
    have hpos : 0 < Nat.find hex := by
      by_contra h0
      have h0' : Nat.find hex = 0 := by omega
      have hmem0 : z ∈ Ideal.span {ϖS ^ 0} := by simp
      exact (Nat.find_spec hex) (h0' ▸ hmem0)
    have hmem_k : z ∈ Ideal.span {ϖS ^ k} := by
      by_contra hn
      have hle := Nat.find_min' hex hn
      omega
    have hnmem_k1 : z ∉ Ideal.span {ϖS ^ (k + 1)} := by
      have hk1 : k + 1 = Nat.find hex := by omega
      rw [hk1]; exact Nat.find_spec hex
    obtain ⟨u, hu⟩ := Ideal.mem_span_singleton.mp hmem_k
    have hu_unit : IsUnit u := by
      apply hunit_of_πS_ne
      intro hπ0
      have hu_mem : u ∈ Ideal.span {ϖS ^ 1} := by
        rw [hpow_iff 1, pow_one]; exact (hker_πS u).mp hπ0
      obtain ⟨w, hw⟩ := Ideal.mem_span_singleton.mp hu_mem
      apply hnmem_k1
      rw [Ideal.mem_span_singleton]
      refine ⟨w, ?_⟩
      rw [hu, hw, pow_one, ← mul_assoc, ← pow_succ]
    exact ⟨k, u, hu_unit, hu⟩
  -- Deduce `IsDomain S` and `IsDiscreteValuationRing S`!
  have hS_nontriv : Nontrivial S := by
    refine ⟨⟨0, 1, fun h01 ↦ ?_⟩⟩
    have := congrArg πS h01
    rw [map_zero, map_one] at this
    exact zero_ne_one this
  have hS_nzd : NoZeroDivisors S := by
    refine ⟨fun {a b} hab ↦ ?_⟩
    by_contra hne
    have ha : a ≠ 0 := fun h ↦ hne (Or.inl h)
    have hb : b ≠ 0 := fun h ↦ hne (Or.inr h)
    obtain ⟨ka, ua, hua, rfl⟩ := hfactor a ha
    obtain ⟨kb, ub, hub, rfl⟩ := hfactor b hb
    have hpow_nzd : ∀ n (w : S), ϖS ^ n * w = 0 → w = 0 := by
      intro n; induction n with
      | zero => intro w hw; simpa using hw
      | succ m ih =>
        intro w hw
        rw [pow_succ', mul_assoc] at hw
        exact ih _ (hϖS_nzd _ hw)
    have huab0 : ua * ub = 0 := hpow_nzd (ka + kb) (ua * ub) (by
      rw [pow_add]; linear_combination hab)
    exact (hua.mul hub).ne_zero huab0
  have hS_dom : IsDomain S := NoZeroDivisors.to_isDomain S
  have hS_pid : IsPrincipalIdealRing S := by
    refine ⟨fun I ↦ ?_⟩
    by_cases hbot : I = ⊥
    · exact ⟨0, by simp [hbot]⟩
    · have hex : ∃ n : ℕ, ∃ z ∈ I, z ≠ 0 ∧ ∃ u : S, IsUnit u ∧ z = ϖS ^ n * u := by
        obtain ⟨z, hzI, hz0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
        obtain ⟨k, u, hu, hzu⟩ := hfactor z hz0
        exact ⟨k, z, hzI, hz0, u, hu, hzu⟩
      let m := Nat.find hex
      obtain ⟨z₀, hz₀I, _, u₀, hu₀, hz₀eq⟩ := Nat.find_spec hex
      have hϖm_mem : ϖS ^ m ∈ I := by
        have hu₀1 : u₀ * (hu₀.unit⁻¹ : Sˣ) = 1 := Units.mul_inv hu₀.unit
        have h1 : z₀ * (hu₀.unit⁻¹ : Sˣ) = ϖS ^ m := by
          rw [hz₀eq, mul_assoc, hu₀1, mul_one]
        rw [← h1]; exact I.mul_mem_right _ hz₀I
      refine ⟨ϖS ^ m, le_antisymm ?_ ((Ideal.span_singleton_le_iff_mem I).mpr hϖm_mem)⟩
      intro x hxI
      by_cases hx0 : x = 0
      · simp [hx0]
      obtain ⟨k, u, hu, rfl⟩ := hfactor x hx0
      have hmk : m ≤ k := Nat.find_min' hex ⟨ϖS ^ k * u, hxI, hx0, u, hu, rfl⟩
      rw [Ideal.mem_span_singleton]
      refine ⟨ϖS ^ (k - m) * u, ?_⟩
      rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le hmk]
  have hϖS_ne0 : ϖS ≠ 0 := by
    intro h0
    have h1 : ϖ • (1 : S) = 0 := by rw [Algebra.smul_def, mul_one]; exact h0
    have h2 := congrArg (fun v : S ↦ pb.basis.repr v ⟨0, by rw [AdjoinRoot.powerBasis'_dim]; exact hg_pos⟩) h1
    have hbasis0 : pb.basis ⟨0, by rw [AdjoinRoot.powerBasis'_dim]; exact hg_pos⟩ = 1 := by
      rw [pb.basis_eq_pow, pow_zero]
    rw [map_smul, ← hbasis0, Module.Basis.repr_self, map_zero] at h2
    simp [hϖ.ne_zero] at h2
  have hϖS_prime : (Ideal.span {ϖS}).IsPrime := by
    have hker_eq : RingHom.ker πS = Ideal.span {ϖS} := by
      ext z
      rw [RingHom.mem_ker, hker_πS, ← pow_one ϖS, hpow_iff 1, pow_one]
    rw [← hker_eq]
    exact RingHom.ker_isPrime πS
  have hS_dvr : IsDiscreteValuationRing S := by
    rw [IsDiscreteValuationRing.iff_pid_with_one_nonzero_prime]
    refine ⟨hS_pid, Ideal.span {ϖS}, ⟨⟨by simp [hϖS_ne0], hϖS_prime⟩, ?_⟩⟩
    rintro P ⟨hPne, hPprime⟩
    obtain ⟨z, hzP, hz0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hPne
    obtain ⟨k, u, hu, hzu⟩ := hfactor z hz0
    have hk_pos : 0 < k := by
      by_contra h0
      have hk0 : k = 0 := by omega
      rw [hk0, pow_zero, one_mul] at hzu
      exact hPprime.ne_top (Ideal.eq_top_of_isUnit_mem P (hzu ▸ hzP) hu)
    have hϖ_mem : ϖS ∈ P := by
      have hϖk : ϖS ^ k ∈ P := by
        have hu1 : u * (hu.unit⁻¹ : Sˣ) = 1 := Units.mul_inv hu.unit
        have h1 : z * (hu.unit⁻¹ : Sˣ) = ϖS ^ k := by
          rw [hzu, mul_assoc, hu1, mul_one]
        rw [← h1]; exact P.mul_mem_right _ hzP
      exact hPprime.mem_of_pow_mem k hϖk
    have hmax : (Ideal.span {ϖS}).IsMaximal := by
      have hker_eq : RingHom.ker πS = Ideal.span {ϖS} := by
        ext x; rw [RingHom.mem_ker, hker_πS, ← pow_one ϖS, hpow_iff 1, pow_one]
      rw [← hker_eq]
      exact RingHom.ker_isMaximal_of_surjective πS hπS_surj
    exact (hmax.eq_of_le hPprime.ne_top ((Ideal.span_singleton_le_iff_mem P).mpr hϖ_mem)).symm
  refine ⟨hS_dom, hS_dvr, ?_, ?_, ?_⟩
  · intro ϖ' hϖ'
    have hmaxR' : IsLocalRing.maximalIdeal R = Ideal.span {ϖ'} :=
      (IsDiscreteValuationRing.irreducible_iff_uniformizer ϖ').mp hϖ'
    have hspan_eq : Ideal.span {ϖ} = Ideal.span {ϖ'} := hmaxR.symm.trans hmaxR'
    have hassoc : Associated ϖ ϖ' := Ideal.span_singleton_eq_span_singleton.mp hspan_eq
    obtain ⟨u, hu⟩ := hassoc
    have hmaxS : IsLocalRing.maximalIdeal S = Ideal.span {ϖS} := by
      have hmax : (Ideal.span {ϖS}).IsMaximal := by
        have hker_eq : RingHom.ker πS = Ideal.span {ϖS} := by
          ext x; rw [RingHom.mem_ker, hker_πS, ← pow_one ϖS, hpow_iff 1, pow_one]
        rw [← hker_eq]
        exact RingHom.ker_isMaximal_of_surjective πS hπS_surj
      exact (IsLocalRing.eq_maximalIdeal hmax).symm
    have hS_eq : Ideal.span {ϖS} = Ideal.span {algebraMap R S ϖ'} := by
      apply Ideal.span_singleton_eq_span_singleton.mpr
      exact ⟨Units.map (algebraMap R S).toMonoidHom u, by
        change algebraMap R S ϖ * algebraMap R S u = algebraMap R S ϖ'
        rw [← map_mul, hu]⟩
    refine ⟨hmaxS.trans hS_eq, fun n ↦ ?_⟩
    rw [hmaxS, hS_eq, Ideal.span_singleton_pow, map_pow]
  · intro u hu
    have hmaxS : IsLocalRing.maximalIdeal S = Ideal.span {ϖS} := by
      have hmax : (Ideal.span {ϖS}).IsMaximal := by
        have hker_eq : RingHom.ker πS = Ideal.span {ϖS} := by
          ext x; rw [RingHom.mem_ker, hker_πS, ← pow_one ϖS, hpow_iff 1, pow_one]
        rw [← hker_eq]
        exact RingHom.ker_isMaximal_of_surjective πS hπS_surj
      exact (IsLocalRing.eq_maximalIdeal hmax).symm
    have hu' : ∀ n, u (n + 1) - u n ∈ Ideal.span {ϖS ^ n} := fun n ↦ by
      have := hu n; rwa [hmaxS, Ideal.span_singleton_pow] at this
    obtain ⟨x, hx⟩ := hS_comp u hu'
    refine ⟨x, fun n ↦ ?_⟩
    rw [hmaxS, Ideal.span_singleton_pow]
    exact hx n
  · have hker_eq : RingHom.ker πS = IsLocalRing.maximalIdeal S := by
      have hker1 : RingHom.ker πS = Ideal.span {ϖS} := by
        ext x; rw [RingHom.mem_ker, hker_πS, ← pow_one ϖS, hpow_iff 1, pow_one]
      have hmax : (Ideal.span {ϖS}).IsMaximal := by
        rw [← hker1]; exact RingHom.ker_isMaximal_of_surjective πS hπS_surj
      exact hker1.trans (IsLocalRing.eq_maximalIdeal hmax)
    let e1 : (S ⧸ IsLocalRing.maximalIdeal S) ≃+* (S ⧸ RingHom.ker πS) :=
      Ideal.quotEquivOfEq hker_eq.symm
    let e2 : (S ⧸ RingHom.ker πS) ≃+* κ_ext :=
      RingHom.quotientKerEquivOfSurjective hπS_surj
    exact ⟨e1.trans e2⟩

/-- In a ramified quadratic extension (`e = 2, f = 1`) with `IsUnit (2 : Rv)` (`v ∤ 2`),
if `E⁄L` has good reduction over `Rw`, then either `E` or `quadTwist E d` has good reduction
over `Rv`. -/
private lemma good_descent_ramified_odd
    {Rv Rw : Type*} [CommRing Rv] [IsDomain Rv] [IsDiscreteValuationRing Rv]
    [CommRing Rw] [IsDomain Rw] [IsDiscreteValuationRing Rw]
    {Kv L : Type*} [Field Kv] [CharZero Kv] [Algebra Rv Kv] [IsFractionRing Rv Kv]
    [Field L] [CharZero L] [Algebra Rw L] [IsFractionRing Rw L]
    [Algebra Rv Rw] [Algebra Kv L] [Algebra Rv L] [IsScalarTower Rv Rw L] [IsScalarTower Rv Kv L]
    [FiniteDimensional Kv L] [IsGalois Kv L]
    (hdeg : Module.finrank Kv L = 2)
    (hf1 : ∀ r : Rw, ∃ a : Rv, r - algebraMap Rv Rw a ∈ IsLocalRing.maximalIdeal Rw)
    (hcomplete_v : ∀ (u : ℕ → Rv),
      (∀ n, u (n + 1) - u n ∈ (IsLocalRing.maximalIdeal Rv) ^ n) →
        ∃ x : Rv, ∀ n, x - u n ∈ (IsLocalRing.maximalIdeal Rv) ^ n)
    (hval_sq : ∀ x : Kv,
      (IsDiscreteValuationRing.maximalIdeal Rw).valuation L (algebraMap Kv L x) =
        ((IsDiscreteValuationRing.maximalIdeal Rv).valuation Kv x) ^ 2)
    (hgal_int : ∀ (g : L ≃ₐ[Kv] L) (r : Rw), ∃ r' : Rw, algebraMap Rw L r' = g (algebraMap Rw L r))
    (h2u : IsUnit (2 : Rv))
    {d : Kv} (hnd : ¬ IsSquare d) {δ : L} (hδ2 : δ ^ 2 = algebraMap Kv L d)
    (E : WeierstrassCurve Kv) [E.IsElliptic]
    (C : VariableChange L) [IsIntegral Rw (C • (E⁄L))]
    (hC_Δ : (IsDiscreteValuationRing.maximalIdeal Rw).valuation L (C • (E⁄L)).Δ = 1) :
    (∃ C₀ : VariableChange Kv, IsIntegral Rv (C₀ • E) ∧
      (IsDiscreteValuationRing.maximalIdeal Rv).valuation Kv (C₀ • E).Δ = 1) ∨
    (∃ C₀ : VariableChange Kv, IsIntegral Rv (C₀ • quadTwist E d) ∧
      (IsDiscreteValuationRing.maximalIdeal Rv).valuation Kv (C₀ • quadTwist E d).Δ = 1) := by
  classical
  have hd0 : d ≠ 0 := fun h ↦ hnd ⟨0, by simp [h]⟩
  have hδ0 : δ ≠ 0 := fun h ↦ hd0 ((algebraMap Kv L).injective (by
    rw [← hδ2, h, zero_pow (by norm_num), map_zero]))
  -- Since `2 ∈ Rvˣ`, `θ := (2 : Rv)⁻¹ ∈ Rw` has `∑ g : Gal(L/Kv), g θ = 1`!
  have htr : ∃ θ : Rw, ∑ g : L ≃ₐ[Kv] L, g (algebraMap Rw L θ) = 1 := by
    refine ⟨algebraMap Rv Rw (h2u.unit⁻¹ : Rvˣ), ?_⟩
    have hcard : Fintype.card (L ≃ₐ[Kv] L) = 2 := by
      rw [← Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank, hdeg]
    have hterm : ∀ g : L ≃ₐ[Kv] L,
        g (algebraMap Rw L (algebraMap Rv Rw (h2u.unit⁻¹ : Rvˣ))) =
          algebraMap Kv L (algebraMap Rv Kv (h2u.unit⁻¹ : Rvˣ)) := fun g ↦ by
      rw [← IsScalarTower.algebraMap_apply Rv Rw L, IsScalarTower.algebraMap_apply Rv Kv L,
        g.commutes]
    simp only [hterm, Finset.sum_const, Finset.card_univ, hcard, nsmul_eq_mul, Nat.cast_ofNat]
    have h2eq : (2 : L) = algebraMap Kv L (algebraMap Rv Kv (2 : Rv)) := by
      rw [map_ofNat, map_ofNat]
    rw [h2eq, ← map_mul, ← map_mul]
    have h1 : (2 : Rv) * (h2u.unit⁻¹ : Rvˣ) = 1 := Units.mul_inv h2u.unit
    rw [h1, map_one, map_one]
  -- Helper: given a curve `W` over `Kv` and a good model `C' • (W⁄L)` whose `u` lies in `Kvˣ * Rwˣ`,
  -- `unramified_descent` gives a good model of `W` over `Rv`!
  have hdesc (W : WeierstrassCurve Kv) [W.IsElliptic] (C' : VariableChange L)
      (hC'_int : IsIntegral Rw (C' • (W⁄L)))
      (hC'_Δ : (IsDiscreteValuationRing.maximalIdeal Rw).valuation L (C' • (W⁄L)).Δ = 1)
      (hC'_u : ∃ (a : Kv) (u : Rwˣ), (C'.u : L) = algebraMap Kv L a * algebraMap Rw L u) :
      ∃ C₀ : VariableChange Kv, IsIntegral Rv (C₀ • W) ∧
        (IsDiscreteValuationRing.maximalIdeal Rv).valuation Kv (C₀ • W).Δ = 1 := by
    let : (W⁄L).IsElliptic := by unfold baseChange; infer_instance
    let : IsIntegral Rw (C' • (W⁄L)) := hC'_int
    have hC'_min : IsMinimal Rw (C' • (W⁄L)) := isMinimal_of_val_Δ_eq_one Rw _ hC'_Δ
    obtain ⟨C₀, U, hC₀⟩ := unramified_descent (Rv := Rv) (Rw := Rw) hgal_int htr W C' hC'_u
    have hW0_eq : (C₀ • W)⁄L = U.map (algebraMap Rw L) • (C' • (W⁄L)) := by
      rw [baseChange, ← map_variableChange, hC₀, mul_smul]; rfl
    have hW0_int : IsIntegral Rv (C₀ • W) := by
      have hL_int : IsIntegral Rw ((C₀ • W)⁄L) := by
        rw [hW0_eq]
        refine ⟨U • (C' • (W⁄L)).integralModel Rw, ?_⟩
        symm
        change (U • (C' • (W⁄L)).integralModel Rw).map (algebraMap Rw L) = _
        rw [← map_variableChange]
        exact congrArg (U.map (algebraMap Rw L) • ·) (baseChange_integralModel_eq Rw _)
      obtain ⟨W_Rw, hW_Rw⟩ := hL_int
      have hcoeff (x : Kv) (r : Rw) (hxr : algebraMap Kv L x = algebraMap Rw L r) :
          ∃ a : Rv, algebraMap Rv Kv a = x := by
        apply exists_algebraMap_of_val_le_one (R := Rv) (K := Kv)
        have hle2 : ((IsDiscreteValuationRing.maximalIdeal Rv).valuation Kv x) ^ 2 ≤ 1 := by
          rw [← hval_sq, hxr, IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap]
          exact IsDedekindDomain.HeightOneSpectrum.intValuation_le_one _ _
        by_contra hgt
        have hgt1 : 1 < (IsDiscreteValuationRing.maximalIdeal Rv).valuation Kv x := lt_of_not_ge hgt
        have hgt2 : 1 < ((IsDiscreteValuationRing.maximalIdeal Rv).valuation Kv x) ^ 2 := by
          rw [sq]
          exact lt_trans hgt1 (by
            simpa [one_mul] using mul_lt_mul_of_pos_right hgt1 (lt_of_le_of_lt zero_le hgt1))
        exact not_lt_of_ge hle2 hgt2
      obtain ⟨a1, ha1⟩ := hcoeff (C₀ • W).a₁ W_Rw.a₁ (by
        have := congrArg WeierstrassCurve.a₁ hW_Rw; simpa [baseChange] using this)
      obtain ⟨a2, ha2⟩ := hcoeff (C₀ • W).a₂ W_Rw.a₂ (by
        have := congrArg WeierstrassCurve.a₂ hW_Rw; simpa [baseChange] using this)
      obtain ⟨a3, ha3⟩ := hcoeff (C₀ • W).a₃ W_Rw.a₃ (by
        have := congrArg WeierstrassCurve.a₃ hW_Rw; simpa [baseChange] using this)
      obtain ⟨a4, ha4⟩ := hcoeff (C₀ • W).a₄ W_Rw.a₄ (by
        have := congrArg WeierstrassCurve.a₄ hW_Rw; simpa [baseChange] using this)
      obtain ⟨a6, ha6⟩ := hcoeff (C₀ • W).a₆ W_Rw.a₆ (by
        have := congrArg WeierstrassCurve.a₆ hW_Rw; simpa [baseChange] using this)
      exact ⟨⟨a1, a2, a3, a4, a6⟩, by ext <;> simp [baseChange, ha1, ha2, ha3, ha4, ha6]⟩
    have hvΔ0 : (IsDiscreteValuationRing.maximalIdeal Rv).valuation Kv (C₀ • W).Δ = 1 := by
      have hsq1 : ((IsDiscreteValuationRing.maximalIdeal Rv).valuation Kv (C₀ • W).Δ) ^ 2 = 1 := by
        rw [← hval_sq]
        have h1 : algebraMap Kv L (C₀ • W).Δ = ((C₀ • W)⁄L).Δ := by simp [baseChange, map_Δ]
        rw [h1, hW0_eq, variableChange_Δ, map_mul, map_pow, hC'_Δ, mul_one]
        have huU : (IsDiscreteValuationRing.maximalIdeal Rw).valuation L
            (((U.map (algebraMap Rw L)).u⁻¹ : Lˣ) : L) = 1 := by
          change (IsDiscreteValuationRing.maximalIdeal Rw).valuation L (algebraMap Rw L (U.u⁻¹ : Rwˣ)) = 1
          rw [IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap,
            IsDedekindDomain.HeightOneSpectrum.intValuation_eq_one_iff]
          exact IsLocalRing.notMem_maximalIdeal.mpr U.u⁻¹.isUnit
        rw [huU, one_pow]
      exact (pow_eq_one_iff_of_nonneg zero_le (by norm_num : 2 ≠ 0)).mp hsq1
    exact ⟨C₀, hW0_int, hvΔ0⟩
  -- For any nonzero `x : L`, express `v_w(x) = ofAdd (-k)` (`k : ℤ`) and check parity of `k`!
  obtain ⟨ϖv, hϖv⟩ := IsDiscreteValuationRing.exists_irreducible Rv
  obtain ⟨ϖw, hϖw⟩ := IsDiscreteValuationRing.exists_irreducible Rw
  have hvϖv : (IsDiscreteValuationRing.maximalIdeal Rv).valuation Kv (algebraMap Rv Kv ϖv) =
      WithZero.coe (Multiplicative.ofAdd (-1 : ℤ)) := by
    rw [IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap]
    exact IsDedekindDomain.HeightOneSpectrum.intValuation_singleton _ hϖv.ne_zero
      (by simpa [IsDiscreteValuationRing.maximalIdeal] using
        (IsDiscreteValuationRing.irreducible_iff_uniformizer ϖv).mp hϖv)
  have hvϖw : (IsDiscreteValuationRing.maximalIdeal Rw).valuation L (algebraMap Rw L ϖw) =
      WithZero.coe (Multiplicative.ofAdd (-1 : ℤ)) := by
    rw [IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap]
    exact IsDedekindDomain.HeightOneSpectrum.intValuation_singleton _ hϖw.ne_zero
      (by simpa [IsDiscreteValuationRing.maximalIdeal] using
        (IsDiscreteValuationRing.irreducible_iff_uniformizer ϖw).mp hϖw)
  have hval_int_exp (x : L) (hx : x ≠ 0) :
      ∃ k : ℤ, (IsDiscreteValuationRing.maximalIdeal Rw).valuation L x =
        WithZero.coe (Multiplicative.ofAdd k) := by
    have hne : (IsDiscreteValuationRing.maximalIdeal Rw).valuation L x ≠ 0 :=
      (Valuation.ne_zero_iff _).mpr hx
    obtain ⟨m, hm⟩ := WithZero.ne_zero_iff_exists.mp hne
    exact ⟨Multiplicative.toAdd m, by rw [← hm]; rfl⟩
  have heven_decomp (x : L) (hx : x ≠ 0) (k : ℤ)
      (hvx : (IsDiscreteValuationRing.maximalIdeal Rw).valuation L x =
        WithZero.coe (Multiplicative.ofAdd (2 * k))) :
      ∃ (a : Kv) (u : Rwˣ), x = algebraMap Kv L a * algebraMap Rw L u := by
    let a : Kv := (algebraMap Rv Kv ϖv) ^ (-k)
    have ha0 : a ≠ 0 := zpow_ne_zero _ (fun h0 ↦ hϖv.ne_zero (IsFractionRing.injective Rv Kv (by simpa using h0)))
    have hva : (IsDiscreteValuationRing.maximalIdeal Rw).valuation L (algebraMap Kv L a) =
        WithZero.coe (Multiplicative.ofAdd (2 * k)) := by
      rw [hval_sq, map_zpow₀, hvϖv, ← WithZero.coe_zpow, ← WithZero.coe_pow]
      congr 1
      rw [← ofAdd_zsmul, ← ofAdd_nsmul]
      congr 1; simp
    have hv_rat : (IsDiscreteValuationRing.maximalIdeal Rw).valuation L (x / algebraMap Kv L a) = 1 := by
      rw [map_div₀, hvx, hva, div_self (WithZero.coe_ne_zero)]
    obtain ⟨u, hu⟩ := unit_lifts Rw (Units.mk0 (x / algebraMap Kv L a)
      (div_ne_zero hx ((map_ne_zero (algebraMap Kv L)).mpr ha0))) hv_rat
    refine ⟨a, u, ?_⟩
    have hu_eq : algebraMap Rw L u = x / algebraMap Kv L a := by
      have := congrArg Units.val hu; simpa using this
    rw [hu_eq, mul_div_cancel₀ _ ((map_ne_zero (algebraMap Kv L)).mpr ha0)]
  -- Show `v_w(δ)` is ODD (since `2 ∈ Rvˣ` and `¬ IsSquare d`!)
  obtain ⟨kδ, hkδ⟩ := hval_int_exp δ hδ0
  have hkδ_odd : ¬ Even kδ := by
    rintro ⟨m, hm⟩
    have hm2 : kδ = 2 * m := by omega
    obtain ⟨a, u, hu⟩ := heven_decomp δ hδ0 m (hm2 ▸ hkδ)
    have ha0 : a ≠ 0 := fun h ↦ hδ0 (by rw [hu, h, map_zero, zero_mul])
    -- `d = a^2 * u^2`, so `u^2 = algebraMap Rv Rw u2` with `u2 ∈ Rvˣ`!
    obtain ⟨u0, hu0⟩ := hf1 u
    have hu0_unit : IsUnit u0 := by
      have hlocal : IsLocalHom (algebraMap Rv Rw) := by
        refine ⟨fun x hx ↦ ?_⟩
        rw [← IsLocalRing.notMem_maximalIdeal]; intro hmem
        have hv1 : (IsDiscreteValuationRing.maximalIdeal Rv).valuation Kv (algebraMap Rv Kv x) < 1 := by
          rw [IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap,
            IsDedekindDomain.HeightOneSpectrum.intValuation_lt_one_iff_mem]
          exact hmem
        have hv2 : (IsDiscreteValuationRing.maximalIdeal Rw).valuation L
            (algebraMap Rw L (algebraMap Rv Rw x)) = 1 := by
          rw [IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap,
            IsDedekindDomain.HeightOneSpectrum.intValuation_eq_one_iff]
          exact IsLocalRing.notMem_maximalIdeal.mpr hx
        rw [← IsScalarTower.algebraMap_apply Rv Rw L, IsScalarTower.algebraMap_apply Rv Kv L,
          hval_sq] at hv2
        have hlt2 : ((IsDiscreteValuationRing.maximalIdeal Rv).valuation Kv (algebraMap Rv Kv x)) ^ 2 < 1 := by
          rw [sq]
          calc _ ≤ 1 * (IsDiscreteValuationRing.maximalIdeal Rv).valuation Kv (algebraMap Rv Kv x) :=
                mul_le_mul_of_nonneg_right (le_of_lt hv1) zero_le
            _ = _ := one_mul _
            _ < 1 := hv1
        exact (ne_of_lt hlt2) hv2
      apply hlocal.1
      rw [← IsLocalRing.notMem_maximalIdeal]; intro hmem
      have hsum := Ideal.add_mem _ hu0 hmem
      rw [sub_add_cancel] at hsum
      exact IsLocalRing.notMem_maximalIdeal.mpr u.isUnit hsum
    -- `d / (a * u0)^2 = (u / u0)^2` lies in `Rv` and is `≡ 1 (mod 𝔪_v)`!
    let ratio : Kv := d / (a * algebraMap Rv Kv u0) ^ 2
    have hratio_L : algebraMap Kv L ratio = (algebraMap Rw L (u : Rw) / algebraMap Rw L (algebraMap Rv Rw u0)) ^ 2 := by
      have hu0K : algebraMap Rv Kv u0 ≠ 0 := (hu0_unit.map (algebraMap Rv Kv)).ne_zero
      rw [map_div₀, map_pow, map_mul, ← hδ2, hu, mul_pow,
        ← IsScalarTower.algebraMap_apply Rv Kv L, IsScalarTower.algebraMap_apply Rv Rw L]
      have haL : algebraMap Kv L a ≠ 0 := (map_ne_zero (algebraMap Kv L)).mpr ha0
      have hu0L : algebraMap Rw L (algebraMap Rv Rw u0) ≠ 0 :=
        ((hu0_unit.map (algebraMap Rv Rw)).map (algebraMap Rw L)).ne_zero
      field_simp
    have hratio_val : (IsDiscreteValuationRing.maximalIdeal Rv).valuation Kv ratio ≤ 1 := by
      have hsq1 : ((IsDiscreteValuationRing.maximalIdeal Rv).valuation Kv ratio) ^ 2 = 1 := by
        rw [← hval_sq, hratio_L, map_pow, map_div₀]
        have hv1 : (IsDiscreteValuationRing.maximalIdeal Rw).valuation L (algebraMap Rw L (u : Rw)) = 1 := by
          rw [IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap,
            IsDedekindDomain.HeightOneSpectrum.intValuation_eq_one_iff]
          exact IsLocalRing.notMem_maximalIdeal.mpr u.isUnit
        have hv2 : (IsDiscreteValuationRing.maximalIdeal Rw).valuation L
            (algebraMap Rw L (algebraMap Rv Rw u0)) = 1 := by
          rw [IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap,
            IsDedekindDomain.HeightOneSpectrum.intValuation_eq_one_iff]
          exact IsLocalRing.notMem_maximalIdeal.mpr (hu0_unit.map (algebraMap Rv Rw))
        rw [hv1, hv2, div_one, one_pow]
      exact le_of_eq ((pow_eq_one_iff_of_nonneg zero_le (by norm_num : 2 ≠ 0)).mp hsq1)
    obtain ⟨r_Rv, hr_Rv⟩ := exists_algebraMap_of_val_le_one hratio_val
    have hmem_v : r_Rv - 1 ∈ IsLocalRing.maximalIdeal Rv := by
      have hmem_w : algebraMap Rv Rw (r_Rv - 1) ∈ IsLocalRing.maximalIdeal Rw := by
        have heq_rw : algebraMap Rv Rw r_Rv * (algebraMap Rv Rw u0) ^ 2 = (u : Rw) ^ 2 := by
          apply IsFractionRing.injective Rw L
          rw [map_mul, map_pow, ← IsScalarTower.algebraMap_apply Rv Rw L,
            IsScalarTower.algebraMap_apply Rv Kv L, hr_Rv, hratio_L, div_pow,
            div_mul_cancel₀ _ (pow_ne_zero 2 ((hu0_unit.map (algebraMap Rv Rw)).map (algebraMap Rw L)).ne_zero),
            map_pow]
        have hdiff_sq : algebraMap Rv Rw (r_Rv - 1) * (algebraMap Rv Rw u0) ^ 2 =
            ((u : Rw) - algebraMap Rv Rw u0) * ((u : Rw) + algebraMap Rv Rw u0) := by
          rw [map_sub, map_one, sub_mul, one_mul, heq_rw]; ring
        have hmem_prod : algebraMap Rv Rw (r_Rv - 1) * (algebraMap Rv Rw u0) ^ 2 ∈
            IsLocalRing.maximalIdeal Rw := by
          rw [hdiff_sq]; exact Ideal.mul_mem_right _ _ hu0
        have hu02 : IsUnit ((algebraMap Rv Rw u0) ^ 2) := (hu0_unit.map (algebraMap Rv Rw)).pow 2
        have h1 : algebraMap Rv Rw (r_Rv - 1) * (algebraMap Rv Rw u0) ^ 2 * (hu02.unit⁻¹ : Rwˣ) =
            algebraMap Rv Rw (r_Rv - 1) := by
          have h2 : (algebraMap Rv Rw u0) ^ 2 * (hu02.unit⁻¹ : Rwˣ) = 1 := Units.mul_inv hu02.unit
          rw [mul_assoc, h2, mul_one]
        rw [← h1]; exact Ideal.mul_mem_right _ _ hmem_prod
      by_contra hnot
      have hu' : IsUnit (r_Rv - 1) := IsLocalRing.notMem_maximalIdeal.mp hnot
      exact IsLocalRing.notMem_maximalIdeal.mpr (hu'.map (algebraMap Rv Rw)) hmem_w
    -- Since `2 ∈ Rvˣ`, `r_Rv = 1 + 4 * ((4⁻¹) * (r_Rv - 1))` is a square in `Rvˣ`!
    have h4u : IsUnit (4 : Rv) := by
      have : (4 : Rv) = 2 * 2 := by norm_num
      rw [this]; exact h2u.mul h2u
    let z : Rv := (h4u.unit⁻¹ : Rvˣ) * (r_Rv - 1)
    have hz : z ∈ IsLocalRing.maximalIdeal Rv := Ideal.mul_mem_left _ _ hmem_v
    obtain ⟨s, hs⟩ := isSquare_one_add_four_mul' (hensel_artin_schreier hcomplete_v) hz
    have hr_sq : r_Rv = (s : Rv) ^ 2 := by
      rw [hs]
      have h4z : (4 : Rv) * z = r_Rv - 1 := by
        dsimp only [z]
        have h1 : (4 : Rv) * (h4u.unit⁻¹ : Rvˣ) = 1 := Units.mul_inv h4u.unit
        rw [← mul_assoc, h1, one_mul]
      linear_combination -h4z
    apply hnd
    refine ⟨a * algebraMap Rv Kv u0 * algebraMap Rv Kv s, ?_⟩
    have hu0K : algebraMap Rv Kv u0 ≠ 0 := (hu0_unit.map (algebraMap Rv Kv)).ne_zero
    have h1 : d = ratio * (a * algebraMap Rv Kv u0) ^ 2 := by
      dsimp only [ratio]; rw [div_mul_cancel₀ _ (pow_ne_zero 2 (mul_ne_zero ha0 hu0K))]
    rw [h1, ← hr_Rv, hr_sq, map_pow]; ring
  -- Now split on parity of `v_w(C.u)`!
  obtain ⟨kC, hkC⟩ := hval_int_exp C.u (Units.ne_zero _)
  rcases Int.even_or_odd kC with ⟨m, hm⟩ | ⟨m, hm⟩
  · left
    exact hdesc E C inferInstance hC_Δ (heven_decomp C.u (Units.ne_zero _) m (by rw [hkC, hm, two_mul]))
  · right
    let T := quadTwist E d
    let : T.IsElliptic := quadTwist_isElliptic E hd0
    let CT : VariableChange L := C * (twistChange E δ hδ0)⁻¹
    have hCT_eq : CT • (T⁄L) = C • (E⁄L) := by
      simp only [CT, mul_smul]
      rw [← twistChange_smul E hδ0 hδ2, inv_smul_smul]
    have hCT_int : IsIntegral Rw (CT • (T⁄L)) := hCT_eq ▸ inferInstance
    have hCT_Δ : (IsDiscreteValuationRing.maximalIdeal Rw).valuation L (CT • (T⁄L)).Δ = 1 :=
      hCT_eq ▸ hC_Δ
    have hvCT_u : (IsDiscreteValuationRing.maximalIdeal Rw).valuation L (CT.u : L) =
        WithZero.coe (Multiplicative.ofAdd (kC + kδ)) := by
      have hCTu : (CT.u : L) = (C.u : L) * (2 * δ) := by
        have hinv : ((twistChange E δ hδ0)⁻¹.u : L) = 2 * δ := by
          have h1 : ((twistChange E δ hδ0)⁻¹.u : L) * ((twistChange E δ hδ0).u : L) = 1 := by
            have h := congrArg (fun V : VariableChange L ↦ (V.u : L)) (inv_mul_cancel (twistChange E δ hδ0))
            simpa only [VariableChange.mul_def, VariableChange.one_def, Units.val_mul, Units.val_one] using h
          simp only [twistChange, Units.val_mk0] at h1
          have hne : (2 * δ) ≠ 0 := mul_ne_zero (by norm_num) hδ0
          have h2 := congrArg (· * (2 * δ)) h1
          simp only [mul_assoc, inv_mul_cancel₀ hne, mul_one, one_mul] at h2
          exact h2
        simp only [CT, VariableChange.mul_def, Units.val_mul, hinv]
      rw [hCTu, map_mul, map_mul, hkC, hkδ]
      have hv2 : (IsDiscreteValuationRing.maximalIdeal Rw).valuation L (2 : L) = 1 := by
        have h2L : (2 : L) = algebraMap Rw L (algebraMap Rv Rw (2 : Rv)) := by
          rw [map_ofNat, map_ofNat]
        rw [h2L, IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap,
          IsDedekindDomain.HeightOneSpectrum.intValuation_eq_one_iff]
        exact IsLocalRing.notMem_maximalIdeal.mpr (h2u.map (algebraMap Rv Rw))
      rw [hv2, one_mul, ← WithZero.coe_mul, ← ofAdd_add]
    have hkδ_odd' : Odd kδ := (Int.even_or_odd kδ).resolve_left hkδ_odd
    obtain ⟨n, hn⟩ := hkδ_odd'
    have heven_sum : kC + kδ = 2 * (m + n + 1) := by omega
    exact hdesc T CT hCT_int hCT_Δ (heven_decomp CT.u (Units.ne_zero _) (m + n + 1)
      (heven_sum ▸ hvCT_u))

/-- Over a finite field `k`, an irreducible monic polynomial `p` divides `X ^ (|k| ^ deg p) - X`. -/
private theorem finField_irred_dvd_X_pow_sub_X
    {k : Type*} [Field k] [Fintype k] (p : k[X]) (hp_mon : p.Monic) (hp_irred : Irreducible p) :
    Nat.card (AdjoinRoot p) = Fintype.card k ^ p.natDegree ∧
      p ∣ (X ^ (Fintype.card k ^ p.natDegree) - X : k[X]) := by
  classical
  let : Fact (Irreducible p) := ⟨hp_irred⟩
  let pb := AdjoinRoot.powerBasis hp_mon.ne_zero
  let : Module.Finite k (AdjoinRoot p) := pb.finite
  let : Finite (AdjoinRoot p) := Module.finite_of_finite k
  let : Fintype (AdjoinRoot p) := Fintype.ofFinite (AdjoinRoot p)
  have hcard : Fintype.card (AdjoinRoot p) = Fintype.card k ^ p.natDegree := by
    rw [Module.card_eq_pow_finrank (K := k) (V := AdjoinRoot p), pb.finrank,
      AdjoinRoot.powerBasis_dim]
  refine ⟨by rw [Nat.card_eq_fintype_card, hcard], ?_⟩
  have hmin : minpoly k (AdjoinRoot.root p) = p := by
    have := AdjoinRoot.minpoly_root hp_mon.ne_zero
    simpa [hp_mon.leadingCoeff] using this
  rw [← hcard]
  have hdvd : minpoly k (AdjoinRoot.root p) ∣ (X ^ Fintype.card (AdjoinRoot p) - X : k[X]) := by
    apply minpoly.dvd
    simp only [map_sub, map_pow, Polynomial.aeval_X, sub_eq_zero]
    exact FiniteField.pow_card (AdjoinRoot.root p)
  rwa [hmin] at hdvd

/-- By Dedekind's lemma, a nonempty finite family of distinct ring homomorphisms `L →+* L`
fixing `k` has a nonvanishing sum at some element of `L`. -/
private theorem exists_sum_ringHom_ne_zero
    {k L : Type*} [Field k] [Field L] {ι : Type*} [Fintype ι] [Nonempty ι]
    (i : k →+* L) (f : ι → (L →+* L)) (hf_comm : ∀ j a, f j (i a) = i a)
    (hf_inj : Function.Injective f) :
    ∃ y : L, (∑ j : ι, f j y) ≠ 0 := by
  classical
  let : Algebra k L := i.toAlgebra
  let g : ι → (L →ₐ[k] L) := fun j ↦ { f j with commutes' := hf_comm j }
  have hg_inj : Function.Injective g := fun j₁ j₂ h ↦
    hf_inj (RingHom.ext fun x ↦ congrArg (fun φ : L →ₐ[k] L ↦ φ x) h)
  by_contra hall
  have hlin_zero : (∑ j : ι, (1 : L) • (g j).toLinearMap) = 0 := by
    ext y
    simp only [LinearMap.sum_apply, one_smul, AlgHom.toLinearMap_apply,
      LinearMap.zero_apply]
    by_contra hne
    exact hall ⟨y, hne⟩
  have hind := (linearIndependent_algHom_toLinearMap k L L).comp g hg_inj
  obtain ⟨j0⟩ := ‹Nonempty ι›
  have h10 := Fintype.linearIndependent_iff.mp hind (fun _ ↦ (1 : L)) hlin_zero j0
  exact one_ne_zero h10

/-- Construct the compatible `Kv`-algebra structure on `FractionRing (AdjoinRoot g)`. -/
private theorem adjoinRoot_exists_frac_algebra
    {Rv Kv : Type*} [CommRing Rv] [IsDomain Rv] [IsDiscreteValuationRing Rv]
    [Field Kv] [Algebra Rv Kv] [IsFractionRing Rv Kv]
    (g : Rv[X]) (hg_mon : g.Monic) (hg_pos : 0 < g.natDegree)
    [IsDomain (AdjoinRoot g)] :
    ∃ halg : Algebra Kv (FractionRing (AdjoinRoot g)),
      ∀ r : Rv, @algebraMap Kv (FractionRing (AdjoinRoot g)) _ _ halg (algebraMap Rv Kv r) =
        algebraMap (AdjoinRoot g) (FractionRing (AdjoinRoot g)) (algebraMap Rv (AdjoinRoot g) r) := by
  set S := AdjoinRoot g
  set K_unr := FractionRing S
  let pb := AdjoinRoot.powerBasis' hg_mon
  have hinj_RS : Function.Injective (algebraMap Rv S) := by
    intro a b hab
    have h0 : (a - b) • (1 : S) = 0 := by rw [Algebra.smul_def, mul_one, map_sub, hab, sub_self]
    have hcoord := congrArg (fun v : S ↦ pb.basis.repr v ⟨0, by rw [AdjoinRoot.powerBasis'_dim]; exact hg_pos⟩) h0
    have hbasis0 : pb.basis ⟨0, by rw [AdjoinRoot.powerBasis'_dim]; exact hg_pos⟩ = 1 := by
      rw [pb.basis_eq_pow, pow_zero]
    rw [map_smul, ← hbasis0, Module.Basis.repr_self, map_zero] at hcoord
    simp only [Finsupp.coe_smul, Pi.smul_apply, Finsupp.single_eq_same, smul_eq_mul, mul_one,
      Finsupp.coe_zero, Pi.zero_apply] at hcoord
    exact sub_eq_zero.mp hcoord
  let fRK : Rv →+* K_unr := (algebraMap S K_unr).comp (algebraMap Rv S)
  have hfRK_unit : ∀ y : nonZeroDivisors Rv, IsUnit (fRK y) := by
    intro ⟨r, hr⟩
    apply isUnit_iff_ne_zero.mpr
    intro h0
    have hrS : algebraMap Rv S r = 0 := IsFractionRing.injective S K_unr (by simpa [fRK] using h0)
    exact nonZeroDivisors.ne_zero hr (hinj_RS (by simpa using hrS))
  let ι : Kv →+* K_unr := IsLocalization.lift (M := nonZeroDivisors Rv) (g := fRK) hfRK_unit
  exact ⟨ι.toAlgebra, fun r ↦ IsLocalization.lift_eq hfRK_unit r⟩

/-- Valuation equality, `e = 1` decomposition, `IsLocalHom`, and `Kv`-basis for
`FractionRing (AdjoinRoot g)`. -/
private theorem adjoinRoot_frac_val_and_basis
    {Rv Kv : Type*} [CommRing Rv] [IsDomain Rv] [IsDiscreteValuationRing Rv]
    [Field Kv] [Algebra Rv Kv] [IsFractionRing Rv Kv]
    (g : Rv[X]) (hg_mon : g.Monic)
    [IsDomain (AdjoinRoot g)] [IsDiscreteValuationRing (AdjoinRoot g)]
    [Algebra Kv (FractionRing (AdjoinRoot g))]
    (hcompat : ∀ r : Rv, algebraMap Kv (FractionRing (AdjoinRoot g)) (algebraMap Rv Kv r) =
      algebraMap (AdjoinRoot g) (FractionRing (AdjoinRoot g)) (algebraMap Rv (AdjoinRoot g) r))
    (hmax_all : ∀ ϖ : Rv, Irreducible ϖ →
      IsLocalRing.maximalIdeal (AdjoinRoot g) = Ideal.span {algebraMap Rv (AdjoinRoot g) ϖ} ∧
      ∀ n : ℕ, (IsLocalRing.maximalIdeal (AdjoinRoot g)) ^ n =
        Ideal.span {algebraMap Rv (AdjoinRoot g) (ϖ ^ n)}) :
    (∀ x : Kv,
      (IsDiscreteValuationRing.maximalIdeal (AdjoinRoot g)).valuation (FractionRing (AdjoinRoot g))
        (algebraMap Kv (FractionRing (AdjoinRoot g)) x) =
        (IsDiscreteValuationRing.maximalIdeal Rv).valuation Kv x) ∧
    (∀ x : FractionRing (AdjoinRoot g), x ≠ 0 →
      ∃ (a : Kv) (u : (AdjoinRoot g)ˣ),
        x = algebraMap Kv (FractionRing (AdjoinRoot g)) a *
          algebraMap (AdjoinRoot g) (FractionRing (AdjoinRoot g)) u) ∧
    FiniteDimensional Kv (FractionRing (AdjoinRoot g)) ∧
    Module.finrank Kv (FractionRing (AdjoinRoot g)) = g.natDegree ∧
    IsLocalHom (algebraMap Rv (AdjoinRoot g)) := by
  classical
  set S := AdjoinRoot g
  set K_unr := FractionRing S
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible Rv
  have hmaxS : IsLocalRing.maximalIdeal S = Ideal.span {algebraMap Rv S ϖ} := (hmax_all ϖ hϖ).1
  have hmaxR : IsLocalRing.maximalIdeal Rv = Ideal.span {ϖ} :=
    (IsDiscreteValuationRing.irreducible_iff_uniformizer ϖ).mp hϖ
  have hϖS_irred : Irreducible (algebraMap Rv S ϖ) :=
    (IsDiscreteValuationRing.irreducible_iff_uniformizer (algebraMap Rv S ϖ)).mpr hmaxS
  have hval_eq (x : Kv) :
      (IsDiscreteValuationRing.maximalIdeal S).valuation K_unr (algebraMap Kv K_unr x) =
        (IsDiscreteValuationRing.maximalIdeal Rv).valuation Kv x := by
    obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := Rv) x
    rw [map_div₀, map_div₀, map_div₀, hcompat a, hcompat b]
    have hmem (r : Rv) :
        (IsDiscreteValuationRing.maximalIdeal S).valuation K_unr (algebraMap S K_unr (algebraMap Rv S r)) =
          (IsDiscreteValuationRing.maximalIdeal Rv).valuation Kv (algebraMap Rv Kv r) := by
      by_cases hr : r = 0
      · simp [hr]
      obtain ⟨k, u, hu⟩ := IsDiscreteValuationRing.associated_pow_irreducible hr hϖ
      have hv1 : (IsDiscreteValuationRing.maximalIdeal Rv).valuation Kv (algebraMap Rv Kv ϖ) =
          WithZero.coe (Multiplicative.ofAdd (-1 : ℤ)) := by
        rw [IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap]
        exact IsDedekindDomain.HeightOneSpectrum.intValuation_singleton _ hϖ.ne_zero
          (by simpa [IsDiscreteValuationRing.maximalIdeal] using hmaxR)
      have hv2 : (IsDiscreteValuationRing.maximalIdeal S).valuation K_unr
          (algebraMap S K_unr (algebraMap Rv S ϖ)) =
          WithZero.coe (Multiplicative.ofAdd (-1 : ℤ)) := by
        rw [IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap]
        exact IsDedekindDomain.HeightOneSpectrum.intValuation_singleton _ hϖS_irred.ne_zero
          (by simpa [IsDiscreteValuationRing.maximalIdeal] using hmaxS)
      have hu1 : (IsDiscreteValuationRing.maximalIdeal Rv).valuation Kv (algebraMap Rv Kv u) = 1 := by
        rw [IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap,
          IsDedekindDomain.HeightOneSpectrum.intValuation_eq_one_iff]
        exact IsLocalRing.notMem_maximalIdeal.mpr u.isUnit
      have hu2 : (IsDiscreteValuationRing.maximalIdeal S).valuation K_unr
          (algebraMap S K_unr (algebraMap Rv S u)) = 1 := by
        rw [IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap,
          IsDedekindDomain.HeightOneSpectrum.intValuation_eq_one_iff]
        exact IsLocalRing.notMem_maximalIdeal.mpr (u.isUnit.map (algebraMap Rv S))
      have h1 : (IsDiscreteValuationRing.maximalIdeal Rv).valuation Kv (algebraMap Rv Kv r) *
          (IsDiscreteValuationRing.maximalIdeal Rv).valuation Kv (algebraMap Rv Kv u) =
          (WithZero.coe (Multiplicative.ofAdd (-1 : ℤ))) ^ k := by
        rw [← map_mul, ← map_mul, hu, map_pow, map_pow, hv1]
      have h2 : (IsDiscreteValuationRing.maximalIdeal S).valuation K_unr
          (algebraMap S K_unr (algebraMap Rv S r)) *
          (IsDiscreteValuationRing.maximalIdeal S).valuation K_unr
            (algebraMap S K_unr (algebraMap Rv S u)) =
          (WithZero.coe (Multiplicative.ofAdd (-1 : ℤ))) ^ k := by
        rw [← map_mul, ← map_mul, ← map_mul, hu, map_pow, map_pow, map_pow, hv2]
      rw [hu1, mul_one] at h1; rw [hu2, mul_one] at h2; rw [h1, h2]
    rw [hmem a, hmem b]
  have he1 (x : K_unr) (hx : x ≠ 0) :
      ∃ (a : Kv) (u : Sˣ), x = algebraMap Kv K_unr a * algebraMap S K_unr u := by
    obtain ⟨n, d, hd, rfl⟩ := IsFractionRing.div_surjective (A := S) x
    have hn : n ≠ 0 := fun h ↦ hx (by simp [h])
    have hd0 : d ≠ 0 := nonZeroDivisors.ne_zero hd
    obtain ⟨kn, un, hun⟩ := IsDiscreteValuationRing.associated_pow_irreducible hn hϖS_irred
    obtain ⟨kd, ud, hud⟩ := IsDiscreteValuationRing.associated_pow_irreducible hd0 hϖS_irred
    let a : Kv := (algebraMap Rv Kv ϖ) ^ ((kn : ℤ) - (kd : ℤ))
    refine ⟨a, ud * un⁻¹, ?_⟩
    have hϖK : algebraMap Kv K_unr (algebraMap Rv Kv ϖ) ≠ 0 := by
      rw [hcompat]; exact fun h0 ↦ hϖS_irred.ne_zero
        (IsFractionRing.injective S K_unr (by rw [map_zero]; exact h0))
    have h1 : algebraMap S K_unr n =
        algebraMap Kv K_unr (algebraMap Rv Kv ϖ) ^ kn * algebraMap S K_unr (un⁻¹ : Sˣ) := by
      have h2 : n = (algebraMap Rv S ϖ) ^ kn * (un⁻¹ : Sˣ) := by
        rw [← hun, mul_assoc, Units.mul_inv, mul_one]
      rw [h2, map_mul, map_pow, ← hcompat]
    have h2 : algebraMap S K_unr d =
        algebraMap Kv K_unr (algebraMap Rv Kv ϖ) ^ kd * algebraMap S K_unr (ud⁻¹ : Sˣ) := by
      have h3 : d = (algebraMap Rv S ϖ) ^ kd * (ud⁻¹ : Sˣ) := by
        rw [← hud, mul_assoc, Units.mul_inv, mul_one]
      rw [h3, map_mul, map_pow, ← hcompat]
    rw [h1, h2]
    dsimp only [a]
    rw [map_zpow₀, zpow_sub₀ hϖK, zpow_natCast, zpow_natCast, Units.val_mul, map_mul]
    have hud0 : algebraMap S K_unr (ud⁻¹ : Sˣ) ≠ 0 := (ud⁻¹.isUnit.map (algebraMap S K_unr)).ne_zero
    have hden0 : algebraMap Kv K_unr (algebraMap Rv Kv ϖ) ^ kd * algebraMap S K_unr (ud⁻¹ : Sˣ) ≠ 0 :=
      mul_ne_zero (pow_ne_zero kd hϖK) hud0
    rw [div_eq_iff hden0]
    have hud_inv : algebraMap S K_unr (ud : S) * algebraMap S K_unr (ud⁻¹ : Sˣ) = 1 := by
      rw [← map_mul, Units.mul_inv, map_one]
    have hpow_div : algebraMap Kv K_unr (algebraMap Rv Kv ϖ) ^ kn /
        algebraMap Kv K_unr (algebraMap Rv Kv ϖ) ^ kd *
        algebraMap Kv K_unr (algebraMap Rv Kv ϖ) ^ kd =
        algebraMap Kv K_unr (algebraMap Rv Kv ϖ) ^ kn :=
      div_mul_cancel₀ _ (pow_ne_zero kd hϖK)
    calc algebraMap Kv K_unr (algebraMap Rv Kv ϖ) ^ kn * algebraMap S K_unr (un⁻¹ : Sˣ)
        = (algebraMap Kv K_unr (algebraMap Rv Kv ϖ) ^ kn /
            algebraMap Kv K_unr (algebraMap Rv Kv ϖ) ^ kd *
            algebraMap Kv K_unr (algebraMap Rv Kv ϖ) ^ kd) *
          (algebraMap S K_unr (ud : S) * algebraMap S K_unr (ud⁻¹ : Sˣ)) *
          algebraMap S K_unr (un⁻¹ : Sˣ) := by rw [hpow_div, hud_inv, mul_one]
      _ = algebraMap Kv K_unr (algebraMap Rv Kv ϖ) ^ kn /
            algebraMap Kv K_unr (algebraMap Rv Kv ϖ) ^ kd *
          (algebraMap S K_unr (ud : S) * algebraMap S K_unr (un⁻¹ : Sˣ)) *
          (algebraMap Kv K_unr (algebraMap Rv Kv ϖ) ^ kd * algebraMap S K_unr (ud⁻¹ : Sˣ)) := by ring
  let pb := AdjoinRoot.powerBasis' hg_mon
  let v_K : Fin pb.dim → K_unr := fun i ↦ algebraMap S K_unr (pb.basis i)
  have hv_span : Submodule.span Kv (Set.range v_K) = ⊤ := by
    rw [eq_top_iff]; intro x _
    by_cases hx0 : x = 0
    · rw [hx0]; exact Submodule.zero_mem _
    obtain ⟨a, u, rfl⟩ := he1 x hx0
    have hsum : (u : S) = ∑ i : Fin pb.dim, pb.basis.repr (u : S) i • pb.basis i :=
      (pb.basis.sum_repr (u : S)).symm
    have hdecomp : algebraMap Kv K_unr a * algebraMap S K_unr (u : S) =
        ∑ i : Fin pb.dim, (a * algebraMap Rv Kv (pb.basis.repr (u : S) i)) • v_K i := by
      conv_lhs => rw [hsum, map_sum, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro i _
      rw [Algebra.smul_def, Algebra.smul_def, map_mul, map_mul, hcompat, mul_assoc]
    rw [hdecomp]
    exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have hv_indep : LinearIndependent Kv v_K := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    let num : Fin pb.dim → Rv := fun i ↦ (IsFractionRing.div_surjective (A := Rv) (c i)).choose
    let den : Fin pb.dim → Rv := fun i ↦ (IsFractionRing.div_surjective (A := Rv) (c i)).choose_spec.choose
    have hden_spec (i : Fin pb.dim) :
        den i ∈ nonZeroDivisors Rv ∧ algebraMap Rv Kv (num i) / algebraMap Rv Kv (den i) = c i :=
      (IsFractionRing.div_surjective (A := Rv) (c i)).choose_spec.choose_spec
    let D : Rv := ∏ i : Fin pb.dim, den i
    have hD_ne : D ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ ↦ nonZeroDivisors.ne_zero (hden_spec i).1
    let r_c : Fin pb.dim → Rv := fun i ↦ num i * ∏ j ∈ Finset.univ.erase i, den j
    have hDc (i : Fin pb.dim) : algebraMap Rv Kv (r_c i) = algebraMap Rv Kv D * c i := by
      have hD_eq : D = den i * ∏ j ∈ Finset.univ.erase i, den j :=
        (Finset.mul_prod_erase Finset.univ den (Finset.mem_univ i)).symm
      have hden0 : algebraMap Rv Kv (den i) ≠ 0 :=
        fun h0 ↦ nonZeroDivisors.ne_zero (hden_spec i).1 (IsFractionRing.injective Rv Kv (by simpa using h0))
      rw [← (hden_spec i).2, hD_eq, map_mul, map_mul]
      field_simp
    have hsumS : (∑ i : Fin pb.dim, r_c i • pb.basis i) = 0 := by
      apply IsFractionRing.injective S K_unr
      rw [map_zero, map_sum]
      have hmul0 : algebraMap Kv K_unr (algebraMap Rv Kv D) * (∑ i : Fin pb.dim, c i • v_K i) = 0 := by
        rw [hc, mul_zero]
      rw [← hmul0, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro i _
      rw [Algebra.smul_def, Algebra.smul_def, map_mul, ← hcompat, hDc i, map_mul, mul_assoc]
    intro i
    have hcoord := congrArg (fun v : S ↦ pb.basis.repr v i) hsumS
    simp only [map_sum, map_smul, Finsupp.coe_finsetSum, Finsupp.coe_smul, Finset.sum_apply,
      Pi.smul_apply, Module.Basis.repr_self, Finsupp.single_apply, smul_eq_mul, mul_ite, mul_one,
      mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, map_zero, Finsupp.coe_zero,
      Pi.zero_apply] at hcoord
    have hDc0 : algebraMap Rv Kv D * c i = 0 := by rw [← hDc i, hcoord, map_zero]
    have hDK0 : algebraMap Rv Kv D ≠ 0 :=
      fun h0 ↦ hD_ne (IsFractionRing.injective Rv Kv (by simpa using h0))
    exact (mul_eq_zero.mp hDc0).resolve_left hDK0
  let bK : Module.Basis (Fin pb.dim) Kv K_unr := Module.Basis.mk hv_indep hv_span.ge
  have hfd : FiniteDimensional Kv K_unr := Module.Finite.of_basis bK
  have hfinrank : Module.finrank Kv K_unr = g.natDegree := by
    rw [Module.finrank_eq_card_basis bK, Fintype.card_fin, AdjoinRoot.powerBasis'_dim]
  have hlocal_RS : IsLocalHom (algebraMap Rv S) := by
    refine ⟨fun x hx ↦ ?_⟩
    rw [← IsLocalRing.notMem_maximalIdeal]; intro hmem
    have hv1 : (IsDiscreteValuationRing.maximalIdeal Rv).valuation Kv (algebraMap Rv Kv x) < 1 := by
      rw [IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap,
        IsDedekindDomain.HeightOneSpectrum.intValuation_lt_one_iff_mem]
      exact hmem
    have hv2 : (IsDiscreteValuationRing.maximalIdeal S).valuation K_unr
        (algebraMap S K_unr (algebraMap Rv S x)) = 1 := by
      rw [IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap,
        IsDedekindDomain.HeightOneSpectrum.intValuation_eq_one_iff]
      exact IsLocalRing.notMem_maximalIdeal.mpr hx
    rw [← hcompat, hval_eq] at hv2
    exact (ne_of_lt hv1) hv2
  exact ⟨hval_eq, he1, hfd, hfinrank, hlocal_RS⟩

/-- Galois structure and integral-ring stability for `FractionRing (AdjoinRoot g) / Kv`. -/
private theorem adjoinRoot_frac_galois
    {Rv Kv : Type*} [CommRing Rv] [IsDomain Rv] [IsDiscreteValuationRing Rv]
    [Field Kv] [Algebra Rv Kv] [IsFractionRing Rv Kv]
    [Fintype (IsLocalRing.ResidueField Rv)]
    (g : Rv[X]) (hg_mon : g.Monic)
    (hg_irred : Irreducible (g.map (IsLocalRing.residue Rv)))
    [IsDomain (AdjoinRoot g)] [IsDiscreteValuationRing (AdjoinRoot g)]
    [Algebra Kv (FractionRing (AdjoinRoot g))]
    [FiniteDimensional Kv (FractionRing (AdjoinRoot g))]
    [IsLocalHom (algebraMap Rv (AdjoinRoot g))]
    (hcompat : ∀ r : Rv, algebraMap Kv (FractionRing (AdjoinRoot g)) (algebraMap Rv Kv r) =
      algebraMap (AdjoinRoot g) (FractionRing (AdjoinRoot g)) (algebraMap Rv (AdjoinRoot g) r))
    (hfinrank : Module.finrank Kv (FractionRing (AdjoinRoot g)) = g.natDegree)
    (hmax_all : ∀ ϖ : Rv, Irreducible ϖ →
      IsLocalRing.maximalIdeal (AdjoinRoot g) = Ideal.span {algebraMap Rv (AdjoinRoot g) ϖ} ∧
      ∀ n : ℕ, (IsLocalRing.maximalIdeal (AdjoinRoot g)) ^ n =
        Ideal.span {algebraMap Rv (AdjoinRoot g) (ϖ ^ n)})
    (hcomp_S : ∀ (u : ℕ → AdjoinRoot g),
      (∀ n, u (n + 1) - u n ∈ (IsLocalRing.maximalIdeal (AdjoinRoot g)) ^ n) →
        ∃ x : AdjoinRoot g, ∀ n, x - u n ∈ (IsLocalRing.maximalIdeal (AdjoinRoot g)) ^ n)
    (eres : IsLocalRing.ResidueField (AdjoinRoot g) ≃+*
      AdjoinRoot (g.map (IsLocalRing.residue Rv))) :
    IsGalois Kv (FractionRing (AdjoinRoot g)) ∧
    (∀ (σ : FractionRing (AdjoinRoot g) ≃ₐ[Kv] FractionRing (AdjoinRoot g)) (r : AdjoinRoot g),
      ∃ r' : AdjoinRoot g, algebraMap (AdjoinRoot g) (FractionRing (AdjoinRoot g)) r' =
        σ (algebraMap (AdjoinRoot g) (FractionRing (AdjoinRoot g)) r)) ∧
    (∀ (σ₁ σ₂ : FractionRing (AdjoinRoot g) ≃ₐ[Kv] FractionRing (AdjoinRoot g))
      (r₁ r₂ : AdjoinRoot g),
      algebraMap (AdjoinRoot g) (FractionRing (AdjoinRoot g)) r₁ =
        σ₁ (algebraMap (AdjoinRoot g) (FractionRing (AdjoinRoot g)) (AdjoinRoot.root g)) →
      algebraMap (AdjoinRoot g) (FractionRing (AdjoinRoot g)) r₂ =
        σ₂ (algebraMap (AdjoinRoot g) (FractionRing (AdjoinRoot g)) (AdjoinRoot.root g)) →
      IsLocalRing.residue (AdjoinRoot g) r₁ = IsLocalRing.residue (AdjoinRoot g) r₂ → σ₁ = σ₂) := by
  classical
  set S := AdjoinRoot g
  set K_unr := FractionRing S
  set gbar := g.map (IsLocalRing.residue Rv)
  have hg_deg : gbar.natDegree = g.natDegree := hg_mon.natDegree_map (IsLocalRing.residue Rv)
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible Rv
  have hmaxS : IsLocalRing.maximalIdeal S = Ideal.span {algebraMap Rv S ϖ} := (hmax_all ϖ hϖ).1
  have hϖS_irred : Irreducible (algebraMap Rv S ϖ) :=
    (IsDiscreteValuationRing.irreducible_iff_uniformizer (algebraMap Rv S ϖ)).mpr hmaxS
  obtain ⟨hcard_ext, hdvd_gbar⟩ :=
    finField_irred_dvd_X_pow_sub_X gbar (hg_mon.map _) hg_irred
  let : Fact (Irreducible gbar) := ⟨hg_irred⟩
  let pb_bar := AdjoinRoot.powerBasis (hg_mon.map (IsLocalRing.residue Rv)).ne_zero
  let : Module.Finite (IsLocalRing.ResidueField Rv) (AdjoinRoot gbar) := pb_bar.finite
  let : Finite (AdjoinRoot gbar) := Module.finite_of_finite (IsLocalRing.ResidueField Rv)
  let : Fintype (AdjoinRoot gbar) := Fintype.ofFinite (AdjoinRoot gbar)
  let : Fintype (IsLocalRing.ResidueField S) := Fintype.ofEquiv (AdjoinRoot gbar) eres.symm.toEquiv
  let qm := Fintype.card (IsLocalRing.ResidueField Rv) ^ gbar.natDegree
  have hcard_resS : Fintype.card (IsLocalRing.ResidueField S) = qm := by
    rw [Fintype.card_congr eres.toEquiv, ← Nat.card_eq_fintype_card, hcard_ext]
  let i_res : IsLocalRing.ResidueField Rv →+* IsLocalRing.ResidueField S :=
    IsLocalRing.ResidueField.map (algebraMap Rv S)
  have hsp_big : ((X ^ qm - X : (IsLocalRing.ResidueField Rv)[X]).map i_res).Splits := by
    rw [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, ← hcard_resS,
      Polynomial.splits_iff_card_roots,
      FiniteField.roots_X_pow_card_sub_X (IsLocalRing.ResidueField S),
      FiniteField.X_pow_card_sub_X_natDegree_eq (IsLocalRing.ResidueField S) Fintype.one_lt_card]
    simp
  have hbig_ne : ((X ^ qm - X : (IsLocalRing.ResidueField Rv)[X]).map i_res) ≠ 0 := by
    rw [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X]
    change (X ^ qm - X : (IsLocalRing.ResidueField S)[X]) ≠ 0
    rw [← hcard_resS]
    exact FiniteField.X_pow_card_sub_X_ne_zero (IsLocalRing.ResidueField S) Fintype.one_lt_card
  have hsp_g : (gbar.map i_res).Splits :=
    Polynomial.Splits.of_dvd hsp_big hbig_ne (Polynomial.map_dvd i_res hdvd_gbar)
  have hnodup_g : (gbar.map i_res).roots.Nodup := by
    have hnodup_big : ((X ^ qm - X : (IsLocalRing.ResidueField Rv)[X]).map i_res).roots.Nodup := by
      rw [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, ← hcard_resS,
        FiniteField.roots_X_pow_card_sub_X (IsLocalRing.ResidueField S)]
      exact Finset.nodup _
    exact Multiset.nodup_of_le
      (Polynomial.roots.le_of_dvd hbig_ne (Polynomial.map_dvd i_res hdvd_gbar)) hnodup_big
  have hcard_roots : (gbar.map i_res).roots.card = g.natDegree := by
    rw [Polynomial.splits_iff_card_roots.mp hsp_g, (hg_mon.map _).natDegree_map, hg_deg]
  have hgS_map : (g.map (algebraMap Rv S)).map (IsLocalRing.residue S) = gbar.map i_res := by
    rw [Polynomial.map_map, Polynomial.map_map]
    congr 1
  have hroot_simple (β : IsLocalRing.ResidueField S) (hβ : β ∈ (gbar.map i_res).roots) :
      ∃ α : S, (g.map (algebraMap Rv S)).eval α = 0 ∧ IsLocalRing.residue S α = β := by
    obtain ⟨a0, ha0⟩ := IsLocalRing.residue_surjective β
    have hfa0 : (g.map (algebraMap Rv S)).eval a0 ∈ IsLocalRing.maximalIdeal S := by
      rw [← IsLocalRing.residue_eq_zero_iff, ← Polynomial.eval_map_apply, hgS_map, ha0]
      exact (Polynomial.mem_roots ((hg_mon.map _).map _).ne_zero).mp hβ
    have hderiv_ne : (gbar.map i_res).derivative.eval β ≠ 0 := by
      intro h0
      obtain ⟨q, hq⟩ := Polynomial.dvd_iff_isRoot.mpr ((Polynomial.mem_roots
        ((hg_mon.map _).map _).ne_zero).mp hβ)
      have hqd : (gbar.map i_res).derivative = (X - C β) * q.derivative + q := by
        rw [hq, Polynomial.derivative_mul, Polynomial.derivative_sub, Polynomial.derivative_X,
          Polynomial.derivative_C, sub_zero, one_mul, add_comm]
      have hq0 : q.eval β = 0 := by
        have := congrArg (Polynomial.eval β) hqd
        simp only [h0, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub,
          Polynomial.eval_X, Polynomial.eval_C, sub_self, zero_mul, zero_add] at this
        exact this.symm
      obtain ⟨q2, hq2⟩ := Polynomial.dvd_iff_isRoot.mpr hq0
      have hdvd2 : (X - C β) ^ 2 ∣ gbar.map i_res := ⟨q2, by rw [hq, hq2]; ring⟩
      have hcnt : Multiset.count β (gbar.map i_res).roots ≥ 2 := by
        rw [Polynomial.count_roots]
        exact (Polynomial.le_rootMultiplicity_iff ((hg_mon.map _).map _).ne_zero).mpr hdvd2
      have hcnt1 : Multiset.count β (gbar.map i_res).roots ≤ 1 :=
        Multiset.nodup_iff_count_le_one.mp hnodup_g β
      omega
    have hfa0' : IsUnit ((g.map (algebraMap Rv S)).derivative.eval a0) := by
      rw [← IsLocalRing.notMem_maximalIdeal, ← IsLocalRing.residue_eq_zero_iff,
        ← Polynomial.eval_map_apply, ← Polynomial.derivative_map, hgS_map, ha0]
      exact hderiv_ne
    obtain ⟨α, hα0, hαm⟩ := hensel_simple_root hcomp_S (fun _ hx ↦ dvr_hausdorff hx)
      (g.map (algebraMap Rv S)) a0 hfa0 hfa0'
    refine ⟨α, hα0, ?_⟩
    have h0 := (IsLocalRing.residue_eq_zero_iff _).mpr hαm
    rw [map_sub, sub_eq_zero] at h0
    rw [h0, ha0]
  let rootsFin : Finset (IsLocalRing.ResidueField S) := (gbar.map i_res).roots.toFinset
  have hrootsFin_card : rootsFin.card = g.natDegree := by
    rw [Multiset.toFinset_card_of_nodup hnodup_g, hcard_roots]
  have haut_of_root (β : IsLocalRing.ResidueField S) (hβ : β ∈ rootsFin) :
      ∃ σ : K_unr ≃ₐ[Kv] K_unr, ∃ σS : S →+* S,
        (∀ r : S, σ (algebraMap S K_unr r) = algebraMap S K_unr (σS r)) ∧
        IsLocalRing.residue S (σS (AdjoinRoot.root g)) = β := by
    have hβ' : β ∈ (gbar.map i_res).roots := Multiset.mem_toFinset.mp hβ
    obtain ⟨α, hα0, hαres⟩ := hroot_simple β hβ'
    let σS : S →+* S := AdjoinRoot.lift (algebraMap Rv S) α (by
      rw [← Polynomial.eval_map]; exact hα0)
    have hσS_alg : ∀ a : Rv, σS (algebraMap Rv S a) = algebraMap Rv S a := fun a ↦ AdjoinRoot.lift_of _
    have hσS_root : σS (AdjoinRoot.root g) = α := AdjoinRoot.lift_root _
    have hσS_ker : ∀ z : S, σS z ∈ IsLocalRing.maximalIdeal S → z ∈ IsLocalRing.maximalIdeal S := by
      have hmax_map : ∀ z ∈ IsLocalRing.maximalIdeal S, σS z ∈ IsLocalRing.maximalIdeal S := by
        intro z hz
        rw [hmaxS, Ideal.mem_span_singleton] at hz ⊢
        obtain ⟨w, rfl⟩ := hz
        exact ⟨σS w, by rw [map_mul, hσS_alg]⟩
      let f_quot : IsLocalRing.ResidueField S →+* IsLocalRing.ResidueField S :=
        Ideal.Quotient.lift (IsLocalRing.maximalIdeal S) ((IsLocalRing.residue S).comp σS)
          fun z hz ↦ (IsLocalRing.residue_eq_zero_iff _).mpr (hmax_map z hz)
      intro z hz
      rw [← IsLocalRing.residue_eq_zero_iff]
      apply f_quot.injective
      rw [map_zero]
      change IsLocalRing.residue S (σS z) = 0
      exact (IsLocalRing.residue_eq_zero_iff _).mpr hz
    have hσS_inj : Function.Injective σS := by
      intro x y hxy
      apply sub_eq_zero.mp
      apply dvr_hausdorff
      intro n
      have h0 : σS (x - y) = 0 := by rw [map_sub, hxy, sub_self]
      clear hxy
      generalize h : x - y = z at h0 ⊢
      clear h x y
      induction n with
      | zero => simp
      | succ k ih =>
        have hmem_k := ih
        rw [(hmax_all ϖ hϖ).2 k, Ideal.mem_span_singleton] at hmem_k
        obtain ⟨w, hw⟩ := hmem_k
        have hσw0 : σS w = 0 := by
          have h1 : algebraMap Rv S (ϖ ^ k) * σS w = 0 := by
            rw [← hσS_alg, ← map_mul, ← hw, h0]
          have hϖk0 : algebraMap Rv S (ϖ ^ k) ≠ 0 := by
            rw [map_pow]; exact pow_ne_zero k hϖS_irred.ne_zero
          exact (mul_eq_zero.mp h1).resolve_left hϖk0
        have hw_mem : w ∈ IsLocalRing.maximalIdeal S :=
          hσS_ker w (by rw [hσw0]; exact Ideal.zero_mem _)
        rw [hmaxS, Ideal.mem_span_singleton] at hw_mem
        obtain ⟨w', hw'⟩ := hw_mem
        rw [(hmax_all ϖ hϖ).2 (k + 1), Ideal.mem_span_singleton]
        exact ⟨w', by rw [hw, hw', pow_succ, map_mul, mul_assoc]⟩
    let σK : K_unr →+* K_unr := IsLocalization.map K_unr σS (M := nonZeroDivisors S)
      (T := nonZeroDivisors S) (fun r hr ↦ mem_nonZeroDivisors_of_ne_zero fun h0 ↦
        nonZeroDivisors.ne_zero hr (hσS_inj (by simpa using h0)))
    have hσK_S : ∀ r : S, σK (algebraMap S K_unr r) = algebraMap S K_unr (σS r) :=
      fun r ↦ IsLocalization.map_eq _ r
    have hσK_K : ∀ x : Kv, σK (algebraMap Kv K_unr x) = algebraMap Kv K_unr x := by
      intro x
      obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := Rv) x
      rw [map_div₀, map_div₀, hcompat a, hcompat b, hσK_S, hσK_S, hσS_alg, hσS_alg]
    let σAlg : K_unr →ₐ[Kv] K_unr := { σK with commutes' := hσK_K }
    have hσAlg_surj : Function.Surjective σAlg :=
      LinearMap.injective_iff_surjective.mp (show Function.Injective σAlg.toLinearMap from σAlg.injective)
    let σEquiv : K_unr ≃ₐ[Kv] K_unr := AlgEquiv.ofBijective σAlg ⟨σAlg.injective, hσAlg_surj⟩
    exact ⟨σEquiv, σS, hσK_S, by rw [hσS_root, hαres]⟩
  -- Every `σ : Gal(K_unr/Kv)` is uniquely determined by `σ (root g)`, which is a root of `g` in `K_unr`!
  let gK : K_unr[X] := (g.map (algebraMap Rv S)).map (algebraMap S K_unr)
  have hgK_ne : gK ≠ 0 := ((hg_mon.map _).map _).ne_zero
  let xRoot : K_unr := algebraMap S K_unr (AdjoinRoot.root g)
  have hroot_mem (σ : K_unr ≃ₐ[Kv] K_unr) : σ xRoot ∈ gK.roots.toFinset := by
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hgK_ne, Polynomial.IsRoot.def]
    have hgK_eq : gK = (g.map (algebraMap Rv Kv)).map (algebraMap Kv K_unr) := by
      simp only [gK, Polynomial.map_map]
      congr 1; ext r; exact (hcompat r).symm
    have h0 : gK.eval xRoot = 0 := by
      dsimp only [gK, xRoot]
      rw [Polynomial.eval_map_apply, Polynomial.eval_map]
      change algebraMap S K_unr (g.eval₂ (AdjoinRoot.of g) (AdjoinRoot.root g)) = 0
      rw [AdjoinRoot.eval₂_root, map_zero]
    have hmap : gK.map (σ : K_unr →+* K_unr) = gK := by
      rw [hgK_eq, Polynomial.map_map]
      congr 1; ext a; exact σ.commutes a
    rw [← hmap]
    change Polynomial.eval ((σ : K_unr →+* K_unr) xRoot) (gK.map (σ : K_unr →+* K_unr)) = 0
    rw [Polynomial.eval_map_apply, h0, map_zero]
  have hroot_inj : Function.Injective (fun σ : K_unr ≃ₐ[Kv] K_unr ↦ (⟨σ xRoot, hroot_mem σ⟩ : gK.roots.toFinset)) := by
    intro σ₁ σ₂ heq
    have hrx : σ₁ xRoot = σ₂ xRoot := congrArg Subtype.val heq
    have hS_eq : ∀ r : S, σ₁ (algebraMap S K_unr r) = σ₂ (algebraMap S K_unr r) := by
      intro r
      obtain ⟨p, rfl⟩ := AdjoinRoot.mk_surjective r
      have hmk (σ : K_unr ≃ₐ[Kv] K_unr) :
          σ (algebraMap S K_unr (AdjoinRoot.mk g p)) =
            (p.map (algebraMap Rv Kv)).eval₂ (algebraMap Kv K_unr) (σ xRoot) := by
        rw [← AdjoinRoot.aeval_eq p, Polynomial.aeval_def]
        have h1 : algebraMap S K_unr (p.eval₂ (algebraMap Rv S) (AdjoinRoot.root g)) =
            p.eval₂ ((algebraMap S K_unr).comp (algebraMap Rv S)) xRoot :=
          Polynomial.hom_eval₂ p (algebraMap Rv S) (algebraMap S K_unr) (AdjoinRoot.root g)
        rw [h1]
        change (σ : K_unr →+* K_unr) (p.eval₂ ((algebraMap S K_unr).comp (algebraMap Rv S)) xRoot) = _
        rw [Polynomial.hom_eval₂, Polynomial.eval₂_map]
        congr 1; ext a; change σ (algebraMap S K_unr (algebraMap Rv S a)) = _
        rw [← hcompat, σ.commutes]; rfl
      rw [hmk σ₁, hmk σ₂, hrx]
    ext z
    obtain ⟨n, d, hd, rfl⟩ := IsFractionRing.div_surjective (A := S) z
    rw [map_div₀, map_div₀, hS_eq n, hS_eq d]
  let : Finite (K_unr ≃ₐ[Kv] K_unr) := Finite.of_injective _ hroot_inj
  let : Fintype (K_unr ≃ₐ[Kv] K_unr) := Fintype.ofFinite (K_unr ≃ₐ[Kv] K_unr)
  have hcard_le : Fintype.card (K_unr ≃ₐ[Kv] K_unr) ≤ g.natDegree := by
    calc Fintype.card (K_unr ≃ₐ[Kv] K_unr)
        ≤ Fintype.card gK.roots.toFinset := Fintype.card_le_of_injective _ hroot_inj
      _ = gK.roots.toFinset.card := Fintype.card_coe _
      _ ≤ gK.roots.card := Multiset.toFinset_card_le _
      _ ≤ gK.natDegree := Polynomial.card_roots' gK
      _ = g.natDegree := by simp only [gK, (hg_mon.map _).natDegree_map, hg_mon.natDegree_map]
  let autMap : rootsFin → (K_unr ≃ₐ[Kv] K_unr) := fun ⟨β, hβ⟩ ↦ (haut_of_root β hβ).choose
  have hautMap_inj : Function.Injective autMap := by
    intro ⟨β₁, hβ₁⟩ ⟨β₂, hβ₂⟩ heq
    apply Subtype.ext; dsimp only
    obtain ⟨σS₁, h1a, h1b⟩ := (haut_of_root β₁ hβ₁).choose_spec
    obtain ⟨σS₂, h2a, h2b⟩ := (haut_of_root β₂ hβ₂).choose_spec
    have hroot_eq : σS₁ (AdjoinRoot.root g) = σS₂ (AdjoinRoot.root g) := by
      apply IsFractionRing.injective S K_unr
      rw [← h1a, ← h2a]
      exact congrArg (fun φ : K_unr ≃ₐ[Kv] K_unr ↦ φ xRoot) heq
    rw [← h1b, ← h2b, hroot_eq]
  have hcard_ge : g.natDegree ≤ Fintype.card (K_unr ≃ₐ[Kv] K_unr) := by
    rw [← hrootsFin_card, ← Fintype.card_coe]
    exact Fintype.card_le_of_injective autMap hautMap_inj
  have hcard_eq : Nat.card (K_unr ≃ₐ[Kv] K_unr) = Module.finrank Kv K_unr := by
    rw [Nat.card_eq_fintype_card, hfinrank]; omega
  have hgal : IsGalois Kv K_unr := IsGalois.of_card_aut_eq_finrank Kv K_unr hcard_eq
  have hautMap_surj : Function.Surjective autMap := by
    have hcards : Fintype.card rootsFin = Fintype.card (K_unr ≃ₐ[Kv] K_unr) := by
      rw [Fintype.card_coe, hrootsFin_card]; omega
    exact ((Fintype.bijective_iff_injective_and_card autMap).mpr ⟨hautMap_inj, hcards⟩).2
  have hgal_int : ∀ (σ : K_unr ≃ₐ[Kv] K_unr) (r : S),
      ∃ r' : S, algebraMap S K_unr r' = σ (algebraMap S K_unr r) := by
    intro σ r
    obtain ⟨⟨β, hβ⟩, rfl⟩ := hautMap_surj σ
    obtain ⟨σS, hS, _⟩ := (haut_of_root β hβ).choose_spec
    exact ⟨σS r, (hS r).symm⟩
  have hres_inj : ∀ (σ₁ σ₂ : K_unr ≃ₐ[Kv] K_unr) (r₁ r₂ : S),
      algebraMap S K_unr r₁ = σ₁ xRoot → algebraMap S K_unr r₂ = σ₂ xRoot →
      IsLocalRing.residue S r₁ = IsLocalRing.residue S r₂ → σ₁ = σ₂ := by
    intro σ₁ σ₂ r₁ r₂ hr₁ hr₂ hres
    obtain ⟨⟨β₁, hβ₁⟩, rfl⟩ := hautMap_surj σ₁
    obtain ⟨⟨β₂, hβ₂⟩, rfl⟩ := hautMap_surj σ₂
    obtain ⟨σS₁, hS1, hres1⟩ := (haut_of_root β₁ hβ₁).choose_spec
    obtain ⟨σS₂, hS2, hres2⟩ := (haut_of_root β₂ hβ₂).choose_spec
    have heq1 : r₁ = σS₁ (AdjoinRoot.root g) := IsFractionRing.injective S K_unr (by rw [hr₁, hS1])
    have heq2 : r₂ = σS₂ (AdjoinRoot.root g) := IsFractionRing.injective S K_unr (by rw [hr₂, hS2])
    have hβeq : β₁ = β₂ := by rw [← hres1, ← hres2, ← heq1, ← heq2, hres]
    exact congrArg autMap (show (⟨β₁, hβ₁⟩ : rootsFin) = ⟨β₂, hβ₂⟩ from Subtype.ext hβeq)
  exact ⟨hgal, hgal_int, hres_inj⟩

/-- Surjective integral trace `∃ θ : AdjoinRoot g, ∑ σ, σ θ = 1` via Dedekind's lemma on the
residue field extension. -/
private theorem adjoinRoot_frac_trace
    {Rv Kv : Type*} [CommRing Rv] [IsDomain Rv] [IsDiscreteValuationRing Rv]
    [Field Kv] [Algebra Rv Kv] [IsFractionRing Rv Kv]
    (g : Rv[X])
    [IsDomain (AdjoinRoot g)] [IsDiscreteValuationRing (AdjoinRoot g)]
    [Algebra Kv (FractionRing (AdjoinRoot g))]
    [FiniteDimensional Kv (FractionRing (AdjoinRoot g))]
    [IsGalois Kv (FractionRing (AdjoinRoot g))]
    [IsLocalHom (algebraMap Rv (AdjoinRoot g))]
    (hcompat : ∀ r : Rv, algebraMap Kv (FractionRing (AdjoinRoot g)) (algebraMap Rv Kv r) =
      algebraMap (AdjoinRoot g) (FractionRing (AdjoinRoot g)) (algebraMap Rv (AdjoinRoot g) r))
    (hval_eq : ∀ x : Kv,
      (IsDiscreteValuationRing.maximalIdeal (AdjoinRoot g)).valuation (FractionRing (AdjoinRoot g))
        (algebraMap Kv (FractionRing (AdjoinRoot g)) x) =
        (IsDiscreteValuationRing.maximalIdeal Rv).valuation Kv x)
    (hmax_all : ∀ ϖ : Rv, Irreducible ϖ →
      IsLocalRing.maximalIdeal (AdjoinRoot g) = Ideal.span {algebraMap Rv (AdjoinRoot g) ϖ} ∧
      ∀ n : ℕ, (IsLocalRing.maximalIdeal (AdjoinRoot g)) ^ n =
        Ideal.span {algebraMap Rv (AdjoinRoot g) (ϖ ^ n)})
    (hgal_int : ∀ (σ : FractionRing (AdjoinRoot g) ≃ₐ[Kv] FractionRing (AdjoinRoot g))
      (r : AdjoinRoot g),
      ∃ r' : AdjoinRoot g, algebraMap (AdjoinRoot g) (FractionRing (AdjoinRoot g)) r' =
        σ (algebraMap (AdjoinRoot g) (FractionRing (AdjoinRoot g)) r))
    (hres_inj : ∀ (σ₁ σ₂ : FractionRing (AdjoinRoot g) ≃ₐ[Kv] FractionRing (AdjoinRoot g))
      (r₁ r₂ : AdjoinRoot g),
      algebraMap (AdjoinRoot g) (FractionRing (AdjoinRoot g)) r₁ =
        σ₁ (algebraMap (AdjoinRoot g) (FractionRing (AdjoinRoot g)) (AdjoinRoot.root g)) →
      algebraMap (AdjoinRoot g) (FractionRing (AdjoinRoot g)) r₂ =
        σ₂ (algebraMap (AdjoinRoot g) (FractionRing (AdjoinRoot g)) (AdjoinRoot.root g)) →
      IsLocalRing.residue (AdjoinRoot g) r₁ = IsLocalRing.residue (AdjoinRoot g) r₂ → σ₁ = σ₂) :
    ∃ θ : AdjoinRoot g,
      ∑ σ : FractionRing (AdjoinRoot g) ≃ₐ[Kv] FractionRing (AdjoinRoot g),
        σ (algebraMap (AdjoinRoot g) (FractionRing (AdjoinRoot g)) θ) = 1 := by
  classical
  set S := AdjoinRoot g
  set K_unr := FractionRing S
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible Rv
  have hmaxS : IsLocalRing.maximalIdeal S = Ideal.span {algebraMap Rv S ϖ} := (hmax_all ϖ hϖ).1
  let i_res : IsLocalRing.ResidueField Rv →+* IsLocalRing.ResidueField S :=
    IsLocalRing.ResidueField.map (algebraMap Rv S)
  have hred_hom (σ : K_unr ≃ₐ[Kv] K_unr) :
      ∃ σbar : IsLocalRing.ResidueField S →+* IsLocalRing.ResidueField S,
        (∀ c, σbar (i_res c) = i_res c) ∧
        (∀ r : S, σbar (IsLocalRing.residue S r) = IsLocalRing.residue S (hgal_int σ r).choose) := by
    let σS_fun : S → S := fun r ↦ (hgal_int σ r).choose
    have hσS_spec : ∀ r : S, algebraMap S K_unr (σS_fun r) = σ (algebraMap S K_unr r) :=
      fun r ↦ (hgal_int σ r).choose_spec
    let σS : S →+* S := {
      toFun := σS_fun
      map_one' := IsFractionRing.injective S K_unr (by rw [hσS_spec, map_one, map_one])
      map_mul' := fun x y ↦ IsFractionRing.injective S K_unr (by
        rw [hσS_spec, map_mul, map_mul, map_mul, hσS_spec, hσS_spec])
      map_zero' := IsFractionRing.injective S K_unr (by rw [hσS_spec, map_zero, map_zero])
      map_add' := fun x y ↦ IsFractionRing.injective S K_unr (by
        rw [hσS_spec, map_add, map_add, map_add, hσS_spec, hσS_spec]) }
    have hmax_map : ∀ r ∈ IsLocalRing.maximalIdeal S, σS r ∈ IsLocalRing.maximalIdeal S := by
      intro r hr
      rw [hmaxS, Ideal.mem_span_singleton] at hr ⊢
      obtain ⟨w, rfl⟩ := hr
      refine ⟨σS w, ?_⟩
      rw [map_mul]; congr 1
      apply IsFractionRing.injective S K_unr
      change algebraMap S K_unr (σS_fun (algebraMap Rv S ϖ)) = _
      rw [hσS_spec, ← hcompat, σ.commutes]
    let f_quot : IsLocalRing.ResidueField S →+* IsLocalRing.ResidueField S :=
      Ideal.Quotient.lift (IsLocalRing.maximalIdeal S) ((IsLocalRing.residue S).comp σS)
        fun r hr ↦ (IsLocalRing.residue_eq_zero_iff _).mpr (hmax_map r hr)
    have hcomm : ∀ c : IsLocalRing.ResidueField Rv, f_quot (i_res c) = i_res c := by
      intro c
      obtain ⟨a, rfl⟩ := IsLocalRing.residue_surjective c
      rw [IsLocalRing.ResidueField.map_residue]
      change IsLocalRing.residue S (σS (algebraMap Rv S a)) = IsLocalRing.residue S (algebraMap Rv S a)
      congr 1
      apply IsFractionRing.injective S K_unr
      change algebraMap S K_unr (σS_fun (algebraMap Rv S a)) = _
      rw [hσS_spec, ← hcompat, σ.commutes]
    exact ⟨f_quot, hcomm, fun _ ↦ rfl⟩
  let redHom : (K_unr ≃ₐ[Kv] K_unr) → (IsLocalRing.ResidueField S →+* IsLocalRing.ResidueField S) :=
    fun σ ↦ (hred_hom σ).choose
  have hredHom_inj : Function.Injective redHom := by
    intro σ₁ σ₂ h12
    have heval := congrArg (fun φ ↦ φ (IsLocalRing.residue S (AdjoinRoot.root g))) h12
    rw [(hred_hom σ₁).choose_spec.2, (hred_hom σ₂).choose_spec.2] at heval
    exact hres_inj σ₁ σ₂ _ _ (hgal_int σ₁ _).choose_spec (hgal_int σ₂ _).choose_spec heval
  obtain ⟨θbar, hθbar⟩ := exists_sum_ringHom_ne_zero i_res redHom
    (fun σ ↦ (hred_hom σ).choose_spec.1) hredHom_inj
  obtain ⟨θ0, rfl⟩ := IsLocalRing.residue_surjective θbar
  let trS : S := ∑ σ : K_unr ≃ₐ[Kv] K_unr, (hgal_int σ θ0).choose
  have htrS_eq : algebraMap S K_unr trS = ∑ σ : K_unr ≃ₐ[Kv] K_unr, σ (algebraMap S K_unr θ0) := by
    simp only [trS, map_sum]
    exact Finset.sum_congr rfl fun σ _ ↦ (hgal_int σ θ0).choose_spec
  have htrS_unit : IsUnit trS := by
    rw [← IsLocalRing.notMem_maximalIdeal, ← IsLocalRing.residue_eq_zero_iff]
    simp only [trS, map_sum]
    have hsum_eq : (∑ σ : K_unr ≃ₐ[Kv] K_unr, IsLocalRing.residue S (hgal_int σ θ0).choose) =
        ∑ σ : K_unr ≃ₐ[Kv] K_unr, redHom σ (IsLocalRing.residue S θ0) :=
      Finset.sum_congr rfl fun σ _ ↦ ((hred_hom σ).choose_spec.2 θ0).symm
    rw [hsum_eq]; exact hθbar
  have htr_fix : ∀ τ : K_unr ≃ₐ[Kv] K_unr, τ (algebraMap S K_unr trS) = algebraMap S K_unr trS := by
    intro τ
    rw [htrS_eq, map_sum]
    exact Fintype.sum_equiv (Equiv.mulLeft τ) _ _ fun σ ↦ rfl
  have htr_in_Kv : ∃ c : Kv, algebraMap Kv K_unr c = algebraMap S K_unr trS := by
    have hmem : algebraMap S K_unr trS ∈ IntermediateField.fixedField (⊤ : Subgroup (K_unr ≃ₐ[Kv] K_unr)) :=
      fun ⟨τ, _⟩ ↦ htr_fix τ
    rw [IsGalois.fixedField_top] at hmem
    exact IntermediateField.mem_bot.mp hmem
  obtain ⟨c, hc⟩ := htr_in_Kv
  have hc_le : (IsDiscreteValuationRing.maximalIdeal Rv).valuation Kv c ≤ 1 := by
    rw [← hval_eq, hc, IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap]
    exact IsDedekindDomain.HeightOneSpectrum.intValuation_le_one _ _
  obtain ⟨uR, huR⟩ := exists_algebraMap_of_val_le_one hc_le
  have huR_eq : algebraMap Rv S uR = trS :=
    IsFractionRing.injective S K_unr (by rw [← hcompat, huR, hc])
  have huR_unit : IsUnit uR := ‹IsLocalHom (algebraMap Rv S)›.1 uR (huR_eq.symm ▸ htrS_unit)
  refine ⟨(algebraMap Rv S (huR_unit.unit⁻¹ : Rvˣ)) * θ0, ?_⟩
  have hterm (σ : K_unr ≃ₐ[Kv] K_unr) :
      σ (algebraMap S K_unr (algebraMap Rv S (huR_unit.unit⁻¹ : Rvˣ) * θ0)) =
        algebraMap Kv K_unr (algebraMap Rv Kv (huR_unit.unit⁻¹ : Rvˣ)) * σ (algebraMap S K_unr θ0) := by
    rw [map_mul, ← hcompat, map_mul, σ.commutes]
  calc ∑ σ : K_unr ≃ₐ[Kv] K_unr,
        σ (algebraMap S K_unr (algebraMap Rv S (huR_unit.unit⁻¹ : Rvˣ) * θ0))
      = ∑ σ : K_unr ≃ₐ[Kv] K_unr,
        algebraMap Kv K_unr (algebraMap Rv Kv (huR_unit.unit⁻¹ : Rvˣ)) * σ (algebraMap S K_unr θ0) :=
      Finset.sum_congr rfl fun σ _ ↦ hterm σ
    _ = algebraMap Kv K_unr (algebraMap Rv Kv (huR_unit.unit⁻¹ : Rvˣ)) *
        ∑ σ : K_unr ≃ₐ[Kv] K_unr, σ (algebraMap S K_unr θ0) := (Finset.mul_sum ..).symm
    _ = algebraMap Kv K_unr (algebraMap Rv Kv ((huR_unit.unit⁻¹ : Rvˣ) * uR)) := by
      rw [← htrS_eq, ← huR_eq, ← hcompat, ← map_mul, ← map_mul]
    _ = 1 := by
      have h1 : (huR_unit.unit⁻¹ : Rvˣ) * uR = 1 := Units.inv_mul huR_unit.unit
      rw [h1, map_one, map_one]

/-- Covariance of the affine Weierstrass equation under any `VariableChange`. -/
private lemma weierPoly_variableChange {F : Type*} [Field F] (W : WeierstrassCurve F)
    (V : VariableChange F) (x y : F) :
    let X := (V.u : F) ^ 2 * x + V.r
    let Y := (V.u : F) ^ 3 * y + (V.u : F) ^ 2 * V.s * x + V.t
    Y ^ 2 + W.a₁ * X * Y + W.a₃ * Y - (X ^ 3 + W.a₂ * X ^ 2 + W.a₄ * X + W.a₆) =
      (V.u : F) ^ 6 * (y ^ 2 + (V • W).a₁ * x * y + (V • W).a₃ * y -
        (x ^ 3 + (V • W).a₂ * x ^ 2 + (V • W).a₄ * x + (V • W).a₆)) := by
  simp only [variableChange_a₁, variableChange_a₂, variableChange_a₃, variableChange_a₄,
    variableChange_a₆, Units.val_inv_eq_inv_val]
  have hu0 : (V.u : F) ≠ 0 := Units.ne_zero _
  field_simp
  ring

/-- `negChange` commutes with every `VariableChange`: `V * negChange W = negChange (V • W) * V`. -/
private lemma variableChange_mul_negChange {F : Type*} [Field F] (W : WeierstrassCurve F)
    (V : VariableChange F) :
    V * negChange W = negChange (V • W) * V := by
  have hu0 : (V.u : F) ≠ 0 := Units.ne_zero _
  ext
  · simp [negChange, VariableChange.mul_def]
  · simp [negChange, VariableChange.mul_def]
  · simp only [negChange, VariableChange.mul_def, variableChange_a₁, Units.val_neg,
      Units.val_one, Units.val_inv_eq_inv_val]
    field_simp; ring
  · simp only [negChange, VariableChange.mul_def, variableChange_a₃, Units.val_neg,
      Units.val_one, Units.val_inv_eq_inv_val]
    field_simp; ring

/-- Over a finite field `κ` of characteristic 2 and any smooth Weierstrass curve `W : WeierstrassCurve κ`,
there exists a monic irreducible `gbar : κ[X]` such that `AdjoinRoot gbar` contains two points
`(x₁, y₁)` and `(x₂, y₂)` on `W` with `x₁ ≠ x₂` and `psi3 W (xᵢ) = 0`. -/
private theorem exists_splitting_psi3_char2
    {κ : Type*} [Field κ] [Fintype κ] (h2 : (2 : κ) = 0)
    (W : WeierstrassCurve κ) (hΔ : W.Δ ≠ 0) :
    ∃ (gbar : κ[X]), gbar.Monic ∧ Irreducible gbar ∧
      let Wext := W.map (AdjoinRoot.of gbar)
      ∃ (x₁ y₁ x₂ y₂ : AdjoinRoot gbar),
        x₁ ≠ x₂ ∧
        (psi3 Wext).eval x₁ = 0 ∧ (psi3 Wext).eval x₂ = 0 ∧
        y₁ ^ 2 + Wext.a₁ * x₁ * y₁ + Wext.a₃ * y₁ -
          (x₁ ^ 3 + Wext.a₂ * x₁ ^ 2 + Wext.a₄ * x₁ + Wext.a₆) = 0 ∧
        y₂ ^ 2 + Wext.a₁ * x₂ * y₂ + Wext.a₃ * y₂ -
          (x₂ ^ 3 + Wext.a₂ * x₂ ^ 2 + Wext.a₄ * x₂ + Wext.a₆) = 0 := by
  classical
  let f1 : κ[X] := psi3 W
  have hf1_eq : f1 = X ^ 4 + (C W.b₂ * X ^ 3 + C W.b₄ * X ^ 2 + C W.b₆ * X + C W.b₈) := by
    have h3 : (3 : κ) = 1 := by linear_combination h2
    simp only [f1, psi3, h3, map_one, one_mul]
    ring
  have hf1_lt : (C W.b₂ * X ^ 3 + C W.b₄ * X ^ 2 + C W.b₆ * X + C W.b₈).degree < (X ^ 4 : κ[X]).degree := by
    rw [Polynomial.degree_X_pow]
    refine lt_of_le_of_lt (Polynomial.degree_add_le _ _) (max_lt ?_ (lt_of_le_of_lt Polynomial.degree_C_le (by decide)))
    refine lt_of_le_of_lt (Polynomial.degree_add_le _ _) (max_lt ?_ ?_)
    · refine lt_of_le_of_lt (Polynomial.degree_add_le _ _) (max_lt ?_ ?_)
      · exact lt_of_le_of_lt (Polynomial.degree_C_mul_X_pow_le 3 W.b₂) (by decide)
      · exact lt_of_le_of_lt (Polynomial.degree_C_mul_X_pow_le 2 W.b₄) (by decide)
    · simpa [pow_one] using lt_of_le_of_lt (Polynomial.degree_C_mul_X_pow_le 1 W.b₆) (by decide)
  have hf1_mon : f1.Monic := by
    rw [hf1_eq]
    exact (Polynomial.monic_X_pow 4).add_of_left hf1_lt
  have hf1_deg : f1.natDegree = 4 := by
    rw [hf1_eq]
    exact Polynomial.natDegree_eq_of_degree_eq_some
      (by rw [Polynomial.degree_add_eq_left_of_degree_lt hf1_lt, Polynomial.degree_X_pow])
  -- Split `f1` in `K₁ = f1.SplittingField`!
  set K₁ := f1.SplittingField
  let f1K := f1.map (algebraMap κ K₁)
  have hf1K_sp : f1K.Splits := Polynomial.SplittingField.splits f1
  have hf1K_card : f1K.roots.card = 4 := by
    rw [Polynomial.splits_iff_card_roots.mp hf1K_sp, hf1_mon.natDegree_map, hf1_deg]
  have hf1K_nodup : f1K.roots.Nodup := by
    rw [Multiset.nodup_iff_count_le_one]
    intro r
    by_contra hgt
    have hge2 : 2 ≤ Polynomial.rootMultiplicity r f1K := by
      rw [← Polynomial.count_roots]; omega
    have hdvd2 : (X - C r) ^ 2 ∣ f1K :=
      (Polynomial.le_rootMultiplicity_iff (hf1_mon.map _).ne_zero).mp hge2
    obtain ⟨q, hq⟩ := hdvd2
    have hr0 : f1K.eval r = 0 := by rw [hq]; simp
    have hr'0 : f1K.derivative.eval r = 0 := by
      rw [hq, Polynomial.derivative_mul, Polynomial.derivative_pow, Polynomial.derivative_sub,
        Polynomial.derivative_X, Polynomial.derivative_C]
      simp
    have hW1 : f1K = psi3 (W.map (algebraMap κ K₁)) := by
      simp only [f1K, f1, psi3_map]
    have h2K : (2 : K₁) = 0 := by rw [← map_ofNat (algebraMap κ K₁) 2, h2, map_zero]
    have hΔK : (W.map (algebraMap κ K₁)).Δ ≠ 0 := by
      rw [map_Δ]; exact (map_ne_zero (algebraMap κ K₁)).mpr hΔ
    exact (psi3_char2_simple h2K (W.map (algebraMap κ K₁)) hΔK (hW1 ▸ hr0)).2 (hW1 ▸ hr'0)
  -- Pick two distinct roots `a₁ ≠ a₂` in `K₁`!
  have hcard_fin : f1K.roots.toFinset.card = 4 := by
    rw [Multiset.toFinset_card_of_nodup hf1K_nodup, hf1K_card]
  have hgt1 : 1 < f1K.roots.toFinset.card := by omega
  obtain ⟨a₁, ha₁, a₂, ha₂, ha12⟩ := Finset.one_lt_card.mp hgt1
  have ha₁_root : (psi3 (W.map (algebraMap κ K₁))).eval a₁ = 0 := by
    rw [← psi3_map]
    exact (Polynomial.mem_roots (hf1_mon.map _).ne_zero).mp (Multiset.mem_toFinset.mp ha₁)
  have ha₂_root : (psi3 (W.map (algebraMap κ K₁))).eval a₂ = 0 := by
    rw [← psi3_map]
    exact (Polynomial.mem_roots (hf1_mon.map _).ne_zero).mp (Multiset.mem_toFinset.mp ha₂)
  -- Split the two Y-quadratics over `K₁` in `K₂ = (q₁ * q₂).SplittingField`!
  let W₁ := W.map (algebraMap κ K₁)
  let q₁ : K₁[X] := X ^ 2 + C (W₁.a₁ * a₁ + W₁.a₃) * X -
    C (a₁ ^ 3 + W₁.a₂ * a₁ ^ 2 + W₁.a₄ * a₁ + W₁.a₆)
  let q₂ : K₁[X] := X ^ 2 + C (W₁.a₁ * a₂ + W₁.a₃) * X -
    C (a₂ ^ 3 + W₁.a₂ * a₂ ^ 2 + W₁.a₄ * a₂ + W₁.a₆)
  have hq_mon (c d : K₁) : (X ^ 2 + C c * X - C d : K₁[X]).Monic := by
    rw [sub_eq_add_neg, add_assoc]
    have hlt : (C c * X + -C d : K₁[X]).degree < (X ^ 2 : K₁[X]).degree := by
      rw [Polynomial.degree_X_pow]
      refine lt_of_le_of_lt (Polynomial.degree_add_le _ _) (max_lt ?_ ?_)
      · simpa [pow_one] using lt_of_le_of_lt (Polynomial.degree_C_mul_X_pow_le 1 c) (by decide)
      · rw [Polynomial.degree_neg]; exact lt_of_le_of_lt Polynomial.degree_C_le (by decide)
    exact (Polynomial.monic_X_pow 2).add_of_left hlt
  have hq_deg (c d : K₁) : (X ^ 2 + C c * X - C d : K₁[X]).natDegree = 2 := by
    rw [sub_eq_add_neg, add_assoc]
    have hlt : (C c * X + -C d : K₁[X]).degree < (X ^ 2 : K₁[X]).degree := by
      rw [Polynomial.degree_X_pow]
      refine lt_of_le_of_lt (Polynomial.degree_add_le _ _) (max_lt ?_ ?_)
      · simpa [pow_one] using lt_of_le_of_lt (Polynomial.degree_C_mul_X_pow_le 1 c) (by decide)
      · rw [Polynomial.degree_neg]; exact lt_of_le_of_lt Polynomial.degree_C_le (by decide)
    exact Polynomial.natDegree_eq_of_degree_eq_some
      (by rw [Polynomial.degree_add_eq_left_of_degree_lt hlt, Polynomial.degree_X_pow])
  set K₂ := (q₁ * q₂).SplittingField
  have hfd2 : FiniteDimensional κ K₂ := Module.Finite.trans K₁ K₂
  have hsp12 : ((q₁ * q₂).map (algebraMap K₁ K₂)).Splits := Polynomial.SplittingField.splits (q₁ * q₂)
  have hsp1 : (q₁.map (algebraMap K₁ K₂)).Splits :=
    Polynomial.Splits.of_dvd hsp12 (by
      rw [Polynomial.map_mul]; exact mul_ne_zero ((hq_mon _ _).map _).ne_zero ((hq_mon _ _).map _).ne_zero)
      (Polynomial.map_dvd _ (dvd_mul_right q₁ q₂))
  have hsp2 : (q₂.map (algebraMap K₁ K₂)).Splits :=
    Polynomial.Splits.of_dvd hsp12 (by
      rw [Polynomial.map_mul]; exact mul_ne_zero ((hq_mon _ _).map _).ne_zero ((hq_mon _ _).map _).ne_zero)
      (Polynomial.map_dvd _ (dvd_mul_left q₂ q₁))
  have hcard1 : (q₁.map (algebraMap K₁ K₂)).roots.card = 2 := by
    rw [Polynomial.splits_iff_card_roots.mp hsp1, (hq_mon _ _).natDegree_map, hq_deg]
  have hcard2 : (q₂.map (algebraMap K₁ K₂)).roots.card = 2 := by
    rw [Polynomial.splits_iff_card_roots.mp hsp2, (hq_mon _ _).natDegree_map, hq_deg]
  obtain ⟨b₁, hb₁⟩ := Multiset.card_pos_iff_exists_mem.mp (by omega : 0 < (q₁.map (algebraMap K₁ K₂)).roots.card)
  obtain ⟨b₂, hb₂⟩ := Multiset.card_pos_iff_exists_mem.mp (by omega : 0 < (q₂.map (algebraMap K₁ K₂)).roots.card)
  -- `K₂ / κ` is finite and separable (`κ` is finite hence perfect), so `K₂ = κ(α)`!
  obtain ⟨α, hα⟩ := Field.exists_primitive_element κ K₂
  let gbar : κ[X] := minpoly κ α
  have hα_int : IsIntegral κ α := Algebra.IsIntegral.isIntegral α
  have hg_mon : gbar.Monic := minpoly.monic hα_int
  have hg_irred : Irreducible gbar := minpoly.irreducible hα_int
  let : Fact (Irreducible gbar) := ⟨hg_irred⟩
  let e1 : AdjoinRoot gbar ≃ₐ[κ] IntermediateField.adjoin κ ({α} : Set K₂) :=
    IntermediateField.adjoinRootEquivAdjoin κ hα_int
  let e2 : IntermediateField.adjoin κ ({α} : Set K₂) ≃ₐ[κ] K₂ :=
    (IntermediateField.equivOfEq hα).trans IntermediateField.topEquiv
  let e : K₂ ≃ₐ[κ] AdjoinRoot gbar := (e1.trans e2).symm
  have he_map (c : κ) : e (algebraMap κ K₂ c) = AdjoinRoot.of gbar c := e.commutes c
  let x₁ : AdjoinRoot gbar := e (algebraMap K₁ K₂ a₁)
  let x₂ : AdjoinRoot gbar := e (algebraMap K₁ K₂ a₂)
  let y₁ : AdjoinRoot gbar := e b₁
  let y₂ : AdjoinRoot gbar := e b₂
  refine ⟨gbar, hg_mon, hg_irred, x₁, y₁, x₂, y₂, ?_, ?_, ?_, ?_, ?_⟩
  · intro h; exact ha12 ((algebraMap K₁ K₂).injective (e.injective h))
  · have hcomp : ((e : K₂ →+* AdjoinRoot gbar).comp (algebraMap K₁ K₂)).comp (algebraMap κ K₁) =
        AdjoinRoot.of gbar := by ext c; exact he_map c
    have hmap : W.map (AdjoinRoot.of gbar) = (W₁.map (algebraMap K₁ K₂)).map (e : K₂ →+* AdjoinRoot gbar) := by
      rw [← hcomp]; simp [W₁, WeierstrassCurve.map_map, RingHom.comp_assoc]
    rw [hmap, ← psi3_map, ← psi3_map]
    change Polynomial.eval ((e : K₂ →+* AdjoinRoot gbar) (algebraMap K₁ K₂ a₁))
      (((psi3 W₁).map (algebraMap K₁ K₂)).map (e : K₂ →+* AdjoinRoot gbar)) = 0
    rw [Polynomial.eval_map_apply, Polynomial.eval_map_apply, ha₁_root, map_zero, map_zero]
  · have hcomp : ((e : K₂ →+* AdjoinRoot gbar).comp (algebraMap K₁ K₂)).comp (algebraMap κ K₁) =
        AdjoinRoot.of gbar := by ext c; exact he_map c
    have hmap : W.map (AdjoinRoot.of gbar) = (W₁.map (algebraMap K₁ K₂)).map (e : K₂ →+* AdjoinRoot gbar) := by
      rw [← hcomp]; simp [W₁, WeierstrassCurve.map_map, RingHom.comp_assoc]
    rw [hmap, ← psi3_map, ← psi3_map]
    change Polynomial.eval ((e : K₂ →+* AdjoinRoot gbar) (algebraMap K₁ K₂ a₂))
      (((psi3 W₁).map (algebraMap K₁ K₂)).map (e : K₂ →+* AdjoinRoot gbar)) = 0
    rw [Polynomial.eval_map_apply, Polynomial.eval_map_apply, ha₂_root, map_zero, map_zero]
  · have h0 := (Polynomial.mem_roots ((hq_mon _ _).map _).ne_zero).mp hb₁
    have h0' : b₁ ^ 2 + (W₁.map (algebraMap K₁ K₂)).a₁ * algebraMap K₁ K₂ a₁ * b₁ +
        (W₁.map (algebraMap K₁ K₂)).a₃ * b₁ -
        ((algebraMap K₁ K₂ a₁) ^ 3 + (W₁.map (algebraMap K₁ K₂)).a₂ * (algebraMap K₁ K₂ a₁) ^ 2 +
          (W₁.map (algebraMap K₁ K₂)).a₄ * algebraMap K₁ K₂ a₁ + (W₁.map (algebraMap K₁ K₂)).a₆) = 0 := by
      simp only [Polynomial.map_sub, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
        Polynomial.map_C, Polynomial.map_X, Polynomial.eval_sub, Polynomial.eval_add,
        Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X,
        Polynomial.IsRoot.def] at h0
      simp only [map_add, map_mul, map_pow, WeierstrassCurve.map_a₁, WeierstrassCurve.map_a₂,
        WeierstrassCurve.map_a₃, WeierstrassCurve.map_a₄, WeierstrassCurve.map_a₆] at h0 ⊢
      linear_combination h0
    have hcomp : ((e : K₂ →+* AdjoinRoot gbar).comp (algebraMap K₁ K₂)).comp (algebraMap κ K₁) =
        AdjoinRoot.of gbar := by ext c; exact he_map c
    have hmap : W.map (AdjoinRoot.of gbar) = (W₁.map (algebraMap K₁ K₂)).map (e : K₂ →+* AdjoinRoot gbar) := by
      rw [← hcomp]; simp [W₁, WeierstrassCurve.map_map, RingHom.comp_assoc]
    have := congrArg e h0'
    simpa [hmap, x₁, y₁] using this
  · have h0 := (Polynomial.mem_roots ((hq_mon _ _).map _).ne_zero).mp hb₂
    have h0' : b₂ ^ 2 + (W₁.map (algebraMap K₁ K₂)).a₁ * algebraMap K₁ K₂ a₂ * b₂ +
        (W₁.map (algebraMap K₁ K₂)).a₃ * b₂ -
        ((algebraMap K₁ K₂ a₂) ^ 3 + (W₁.map (algebraMap K₁ K₂)).a₂ * (algebraMap K₁ K₂ a₂) ^ 2 +
          (W₁.map (algebraMap K₁ K₂)).a₄ * algebraMap K₁ K₂ a₂ + (W₁.map (algebraMap K₁ K₂)).a₆) = 0 := by
      simp only [Polynomial.map_sub, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
        Polynomial.map_C, Polynomial.map_X, Polynomial.eval_sub, Polynomial.eval_add,
        Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X,
        Polynomial.IsRoot.def] at h0
      simp only [map_add, map_mul, map_pow, WeierstrassCurve.map_a₁, WeierstrassCurve.map_a₂,
        WeierstrassCurve.map_a₃, WeierstrassCurve.map_a₄, WeierstrassCurve.map_a₆] at h0 ⊢
      linear_combination h0
    have hcomp : ((e : K₂ →+* AdjoinRoot gbar).comp (algebraMap K₁ K₂)).comp (algebraMap κ K₁) =
        AdjoinRoot.of gbar := by ext c; exact he_map c
    have hmap : W.map (AdjoinRoot.of gbar) = (W₁.map (algebraMap K₁ K₂)).map (e : K₂ →+* AdjoinRoot gbar) := by
      rw [← hcomp]; simp [W₁, WeierstrassCurve.map_map, RingHom.comp_assoc]
    have := congrArg e h0'
    simpa [hmap, x₂, y₂] using this

/-- Lift a ramified quadratic Galois involution `σ : Gal(L/Kv)` (`e = 2, f = 1`) to the unramified
extension `AdjoinRoot (g.map (algebraMap Rv Rw))`, proving valuation squaring, trivial residue
action, and descent of `σ_L`-fixed points to `FractionRing (AdjoinRoot g)`. -/
private theorem adjoinRoot_fixed_descends
    {Rv Kv Rw L : Type*} [CommRing Rv] [IsDomain Rv] [IsDiscreteValuationRing Rv]
    [Field Kv] [Algebra Rv Kv] [IsFractionRing Rv Kv]
    [CommRing Rw] [IsDomain Rw] [IsDiscreteValuationRing Rw]
    [Field L] [Algebra Rw L] [IsFractionRing Rw L]
    [Algebra Rv Rw] [Algebra Kv L] [Algebra Rv L] [IsScalarTower Rv Rw L] [IsScalarTower Rv Kv L]
    [IsLocalHom (algebraMap Rv Rw)]
    [FiniteDimensional Kv L] [IsGalois Kv L]
    (hdeg2 : Module.finrank Kv L = 2)
    (σ : L ≃ₐ[Kv] L) (hσ_ne : σ ≠ 1)
    (hσ_Rw : ∀ r : Rw, ∃ r' : Rw, algebraMap Rw L r' = σ (algebraMap Rw L r))
    (hval_sq : ∀ x : Kv,
      (IsDiscreteValuationRing.maximalIdeal Rw).valuation L (algebraMap Kv L x) =
        ((IsDiscreteValuationRing.maximalIdeal Rv).valuation Kv x) ^ 2)
    (hf1 : Function.Surjective (IsLocalRing.ResidueField.map (algebraMap Rv Rw)))
    (g : Rv[X]) (hg_mon : g.Monic)
    [IsDomain (AdjoinRoot g)] [IsDiscreteValuationRing (AdjoinRoot g)]
    [IsDomain (AdjoinRoot (g.map (algebraMap Rv Rw)))]
    [IsDiscreteValuationRing (AdjoinRoot (g.map (algebraMap Rv Rw)))]
    [Algebra Kv (FractionRing (AdjoinRoot g))]
    [Algebra L (FractionRing (AdjoinRoot (g.map (algebraMap Rv Rw))))]
    (hcompat_v : ∀ r : Rv,
      algebraMap Kv (FractionRing (AdjoinRoot g)) (algebraMap Rv Kv r) =
        algebraMap (AdjoinRoot g) (FractionRing (AdjoinRoot g)) (algebraMap Rv (AdjoinRoot g) r))
    (hcompat_w : ∀ r : Rw,
      algebraMap L (FractionRing (AdjoinRoot (g.map (algebraMap Rv Rw)))) (algebraMap Rw L r) =
        algebraMap (AdjoinRoot (g.map (algebraMap Rv Rw)))
          (FractionRing (AdjoinRoot (g.map (algebraMap Rv Rw))))
          (algebraMap Rw (AdjoinRoot (g.map (algebraMap Rv Rw))) r))
    (hmax_v : ∀ ϖv : Rv, Irreducible ϖv →
      IsLocalRing.maximalIdeal (AdjoinRoot g) = Ideal.span {algebraMap Rv (AdjoinRoot g) ϖv} ∧
      ∀ n : ℕ, (IsLocalRing.maximalIdeal (AdjoinRoot g)) ^ n =
        Ideal.span {algebraMap Rv (AdjoinRoot g) (ϖv ^ n)})
    (hmax_w : ∀ ϖw : Rw, Irreducible ϖw →
      IsLocalRing.maximalIdeal (AdjoinRoot (g.map (algebraMap Rv Rw))) =
        Ideal.span {algebraMap Rw (AdjoinRoot (g.map (algebraMap Rv Rw))) ϖw} ∧
      ∀ n : ℕ, (IsLocalRing.maximalIdeal (AdjoinRoot (g.map (algebraMap Rv Rw)))) ^ n =
        Ideal.span {algebraMap Rw (AdjoinRoot (g.map (algebraMap Rv Rw))) (ϖw ^ n)}) :
    let g_w := g.map (algebraMap Rv Rw)
    let R_unr := AdjoinRoot g
    let K_unr := FractionRing R_unr
    let R_Lunr := AdjoinRoot g_w
    let L_unr := FractionRing R_Lunr
    ∃ (ι_R : R_unr →+* R_Lunr) (ι_K : K_unr →+* L_unr)
      (σ_R : R_Lunr →+* R_Lunr) (σ_L : L_unr →+* L_unr),
      (∀ r : Rv, ι_R (algebraMap Rv R_unr r) = algebraMap Rw R_Lunr (algebraMap Rv Rw r)) ∧
      (∀ r : R_unr, ι_K (algebraMap R_unr K_unr r) = algebraMap R_Lunr L_unr (ι_R r)) ∧
      (∀ x : Kv, ι_K (algebraMap Kv K_unr x) = algebraMap L L_unr (algebraMap Kv L x)) ∧
      (∀ r : Rw, algebraMap Rw L_unr (hσ_Rw r).choose = σ_L (algebraMap Rw L_unr r)) ∧
      (∀ r : R_Lunr, σ_L (algebraMap R_Lunr L_unr r) = algebraMap R_Lunr L_unr (σ_R r)) ∧
      (∀ x : L, σ_L (algebraMap L L_unr x) = algebraMap L L_unr (σ x)) ∧
      (∀ z : R_Lunr, IsLocalRing.residue R_Lunr (σ_R z) = IsLocalRing.residue R_Lunr z) ∧
      (∀ z : L_unr, σ_L z = z → ∃ x : K_unr, ι_K x = z) ∧
      (∀ x : K_unr,
        (IsDiscreteValuationRing.maximalIdeal R_Lunr).valuation L_unr (ι_K x) =
          ((IsDiscreteValuationRing.maximalIdeal R_unr).valuation K_unr x) ^ 2) := by
  classical
  let g_w := g.map (algebraMap Rv Rw)
  let R_unr := AdjoinRoot g
  let K_unr := FractionRing R_unr
  let R_Lunr := AdjoinRoot g_w
  let L_unr := FractionRing R_Lunr
  have hg_w_mon : g_w.Monic := hg_mon.map (algebraMap Rv Rw)
  -- `σ` has order 2 and is the unique nontrivial automorphism of `L / Kv`!
  have hgal_card : Fintype.card (L ≃ₐ[Kv] L) = 2 := by
    rw [← Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank Kv L, hdeg2]
  have hgal_all : ∀ τ : L ≃ₐ[Kv] L, τ = 1 ∨ τ = σ := by
    intro τ
    by_contra h
    have h1 : τ ≠ 1 := fun h1 ↦ h (Or.inl h1)
    have h2 : τ ≠ σ := fun h2 ↦ h (Or.inr h2)
    have h3 : 3 ≤ Fintype.card (L ≃ₐ[Kv] L) := by
      have hcard3 : ({(1 : L ≃ₐ[Kv] L), σ, τ} : Finset (L ≃ₐ[Kv] L)).card = 3 := by
        rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
        · simp [Ne.symm h2]
        · simp [Ne.symm hσ_ne, Ne.symm h1]
      rw [← hcard3]
      exact Finset.card_le_univ _
    omega
  have hσ_sq : σ * σ = 1 := by
    rcases hgal_all (σ * σ) with h | h
    · exact h
    · exfalso; exact hσ_ne (mul_left_cancel (h.trans (mul_one σ).symm))
  have hσ_inv (x : L) : σ (σ x) = x := by
    change (σ * σ) x = x; rw [hσ_sq]; rfl
  -- Integral fixed-point descent `Rw^σ = Rv`!
  have hinj_Rw : Function.Injective (algebraMap Rv Rw) := by
    intro a b hab
    apply IsFractionRing.injective Rv Kv
    apply (algebraMap Kv L).injective
    rw [← IsScalarTower.algebraMap_apply Rv Kv L, ← IsScalarTower.algebraMap_apply Rv Kv L,
      IsScalarTower.algebraMap_apply Rv Rw L, IsScalarTower.algebraMap_apply Rv Rw L, hab]
  have hfix_Rw : ∀ r : Rw, σ (algebraMap Rw L r) = algebraMap Rw L r →
      ∃ a : Rv, algebraMap Rv Rw a = r := by
    intro r hr
    have hmem : algebraMap Rw L r ∈ IntermediateField.fixedField (⊤ : Subgroup (L ≃ₐ[Kv] L)) := by
      intro ⟨τ, _⟩
      rcases hgal_all τ with rfl | rfl
      · rfl
      · exact hr
    rw [IsGalois.fixedField_top] at hmem
    obtain ⟨x, hx⟩ := IntermediateField.mem_bot.mp hmem
    have hvle : (IsDiscreteValuationRing.maximalIdeal Rv).valuation Kv x ≤ 1 := by
      have hsq : ((IsDiscreteValuationRing.maximalIdeal Rv).valuation Kv x) ^ 2 ≤ 1 := by
        rw [← hval_sq, hx, IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap]
        exact IsDedekindDomain.HeightOneSpectrum.intValuation_le_one _ _
      by_contra hgt
      have h1 : 1 < (IsDiscreteValuationRing.maximalIdeal Rv).valuation Kv x := lt_of_not_ge hgt
      have h2 : 1 < ((IsDiscreteValuationRing.maximalIdeal Rv).valuation Kv x) ^ 2 := by
        rw [sq]; exact lt_trans h1 (by simpa [one_mul] using mul_lt_mul_of_pos_right h1 (lt_of_le_of_lt zero_le h1))
      exact not_lt_of_ge hsq h2
    obtain ⟨a, ha⟩ := exists_algebraMap_of_val_le_one hvle
    refine ⟨a, IsFractionRing.injective Rw L ?_⟩
    rw [← IsScalarTower.algebraMap_apply Rv Rw L, IsScalarTower.algebraMap_apply Rv Kv L, ha, hx]
  -- Construct `σ_Rw : Rw →+* Rw`!
  let σ_Rw_fun : Rw → Rw := fun r ↦ (hσ_Rw r).choose
  have hσ_Rw_spec : ∀ r : Rw, algebraMap Rw L (σ_Rw_fun r) = σ (algebraMap Rw L r) :=
    fun r ↦ (hσ_Rw r).choose_spec
  let σ_Rw : Rw →+* Rw := {
    toFun := σ_Rw_fun
    map_one' := IsFractionRing.injective Rw L (by rw [hσ_Rw_spec, map_one, map_one])
    map_mul' := fun x y ↦ IsFractionRing.injective Rw L (by
      rw [hσ_Rw_spec, map_mul, map_mul, map_mul, hσ_Rw_spec, hσ_Rw_spec])
    map_zero' := IsFractionRing.injective Rw L (by rw [hσ_Rw_spec, map_zero, map_zero])
    map_add' := fun x y ↦ IsFractionRing.injective Rw L (by
      rw [hσ_Rw_spec, map_add, map_add, map_add, hσ_Rw_spec, hσ_Rw_spec]) }
  have hσ_Rw_Rv (a : Rv) : σ_Rw (algebraMap Rv Rw a) = algebraMap Rv Rw a := by
    apply IsFractionRing.injective Rw L
    change algebraMap Rw L (σ_Rw_fun (algebraMap Rv Rw a)) = _
    rw [hσ_Rw_spec, ← IsScalarTower.algebraMap_apply Rv Rw L,
      IsScalarTower.algebraMap_apply Rv Kv L, σ.commutes]
  have hσ_Rw_sq (r : Rw) : σ_Rw (σ_Rw r) = r := by
    apply IsFractionRing.injective Rw L
    change algebraMap Rw L (σ_Rw_fun (σ_Rw_fun r)) = _
    rw [hσ_Rw_spec, hσ_Rw_spec, hσ_inv]
  -- Construct `ι_R : R_unr →+* R_Lunr` and check injectivity + coordinate representation!
  let ι_R : R_unr →+* R_Lunr :=
    AdjoinRoot.lift ((algebraMap Rw R_Lunr).comp (algebraMap Rv Rw)) (AdjoinRoot.root g_w) (by
      rw [← Polynomial.eval₂_map]; exact AdjoinRoot.eval₂_root g_w)
  have hι_R_Rv (a : Rv) : ι_R (algebraMap Rv R_unr a) = algebraMap Rw R_Lunr (algebraMap Rv Rw a) :=
    AdjoinRoot.lift_of _
  have hι_R_root : ι_R (AdjoinRoot.root g) = AdjoinRoot.root g_w := AdjoinRoot.lift_root _
  let pb_v := AdjoinRoot.powerBasis' hg_mon
  let pb_w := AdjoinRoot.powerBasis' hg_w_mon
  have hdim_eq : pb_v.dim = pb_w.dim := by
    rw [AdjoinRoot.powerBasis'_dim, AdjoinRoot.powerBasis'_dim, hg_mon.natDegree_map]
  have hι_R_repr (x : R_unr) (j : Fin pb_v.dim) :
      pb_w.basis.repr (ι_R x) ⟨j.1, hdim_eq ▸ j.2⟩ = algebraMap Rv Rw (pb_v.basis.repr x j) := by
    have hx : x = ∑ i : Fin pb_v.dim, pb_v.basis.repr x i • pb_v.basis i := (pb_v.basis.sum_repr x).symm
    have hιx : ι_R x = ∑ i : Fin pb_v.dim,
        algebraMap Rv Rw (pb_v.basis.repr x i) • pb_w.basis ⟨i.1, hdim_eq ▸ i.2⟩ := by
      conv_lhs => rw [hx, map_sum]
      apply Finset.sum_congr rfl; intro i _
      rw [Algebra.smul_def, map_mul, hι_R_Rv, pb_v.basis_eq_pow, AdjoinRoot.powerBasis'_gen,
        map_pow, hι_R_root, pb_w.basis_eq_pow, AdjoinRoot.powerBasis'_gen, Algebra.smul_def]
    rw [hιx, map_sum]
    simp only [map_smul, Finsupp.coe_finsetSum, Finsupp.coe_smul, Finset.sum_apply, Pi.smul_apply,
      Module.Basis.repr_self, Finsupp.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_eq_single j]
    · simp
    · intro b _ hbj
      have hne : (⟨b.1, hdim_eq ▸ b.2⟩ : Fin pb_w.dim) ≠ ⟨j.1, hdim_eq ▸ j.2⟩ :=
        fun h ↦ hbj (Fin.ext (by simpa using congrArg Fin.val h))
      simp [hne]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  have hι_R_inj : Function.Injective ι_R := by
    intro x y hxy
    apply pb_v.basis.repr.injective
    ext j
    apply hinj_Rw
    rw [← hι_R_repr x j, ← hι_R_repr y j, hxy]
  -- Lift `ι_R` to `ι_K : K_unr →+* L_unr`!
  let ι_K : K_unr →+* L_unr := IsLocalization.map L_unr ι_R (M := nonZeroDivisors R_unr)
    (T := nonZeroDivisors R_Lunr) (fun r hr ↦ mem_nonZeroDivisors_of_ne_zero fun h0 ↦
      nonZeroDivisors.ne_zero hr (hι_R_inj (by rw [map_zero]; exact h0)))
  have hι_K_R (r : R_unr) : ι_K (algebraMap R_unr K_unr r) = algebraMap R_Lunr L_unr (ι_R r) :=
    IsLocalization.map_eq _ r
  have hι_K_Kv (x : Kv) : ι_K (algebraMap Kv K_unr x) = algebraMap L L_unr (algebraMap Kv L x) := by
    obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := Rv) x
    rw [map_div₀, map_div₀, map_div₀, map_div₀, hcompat_v a, hcompat_v b, hι_K_R, hι_K_R,
      hι_R_Rv, hι_R_Rv, ← hcompat_w, ← hcompat_w, ← IsScalarTower.algebraMap_apply Rv Rw L,
      ← IsScalarTower.algebraMap_apply Rv Rw L, IsScalarTower.algebraMap_apply Rv Kv L,
      IsScalarTower.algebraMap_apply Rv Kv L]
  -- Construct `σ_R : R_Lunr →+* R_Lunr` and `σ_L : L_unr →+* L_unr`!
  let σ_R : R_Lunr →+* R_Lunr :=
    AdjoinRoot.lift ((algebraMap Rw R_Lunr).comp σ_Rw) (AdjoinRoot.root g_w) (by
      have hmap : g_w.map σ_Rw = g_w := by
        simp only [g_w, Polynomial.map_map]
        congr 1; ext a; exact hσ_Rw_Rv a
      rw [← Polynomial.eval₂_map, hmap]
      exact AdjoinRoot.eval₂_root g_w)
  have hσ_R_Rw (r : Rw) : σ_R (algebraMap Rw R_Lunr r) = algebraMap Rw R_Lunr (σ_Rw r) :=
    AdjoinRoot.lift_of _
  have hσ_R_root : σ_R (AdjoinRoot.root g_w) = AdjoinRoot.root g_w := AdjoinRoot.lift_root _
  have hσ_R_sq (z : R_Lunr) : σ_R (σ_R z) = z := by
    have hcomp : σ_R.comp σ_R = RingHom.id R_Lunr := by
      apply AdjoinRoot.ringHom_ext
      · ext r; change σ_R (σ_R (algebraMap Rw R_Lunr r)) = algebraMap Rw R_Lunr r
        rw [hσ_R_Rw, hσ_R_Rw, hσ_Rw_sq]
      · change σ_R (σ_R (AdjoinRoot.root g_w)) = AdjoinRoot.root g_w
        rw [hσ_R_root, hσ_R_root]
    exact RingHom.congr_fun hcomp z
  have hσ_R_inj : Function.Injective σ_R := Function.LeftInverse.injective hσ_R_sq
  have hσ_R_repr (z : R_Lunr) (j : Fin pb_w.dim) :
      pb_w.basis.repr (σ_R z) j = σ_Rw (pb_w.basis.repr z j) := by
    have hz : z = ∑ i : Fin pb_w.dim, pb_w.basis.repr z i • pb_w.basis i := (pb_w.basis.sum_repr z).symm
    have hσz : σ_R z = ∑ i : Fin pb_w.dim, σ_Rw (pb_w.basis.repr z i) • pb_w.basis i := by
      conv_lhs => rw [hz, map_sum]
      apply Finset.sum_congr rfl; intro i _
      rw [Algebra.smul_def, map_mul, hσ_R_Rw, pb_w.basis_eq_pow, AdjoinRoot.powerBasis'_gen,
        map_pow, hσ_R_root, Algebra.smul_def]
    rw [hσz, map_sum]
    simp only [map_smul, Finsupp.coe_finsetSum, Finsupp.coe_smul, Finset.sum_apply, Pi.smul_apply,
      Module.Basis.repr_self, Finsupp.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  -- Fixed points of `σ_R` in `R_Lunr` lie in `ι_R(R_unr)`!
  have hfix_R (z : R_Lunr) (hz : σ_R z = z) : ∃ x : R_unr, ι_R x = z := by
    have hcoord (j : Fin pb_w.dim) : ∃ a : Rv, algebraMap Rv Rw a = pb_w.basis.repr z j := by
      apply hfix_Rw
      rw [← hσ_Rw_spec]
      change algebraMap Rw L (σ_Rw (pb_w.basis.repr z j)) = _
      rw [← hσ_R_repr z j, hz]
    let x : R_unr := ∑ i : Fin pb_v.dim, (hcoord ⟨i.1, hdim_eq ▸ i.2⟩).choose • pb_v.basis i
    refine ⟨x, ?_⟩
    apply pb_w.basis.repr.injective
    ext j
    have h1 := hι_R_repr x ⟨j.1, hdim_eq.symm ▸ j.2⟩
    have h2 : pb_v.basis.repr x ⟨j.1, hdim_eq.symm ▸ j.2⟩ = (hcoord j).choose := by
      simp only [x, map_sum, map_smul, Finsupp.coe_finsetSum, Finsupp.coe_smul, Finset.sum_apply,
        Pi.smul_apply, Module.Basis.repr_self, Finsupp.single_apply, smul_eq_mul, mul_ite, mul_one,
        mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [h1, h2, (hcoord j).choose_spec]
  -- Lift `σ_R` to `σ_L : L_unr →+* L_unr`!
  let σ_L : L_unr →+* L_unr := IsLocalization.map L_unr σ_R (M := nonZeroDivisors R_Lunr)
    (T := nonZeroDivisors R_Lunr) (fun r hr ↦ mem_nonZeroDivisors_of_ne_zero fun h0 ↦
      nonZeroDivisors.ne_zero hr (hσ_R_inj (by rw [map_zero]; exact h0)))
  have hσ_L_R (r : R_Lunr) : σ_L (algebraMap R_Lunr L_unr r) = algebraMap R_Lunr L_unr (σ_R r) :=
    IsLocalization.map_eq _ r
  have hσ_L_L (x : L) : σ_L (algebraMap L L_unr x) = algebraMap L L_unr (σ x) := by
    obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := Rw) x
    rw [map_div₀, map_div₀, map_div₀, map_div₀, hcompat_w a, hcompat_w b, hσ_L_R, hσ_L_R,
      hσ_R_Rw, hσ_R_Rw, ← hcompat_w, ← hcompat_w]
    change algebraMap L L_unr (algebraMap Rw L (σ_Rw_fun a)) /
      algebraMap L L_unr (algebraMap Rw L (σ_Rw_fun b)) = _
    rw [hσ_Rw_spec a, hσ_Rw_spec b]
  -- Trivial action of `σ_R` on `ResidueField R_Lunr` (since `f = 1` and `σ_R(root g_w) = root g_w`!)
  have hσ_res (z : R_Lunr) : IsLocalRing.residue R_Lunr (σ_R z) = IsLocalRing.residue R_Lunr z := by
    have hz : z = ∑ i : Fin pb_w.dim, pb_w.basis.repr z i • pb_w.basis i := (pb_w.basis.sum_repr z).symm
    have hσ_rw_res (r : Rw) : IsLocalRing.residue Rw (σ_Rw r) = IsLocalRing.residue Rw r := by
      obtain ⟨c, hc⟩ := hf1 (IsLocalRing.residue Rw r)
      obtain ⟨a, rfl⟩ := IsLocalRing.residue_surjective c
      rw [IsLocalRing.ResidueField.map_residue] at hc
      have hdiff : r - algebraMap Rv Rw a ∈ IsLocalRing.maximalIdeal Rw := by
        rw [← IsLocalRing.residue_eq_zero_iff, map_sub, hc, sub_self]
      have hσ_diff : σ_Rw (r - algebraMap Rv Rw a) ∈ IsLocalRing.maximalIdeal Rw := by
        by_contra hnot
        have hunit : IsUnit (σ_Rw (r - algebraMap Rv Rw a)) := IsLocalRing.notMem_maximalIdeal.mp hnot
        have hunit2 : IsUnit (r - algebraMap Rv Rw a) := by
          rw [← hσ_Rw_sq (r - algebraMap Rv Rw a)]; exact hunit.map σ_Rw
        exact (IsLocalRing.notMem_maximalIdeal.mpr hunit2) hdiff
      have h0 := (IsLocalRing.residue_eq_zero_iff _).mpr hσ_diff
      rw [map_sub, hσ_Rw_Rv, map_sub, sub_eq_zero] at h0
      rw [h0, hc]
    have hlocal_w : ∀ r ∈ IsLocalRing.maximalIdeal Rw,
        algebraMap Rw R_Lunr r ∈ IsLocalRing.maximalIdeal R_Lunr := by
      intro r hr
      obtain ⟨ϖw, hϖw⟩ := IsDiscreteValuationRing.exists_irreducible Rw
      rw [(IsDiscreteValuationRing.irreducible_iff_uniformizer ϖw).mp hϖw,
        Ideal.mem_span_singleton] at hr
      obtain ⟨w, rfl⟩ := hr
      rw [(hmax_w ϖw hϖw).1, Ideal.mem_span_singleton]
      exact ⟨algebraMap Rw R_Lunr w, map_mul ..⟩
    conv_lhs => rw [hz, map_sum, map_sum]
    conv_rhs => rw [hz, map_sum]
    apply Finset.sum_congr rfl; intro i _
    have hi_eq : IsLocalRing.residue R_Lunr (algebraMap Rw R_Lunr (σ_Rw (pb_w.basis.repr z i))) =
        IsLocalRing.residue R_Lunr (algebraMap Rw R_Lunr (pb_w.basis.repr z i)) := by
      apply sub_eq_zero.mp
      rw [← map_sub, ← map_sub, IsLocalRing.residue_eq_zero_iff]
      exact hlocal_w _ ((IsLocalRing.residue_eq_zero_iff _).mp (by
        rw [map_sub, hσ_rw_res, sub_self]))
    have h1 : σ_R (pb_w.basis.repr z i • pb_w.basis i) =
        algebraMap Rw R_Lunr (σ_Rw (pb_w.basis.repr z i)) * (AdjoinRoot.root g_w) ^ (i : ℕ) := by
      rw [Algebra.smul_def, map_mul, hσ_R_Rw, pb_w.basis_eq_pow, AdjoinRoot.powerBasis'_gen,
        map_pow, hσ_R_root]
    have h2 : pb_w.basis.repr z i • pb_w.basis i =
        algebraMap Rw R_Lunr (pb_w.basis.repr z i) * (AdjoinRoot.root g_w) ^ (i : ℕ) := by
      rw [Algebra.smul_def, pb_w.basis_eq_pow, AdjoinRoot.powerBasis'_gen]
    rw [h1, h2, map_mul, map_mul, hi_eq]
  -- 5-line `b * σ_R b` descent of `σ_L`-fixed points to `K_unr`!
  have hfix_L (z : L_unr) (hz : σ_L z = z) : ∃ x : K_unr, ι_K x = z := by
    obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := R_Lunr) z
    have hb0 : b ≠ 0 := nonZeroDivisors.ne_zero hb
    have hσb0 : σ_R b ≠ 0 := fun h ↦ hb0 (hσ_R_inj (by rw [map_zero]; exact h))
    have hden_fix : σ_R (b * σ_R b) = b * σ_R b := by rw [map_mul, hσ_R_sq, mul_comm]
    obtain ⟨den0, hden0⟩ := hfix_R (b * σ_R b) hden_fix
    have hden0_ne : den0 ≠ 0 := fun h ↦ mul_ne_zero hb0 hσb0 (by rw [← hden0, h, map_zero])
    have hnum_eq : algebraMap R_Lunr L_unr (a * σ_R b) =
        (algebraMap R_Lunr L_unr a / algebraMap R_Lunr L_unr b) *
          algebraMap R_Lunr L_unr (b * σ_R b) := by
      have hbL0 : algebraMap R_Lunr L_unr b ≠ 0 :=
        fun h ↦ hb0 (IsFractionRing.injective R_Lunr L_unr (by rw [map_zero]; exact h))
      calc algebraMap R_Lunr L_unr (a * σ_R b)
          = algebraMap R_Lunr L_unr a * algebraMap R_Lunr L_unr (σ_R b) := map_mul ..
        _ = (algebraMap R_Lunr L_unr a / algebraMap R_Lunr L_unr b * algebraMap R_Lunr L_unr b) *
            algebraMap R_Lunr L_unr (σ_R b) := by rw [div_mul_cancel₀ _ hbL0]
        _ = (algebraMap R_Lunr L_unr a / algebraMap R_Lunr L_unr b) *
            algebraMap R_Lunr L_unr (b * σ_R b) := by rw [map_mul, mul_assoc]
    have hnum_fix : σ_R (a * σ_R b) = a * σ_R b := by
      apply IsFractionRing.injective R_Lunr L_unr
      rw [← hσ_L_R, hnum_eq, map_mul, hz, hσ_L_R, hden_fix]
    obtain ⟨num0, hnum0⟩ := hfix_R (a * σ_R b) hnum_fix
    refine ⟨algebraMap R_unr K_unr num0 / algebraMap R_unr K_unr den0, ?_⟩
    rw [map_div₀, hι_K_R, hι_K_R, hnum0, hden0, hnum_eq]
    have hdenL0 : algebraMap R_Lunr L_unr (b * σ_R b) ≠ 0 :=
      fun h ↦ mul_ne_zero hb0 hσb0 (IsFractionRing.injective R_Lunr L_unr (by rw [map_zero]; exact h))
    exact mul_div_cancel_right₀ _ hdenL0
  -- Valuation squaring `v_{R_Lunr}(ι_K x) = v_{R_unr}(x)^2`!
  have hval_sq_unr (x : K_unr) :
      (IsDiscreteValuationRing.maximalIdeal R_Lunr).valuation L_unr (ι_K x) =
        ((IsDiscreteValuationRing.maximalIdeal R_unr).valuation K_unr x) ^ 2 := by
    obtain ⟨ϖv, hϖv⟩ := IsDiscreteValuationRing.exists_irreducible Rv
    obtain ⟨ϖw, hϖw⟩ := IsDiscreteValuationRing.exists_irreducible Rw
    have hϖvS : Irreducible (algebraMap Rv R_unr ϖv) :=
      (IsDiscreteValuationRing.irreducible_iff_uniformizer _).mpr (hmax_v ϖv hϖv).1
    have hϖwS : Irreducible (algebraMap Rw R_Lunr ϖw) :=
      (IsDiscreteValuationRing.irreducible_iff_uniformizer _).mpr (hmax_w ϖw hϖw).1
    have hϖv_val : (IsDiscreteValuationRing.maximalIdeal Rw).valuation L
        (algebraMap Rw L (algebraMap Rv Rw ϖv)) =
        WithZero.coe (Multiplicative.ofAdd (-2 : ℤ)) := by
      rw [← IsScalarTower.algebraMap_apply Rv Rw L, IsScalarTower.algebraMap_apply Rv Kv L,
        hval_sq, IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap,
        IsDedekindDomain.HeightOneSpectrum.intValuation_singleton _ hϖv.ne_zero
          (by simpa [IsDiscreteValuationRing.maximalIdeal] using
            (IsDiscreteValuationRing.irreducible_iff_uniformizer ϖv).mp hϖv)]
      rfl
    obtain ⟨k, u, hu⟩ := IsDiscreteValuationRing.associated_pow_irreducible
      (show algebraMap Rv Rw ϖv ≠ 0 from fun h ↦ hϖv.ne_zero (hinj_Rw (by rw [map_zero]; exact h))) hϖw
    have hk2 : k = 2 := by
      have hv1 : (IsDiscreteValuationRing.maximalIdeal Rw).valuation L
          (algebraMap Rw L (algebraMap Rv Rw ϖv) * algebraMap Rw L u) =
          (WithZero.coe (Multiplicative.ofAdd (-1 : ℤ))) ^ k := by
        rw [← map_mul, hu, map_pow, map_pow, IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap,
          IsDedekindDomain.HeightOneSpectrum.intValuation_singleton _ hϖw.ne_zero
            (by simpa [IsDiscreteValuationRing.maximalIdeal] using
              (IsDiscreteValuationRing.irreducible_iff_uniformizer ϖw).mp hϖw)]
        rfl
      have hu1 : (IsDiscreteValuationRing.maximalIdeal Rw).valuation L (algebraMap Rw L u) = 1 := by
        rw [IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap,
          IsDedekindDomain.HeightOneSpectrum.intValuation_eq_one_iff]
        exact IsLocalRing.notMem_maximalIdeal.mpr u.isUnit
      rw [map_mul, hϖv_val, hu1, mul_one, ← WithZero.coe_pow] at hv1
      have h2 := congrArg Multiplicative.toAdd (WithZero.coe_inj.mp hv1)
      simp only [toAdd_pow, toAdd_ofAdd, nsmul_eq_mul, mul_neg, mul_one] at h2
      omega
    have hmem (r : R_unr) :
        (IsDiscreteValuationRing.maximalIdeal R_Lunr).valuation L_unr
          (algebraMap R_Lunr L_unr (ι_R r)) =
          ((IsDiscreteValuationRing.maximalIdeal R_unr).valuation K_unr
            (algebraMap R_unr K_unr r)) ^ 2 := by
      by_cases hr : r = 0
      · simp [hr]
      obtain ⟨m, ur, hur⟩ := IsDiscreteValuationRing.associated_pow_irreducible hr hϖvS
      have h1 : (IsDiscreteValuationRing.maximalIdeal R_unr).valuation K_unr (algebraMap R_unr K_unr r) =
          (WithZero.coe (Multiplicative.ofAdd (-1 : ℤ))) ^ m := by
        have hmul := congrArg (fun z ↦ (IsDiscreteValuationRing.maximalIdeal R_unr).valuation K_unr
          (algebraMap R_unr K_unr z)) hur
        rw [map_mul, map_mul, map_pow, map_pow] at hmul
        have hur1 : (IsDiscreteValuationRing.maximalIdeal R_unr).valuation K_unr
            (algebraMap R_unr K_unr ur) = 1 := by
          rw [IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap,
            IsDedekindDomain.HeightOneSpectrum.intValuation_eq_one_iff]
          exact IsLocalRing.notMem_maximalIdeal.mpr ur.isUnit
        have hvϖ1 : (IsDiscreteValuationRing.maximalIdeal R_unr).valuation K_unr
            (algebraMap R_unr K_unr (algebraMap Rv R_unr ϖv)) =
            WithZero.coe (Multiplicative.ofAdd (-1 : ℤ)) := by
          rw [IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap]
          exact IsDedekindDomain.HeightOneSpectrum.intValuation_singleton _ hϖvS.ne_zero
            (by exact (hmax_v ϖv hϖv).1)
        rw [hur1, mul_one, hvϖ1] at hmul; exact hmul
      have h2 : (IsDiscreteValuationRing.maximalIdeal R_Lunr).valuation L_unr
          (algebraMap R_Lunr L_unr (ι_R r)) =
          ((WithZero.coe (Multiplicative.ofAdd (-1 : ℤ))) ^ 2) ^ m := by
        have hmul := congrArg (fun z ↦ (IsDiscreteValuationRing.maximalIdeal R_Lunr).valuation L_unr
          (algebraMap R_Lunr L_unr (ι_R z))) hur
        rw [map_mul, map_mul, map_mul, map_pow, map_pow, map_pow] at hmul
        have hur2 : (IsDiscreteValuationRing.maximalIdeal R_Lunr).valuation L_unr
            (algebraMap R_Lunr L_unr (ι_R ur)) = 1 := by
          rw [IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap,
            IsDedekindDomain.HeightOneSpectrum.intValuation_eq_one_iff]
          exact IsLocalRing.notMem_maximalIdeal.mpr (ur.isUnit.map ι_R)
        have hvϖ2 : (IsDiscreteValuationRing.maximalIdeal R_Lunr).valuation L_unr
            (algebraMap R_Lunr L_unr (ι_R (algebraMap Rv R_unr ϖv))) =
            (WithZero.coe (Multiplicative.ofAdd (-1 : ℤ))) ^ 2 := by
          rw [hι_R_Rv]
          have hmul2 := congrArg (fun z ↦ (IsDiscreteValuationRing.maximalIdeal R_Lunr).valuation L_unr
            (algebraMap R_Lunr L_unr (algebraMap Rw R_Lunr z))) hu
          rw [hk2, map_mul, map_mul, map_mul, map_pow, map_pow, map_pow] at hmul2
          have hu2 : (IsDiscreteValuationRing.maximalIdeal R_Lunr).valuation L_unr
              (algebraMap R_Lunr L_unr (algebraMap Rw R_Lunr u)) = 1 := by
            rw [IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap,
              IsDedekindDomain.HeightOneSpectrum.intValuation_eq_one_iff]
            exact IsLocalRing.notMem_maximalIdeal.mpr (u.isUnit.map (algebraMap Rw R_Lunr))
          have hvw : (IsDiscreteValuationRing.maximalIdeal R_Lunr).valuation L_unr
              (algebraMap R_Lunr L_unr (algebraMap Rw R_Lunr ϖw)) =
              WithZero.coe (Multiplicative.ofAdd (-1 : ℤ)) := by
            rw [IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap]
            exact IsDedekindDomain.HeightOneSpectrum.intValuation_singleton _ hϖwS.ne_zero
              (by exact (hmax_w ϖw hϖw).1)
          rw [hu2, mul_one, hvw] at hmul2; exact hmul2
        rw [hur2, mul_one, hvϖ2] at hmul; exact hmul
      rw [h1, h2, ← pow_mul, ← pow_mul, mul_comm]
    obtain ⟨n, d, hd, rfl⟩ := IsFractionRing.div_surjective (A := R_unr) x
    rw [map_div₀, map_div₀, map_div₀, div_pow, hι_K_R n, hι_K_R d, hmem n, hmem d]
  refine ⟨ι_R, ι_K, σ_R, σ_L, hι_R_Rv, hι_K_R, hι_K_Kv, ?_, hσ_L_R, hσ_L_L, hσ_res, hfix_L, hval_sq_unr⟩
  intro r
  rw [IsScalarTower.algebraMap_apply Rw R_Lunr L_unr, IsScalarTower.algebraMap_apply Rw R_Lunr L_unr,
    hσ_L_R, hσ_R_Rw]
  rfl

/-- Hensel-lift a mod-`𝔪` point `(xbar, ybar)` with `psi3 W̄ (xbar) = 0` on a smooth curve `W_R`
over a complete DVR `R` of residue characteristic 2 to a point `(x, y) ∈ R²` fixed by the
cocycle-twisted automorphism `D_R ∘ σ_R` when `D_R ≡ 1 (mod 𝔪)` and `σ_R ≡ id (mod 𝔪)`. -/
private theorem hensel_lift_char2_psi3_point
    {R F : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [Field F] [Algebra R F] [IsFractionRing R F]
    (hcomp : ∀ (u : ℕ → R),
      (∀ n, u (n + 1) - u n ∈ (IsLocalRing.maximalIdeal R) ^ n) →
        ∃ x : R, ∀ n, x - u n ∈ (IsLocalRing.maximalIdeal R) ^ n)
    (h2bar : (2 : IsLocalRing.ResidueField R) = 0)
    (W_R : WeierstrassCurve R) (hΔ : IsUnit W_R.Δ)
    (D_R : VariableChange R) (σ_R : R →+* R)
    (hDR_W : D_R • W_R = W_R.map σ_R)
    (hDR_res : D_R.map (IsLocalRing.residue R) = 1)
    (hσ_res : ∀ z : R, IsLocalRing.residue R (σ_R z) = IsLocalRing.residue R z)
    (xbar ybar : IsLocalRing.ResidueField R)
    (hxbar : (psi3 (W_R.map (IsLocalRing.residue R))).eval xbar = 0)
    (hybar : ybar ^ 2 + (W_R.map (IsLocalRing.residue R)).a₁ * xbar * ybar +
        (W_R.map (IsLocalRing.residue R)).a₃ * ybar -
        (xbar ^ 3 + (W_R.map (IsLocalRing.residue R)).a₂ * xbar ^ 2 +
          (W_R.map (IsLocalRing.residue R)).a₄ * xbar + (W_R.map (IsLocalRing.residue R)).a₆) = 0) :
    ∃ x y : R,
      IsLocalRing.residue R x = xbar ∧
      IsLocalRing.residue R y = ybar ∧
      (D_R.u : R) ^ 2 * σ_R x + D_R.r = x ∧
      (D_R.u : R) ^ 3 * σ_R y + (D_R.u : R) ^ 2 * D_R.s * σ_R x + D_R.t = y := by
  set Wbar := W_R.map (IsLocalRing.residue R)
  have hΔbar : Wbar.Δ ≠ 0 := by
    rw [show Wbar.Δ = IsLocalRing.residue R W_R.Δ from map_Δ ..]
    exact (hΔ.map (IsLocalRing.residue R)).ne_zero
  obtain ⟨ha13_ne, hpsi_deriv_ne⟩ := psi3_char2_simple h2bar Wbar hΔbar hxbar
  -- Step 1: Hensel-lift `xbar` to a root `x : R` of `psi3 W_R`!
  obtain ⟨x0, hx0⟩ := IsLocalRing.residue_surjective xbar
  have hfx0 : (psi3 W_R).eval x0 ∈ IsLocalRing.maximalIdeal R := by
    rw [← IsLocalRing.residue_eq_zero_iff, ← Polynomial.eval_map_apply, psi3_map, hx0]; exact hxbar
  have hfx0' : IsUnit ((psi3 W_R).derivative.eval x0) := by
    rw [← IsLocalRing.notMem_maximalIdeal, ← IsLocalRing.residue_eq_zero_iff,
      ← Polynomial.eval_map_apply, ← Polynomial.derivative_map, psi3_map, hx0]
    exact hpsi_deriv_ne
  obtain ⟨x, hx_root, hx_m⟩ := hensel_simple_root hcomp (fun _ hz ↦ dvr_hausdorff hz)
    (psi3 W_R) x0 hfx0 hfx0'
  have hx_res : IsLocalRing.residue R x = xbar := by
    have h0 := (IsLocalRing.residue_eq_zero_iff _).mpr hx_m
    rw [map_sub, sub_eq_zero] at h0; rw [h0, hx0]
  -- Uniqueness: `x' := D_R.u^2 * σ_R x + D_R.r` is also a root of `psi3 W_R` congruent to `x`!
  let x' : R := (D_R.u : R) ^ 2 * σ_R x + D_R.r
  have hDu_res : IsLocalRing.residue R (D_R.u : R) = 1 := by
    have := congrArg (fun V : VariableChange (IsLocalRing.ResidueField R) ↦ (V.u : IsLocalRing.ResidueField R)) hDR_res
    simpa [VariableChange.one_def] using this
  have hDr_res : IsLocalRing.residue R D_R.r = 0 := by
    have := congrArg VariableChange.r hDR_res; simpa [VariableChange.one_def] using this
  have hDs_res : IsLocalRing.residue R D_R.s = 0 := by
    have := congrArg VariableChange.s hDR_res; simpa [VariableChange.one_def] using this
  have hDt_res : IsLocalRing.residue R D_R.t = 0 := by
    have := congrArg VariableChange.t hDR_res; simpa [VariableChange.one_def] using this
  have hx'_root : (psi3 W_R).eval x' = 0 := by
    apply IsFractionRing.injective R F
    rw [map_zero, ← Polynomial.eval_map_apply, psi3_map]
    have hcov := psi3_variableChange (W_R⁄F) (D_R.map (algebraMap R F)) (algebraMap R F (σ_R x))
    have hDF : D_R.map (algebraMap R F) • (W_R⁄F) = (W_R.map σ_R)⁄F := by
      rw [← hDR_W, baseChange, baseChange, WeierstrassCurve.map_variableChange]
    have hlhs : (psi3 (D_R.map (algebraMap R F) • (W_R⁄F))).eval (algebraMap R F (σ_R x)) = 0 := by
      rw [hDF]
      change (psi3 ((W_R.map σ_R).map (algebraMap R F))).eval (algebraMap R F (σ_R x)) = 0
      rw [← psi3_map, Polynomial.eval_map_apply]
      have hσ : (psi3 (W_R.map σ_R)).eval (σ_R x) = 0 := by
        rw [← psi3_map, Polynomial.eval_map_apply, hx_root, map_zero]
      rw [hσ, map_zero]
    rw [hlhs] at hcov
    have hu8 : (((D_R.map (algebraMap R F)).u⁻¹ : Fˣ) : F) ^ 8 ≠ 0 :=
      pow_ne_zero 8 (Units.ne_zero _)
    have hrhs := (mul_eq_zero.mp hcov.symm).resolve_left hu8
    simpa [x', baseChange, map_add, map_mul, map_pow] using hrhs
  have hx'_eq : x' = x := by
    apply hensel_simple_root_unique (psi3 W_R) hx_root hx'_root
    · rw [← IsLocalRing.residue_eq_zero_iff, map_sub]
      simp only [x', map_add, map_mul, map_pow, hDu_res, hDr_res, hσ_res, one_pow, one_mul,
        add_zero, sub_self]
    · rw [← IsLocalRing.notMem_maximalIdeal, ← IsLocalRing.residue_eq_zero_iff,
        ← Polynomial.eval_map_apply, ← Polynomial.derivative_map, psi3_map, hx_res]
      exact hpsi_deriv_ne
  -- Step 2: Hensel-lift `ybar` to a root `y : R` of `q(Y) = Y^2 + (a₁ x + a₃) Y - (...)`!
  let q : R[X] := X ^ 2 + C (W_R.a₁ * x + W_R.a₃) * X -
    C (x ^ 3 + W_R.a₂ * x ^ 2 + W_R.a₄ * x + W_R.a₆)
  have hq_eval (y : R) : q.eval y =
      y ^ 2 + W_R.a₁ * x * y + W_R.a₃ * y - (x ^ 3 + W_R.a₂ * x ^ 2 + W_R.a₄ * x + W_R.a₆) := by
    simp only [q, Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_C, Polynomial.eval_X]; ring
  have hq_deriv (y : R) : q.derivative.eval y = 2 * y + W_R.a₁ * x + W_R.a₃ := by
    have hd : q.derivative = C 2 * X + C (W_R.a₁ * x + W_R.a₃) := by
      simp only [q, Polynomial.derivative_sub, Polynomial.derivative_add, Polynomial.derivative_mul,
        Polynomial.derivative_pow, Polynomial.derivative_C, Polynomial.derivative_X, Nat.cast_ofNat]
      ring
    rw [hd]; simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    ring
  obtain ⟨y0, hy0⟩ := IsLocalRing.residue_surjective ybar
  have hqy0 : q.eval y0 ∈ IsLocalRing.maximalIdeal R := by
    rw [← IsLocalRing.residue_eq_zero_iff, hq_eval]
    simp only [map_sub, map_add, map_mul, map_pow, hy0, hx_res]
    exact hybar
  have hqy0' : IsUnit (q.derivative.eval y0) := by
    rw [← IsLocalRing.notMem_maximalIdeal, ← IsLocalRing.residue_eq_zero_iff, hq_deriv]
    simp only [map_add, map_mul, map_ofNat, h2bar, zero_mul, zero_add, hx_res]
    exact ha13_ne
  obtain ⟨y, hy_root, hy_m⟩ := hensel_simple_root hcomp (fun _ hz ↦ dvr_hausdorff hz)
    q y0 hqy0 hqy0'
  have hy_res : IsLocalRing.residue R y = ybar := by
    have h0 := (IsLocalRing.residue_eq_zero_iff _).mpr hy_m
    rw [map_sub, sub_eq_zero] at h0; rw [h0, hy0]
  let y' : R := (D_R.u : R) ^ 3 * σ_R y + (D_R.u : R) ^ 2 * D_R.s * σ_R x + D_R.t
  have hy'_root : q.eval y' = 0 := by
    apply IsFractionRing.injective R F
    rw [map_zero, hq_eval]
    have hcov := weierPoly_variableChange (W_R⁄F) (D_R.map (algebraMap R F))
      (algebraMap R F (σ_R x)) (algebraMap R F (σ_R y))
    have hDF : D_R.map (algebraMap R F) • (W_R⁄F) = (W_R.map σ_R)⁄F := by
      rw [← hDR_W, baseChange, baseChange, WeierstrassCurve.map_variableChange]
    have hxy0 : algebraMap R F (σ_R y) ^ 2 +
        (D_R.map (algebraMap R F) • (W_R⁄F)).a₁ * algebraMap R F (σ_R x) * algebraMap R F (σ_R y) +
        (D_R.map (algebraMap R F) • (W_R⁄F)).a₃ * algebraMap R F (σ_R y) -
        (algebraMap R F (σ_R x) ^ 3 +
          (D_R.map (algebraMap R F) • (W_R⁄F)).a₂ * algebraMap R F (σ_R x) ^ 2 +
          (D_R.map (algebraMap R F) • (W_R⁄F)).a₄ * algebraMap R F (σ_R x) +
          (D_R.map (algebraMap R F) • (W_R⁄F)).a₆) = 0 := by
      rw [hDF]
      have hy0' : y ^ 2 + W_R.a₁ * x * y + W_R.a₃ * y -
          (x ^ 3 + W_R.a₂ * x ^ 2 + W_R.a₄ * x + W_R.a₆) = 0 := by
        rw [← hq_eval]; exact hy_root
      have := congrArg ((algebraMap R F).comp σ_R) hy0'
      simpa [baseChange, map_sub, map_add, map_mul, map_pow] using this
    rw [hxy0, mul_zero] at hcov
    have hx'F : algebraMap R F x =
        ((D_R.map (algebraMap R F)).u : F) ^ 2 * algebraMap R F (σ_R x) +
          (D_R.map (algebraMap R F)).r := by
      conv_lhs => rw [← hx'_eq]
      simp [x', map_add, map_mul, map_pow]
    have hy'F : algebraMap R F y' =
        ((D_R.map (algebraMap R F)).u : F) ^ 3 * algebraMap R F (σ_R y) +
          ((D_R.map (algebraMap R F)).u : F) ^ 2 * (D_R.map (algebraMap R F)).s *
            algebraMap R F (σ_R x) + (D_R.map (algebraMap R F)).t := by
      simp [y', map_add, map_mul, map_pow]
    simpa [baseChange, hx'F, hy'F, map_sub, map_add, map_mul, map_pow] using hcov
  have hy'_eq : y' = y := by
    apply hensel_simple_root_unique q hy_root hy'_root
    · rw [← IsLocalRing.residue_eq_zero_iff, map_sub]
      simp only [y', map_add, map_mul, map_pow, hDu_res, hDs_res, hDt_res, hσ_res, one_pow,
        one_mul, mul_zero, zero_mul, add_zero, sub_self]
    · rw [← IsLocalRing.notMem_maximalIdeal, ← IsLocalRing.residue_eq_zero_iff, hq_deriv]
      simp only [map_add, map_mul, map_ofNat, h2bar, zero_mul, zero_add, hx_res]
      exact ha13_ne
  exact ⟨x, y, hx_res, hy_res, hx'_eq, hy'_eq⟩

/-- Given two distinct mod-`𝔪` roots `(xb1, yb1), (xb2, yb2)` of `psi3 W_RL` over `R_Lunr`,
Hensel-lift them to `σ_L`-invariant points `(X_i, Y_i) ∈ K_unr²` and construct `C_unr : VariableChange K_unr`
giving a good minimal model `C_unr • (W⁄K_unr)` over `R_unr`. -/
private theorem good_descent_char2_unr_step
    {Rv Kv Rw L R_unr K_unr R_Lunr L_unr : Type*}
    [CommRing Rv] [IsDomain Rv] [IsDiscreteValuationRing Rv]
    [Field Kv] [Algebra Rv Kv] [IsFractionRing Rv Kv]
    [CommRing Rw] [IsDomain Rw] [IsDiscreteValuationRing Rw]
    [Field L] [Algebra Rw L] [IsFractionRing Rw L]
    [CommRing R_unr] [IsDomain R_unr] [IsDiscreteValuationRing R_unr]
    [Field K_unr] [Algebra R_unr K_unr] [IsFractionRing R_unr K_unr]
    [CommRing R_Lunr] [IsDomain R_Lunr] [IsDiscreteValuationRing R_Lunr]
    [Field L_unr] [Algebra R_Lunr L_unr] [IsFractionRing R_Lunr L_unr]
    [Algebra Kv L] [Algebra Kv K_unr] [Algebra Rw R_Lunr] [Algebra L L_unr]
    (hcompat_w : ∀ r : Rw, algebraMap L L_unr (algebraMap Rw L r) =
      algebraMap R_Lunr L_unr (algebraMap Rw R_Lunr r))
    (hcomp_w_unr : ∀ (u : ℕ → R_Lunr),
      (∀ n, u (n + 1) - u n ∈ (IsLocalRing.maximalIdeal R_Lunr) ^ n) →
        ∃ x : R_Lunr, ∀ n, x - u n ∈ (IsLocalRing.maximalIdeal R_Lunr) ^ n)
    (h2bar_RL : (2 : IsLocalRing.ResidueField R_Lunr) = 0)
    (σ : L ≃ₐ[Kv] L)
    (ι_K : K_unr →+* L_unr) (σ_R : R_Lunr →+* R_Lunr) (σ_L : L_unr →+* L_unr)
    (hι_K_Kv : ∀ x : Kv, ι_K (algebraMap Kv K_unr x) = algebraMap L L_unr (algebraMap Kv L x))
    (hσ_L_R : ∀ r : R_Lunr, σ_L (algebraMap R_Lunr L_unr r) = algebraMap R_Lunr L_unr (σ_R r))
    (hσ_L_L : ∀ x : L, σ_L (algebraMap L L_unr x) = algebraMap L L_unr (σ x))
    (hσ_res : ∀ z : R_Lunr, IsLocalRing.residue R_Lunr (σ_R z) = IsLocalRing.residue R_Lunr z)
    (hfix_L : ∀ z : L_unr, σ_L z = z → ∃ x : K_unr, ι_K x = z)
    (hval_sq_unr : ∀ x : K_unr,
      (IsDiscreteValuationRing.maximalIdeal R_Lunr).valuation L_unr (ι_K x) =
        ((IsDiscreteValuationRing.maximalIdeal R_unr).valuation K_unr x) ^ 2)
    (W : WeierstrassCurve Kv)
    (V : VariableChange L) (W_Rw : WeierstrassCurve Rw)
    (hW_Rw : W_Rw⁄L = V • (W⁄L)) (hΔ_unit : IsUnit W_Rw.Δ)
    (D_R : VariableChange Rw)
    (hDR_eq : D_R.map (algebraMap Rw L) = V.map σ.toRingHom * V⁻¹)
    (hDR_res : D_R.map (IsLocalRing.residue Rw) = 1)
    [IsLocalHom (algebraMap Rw R_Lunr)]
    (xb1 yb1 xb2 yb2 : IsLocalRing.ResidueField R_Lunr) (hxb12 : xb1 ≠ xb2)
    (hpsi1' : (psi3 ((W_Rw.map (algebraMap Rw R_Lunr)).map (IsLocalRing.residue R_Lunr))).eval xb1 = 0)
    (hpsi2' : (psi3 ((W_Rw.map (algebraMap Rw R_Lunr)).map (IsLocalRing.residue R_Lunr))).eval xb2 = 0)
    (hwe1' : yb1 ^ 2 + ((W_Rw.map (algebraMap Rw R_Lunr)).map (IsLocalRing.residue R_Lunr)).a₁ * xb1 * yb1 +
      ((W_Rw.map (algebraMap Rw R_Lunr)).map (IsLocalRing.residue R_Lunr)).a₃ * yb1 -
      (xb1 ^ 3 + ((W_Rw.map (algebraMap Rw R_Lunr)).map (IsLocalRing.residue R_Lunr)).a₂ * xb1 ^ 2 +
        ((W_Rw.map (algebraMap Rw R_Lunr)).map (IsLocalRing.residue R_Lunr)).a₄ * xb1 +
        ((W_Rw.map (algebraMap Rw R_Lunr)).map (IsLocalRing.residue R_Lunr)).a₆) = 0)
    (hwe2' : yb2 ^ 2 + ((W_Rw.map (algebraMap Rw R_Lunr)).map (IsLocalRing.residue R_Lunr)).a₁ * xb2 * yb2 +
      ((W_Rw.map (algebraMap Rw R_Lunr)).map (IsLocalRing.residue R_Lunr)).a₃ * yb2 -
      (xb2 ^ 3 + ((W_Rw.map (algebraMap Rw R_Lunr)).map (IsLocalRing.residue R_Lunr)).a₂ * xb2 ^ 2 +
        ((W_Rw.map (algebraMap Rw R_Lunr)).map (IsLocalRing.residue R_Lunr)).a₄ * xb2 +
        ((W_Rw.map (algebraMap Rw R_Lunr)).map (IsLocalRing.residue R_Lunr)).a₆) = 0) :
    ∃ C_unr : VariableChange K_unr,
      (∃ W_Runr : WeierstrassCurve R_unr, W_Runr⁄K_unr = C_unr • (W⁄K_unr)) ∧
      (IsDiscreteValuationRing.maximalIdeal R_unr).valuation K_unr (C_unr • (W⁄K_unr)).Δ = 1 := by
  let W_RL : WeierstrassCurve R_Lunr := W_Rw.map (algebraMap Rw R_Lunr)
  let D_RL : VariableChange R_Lunr := D_R.map (algebraMap Rw R_Lunr)
  let V_L : VariableChange L_unr := V.map (algebraMap L L_unr)
  let W_K : WeierstrassCurve K_unr := W⁄K_unr
  have hcomp_wL : (algebraMap R_Lunr L_unr).comp (algebraMap Rw R_Lunr) =
      (algebraMap L L_unr).comp (algebraMap Rw L) := by ext r; exact (hcompat_w r).symm
  have hΔ_RL : IsUnit W_RL.Δ := by
    rw [show W_RL.Δ = algebraMap Rw R_Lunr W_Rw.Δ from map_Δ ..]
    exact hΔ_unit.map (algebraMap Rw R_Lunr)
  have hDRL_W : D_RL • W_RL = W_RL.map σ_R := by
    have hL : (D_RL • W_RL)⁄L_unr = (W_RL.map σ_R)⁄L_unr := by
      have h1 : (D_RL • W_RL)⁄L_unr =
          (D_R.map (algebraMap Rw L)).map (algebraMap L L_unr) • (W_Rw⁄L).map (algebraMap L L_unr) := by
        have hLHS : (D_RL • W_RL)⁄L_unr =
            D_RL.map (algebraMap R_Lunr L_unr) • (W_RL⁄L_unr) := by
          rw [baseChange, baseChange, ← WeierstrassCurve.map_variableChange]
        rw [hLHS]
        have hD : D_RL.map (algebraMap R_Lunr L_unr) =
            (D_R.map (algebraMap Rw L)).map (algebraMap L L_unr) := by
          simp only [D_RL, VariableChange.map_map, hcomp_wL]
        have hW : W_RL⁄L_unr = (W_Rw⁄L).map (algebraMap L L_unr) := by
          simp only [W_RL, baseChange, WeierstrassCurve.map_map, hcomp_wL]
        rw [hD, hW]
      have h2 : (W_RL.map σ_R)⁄L_unr = ((W_Rw⁄L).map (algebraMap L L_unr)).map σ_L := by
        have hcomp1 : (algebraMap R_Lunr L_unr).comp (σ_R.comp (algebraMap Rw R_Lunr)) =
            σ_L.comp ((algebraMap L L_unr).comp (algebraMap Rw L)) := by
          ext r; simp only [RingHom.coe_comp, Function.comp_apply, hσ_L_R, hcompat_w]
        simp only [W_RL, baseChange, WeierstrassCurve.map_map, ← RingHom.comp_assoc, hcomp1]
      rw [h1, h2, hDR_eq, hW_Rw]
      have hW_fix : ((W⁄L).map (algebraMap L L_unr)).map σ_L = (W⁄L).map (algebraMap L L_unr) := by
        have hcomp : σ_L.comp ((algebraMap L L_unr).comp (algebraMap Kv L)) =
            (algebraMap L L_unr).comp (algebraMap Kv L) := by
          ext a; simp only [RingHom.coe_comp, Function.comp_apply, hσ_L_L, σ.commutes]
        simp only [baseChange, WeierstrassCurve.map_map, ← RingHom.comp_assoc]
        rw [RingHom.comp_assoc, hcomp]
      have hV_sig : (V.map (algebraMap L L_unr)).map σ_L =
          (V.map σ.toRingHom).map (algebraMap L L_unr) := by
        have hcomp : σ_L.comp (algebraMap L L_unr) = (algebraMap L L_unr).comp σ.toRingHom := by
          ext x; exact hσ_L_L x
        simp only [VariableChange.map_map, hcomp]
      rw [← WeierstrassCurve.map_variableChange, ← WeierstrassCurve.map_variableChange,
        hW_fix, hV_sig, variableChange_map_mul, variableChange_map_inv, mul_smul, inv_smul_smul]
    ext <;> apply IsFractionRing.injective R_Lunr L_unr
    · simpa [baseChange] using congrArg WeierstrassCurve.a₁ hL
    · simpa [baseChange] using congrArg WeierstrassCurve.a₂ hL
    · simpa [baseChange] using congrArg WeierstrassCurve.a₃ hL
    · simpa [baseChange] using congrArg WeierstrassCurve.a₄ hL
    · simpa [baseChange] using congrArg WeierstrassCurve.a₆ hL
  have hDRL_res : D_RL.map (IsLocalRing.residue R_Lunr) = 1 := by
    have hcomp : (IsLocalRing.residue R_Lunr).comp (algebraMap Rw R_Lunr) =
        (IsLocalRing.ResidueField.map (algebraMap Rw R_Lunr)).comp (IsLocalRing.residue Rw) := by
      ext r; exact (IsLocalRing.ResidueField.map_residue (algebraMap Rw R_Lunr) r).symm
    have h1 : D_RL.map (IsLocalRing.residue R_Lunr) =
        (D_R.map (IsLocalRing.residue Rw)).map (IsLocalRing.ResidueField.map (algebraMap Rw R_Lunr)) := by
      simp only [D_RL, VariableChange.map_map, hcomp]
    rw [h1, hDR_res, variableChange_map_one]
  obtain ⟨x1, y1, hx1_res, _, hx1_inv, hy1_inv⟩ :=
    hensel_lift_char2_psi3_point (F := L_unr) hcomp_w_unr h2bar_RL W_RL hΔ_RL D_RL σ_R
      hDRL_W hDRL_res hσ_res xb1 yb1 hpsi1' hwe1'
  obtain ⟨x2, y2, hx2_res, _, hx2_inv, hy2_inv⟩ :=
    hensel_lift_char2_psi3_point (F := L_unr) hcomp_w_unr h2bar_RL W_RL hΔ_RL D_RL σ_R
      hDRL_W hDRL_res hσ_res xb2 yb2 hpsi2' hwe2'
  have hdx_unit : IsUnit (x1 - x2) := by
    rw [← IsLocalRing.notMem_maximalIdeal, ← IsLocalRing.residue_eq_zero_iff, map_sub, hx1_res, hx2_res]
    exact sub_ne_zero.mpr hxb12
  have hdy_unit : IsUnit (2 * y1 + W_RL.a₁ * x1 + W_RL.a₃) := by
    rw [← IsLocalRing.notMem_maximalIdeal, ← IsLocalRing.residue_eq_zero_iff]
    simp only [map_add, map_mul, map_ofNat, h2bar_RL, zero_mul, zero_add, hx1_res]
    have hΔ_bar_RL : (W_RL.map (IsLocalRing.residue R_Lunr)).Δ ≠ 0 := by
      rw [show (W_RL.map (IsLocalRing.residue R_Lunr)).Δ = IsLocalRing.residue R_Lunr W_RL.Δ from map_Δ ..]
      exact (hΔ_RL.map (IsLocalRing.residue R_Lunr)).ne_zero
    exact (psi3_char2_simple h2bar_RL (W_RL.map (IsLocalRing.residue R_Lunr)) hΔ_bar_RL hpsi1').1
  let x1L := algebraMap R_Lunr L_unr x1
  let y1L := algebraMap R_Lunr L_unr y1
  let x2L := algebraMap R_Lunr L_unr x2
  let y2L := algebraMap R_Lunr L_unr y2
  let X1 : L_unr := (V_L.u : L_unr) ^ 2 * x1L + V_L.r
  let Y1 : L_unr := (V_L.u : L_unr) ^ 3 * y1L + (V_L.u : L_unr) ^ 2 * V_L.s * x1L + V_L.t
  let X2 : L_unr := (V_L.u : L_unr) ^ 2 * x2L + V_L.r
  let Y2 : L_unr := (V_L.u : L_unr) ^ 3 * y2L + (V_L.u : L_unr) ^ 2 * V_L.s * x2L + V_L.t
  have hV_L_sig : V_L.map σ_L = D_RL.map (algebraMap R_Lunr L_unr) * V_L := by
    have hD_map : D_RL.map (algebraMap R_Lunr L_unr) =
        (D_R.map (algebraMap Rw L)).map (algebraMap L L_unr) := by
      simp only [D_RL, VariableChange.map_map, hcomp_wL]
    have hVL_map : V_L.map σ_L = (V.map σ.toRingHom).map (algebraMap L L_unr) := by
      have hcomp : σ_L.comp (algebraMap L L_unr) = (algebraMap L L_unr).comp σ.toRingHom := by
        ext x; exact hσ_L_L x
      simp only [V_L, VariableChange.map_map, hcomp]
    rw [hVL_map, hD_map, hDR_eq, variableChange_map_mul, variableChange_map_inv, mul_assoc,
      inv_mul_cancel, mul_one]
  have hfix_pt (x y : R_Lunr)
      (hxi : (D_RL.u : R_Lunr) ^ 2 * σ_R x + D_RL.r = x)
      (hyi : (D_RL.u : R_Lunr) ^ 3 * σ_R y + (D_RL.u : R_Lunr) ^ 2 * D_RL.s * σ_R x + D_RL.t = y) :
      σ_L ((V_L.u : L_unr) ^ 2 * algebraMap R_Lunr L_unr x + V_L.r) =
        (V_L.u : L_unr) ^ 2 * algebraMap R_Lunr L_unr x + V_L.r ∧
      σ_L ((V_L.u : L_unr) ^ 3 * algebraMap R_Lunr L_unr y +
          (V_L.u : L_unr) ^ 2 * V_L.s * algebraMap R_Lunr L_unr x + V_L.t) =
        (V_L.u : L_unr) ^ 3 * algebraMap R_Lunr L_unr y +
          (V_L.u : L_unr) ^ 2 * V_L.s * algebraMap R_Lunr L_unr x + V_L.t := by
    have hVu : σ_L (V_L.u : L_unr) = algebraMap R_Lunr L_unr (D_RL.u : R_Lunr) * (V_L.u : L_unr) :=
      congrArg (fun M : VariableChange L_unr ↦ (M.u : L_unr)) hV_L_sig
    have hVr : σ_L V_L.r = (algebraMap R_Lunr L_unr D_RL.r) * (V_L.u : L_unr) ^ 2 + V_L.r := by
      have := congrArg VariableChange.r hV_L_sig
      simpa [VariableChange.map_r, VariableChange.mul_def] using this
    have hVs : σ_L V_L.s = (V_L.u : L_unr) * algebraMap R_Lunr L_unr D_RL.s + V_L.s := by
      have := congrArg VariableChange.s hV_L_sig
      simpa [VariableChange.map_s, VariableChange.mul_def, mul_comm] using this
    have hVt : σ_L V_L.t = (algebraMap R_Lunr L_unr D_RL.t) * (V_L.u : L_unr) ^ 3 +
        (algebraMap R_Lunr L_unr D_RL.r) * V_L.s * (V_L.u : L_unr) ^ 2 + V_L.t := by
      have := congrArg VariableChange.t hV_L_sig
      simpa [VariableChange.map_t, VariableChange.mul_def] using this
    have hxL := congrArg (algebraMap R_Lunr L_unr) hxi
    have hyL := congrArg (algebraMap R_Lunr L_unr) hyi
    simp only [map_add, map_mul, map_pow] at hxL hyL
    constructor
    · simp only [map_add, map_mul, map_pow, hσ_L_R]
      rw [hVu, hVr]; linear_combination (V_L.u : L_unr) ^ 2 * hxL
    · simp only [map_add, map_mul, map_pow, hσ_L_R]
      rw [hVu, hVs, hVt]
      linear_combination (V_L.u : L_unr) ^ 3 * hyL + (V_L.u : L_unr) ^ 2 * V_L.s * hxL
  obtain ⟨hX1_fix, hY1_fix⟩ := hfix_pt x1 y1 hx1_inv hy1_inv
  obtain ⟨hX2_fix, hY2_fix⟩ := hfix_pt x2 y2 hx2_inv hy2_inv
  obtain ⟨X1K, hX1K⟩ := hfix_L X1 hX1_fix
  obtain ⟨Y1K, hY1K⟩ := hfix_L Y1 hY1_fix
  obtain ⟨X2K, hX2K⟩ := hfix_L X2 hX2_fix
  obtain ⟨Y2K, hY2K⟩ := hfix_L Y2 hY2_fix
  let U : VariableChange R_Lunr :=
    ⟨hdy_unit.unit * hdx_unit.unit⁻¹, x1, -(y2 - y1) * (hdx_unit.unit⁻¹ : R_Lunrˣ), y1⟩
  have hWL_eq : W_RL⁄L_unr = V_L • (W_K.map ι_K) := by
    have hcomp2 : ι_K.comp (algebraMap Kv K_unr) = (algebraMap L L_unr).comp (algebraMap Kv L) := by
      ext a; exact hι_K_Kv a
    have h1 : W_RL⁄L_unr = (W_Rw⁄L).map (algebraMap L L_unr) := by
      simp only [W_RL, baseChange, WeierstrassCurve.map_map, hcomp_wL]
    rw [h1, hW_Rw, ← WeierstrassCurve.map_variableChange]
    simp only [W_K, V_L, baseChange, WeierstrassCurve.map_map, hcomp2]
  have hu_num_eq : ι_K (2 * Y1K + W_K.a₁ * X1K + W_K.a₃) =
      (V_L.u : L_unr) ^ 3 * algebraMap R_Lunr L_unr (2 * y1 + W_RL.a₁ * x1 + W_RL.a₃) := by
    have ha1 : (W_RL⁄L_unr).a₁ = ((V_L.u⁻¹ : L_unrˣ) : L_unr) * ((W_K.map ι_K).a₁ + 2 * V_L.s) := by
      rw [hWL_eq, variableChange_a₁]
    have ha3 : (W_RL⁄L_unr).a₃ = ((V_L.u⁻¹ : L_unrˣ) : L_unr) ^ 3 *
        ((W_K.map ι_K).a₃ + V_L.r * (W_K.map ι_K).a₁ + 2 * V_L.t) := by
      rw [hWL_eq, variableChange_a₃]
    have huv : (V_L.u : L_unr) * ((V_L.u⁻¹ : L_unrˣ) : L_unr) = 1 := Units.mul_inv V_L.u
    simp only [map_add, map_mul, map_ofNat, hY1K, hX1K]
    change 2 * Y1 + (W_K.map ι_K).a₁ * X1 + (W_K.map ι_K).a₃ =
      (V_L.u : L_unr) ^ 3 * (2 * y1L + (W_RL⁄L_unr).a₁ * x1L + (W_RL⁄L_unr).a₃)
    rw [ha1, ha3]
    simp only [X1, Y1]
    linear_combination
      -((V_L.u : L_unr) ^ 2 * x1L * ((W_K.map ι_K).a₁ + 2 * V_L.s) +
        ((W_K.map ι_K).a₃ + V_L.r * (W_K.map ι_K).a₁ + 2 * V_L.t) *
        (1 + (V_L.u : L_unr) * ((V_L.u⁻¹ : L_unrˣ) : L_unr) +
          ((V_L.u : L_unr) * ((V_L.u⁻¹ : L_unrˣ) : L_unr)) ^ 2)) * huv
  have hdx_eq : ι_K (X1K - X2K) = (V_L.u : L_unr) ^ 2 * algebraMap R_Lunr L_unr (x1 - x2) := by
    rw [map_sub, hX1K, hX2K, map_sub]; simp only [X1, X2, x1L, x2L]; ring
  have hdxL_ne : algebraMap R_Lunr L_unr (x1 - x2) ≠ 0 :=
    (hdx_unit.map (algebraMap R_Lunr L_unr)).ne_zero
  have hdxK_ne : X1K - X2K ≠ 0 := fun h0 ↦ by
    have h1 := congrArg ι_K h0; rw [map_zero, hdx_eq] at h1
    exact mul_ne_zero (pow_ne_zero 2 (Units.ne_zero V_L.u)) hdxL_ne h1
  have huK_ne : (2 * Y1K + W_K.a₁ * X1K + W_K.a₃) / (X1K - X2K) ≠ 0 := by
    apply div_ne_zero _ hdxK_ne
    intro h0; have h1 := congrArg ι_K h0; rw [map_zero, hu_num_eq] at h1
    exact mul_ne_zero (pow_ne_zero 3 (Units.ne_zero V_L.u))
      (hdy_unit.map (algebraMap R_Lunr L_unr)).ne_zero h1
  let C_unr : VariableChange K_unr :=
    ⟨Units.mk0 ((2 * Y1K + W_K.a₁ * X1K + W_K.a₃) / (X1K - X2K)) huK_ne,
      X1K, -(Y2K - Y1K) / (X1K - X2K), Y1K⟩
  have hC_unr_eq : C_unr.map ι_K = U.map (algebraMap R_Lunr L_unr) * V_L := by
    have hdxL : algebraMap R_Lunr L_unr (hdx_unit.unit⁻¹ : R_Lunrˣ) *
        algebraMap R_Lunr L_unr (x1 - x2) = 1 := by
      rw [← map_mul, show (hdx_unit.unit⁻¹ : R_Lunrˣ) * (x1 - x2) = 1 from Units.inv_mul hdx_unit.unit,
        map_one]
    have hVu0 : (V_L.u : L_unr) ≠ 0 := Units.ne_zero _
    ext
    · simp only [C_unr, U, VariableChange.map_u, VariableChange.mul_def, Units.val_mul,
        Units.coe_map, Units.val_mk0, MonoidHom.coe_coe, map_mul]
      rw [map_div₀, hu_num_eq, hdx_eq, div_eq_iff (mul_ne_zero (pow_ne_zero 2 hVu0) hdxL_ne)]
      change (V_L.u : L_unr) ^ 3 * algebraMap R_Lunr L_unr (2 * y1 + W_RL.a₁ * x1 + W_RL.a₃) =
        algebraMap R_Lunr L_unr (2 * y1 + W_RL.a₁ * x1 + W_RL.a₃) *
          algebraMap R_Lunr L_unr (hdx_unit.unit⁻¹ : R_Lunrˣ) * (V_L.u : L_unr) *
          ((V_L.u : L_unr) ^ 2 * algebraMap R_Lunr L_unr (x1 - x2))
      linear_combination -(V_L.u : L_unr) ^ 3 *
        algebraMap R_Lunr L_unr (2 * y1 + W_RL.a₁ * x1 + W_RL.a₃) * hdxL
    · simp only [C_unr, U, VariableChange.map_r, VariableChange.mul_def, hX1K, X1, x1L]; ring
    · simp only [C_unr, U, VariableChange.map_s, VariableChange.mul_def]
      rw [map_div₀, map_neg, map_sub, hY1K, hY2K, hdx_eq,
        div_eq_iff (mul_ne_zero (pow_ne_zero 2 hVu0) hdxL_ne)]
      have hdy21 : Y2 - Y1 = (V_L.u : L_unr) ^ 3 * (y2L - y1L) +
          (V_L.u : L_unr) ^ 2 * V_L.s * (x2L - x1L) := by simp only [Y1, Y2]; ring
      have hsubx : algebraMap R_Lunr L_unr (x1 - x2) = x1L - x2L := map_sub ..
      have hsuby : algebraMap R_Lunr L_unr (-(y2 - y1) * (hdx_unit.unit⁻¹ : R_Lunrˣ)) =
          -(y2L - y1L) * algebraMap R_Lunr L_unr (hdx_unit.unit⁻¹ : R_Lunrˣ) := by
        rw [map_mul, map_neg, map_sub]
      have hdxL' : algebraMap R_Lunr L_unr (hdx_unit.unit⁻¹ : R_Lunrˣ) * (x1L - x2L) = 1 :=
        hsubx ▸ hdxL
      rw [hdy21, hsuby, hsubx]
      linear_combination (V_L.u : L_unr) ^ 3 * (y2L - y1L) * hdxL'
    · simp only [C_unr, U, VariableChange.map_t, VariableChange.mul_def, hY1K, Y1, x1L, y1L]
      change (V_L.u : L_unr) ^ 3 * algebraMap R_Lunr L_unr y1 +
          (V_L.u : L_unr) ^ 2 * V_L.s * algebraMap R_Lunr L_unr x1 + V_L.t =
        algebraMap R_Lunr L_unr y1 * (V_L.u : L_unr) ^ 3 +
          algebraMap R_Lunr L_unr x1 * V_L.s * (V_L.u : L_unr) ^ 2 + V_L.t
      ring
  have hW_eq : (C_unr • W_K).map ι_K = (U • W_RL)⁄L_unr := by
    rw [← WeierstrassCurve.map_variableChange, hC_unr_eq, mul_smul, ← hWL_eq,
      baseChange, baseChange, ← WeierstrassCurve.map_variableChange]
  have hCunr_int : ∃ W_Runr : WeierstrassCurve R_unr, W_Runr⁄K_unr = C_unr • W_K := by
    have hcoeff (x : K_unr) (r : R_Lunr) (hxr : ι_K x = algebraMap R_Lunr L_unr r) :
        ∃ a : R_unr, algebraMap R_unr K_unr a = x := by
      apply exists_algebraMap_of_val_le_one (R := R_unr) (K := K_unr)
      have hsq : ((IsDiscreteValuationRing.maximalIdeal R_unr).valuation K_unr x) ^ 2 ≤ 1 := by
        rw [← hval_sq_unr, hxr, IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap]
        exact IsDedekindDomain.HeightOneSpectrum.intValuation_le_one _ _
      by_contra hgt
      have h1 : 1 < (IsDiscreteValuationRing.maximalIdeal R_unr).valuation K_unr x := lt_of_not_ge hgt
      have h2 : 1 < ((IsDiscreteValuationRing.maximalIdeal R_unr).valuation K_unr x) ^ 2 := by
        rw [sq]; exact lt_trans h1 (by simpa [one_mul] using mul_lt_mul_of_pos_right h1 (lt_of_le_of_lt zero_le h1))
      exact not_lt_of_ge hsq h2
    obtain ⟨a1, ha1⟩ := hcoeff (C_unr • W_K).a₁ (U • W_RL).a₁ (by
      simpa [baseChange] using congrArg WeierstrassCurve.a₁ hW_eq)
    obtain ⟨a2, ha2⟩ := hcoeff (C_unr • W_K).a₂ (U • W_RL).a₂ (by
      simpa [baseChange] using congrArg WeierstrassCurve.a₂ hW_eq)
    obtain ⟨a3, ha3⟩ := hcoeff (C_unr • W_K).a₃ (U • W_RL).a₃ (by
      simpa [baseChange] using congrArg WeierstrassCurve.a₃ hW_eq)
    obtain ⟨a4, ha4⟩ := hcoeff (C_unr • W_K).a₄ (U • W_RL).a₄ (by
      simpa [baseChange] using congrArg WeierstrassCurve.a₄ hW_eq)
    obtain ⟨a6, ha6⟩ := hcoeff (C_unr • W_K).a₆ (U • W_RL).a₆ (by
      simpa [baseChange] using congrArg WeierstrassCurve.a₆ hW_eq)
    exact ⟨⟨a1, a2, a3, a4, a6⟩, by ext <;> simp [baseChange, ha1, ha2, ha3, ha4, ha6]⟩
  have hCunr_Δ : (IsDiscreteValuationRing.maximalIdeal R_unr).valuation K_unr (C_unr • W_K).Δ = 1 := by
    have hsq1 : ((IsDiscreteValuationRing.maximalIdeal R_unr).valuation K_unr (C_unr • W_K).Δ) ^ 2 = 1 := by
      rw [← hval_sq_unr, show ι_K (C_unr • W_K).Δ = ((C_unr • W_K).map ι_K).Δ from (map_Δ ..).symm,
        hW_eq, show ((U • W_RL)⁄L_unr).Δ = algebraMap R_Lunr L_unr (U • W_RL).Δ from map_Δ ..,
        IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap,
        IsDedekindDomain.HeightOneSpectrum.intValuation_eq_one_iff]
      apply IsLocalRing.notMem_maximalIdeal.mpr
      rw [variableChange_Δ]
      exact (U.u⁻¹.isUnit.pow 12).mul hΔ_RL
    exact (pow_eq_one_iff_of_nonneg zero_le (by norm_num : 2 ≠ 0)).mp hsq1
  exact ⟨C_unr, hCunr_int, hCunr_Δ⟩

/-- Core residue-characteristic-2 ramified good-reduction descent when the cocycle
`D = σ(V) * V⁻¹` reduces to `1` modulo `𝔪_w`. -/
private theorem good_descent_ramified_even_trivial_cocycle
    {Rv Kv Rw L : Type*} [CommRing Rv] [IsDomain Rv] [IsDiscreteValuationRing Rv]
    [Field Kv] [Algebra Rv Kv] [IsFractionRing Rv Kv]
    [Fintype (IsLocalRing.ResidueField Rv)]
    [CommRing Rw] [IsDomain Rw] [IsDiscreteValuationRing Rw]
    [Field L] [Algebra Rw L] [IsFractionRing Rw L]
    [Algebra Rv Rw] [Algebra Kv L] [Algebra Rv L] [IsScalarTower Rv Rw L] [IsScalarTower Rv Kv L]
    [IsLocalHom (algebraMap Rv Rw)]
    [FiniteDimensional Kv L] [IsGalois Kv L]
    (hdeg2 : Module.finrank Kv L = 2)
    (h2bar : (2 : IsLocalRing.ResidueField Rv) = 0)
    (hcomplete_v : ∀ (u : ℕ → Rv),
      (∀ n, u (n + 1) - u n ∈ (IsLocalRing.maximalIdeal Rv) ^ n) →
        ∃ x : Rv, ∀ n, x - u n ∈ (IsLocalRing.maximalIdeal Rv) ^ n)
    (hcomplete_w : ∀ (u : ℕ → Rw),
      (∀ n, u (n + 1) - u n ∈ (IsLocalRing.maximalIdeal Rw) ^ n) →
        ∃ x : Rw, ∀ n, x - u n ∈ (IsLocalRing.maximalIdeal Rw) ^ n)
    (σ : L ≃ₐ[Kv] L) (hσ_ne : σ ≠ 1)
    (hσ_Rw : ∀ r : Rw, ∃ r' : Rw, algebraMap Rw L r' = σ (algebraMap Rw L r))
    (hval_sq : ∀ x : Kv,
      (IsDiscreteValuationRing.maximalIdeal Rw).valuation L (algebraMap Kv L x) =
        ((IsDiscreteValuationRing.maximalIdeal Rv).valuation Kv x) ^ 2)
    (hf1 : Function.Surjective (IsLocalRing.ResidueField.map (algebraMap Rv Rw)))
    (W : WeierstrassCurve Kv) [W.IsElliptic]
    (V : VariableChange L) (W_Rw : WeierstrassCurve Rw)
    (hW_Rw : W_Rw⁄L = V • (W⁄L))
    (hΔ_unit : IsUnit W_Rw.Δ)
    (D_R : VariableChange Rw)
    (hDR_eq : D_R.map (algebraMap Rw L) = V.map σ.toRingHom * V⁻¹)
    (hDR_res : D_R.map (IsLocalRing.residue Rw) = 1) :
    ∃ C₀ : VariableChange Kv,
      (∃ W_Rv : WeierstrassCurve Rv, W_Rv⁄Kv = C₀ • W) ∧
      (IsDiscreteValuationRing.maximalIdeal Rv).valuation Kv (C₀ • W).Δ = 1 := by
  classical
  let i_vw : IsLocalRing.ResidueField Rv →+* IsLocalRing.ResidueField Rw :=
    IsLocalRing.ResidueField.map (algebraMap Rv Rw)
  let e_vw : IsLocalRing.ResidueField Rv ≃+* IsLocalRing.ResidueField Rw :=
    RingEquiv.ofBijective i_vw ⟨i_vw.injective, hf1⟩
  let Wbar_w : WeierstrassCurve (IsLocalRing.ResidueField Rw) := W_Rw.map (IsLocalRing.residue Rw)
  let Wbar_v : WeierstrassCurve (IsLocalRing.ResidueField Rv) := Wbar_w.map e_vw.symm.toRingHom
  have hΔ_bar_v : Wbar_v.Δ ≠ 0 := by
    rw [show Wbar_v.Δ = e_vw.symm (IsLocalRing.residue Rw W_Rw.Δ) from by simp [Wbar_v, Wbar_w, map_Δ]]
    exact ((hΔ_unit.map (IsLocalRing.residue Rw)).map e_vw.symm.toRingHom).ne_zero
  obtain ⟨gbar, hgbar_mon, hgbar_irred, xb1, yb1, xb2, yb2, hxb12, hpsi1, hpsi2, hwe1, hwe2⟩ :=
    exists_splitting_psi3_char2 h2bar Wbar_v hΔ_bar_v
  let d := gbar.natDegree
  have hd_pos : 0 < d := by
    by_contra h0
    have h1 : gbar = 1 := Polynomial.eq_one_of_monic_natDegree_zero hgbar_mon (by omega)
    exact hgbar_irred.not_isUnit (h1 ▸ isUnit_one)
  let g : Rv[X] := X ^ d + ∑ i ∈ Finset.range d,
    Polynomial.C (IsLocalRing.residue_surjective (gbar.coeff i)).choose * X ^ i
  have hg_lt : (∑ i ∈ Finset.range d,
      Polynomial.C (IsLocalRing.residue_surjective (gbar.coeff i)).choose * X ^ i).degree <
      (X ^ d : Rv[X]).degree := by
    rw [Polynomial.degree_X_pow]
    exact lt_of_le_of_lt (Polynomial.degree_sum_le _ _)
      (Finset.sup_lt_iff (WithBot.bot_lt_coe d) |>.mpr fun i hi ↦
        lt_of_le_of_lt (Polynomial.degree_C_mul_X_pow_le i _)
          (WithBot.coe_lt_coe.mpr (Finset.mem_range.mp hi)))
  have hg_mon : g.Monic := (Polynomial.monic_X_pow d).add_of_left hg_lt
  have hg_deg : g.natDegree = d :=
    Polynomial.natDegree_eq_of_degree_eq_some
      (by rw [Polynomial.degree_add_eq_left_of_degree_lt hg_lt, Polynomial.degree_X_pow])
  have hg_map_v : g.map (IsLocalRing.residue Rv) = gbar := by
    ext i
    rw [Polynomial.coeff_map]
    simp only [g, Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.finsetSum_coeff,
      Polynomial.coeff_C_mul_X_pow, Finset.sum_ite_eq, Finset.mem_range]
    by_cases hid : i < d
    · have hne : i ≠ d := ne_of_lt hid
      simp [hne, hid, (IsLocalRing.residue_surjective (gbar.coeff i)).choose_spec]
    · by_cases heq : i = d
      · subst heq
        have hlc : gbar.coeff d = 1 := hgbar_mon.coeff_natDegree
        simp [hlc]
      · have hgt : d < i := by omega
        simp [heq, hid, Polynomial.coeff_eq_zero_of_natDegree_lt hgt]
  have hg_irred_v : Irreducible (g.map (IsLocalRing.residue Rv)) := hg_map_v ▸ hgbar_irred
  let g_w : Rw[X] := g.map (algebraMap Rv Rw)
  have hgw_mon : g_w.Monic := hg_mon.map (algebraMap Rv Rw)
  have hgw_map_w : g_w.map (IsLocalRing.residue Rw) = gbar.map e_vw.toRingHom := by
    rw [← hg_map_v]
    simp only [g_w, Polynomial.map_map]
    congr 1
  have hgw_irred_w : Irreducible (g_w.map (IsLocalRing.residue Rw)) := by
    rw [hgw_map_w]
    have hcomp1 : (e_vw.symm.toRingHom).comp e_vw.toRingHom = RingHom.id _ := by
      ext x; exact e_vw.symm_apply_apply x
    have hcomp2 : e_vw.toRingHom.comp e_vw.symm.toRingHom = RingHom.id _ := by
      ext x; exact e_vw.apply_symm_apply x
    refine ⟨fun hu ↦ hgbar_irred.not_isUnit ?_, fun a b hab ↦ ?_⟩
    · have h1 := hu.map (Polynomial.mapRingHom e_vw.symm.toRingHom)
      simpa [Polynomial.map_map, hcomp1] using h1
    · have h1 := congrArg (Polynomial.map e_vw.symm.toRingHom) hab
      rw [Polynomial.map_map, hcomp1, Polynomial.map_id, Polynomial.map_mul] at h1
      rcases hgbar_irred.isUnit_or_isUnit h1 with ha | hb
      · left
        have h2 := ha.map (Polynomial.mapRingHom e_vw.toRingHom)
        simpa [Polynomial.map_map, hcomp2] using h2
      · right
        have h2 := hb.map (Polynomial.mapRingHom e_vw.toRingHom)
        simpa [Polynomial.map_map, hcomp2] using h2
  obtain ⟨hdom_v, hdvr_v, hmax_v, hcomp_v_unr, ⟨eres_v⟩⟩ :=
    unramified_adjoinRoot_dvr hcomplete_v g hg_mon hg_irred_v
  obtain ⟨hdom_w, hdvr_w, hmax_w, hcomp_w_unr, _⟩ :=
    unramified_adjoinRoot_dvr hcomplete_w g_w hgw_mon hgw_irred_w
  let : IsDomain (AdjoinRoot g) := hdom_v
  let : IsDiscreteValuationRing (AdjoinRoot g) := hdvr_v
  let : IsDomain (AdjoinRoot g_w) := hdom_w
  let : IsDiscreteValuationRing (AdjoinRoot g_w) := hdvr_w
  obtain ⟨halg_v, hcompat_v⟩ := adjoinRoot_exists_frac_algebra (Kv := Kv) g hg_mon (hg_deg ▸ hd_pos)
  obtain ⟨halg_w, hcompat_w⟩ := adjoinRoot_exists_frac_algebra (Kv := L) g_w hgw_mon
    (by rw [hg_mon.natDegree_map, hg_deg]; exact hd_pos)
  let : Algebra Kv (FractionRing (AdjoinRoot g)) := halg_v
  let : Algebra L (FractionRing (AdjoinRoot g_w)) := halg_w
  obtain ⟨hval_v, he1_v, hfd_v, hfinrank_v, hloc_v⟩ :=
    adjoinRoot_frac_val_and_basis g hg_mon hcompat_v hmax_v
  obtain ⟨_, _, _, _, hloc_w⟩ := adjoinRoot_frac_val_and_basis g_w hgw_mon hcompat_w hmax_w
  let : FiniteDimensional Kv (FractionRing (AdjoinRoot g)) := hfd_v
  let : IsLocalHom (algebraMap Rv (AdjoinRoot g)) := hloc_v
  let : IsLocalHom (algebraMap Rw (AdjoinRoot g_w)) := hloc_w
  obtain ⟨hgal_v, hgal_int_v, hres_inj_v⟩ :=
    adjoinRoot_frac_galois g hg_mon hg_irred_v hcompat_v hfinrank_v hmax_v hcomp_v_unr eres_v
  let : IsGalois Kv (FractionRing (AdjoinRoot g)) := hgal_v
  have htr_v := adjoinRoot_frac_trace g hcompat_v hval_v hmax_v hgal_int_v hres_inj_v
  obtain ⟨_, ι_K, σ_R, σ_L, _, _, hι_K_Kv, _, hσ_L_R, hσ_L_L, hσ_res, hfix_L, hval_sq_unr⟩ :=
    adjoinRoot_fixed_descends hdeg2 σ hσ_ne hσ_Rw hval_sq hf1 g hg_mon hcompat_v hcompat_w hmax_v hmax_w
  let R_unr := AdjoinRoot g
  let K_unr := FractionRing R_unr
  let R_Lunr := AdjoinRoot g_w
  let L_unr := FractionRing R_Lunr
  let i_w_res : IsLocalRing.ResidueField Rw →+* IsLocalRing.ResidueField R_Lunr :=
    IsLocalRing.ResidueField.map (algebraMap Rw R_Lunr)
  let φ_res : AdjoinRoot gbar →+* IsLocalRing.ResidueField R_Lunr :=
    AdjoinRoot.lift (i_w_res.comp e_vw.toRingHom) (IsLocalRing.residue R_Lunr (AdjoinRoot.root g_w)) (by
      have h0 : g_w.eval₂ (algebraMap Rw R_Lunr) (AdjoinRoot.root g_w) = 0 := AdjoinRoot.eval₂_root g_w
      have h1 := congrArg (IsLocalRing.residue R_Lunr) h0
      rw [Polynomial.hom_eval₂, map_zero] at h1
      have h2 : (IsLocalRing.residue R_Lunr).comp (algebraMap Rw R_Lunr) =
          i_w_res.comp (IsLocalRing.residue Rw) := by
        ext r; exact (IsLocalRing.ResidueField.map_residue (algebraMap Rw R_Lunr) r).symm
      rw [h2, ← Polynomial.eval₂_map, hgw_map_w, Polynomial.eval₂_map] at h1
      exact h1)
  have hφ_res_inj : Function.Injective φ_res := by
    let : Fact (Irreducible gbar) := ⟨hgbar_irred⟩
    exact φ_res.injective
  have hφ_res_alg (r : Rw) :
      φ_res (AdjoinRoot.of gbar (e_vw.symm (IsLocalRing.residue Rw r))) =
        IsLocalRing.residue R_Lunr (algebraMap Rw R_Lunr r) := by
    change AdjoinRoot.lift _ _ _ (AdjoinRoot.of gbar _) = _
    rw [AdjoinRoot.lift_of]
    simp only [RingHom.coe_comp, Function.comp_apply, RingEquiv.toRingHom_eq_coe,
      RingHom.coe_coe, RingEquiv.apply_symm_apply, i_w_res]
    exact IsLocalRing.ResidueField.map_residue (algebraMap Rw R_Lunr) r
  have hW_RL_res : (W_Rw.map (algebraMap Rw R_Lunr)).map (IsLocalRing.residue R_Lunr) =
      (Wbar_v.map (AdjoinRoot.of gbar)).map φ_res := by
    ext <;> simp [Wbar_v, Wbar_w, hφ_res_alg]
  have h2bar_RL : (2 : IsLocalRing.ResidueField R_Lunr) = 0 := by
    have := congrArg (i_w_res.comp e_vw.toRingHom) h2bar
    simpa [map_ofNat, map_zero] using this
  have hpsi1' : (psi3 ((W_Rw.map (algebraMap Rw R_Lunr)).map (IsLocalRing.residue R_Lunr))).eval (φ_res xb1) = 0 := by
    rw [hW_RL_res, ← psi3_map, Polynomial.eval_map_apply, hpsi1, map_zero]
  have hpsi2' : (psi3 ((W_Rw.map (algebraMap Rw R_Lunr)).map (IsLocalRing.residue R_Lunr))).eval (φ_res xb2) = 0 := by
    rw [hW_RL_res, ← psi3_map, Polynomial.eval_map_apply, hpsi2, map_zero]
  have hwe1' : φ_res yb1 ^ 2 + ((W_Rw.map (algebraMap Rw R_Lunr)).map (IsLocalRing.residue R_Lunr)).a₁ * φ_res xb1 * φ_res yb1 +
      ((W_Rw.map (algebraMap Rw R_Lunr)).map (IsLocalRing.residue R_Lunr)).a₃ * φ_res yb1 -
      (φ_res xb1 ^ 3 + ((W_Rw.map (algebraMap Rw R_Lunr)).map (IsLocalRing.residue R_Lunr)).a₂ * φ_res xb1 ^ 2 +
        ((W_Rw.map (algebraMap Rw R_Lunr)).map (IsLocalRing.residue R_Lunr)).a₄ * φ_res xb1 +
        ((W_Rw.map (algebraMap Rw R_Lunr)).map (IsLocalRing.residue R_Lunr)).a₆) = 0 := by
    rw [hW_RL_res]; have := congrArg φ_res hwe1; simpa using this
  have hwe2' : φ_res yb2 ^ 2 + ((W_Rw.map (algebraMap Rw R_Lunr)).map (IsLocalRing.residue R_Lunr)).a₁ * φ_res xb2 * φ_res yb2 +
      ((W_Rw.map (algebraMap Rw R_Lunr)).map (IsLocalRing.residue R_Lunr)).a₃ * φ_res yb2 -
      (φ_res xb2 ^ 3 + ((W_Rw.map (algebraMap Rw R_Lunr)).map (IsLocalRing.residue R_Lunr)).a₂ * φ_res xb2 ^ 2 +
        ((W_Rw.map (algebraMap Rw R_Lunr)).map (IsLocalRing.residue R_Lunr)).a₄ * φ_res xb2 +
        ((W_Rw.map (algebraMap Rw R_Lunr)).map (IsLocalRing.residue R_Lunr)).a₆) = 0 := by
    rw [hW_RL_res]; have := congrArg φ_res hwe2; simpa using this
  obtain ⟨C_unr, hCunr_int, hCunr_Δ⟩ :=
    good_descent_char2_unr_step (Rv := Rv) (Kv := Kv) (Rw := Rw) (L := L)
      (R_unr := R_unr) (K_unr := K_unr) (R_Lunr := R_Lunr) (L_unr := L_unr)
      hcompat_w hcomp_w_unr h2bar_RL σ ι_K σ_R σ_L hι_K_Kv hσ_L_R hσ_L_L hσ_res hfix_L hval_sq_unr
      W V W_Rw hW_Rw hΔ_unit D_R hDR_eq hDR_res (φ_res xb1) (φ_res yb1) (φ_res xb2) (φ_res yb2)
      (fun h ↦ hxb12 (hφ_res_inj h)) hpsi1' hpsi2' hwe1' hwe2'
  obtain ⟨W_Runr, hW_Runr⟩ := hCunr_int
  let : IsIntegral R_unr (C_unr • (W⁄K_unr)) := ⟨W_Runr, hW_Runr.symm⟩
  let : IsMinimal R_unr (C_unr • (W⁄K_unr)) := isMinimal_of_val_Δ_eq_one R_unr (C_unr • (W⁄K_unr)) hCunr_Δ
  obtain ⟨C₀, U₀, hC₀_eq⟩ := unramified_descent (Rv := Rv) (Kv := Kv) (Rw := R_unr) (L := K_unr)
    hgal_int_v htr_v W C_unr (he1_v C_unr.u (Units.ne_zero _))
  have hW0_eq : (C₀ • W)⁄K_unr = U₀.map (algebraMap R_unr K_unr) • (C_unr • (W⁄K_unr)) := by
    rw [← mul_smul, ← hC₀_eq, baseChange, baseChange, ← WeierstrassCurve.map_variableChange]
  have hW0_int : ∃ W_Rv : WeierstrassCurve Rv, W_Rv⁄Kv = C₀ • W := by
    have hcoeff (x : Kv) (r : R_unr) (hxr : algebraMap Kv K_unr x = algebraMap R_unr K_unr r) :
        ∃ a : Rv, algebraMap Rv Kv a = x := by
      apply exists_algebraMap_of_val_le_one (R := Rv) (K := Kv)
      rw [← hval_v, hxr, IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap]
      exact IsDedekindDomain.HeightOneSpectrum.intValuation_le_one _ _
    have hU0W : (C₀ • W)⁄K_unr = (U₀ • W_Runr)⁄K_unr := by
      rw [hW0_eq, ← hW_Runr, baseChange, baseChange, ← WeierstrassCurve.map_variableChange]
    obtain ⟨a1, ha1⟩ := hcoeff (C₀ • W).a₁ (U₀ • W_Runr).a₁ (by
      simpa [baseChange] using congrArg WeierstrassCurve.a₁ hU0W)
    obtain ⟨a2, ha2⟩ := hcoeff (C₀ • W).a₂ (U₀ • W_Runr).a₂ (by
      simpa [baseChange] using congrArg WeierstrassCurve.a₂ hU0W)
    obtain ⟨a3, ha3⟩ := hcoeff (C₀ • W).a₃ (U₀ • W_Runr).a₃ (by
      simpa [baseChange] using congrArg WeierstrassCurve.a₃ hU0W)
    obtain ⟨a4, ha4⟩ := hcoeff (C₀ • W).a₄ (U₀ • W_Runr).a₄ (by
      simpa [baseChange] using congrArg WeierstrassCurve.a₄ hU0W)
    obtain ⟨a6, ha6⟩ := hcoeff (C₀ • W).a₆ (U₀ • W_Runr).a₆ (by
      simpa [baseChange] using congrArg WeierstrassCurve.a₆ hU0W)
    exact ⟨⟨a1, a2, a3, a4, a6⟩, by ext <;> simp [baseChange, ha1, ha2, ha3, ha4, ha6]⟩
  have hW0_Δ : (IsDiscreteValuationRing.maximalIdeal Rv).valuation Kv (C₀ • W).Δ = 1 := by
    rw [← hval_v, show algebraMap Kv K_unr (C₀ • W).Δ = ((C₀ • W)⁄K_unr).Δ from (map_Δ ..).symm,
      hW0_eq, variableChange_Δ, map_mul, map_pow, hCunr_Δ, mul_one]
    have hu0 : (IsDiscreteValuationRing.maximalIdeal R_unr).valuation K_unr
        (((U₀.map (algebraMap R_unr K_unr)).u⁻¹ : K_unrˣ) : K_unr) = 1 := by
      change (IsDiscreteValuationRing.maximalIdeal R_unr).valuation K_unr
        (algebraMap R_unr K_unr (U₀.u⁻¹ : R_unrˣ)) = 1
      rw [IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap,
        IsDedekindDomain.HeightOneSpectrum.intValuation_eq_one_iff]
      exact IsLocalRing.notMem_maximalIdeal.mpr U₀.u⁻¹.isUnit
    rw [hu0, one_pow]
  exact ⟨C₀, hW0_int, hW0_Δ⟩

/-- For any degree-2 Galois extension `L / Kv`, there is a unique nontrivial `σ ∈ Gal(L / Kv)`
and it satisfies `σ * σ = 1`. -/
private lemma galois_quad_unique_aut {Kv L : Type*} [Field Kv] [Field L] [Algebra Kv L]
    [FiniteDimensional Kv L] [IsGalois Kv L] (hdeg2 : Module.finrank Kv L = 2) :
    ∃ σ : L ≃ₐ[Kv] L, σ ≠ 1 ∧ (∀ τ : L ≃ₐ[Kv] L, τ = 1 ∨ τ = σ) ∧ σ * σ = 1 := by
  classical
  have hgal_card : Fintype.card (L ≃ₐ[Kv] L) = 2 := by
    rw [← Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank Kv L, hdeg2]
  obtain ⟨σ, hσ_ne⟩ : ∃ σ : L ≃ₐ[Kv] L, σ ≠ 1 := by
    obtain ⟨a, _, b, _, hab⟩ := Finset.one_lt_card.mp
      (by rw [Finset.card_univ, hgal_card]; norm_num : 1 < (Finset.univ : Finset (L ≃ₐ[Kv] L)).card)
    by_cases ha : a = 1
    · exact ⟨b, fun hb ↦ hab (ha.trans hb.symm)⟩
    · exact ⟨a, ha⟩
  have hgal_all : ∀ τ : L ≃ₐ[Kv] L, τ = 1 ∨ τ = σ := by
    intro τ; by_contra h
    have h1 : τ ≠ 1 := fun h1 ↦ h (Or.inl h1)
    have h2 : τ ≠ σ := fun h2 ↦ h (Or.inr h2)
    have h3 : 3 ≤ Fintype.card (L ≃ₐ[Kv] L) := by
      have hcard3 : ({(1 : L ≃ₐ[Kv] L), σ, τ} : Finset (L ≃ₐ[Kv] L)).card = 3 := by
        rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
        · simp [Ne.symm h2]
        · simp [Ne.symm hσ_ne, Ne.symm h1]
      rw [← hcard3]; exact Finset.card_le_univ _
    omega
  have hσ_sq : σ * σ = 1 := by
    rcases hgal_all (σ * σ) with h | h
    · exact h
    · exfalso; exact hσ_ne (mul_left_cancel (h.trans (mul_one σ).symm))
  exact ⟨σ, hσ_ne, hgal_all, hσ_sq⟩

/-- An involution `σ` of a ramified extension `Rw / Rv` (`f = 1`) induces a ring endomorphism
`σ_Rw : Rw →+* Rw` with `σ_Rw² = id` acting trivially on `ResidueField Rw`. -/
private lemma ramified_aut_on_ring
    {Rv Kv Rw L : Type*} [CommRing Rv] [IsDomain Rv] [IsDiscreteValuationRing Rv]
    [Field Kv] [Algebra Rv Kv] [IsFractionRing Rv Kv]
    [CommRing Rw] [IsDomain Rw] [IsDiscreteValuationRing Rw]
    [Field L] [Algebra Rw L] [IsFractionRing Rw L]
    [Algebra Rv Rw] [Algebra Kv L] [Algebra Rv L] [IsScalarTower Rv Rw L] [IsScalarTower Rv Kv L]
    [IsLocalHom (algebraMap Rv Rw)]
    (σ : L ≃ₐ[Kv] L) (hσ_sq : σ * σ = 1)
    (hσ_Rw : ∀ r : Rw, ∃ r' : Rw, algebraMap Rw L r' = σ (algebraMap Rw L r))
    (hf1 : Function.Surjective (IsLocalRing.ResidueField.map (algebraMap Rv Rw))) :
    ∃ σ_Rw : Rw →+* Rw,
      (∀ r : Rw, algebraMap Rw L (σ_Rw r) = σ (algebraMap Rw L r)) ∧
      (∀ r : Rw, IsLocalRing.residue Rw (σ_Rw r) = IsLocalRing.residue Rw r) := by
  let σ_Rw_fun : Rw → Rw := fun r ↦ (hσ_Rw r).choose
  have hσ_Rw_spec : ∀ r : Rw, algebraMap Rw L (σ_Rw_fun r) = σ (algebraMap Rw L r) :=
    fun r ↦ (hσ_Rw r).choose_spec
  let σ_Rw : Rw →+* Rw := {
    toFun := σ_Rw_fun
    map_one' := IsFractionRing.injective Rw L (by rw [hσ_Rw_spec, map_one, map_one])
    map_mul' := fun x y ↦ IsFractionRing.injective Rw L (by
      rw [hσ_Rw_spec, map_mul, map_mul, map_mul, hσ_Rw_spec, hσ_Rw_spec])
    map_zero' := IsFractionRing.injective Rw L (by rw [hσ_Rw_spec, map_zero, map_zero])
    map_add' := fun x y ↦ IsFractionRing.injective Rw L (by
      rw [hσ_Rw_spec, map_add, map_add, map_add, hσ_Rw_spec, hσ_Rw_spec]) }
  have hσ_Rw_sq (r : Rw) : σ_Rw (σ_Rw r) = r := by
    apply IsFractionRing.injective Rw L
    change algebraMap Rw L (σ_Rw_fun (σ_Rw_fun r)) = _
    rw [hσ_Rw_spec, hσ_Rw_spec]; change (σ * σ) (algebraMap Rw L r) = _; rw [hσ_sq]; rfl
  refine ⟨σ_Rw, hσ_Rw_spec, fun r ↦ ?_⟩
  obtain ⟨c, hc⟩ := hf1 (IsLocalRing.residue Rw r)
  obtain ⟨a, rfl⟩ := IsLocalRing.residue_surjective c
  rw [IsLocalRing.ResidueField.map_residue] at hc
  have hdiff : r - algebraMap Rv Rw a ∈ IsLocalRing.maximalIdeal Rw := by
    rw [← IsLocalRing.residue_eq_zero_iff, map_sub, hc, sub_self]
  have hσ_a : σ_Rw (algebraMap Rv Rw a) = algebraMap Rv Rw a := by
    apply IsFractionRing.injective Rw L
    change algebraMap Rw L (σ_Rw_fun (algebraMap Rv Rw a)) = _
    rw [hσ_Rw_spec, ← IsScalarTower.algebraMap_apply Rv Rw L,
      IsScalarTower.algebraMap_apply Rv Kv L, σ.commutes]
  have hσ_diff : σ_Rw (r - algebraMap Rv Rw a) ∈ IsLocalRing.maximalIdeal Rw := by
    by_contra hnot
    have hunit : IsUnit (σ_Rw (r - algebraMap Rv Rw a)) := IsLocalRing.notMem_maximalIdeal.mp hnot
    have hunit2 : IsUnit (r - algebraMap Rv Rw a) := by
      rw [← hσ_Rw_sq (r - algebraMap Rv Rw a)]; exact hunit.map σ_Rw
    exact (IsLocalRing.notMem_maximalIdeal.mpr hunit2) hdiff
  have h0 := (IsLocalRing.residue_eq_zero_iff _).mpr hσ_diff
  rw [map_sub, hσ_a, map_sub, sub_eq_zero] at h0
  rw [h0, hc]

/-- Lift the Galois cocycle `D = σ(C) * C⁻¹` of a good model `W_Rw⁄L = C • (E⁄L)` over a ramified
quadratic extension `L / Kv` (`e = 2, f = 1`) to `D_R : VariableChange Rw` whose reduction `D̄`
is an order-2 automorphism of `W̄_Rw`. -/
private theorem ramified_cocycle_lifts_order_two
    {Rv Kv Rw L : Type*} [CommRing Rv] [IsDomain Rv] [IsDiscreteValuationRing Rv]
    [Field Kv] [Algebra Rv Kv] [IsFractionRing Rv Kv]
    [CommRing Rw] [IsDomain Rw] [IsDiscreteValuationRing Rw]
    [Field L] [Algebra Rw L] [IsFractionRing Rw L]
    [Algebra Rv Rw] [Algebra Kv L] [Algebra Rv L] [IsScalarTower Rv Rw L] [IsScalarTower Rv Kv L]
    [IsLocalHom (algebraMap Rv Rw)]
    [FiniteDimensional Kv L] [IsGalois Kv L]
    (hdeg2 : Module.finrank Kv L = 2)
    (hgal_int : ∀ (τ : L ≃ₐ[Kv] L) (r : Rw), ∃ r' : Rw, algebraMap Rw L r' = τ (algebraMap Rw L r))
    (hf1 : Function.Surjective (IsLocalRing.ResidueField.map (algebraMap Rv Rw)))
    (E : WeierstrassCurve Kv)
    (C : VariableChange L) (W_Rw : WeierstrassCurve Rw)
    (hW_Rw : W_Rw⁄L = C • (E⁄L)) (hΔ_unit : IsUnit W_Rw.Δ) :
    ∃ (σ : L ≃ₐ[Kv] L) (D_R : VariableChange Rw),
      σ ≠ 1 ∧ (∀ τ : L ≃ₐ[Kv] L, τ = 1 ∨ τ = σ) ∧
      D_R.map (algebraMap Rw L) = C.map σ.toRingHom * C⁻¹ ∧
      D_R.map (IsLocalRing.residue Rw) • W_Rw.map (IsLocalRing.residue Rw) =
        W_Rw.map (IsLocalRing.residue Rw) ∧
      D_R.map (IsLocalRing.residue Rw) * D_R.map (IsLocalRing.residue Rw) = 1 := by
  classical
  obtain ⟨σ, hσ_ne, hgal_all, hσ_sq⟩ := galois_quad_unique_aut (Kv := Kv) (L := L) hdeg2
  obtain ⟨σ_Rw, hσ_Rw_spec, hσ_Rw_res⟩ := ramified_aut_on_ring σ hσ_sq (hgal_int σ) hf1
  let D : VariableChange L := C.map σ.toRingHom * C⁻¹
  have hDW : D • (W_Rw⁄L) = (W_Rw⁄L).map σ.toRingHom := by
    rw [hW_Rw, ← WeierstrassCurve.map_variableChange]
    have hE_fix : (E⁄L).map σ.toRingHom = E⁄L := by
      have hcomp : σ.toRingHom.comp (algebraMap Kv L) = algebraMap Kv L := by
        ext a; exact σ.commutes a
      simp only [baseChange, WeierstrassCurve.map_map, hcomp]
    rw [hE_fix, ← mul_smul]; simp only [D, mul_assoc, inv_mul_cancel, mul_one]
  have hW_sig_eq : (W_Rw.map σ_Rw)⁄L = (W_Rw⁄L).map σ.toRingHom := by
    have hcomp : (algebraMap Rw L).comp σ_Rw = σ.toRingHom.comp (algebraMap Rw L) := by
      ext r; exact hσ_Rw_spec r
    simp only [baseChange, WeierstrassCurve.map_map, hcomp]
  have hW_Rw_Δ_val : (IsDiscreteValuationRing.maximalIdeal Rw).valuation L (W_Rw⁄L).Δ = 1 := by
    rw [show (W_Rw⁄L).Δ = algebraMap Rw L W_Rw.Δ from map_Δ ..,
      IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap,
      IsDedekindDomain.HeightOneSpectrum.intValuation_eq_one_iff]
    exact IsLocalRing.notMem_maximalIdeal.mpr hΔ_unit
  have hW_sig_Δ_val : (IsDiscreteValuationRing.maximalIdeal Rw).valuation L ((W_Rw.map σ_Rw)⁄L).Δ = 1 := by
    rw [show ((W_Rw.map σ_Rw)⁄L).Δ = algebraMap Rw L (W_Rw.map σ_Rw).Δ from map_Δ ..,
      IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap,
      IsDedekindDomain.HeightOneSpectrum.intValuation_eq_one_iff,
      show (W_Rw.map σ_Rw).Δ = σ_Rw W_Rw.Δ from map_Δ ..]
    exact IsLocalRing.notMem_maximalIdeal.mpr (hΔ_unit.map σ_Rw)
  let : (W_Rw⁄L).IsElliptic :=
    ⟨by rw [show (W_Rw⁄L).Δ = algebraMap Rw L W_Rw.Δ from map_Δ ..]; exact hΔ_unit.map (algebraMap Rw L)⟩
  let : IsIntegral Rw (W_Rw⁄L) := ⟨W_Rw, rfl⟩
  let : IsIntegral Rw ((W_Rw.map σ_Rw)⁄L) := ⟨W_Rw.map σ_Rw, rfl⟩
  let : IsMinimal Rw (W_Rw⁄L) := isMinimal_of_val_Δ_eq_one Rw (W_Rw⁄L) hW_Rw_Δ_val
  let : IsMinimal Rw ((W_Rw.map σ_Rw)⁄L) := isMinimal_of_val_Δ_eq_one Rw ((W_Rw.map σ_Rw)⁄L) hW_sig_Δ_val
  obtain ⟨D_R, hDR_eq⟩ := minimal_change_lifts Rw D (by
    rw [hDW, ← hW_sig_eq])
  have hDR_W : D_R • W_Rw = W_Rw.map σ_Rw := by
    have hL : (D_R • W_Rw)⁄L = (W_Rw.map σ_Rw)⁄L := by
      rw [baseChange, baseChange, ← WeierstrassCurve.map_variableChange, hDR_eq]
      exact hDW.trans hW_sig_eq.symm
    exact WeierstrassCurve.map_injective (IsFractionRing.injective Rw L) hL
  have hDbar_W : D_R.map (IsLocalRing.residue Rw) • W_Rw.map (IsLocalRing.residue Rw) =
      W_Rw.map (IsLocalRing.residue Rw) := by
    rw [WeierstrassCurve.map_variableChange, hDR_W]
    ext <;> simp [hσ_Rw_res]
  have hD_coc : D.map σ.toRingHom * D = 1 := by
    have hC_sq : (C.map σ.toRingHom).map σ.toRingHom = C := by
      have hcomp : σ.toRingHom.comp σ.toRingHom = RingHom.id L := by
        ext x; change (σ * σ) x = x; rw [hσ_sq]; rfl
      rw [VariableChange.map_map, hcomp]; ext <;> rfl
    simp only [D, variableChange_map_mul, variableChange_map_inv, hC_sq, mul_assoc,
      inv_mul_cancel_left, mul_inv_cancel]
  have hDR_coc : D_R.map σ_Rw * D_R = 1 := by
    have hL : (D_R.map σ_Rw * D_R).map (algebraMap Rw L) = (1 : VariableChange Rw).map (algebraMap Rw L) := by
      have hcomp : (algebraMap Rw L).comp σ_Rw = σ.toRingHom.comp (algebraMap Rw L) := by
        ext r; exact hσ_Rw_spec r
      have h1 : (D_R.map σ_Rw).map (algebraMap Rw L) = (D_R.map (algebraMap Rw L)).map σ.toRingHom := by
        simp only [VariableChange.map_map, hcomp]
      rw [variableChange_map_mul, h1, hDR_eq, hD_coc, variableChange_map_one]
    ext
    · exact IsFractionRing.injective Rw L (congrArg (fun V : VariableChange L ↦ (V.u : L)) hL)
    · exact IsFractionRing.injective Rw L (congrArg VariableChange.r hL)
    · exact IsFractionRing.injective Rw L (congrArg VariableChange.s hL)
    · exact IsFractionRing.injective Rw L (congrArg VariableChange.t hL)
  have hDbar_sq : D_R.map (IsLocalRing.residue Rw) * D_R.map (IsLocalRing.residue Rw) = 1 := by
    have h1 := congrArg (fun V : VariableChange Rw ↦ V.map (IsLocalRing.residue Rw)) hDR_coc
    rw [variableChange_map_mul, variableChange_map_one] at h1
    have hcomp : (IsLocalRing.residue Rw).comp σ_Rw = IsLocalRing.residue Rw := by
      ext r; exact hσ_Rw_res r
    simpa only [VariableChange.map_map, hcomp] using h1
  exact ⟨σ, D_R, hσ_ne, hgal_all, hDR_eq, hDbar_W, hDbar_sq⟩

/-- Ramified good-reduction descent in residue characteristic 2 (`¬ IsUnit (2 : Rv)`):
if `E⁄L` has good reduction over `Rw` (where `L / Kv` is ramified quadratic with `e = 2, f = 1`),
then either `E` or its quadratic twist `T = quadTwist E d` has good reduction over `Rv`! -/
private theorem good_descent_ramified_even
    {Rv Kv Rw L : Type*} [CommRing Rv] [IsDomain Rv] [IsDiscreteValuationRing Rv]
    [Field Kv] [CharZero Kv] [Algebra Rv Kv] [IsFractionRing Rv Kv]
    [Fintype (IsLocalRing.ResidueField Rv)]
    [CommRing Rw] [IsDomain Rw] [IsDiscreteValuationRing Rw]
    [Field L] [CharZero L] [Algebra Rw L] [IsFractionRing Rw L]
    [Algebra Rv Rw] [Algebra Kv L] [Algebra Rv L] [IsScalarTower Rv Rw L] [IsScalarTower Rv Kv L]
    [IsLocalHom (algebraMap Rv Rw)]
    [FiniteDimensional Kv L] [IsGalois Kv L]
    (hdeg2 : Module.finrank Kv L = 2)
    (h2_nonunit : ¬ IsUnit (2 : Rv))
    (hcomplete_v : ∀ (u : ℕ → Rv),
      (∀ n, u (n + 1) - u n ∈ (IsLocalRing.maximalIdeal Rv) ^ n) →
        ∃ x : Rv, ∀ n, x - u n ∈ (IsLocalRing.maximalIdeal Rv) ^ n)
    (hcomplete_w : ∀ (u : ℕ → Rw),
      (∀ n, u (n + 1) - u n ∈ (IsLocalRing.maximalIdeal Rw) ^ n) →
        ∃ x : Rw, ∀ n, x - u n ∈ (IsLocalRing.maximalIdeal Rw) ^ n)
    (hgal_int : ∀ (τ : L ≃ₐ[Kv] L) (r : Rw), ∃ r' : Rw, algebraMap Rw L r' = τ (algebraMap Rw L r))
    (hval_sq : ∀ x : Kv,
      (IsDiscreteValuationRing.maximalIdeal Rw).valuation L (algebraMap Kv L x) =
        ((IsDiscreteValuationRing.maximalIdeal Rv).valuation Kv x) ^ 2)
    (hf1 : Function.Surjective (IsLocalRing.ResidueField.map (algebraMap Rv Rw)))
    (E : WeierstrassCurve Kv) [E.IsElliptic]
    (d : Kv) (hd_nsq : ¬ IsSquare d) (δ : L) (hδ : δ ^ 2 = algebraMap Kv L d)
    (C : VariableChange L) (W_Rw : WeierstrassCurve Rw)
    (hW_Rw : W_Rw⁄L = C • (E⁄L))
    (hΔ_unit : IsUnit W_Rw.Δ) :
    (∃ C₀ : VariableChange Kv,
      (∃ W_Rv : WeierstrassCurve Rv, W_Rv⁄Kv = C₀ • E) ∧
      (IsDiscreteValuationRing.maximalIdeal Rv).valuation Kv (C₀ • E).Δ = 1) ∨
    (∃ C₀ : VariableChange Kv,
      (∃ W_Rv : WeierstrassCurve Rv, W_Rv⁄Kv = C₀ • quadTwist E d) ∧
      (IsDiscreteValuationRing.maximalIdeal Rv).valuation Kv (C₀ • quadTwist E d).Δ = 1) := by
  classical
  have h2bar_v : (2 : IsLocalRing.ResidueField Rv) = 0 := by
    rw [← map_ofNat (IsLocalRing.residue Rv) 2, IsLocalRing.residue_eq_zero_iff]
    by_contra hnot
    exact h2_nonunit (IsLocalRing.notMem_maximalIdeal.mp hnot)
  have h2bar_w : (2 : IsLocalRing.ResidueField Rw) = 0 := by
    have := congrArg (IsLocalRing.ResidueField.map (algebraMap Rv Rw)) h2bar_v
    simpa [map_ofNat, map_zero] using this
  obtain ⟨σ, D_R, hσ_ne, hgal_all, hDR_eq, hDbar_W, hDbar_sq⟩ :=
    ramified_cocycle_lifts_order_two hdeg2 hgal_int hf1 E C W_Rw hW_Rw hΔ_unit
  let Wbar := W_Rw.map (IsLocalRing.residue Rw)
  have hΔbar : Wbar.Δ ≠ 0 := by
    rw [show Wbar.Δ = IsLocalRing.residue Rw W_Rw.Δ from map_Δ ..]
    exact (hΔ_unit.map (IsLocalRing.residue Rw)).ne_zero
  rcases order_two_aut_char2 h2bar_w Wbar (D_R.map (IsLocalRing.residue Rw)) hDbar_sq hDbar_W
    with hDbar1 | hDbar_neg
  · exact Or.inl (good_descent_ramified_even_trivial_cocycle hdeg2 h2bar_v hcomplete_v hcomplete_w
      σ hσ_ne (hgal_int σ) hval_sq hf1 E C W_Rw hW_Rw hΔ_unit D_R hDR_eq hDbar1)
  · have hd0 : d ≠ 0 := fun h0 ↦ hd_nsq ⟨0, by simp [h0]⟩
    have hδ0 : δ ≠ 0 := fun h0 ↦ hd0 ((algebraMap Kv L).injective (by rw [← hδ, h0, zero_pow (by norm_num), map_zero]))
    have hσδ : σ δ = -δ := by
      have hsq : (σ δ) ^ 2 = δ ^ 2 := by rw [← map_pow, hδ, σ.commutes]
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with heq | hneg
      · exfalso
        have hmem : δ ∈ IntermediateField.fixedField (⊤ : Subgroup (L ≃ₐ[Kv] L)) := by
          intro ⟨τ, _⟩
          rcases hgal_all τ with rfl | rfl
          · rfl
          · exact heq
        rw [IsGalois.fixedField_top] at hmem
        obtain ⟨c, hc⟩ := IntermediateField.mem_bot.mp hmem
        exact hd_nsq ⟨c, (algebraMap Kv L).injective (by rw [map_mul, hc, ← sq, hδ])⟩
      · exact hneg
    let J : VariableChange L := twistChange E δ hδ0
    let T : WeierstrassCurve Kv := quadTwist E d
    let : T.IsElliptic := quadTwist_isElliptic E hd0
    let C_T : VariableChange L := C * J⁻¹
    have hCT_W : W_Rw⁄L = C_T • (T⁄L) := by
      rw [hW_Rw]; simp only [C_T, T, J, mul_smul, ← twistChange_smul E hδ0 hδ, inv_smul_smul]
    have hJ_sig : J.map σ.toRingHom = negChange (T⁄L) * J := by
      have h1 : J.map σ.toRingHom = twistChange E (-δ) (neg_ne_zero.mpr hδ0) := by
        ext <;> simp [J, twistChange, hσδ, σ.commutes, map_ofNat]
      rw [h1, twistChange_neg E hδ0]
      congr 1; ext <;> simp [negChange, T, quadTwist, baseChange]
    have hDT_eq : (D_R * negChange W_Rw).map (algebraMap Rw L) = C_T.map σ.toRingHom * C_T⁻¹ := by
      rw [variableChange_map_mul, hDR_eq]
      have hneg_map : (negChange W_Rw).map (algebraMap Rw L) = negChange (W_Rw⁄L) := by
        ext <;> simp [negChange, baseChange]
      rw [hneg_map, hW_Rw, ← negChange_conj (E⁄L) C]
      have hneg_J : J⁻¹ * negChange (T⁄L) * J = negChange (E⁄L) := by
        have h1 := negChange_conj (E⁄L) J
        rw [twistChange_smul E hδ0 hδ] at h1
        rw [← h1]; group
      simp only [C_T, variableChange_map_mul, variableChange_map_inv, hJ_sig, mul_inv_rev]
      have hneg_inv : (negChange (T⁄L))⁻¹ = negChange (T⁄L) :=
        inv_eq_of_mul_eq_one_right (negChange_sq _)
      rw [hneg_inv]
      calc (C.map σ.toRingHom * C⁻¹) * (C * negChange (E⁄L) * C⁻¹)
          = C.map σ.toRingHom * negChange (E⁄L) * C⁻¹ := by group
        _ = C.map σ.toRingHom * (J⁻¹ * negChange (T⁄L) * J) * C⁻¹ := by rw [hneg_J]
        _ = C.map σ.toRingHom * (J⁻¹ * negChange (T⁄L)) * (J⁻¹⁻¹ * C⁻¹) := by
          rw [inv_inv]; group
    have hDT_res : (D_R * negChange W_Rw).map (IsLocalRing.residue Rw) = 1 := by
      rw [variableChange_map_mul, hDbar_neg]
      have hneg_bar : (negChange W_Rw).map (IsLocalRing.residue Rw) = negChange Wbar := by
        ext <;> simp [negChange, Wbar]
      rw [hneg_bar, negChange_sq]
    exact Or.inr (good_descent_ramified_even_trivial_cocycle hdeg2 h2bar_v hcomplete_v hcomplete_w
      σ hσ_ne (hgal_int σ) hval_sq hf1 T C_T W_Rw hCT_W hΔ_unit (D_R * negChange W_Rw) hDT_eq hDT_res)

/-- Cardinality of affine nonsingular points is invariant under any field isomorphism `e : κ ≃+* Λ`. -/
private lemma card_point_ringEquiv {κ Λ : Type*} [Field κ] [Field Λ] (e : κ ≃+* Λ)
    (W : WeierstrassCurve κ) :
    Nat.card (W.map e.toRingHom).toAffine.Point = Nat.card W.toAffine.Point := by
  have heq_iff (x y : κ) :
      (W.map e.toRingHom).toAffine.Equation (e x) (e y) ↔ W.toAffine.Equation x y := by
    simp only [WeierstrassCurve.Affine.equation_iff, WeierstrassCurve.map_a₁, WeierstrassCurve.map_a₂,
      WeierstrassCurve.map_a₃, WeierstrassCurve.map_a₄, WeierstrassCurve.map_a₆,
      RingEquiv.toRingHom_eq_coe, RingHom.coe_coe]
    have hL : e (y ^ 2 + W.a₁ * x * y + W.a₃ * y) = e y ^ 2 + e W.a₁ * e x * e y + e W.a₃ * e y := by
      simp [map_add, map_mul, map_pow]
    have hR : e (x ^ 3 + W.a₂ * x ^ 2 + W.a₄ * x + W.a₆) =
        e x ^ 3 + e W.a₂ * e x ^ 2 + e W.a₄ * e x + e W.a₆ := by
      simp [map_add, map_mul, map_pow]
    change e y ^ 2 + e W.a₁ * e x * e y + e W.a₃ * e y =
        e x ^ 3 + e W.a₂ * e x ^ 2 + e W.a₄ * e x + e W.a₆ ↔
      y ^ 2 + W.a₁ * x * y + W.a₃ * y = x ^ 3 + W.a₂ * x ^ 2 + W.a₄ * x + W.a₆
    rw [← hL, ← hR]; exact e.injective.eq_iff
  have hns_iff (x y : κ) :
      (W.map e.toRingHom).toAffine.Nonsingular (e x) (e y) ↔ W.toAffine.Nonsingular x y := by
    simp only [WeierstrassCurve.Affine.nonsingular_iff,
      WeierstrassCurve.map_a₁, WeierstrassCurve.map_a₂, WeierstrassCurve.map_a₃,
      WeierstrassCurve.map_a₄, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe]
    have hX1 : e (W.a₁ * y) = e W.a₁ * e y := map_mul ..
    have hX2 : e (3 * x ^ 2 + 2 * W.a₂ * x + W.a₄) =
        3 * e x ^ 2 + 2 * e W.a₂ * e x + e W.a₄ := by simp [map_add, map_mul, map_pow, map_ofNat]
    have hY2 : e (-y - W.a₁ * x - W.a₃) = -e y - e W.a₁ * e x - e W.a₃ := by
      simp [map_sub, map_neg, map_mul]
    rw [← RingEquiv.toRingHom_eq_coe, heq_iff x y]
    change W.toAffine.Equation x y ∧
        (e W.a₁ * e y ≠ 3 * e x ^ 2 + 2 * e W.a₂ * e x + e W.a₄ ∨
          e y ≠ -e y - e W.a₁ * e x - e W.a₃) ↔
      W.toAffine.Equation x y ∧
        (W.a₁ * y ≠ 3 * x ^ 2 + 2 * W.a₂ * x + W.a₄ ∨
          y ≠ -y - W.a₁ * x - W.a₃)
    rw [← hX1, ← hX2, ← hY2, e.injective.ne_iff, e.injective.ne_iff]
  let equiv : W.toAffine.Point ≃ (W.map e.toRingHom).toAffine.Point := {
    toFun := fun P ↦ match P with
      | .zero => .zero
      | .some x y h => .some (e x) (e y) ((hns_iff x y).mpr h)
    invFun := fun Q ↦ match Q with
      | .zero => .zero
      | .some x y h => .some (e.symm x) (e.symm y)
          ((hns_iff (e.symm x) (e.symm y)).mp (by simpa using h))
    left_inv := fun P ↦ by cases P <;> simp
    right_inv := fun Q ↦ by cases Q <;> simp }
  exact (Nat.card_congr equiv).symm

private lemma val_Δ_lt_one_of_not_good
    {R K : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [Field K] [Algebra R K] [IsFractionRing R K] (W : WeierstrassCurve K)
    (hnot : ¬ ∃ C : VariableChange K, IsIntegral R (C • W) ∧
      (IsDiscreteValuationRing.maximalIdeal R).valuation K (C • W).Δ = 1) :
    ∀ C : VariableChange K, IsIntegral R (C • W) →
      (IsDiscreteValuationRing.maximalIdeal R).valuation K (C • W).Δ < 1 := by
  intro C hC
  obtain ⟨WR, hWR⟩ := hC
  have hle : (IsDiscreteValuationRing.maximalIdeal R).valuation K (C • W).Δ ≤ 1 := by
    rw [hWR, show (WR⁄K).Δ = algebraMap R K WR.Δ from map_Δ ..,
      IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap]
    exact IsDedekindDomain.HeightOneSpectrum.intValuation_le_one _ _
  exact lt_of_le_of_ne hle fun heq ↦ hnot ⟨C, ⟨WR, hWR⟩, heq⟩

/-- Complete ramified potential-good local Euler factor identity in ALL characteristics (including
wildly ramified primes `v ∣ 2`!): when `E` has potential good reduction (`v(E.c₄^3) ≤ v(E.Δ)`) and
`L / Kv` is ramified quadratic (`e = 2, f = 1`), we have
`localPolynomial Rw (E⁄L) = localPolynomial Rv E * localPolynomial Rv (quadTwist E d)`. -/
private theorem localPoly_ramified_potGood
    {Rv Kv Rw L : Type*} [CommRing Rv] [IsDomain Rv] [IsDiscreteValuationRing Rv]
    [Field Kv] [CharZero Kv] [Algebra Rv Kv] [IsFractionRing Rv Kv]
    [Fintype (IsLocalRing.ResidueField Rv)]
    [CommRing Rw] [IsDomain Rw] [IsDiscreteValuationRing Rw]
    [Field L] [CharZero L] [Algebra Rw L] [IsFractionRing Rw L]
    [Fintype (IsLocalRing.ResidueField Rw)]
    [Algebra Rv Rw] [Algebra Kv L] [Algebra Rv L] [IsScalarTower Rv Rw L] [IsScalarTower Rv Kv L]
    [IsLocalHom (algebraMap Rv Rw)]
    [FiniteDimensional Kv L] [IsGalois Kv L]
    (hdeg2 : Module.finrank Kv L = 2)
    (hcomplete_v : ∀ (u : ℕ → Rv),
      (∀ n, u (n + 1) - u n ∈ (IsLocalRing.maximalIdeal Rv) ^ n) →
        ∃ x : Rv, ∀ n, x - u n ∈ (IsLocalRing.maximalIdeal Rv) ^ n)
    (hcomplete_w : ∀ (u : ℕ → Rw),
      (∀ n, u (n + 1) - u n ∈ (IsLocalRing.maximalIdeal Rw) ^ n) →
        ∃ x : Rw, ∀ n, x - u n ∈ (IsLocalRing.maximalIdeal Rw) ^ n)
    (hgal_int : ∀ (τ : L ≃ₐ[Kv] L) (r : Rw), ∃ r' : Rw, algebraMap Rw L r' = τ (algebraMap Rw L r))
    (hval_sq : ∀ x : Kv,
      (IsDiscreteValuationRing.maximalIdeal Rw).valuation L (algebraMap Kv L x) =
        ((IsDiscreteValuationRing.maximalIdeal Rv).valuation Kv x) ^ 2)
    (hf1 : Function.Surjective (IsLocalRing.ResidueField.map (algebraMap Rv Rw)))
    (E : WeierstrassCurve Kv) [E.IsElliptic]
    (d : Kv) (hd_nsq : ¬ IsSquare d) (δ : L) (hδ : δ ^ 2 = algebraMap Kv L d)
    (hj : (IsDiscreteValuationRing.maximalIdeal Rv).valuation Kv (E.c₄ ^ 3) ≤
      (IsDiscreteValuationRing.maximalIdeal Rv).valuation Kv E.Δ)
    [(quadTwist E d).IsElliptic] :
    (E⁄L).localPolynomial Rw = E.localPolynomial Rv * (quadTwist E d).localPolynomial Rv := by
  classical
  have hd0 : d ≠ 0 := fun h0 ↦ hd_nsq ⟨0, by simp [h0]⟩
  have hδ0 : δ ≠ 0 := fun h0 ↦ hd0 ((algebraMap Kv L).injective (by rw [← hδ, h0, zero_pow (by norm_num), map_zero]))
  let T := quadTwist E d
  have hjT : (IsDiscreteValuationRing.maximalIdeal Rv).valuation Kv (T.c₄ ^ 3) ≤
      (IsDiscreteValuationRing.maximalIdeal Rv).valuation Kv T.Δ := by
    have hc4 : T.c₄ ^ 3 = (2 : Kv) ^ 12 * d ^ 6 * E.c₄ ^ 3 := by
      simp only [T, quadTwist_c₄]; ring
    rw [hc4, show T.Δ = (2 : Kv) ^ 12 * d ^ 6 * E.Δ from quadTwist_Δ E d]
    simp only [map_mul]
    exact mul_le_mul_of_nonneg_left hj zero_le
  have hjL : (IsDiscreteValuationRing.maximalIdeal Rw).valuation L ((E⁄L).c₄ ^ 3) ≤
      (IsDiscreteValuationRing.maximalIdeal Rw).valuation L (E⁄L).Δ := by
    rw [show (E⁄L).c₄ ^ 3 = algebraMap Kv L (E.c₄ ^ 3) from by rw [baseChange, map_c₄, map_pow],
      show (E⁄L).Δ = algebraMap Kv L E.Δ from map_Δ .., hval_sq, hval_sq]
    exact pow_le_pow_left₀ zero_le hj 2
  have hf1_sub : ∀ r : Rw, ∃ a : Rv, r - algebraMap Rv Rw a ∈ IsLocalRing.maximalIdeal Rw := by
    intro r
    obtain ⟨c, hc⟩ := hf1 (IsLocalRing.residue Rw r)
    obtain ⟨a, rfl⟩ := IsLocalRing.residue_surjective c
    rw [IsLocalRing.ResidueField.map_residue] at hc
    exact ⟨a, (IsLocalRing.residue_eq_zero_iff _).mp (by rw [map_sub, hc, sub_self])⟩
  have hcomp_RL : (algebraMap Rw L).comp (algebraMap Rv Rw) = (algebraMap Kv L).comp (algebraMap Rv Kv) := by
    ext a; simp only [RingHom.coe_comp, Function.comp_apply,
      ← IsScalarTower.algebraMap_apply Rv Rw L, IsScalarTower.algebraMap_apply Rv Kv L]
  obtain ⟨σ, hσ_ne, hgal_all, _⟩ := galois_quad_unique_aut (Kv := Kv) (L := L) hdeg2
  have hσδ : σ δ = -δ := by
    have hsq : (σ δ) ^ 2 = δ ^ 2 := by rw [← map_pow, hδ, σ.commutes]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with heq | hneg
    · exfalso
      have hmem : δ ∈ IntermediateField.fixedField (⊤ : Subgroup (L ≃ₐ[Kv] L)) := by
        intro ⟨τ, _⟩
        rcases hgal_all τ with rfl | rfl
        · rfl
        · exact heq
      rw [IsGalois.fixedField_top] at hmem
      obtain ⟨c, hc⟩ := IntermediateField.mem_bot.mp hmem
      exact hd_nsq ⟨c, (algebraMap Kv L).injective (by rw [map_mul, hc, ← sq, hδ])⟩
    · exact hneg
  let : (E⁄L).IsElliptic :=
    ⟨by rw [show (E⁄L).Δ = algebraMap Kv L E.Δ from map_Δ ..]; exact E.isUnit_Δ.map (algebraMap Kv L)⟩
  let : (T⁄L).IsElliptic :=
    ⟨by rw [show (T⁄L).Δ = algebraMap Kv L T.Δ from map_Δ ..]; exact T.isUnit_Δ.map (algebraMap Kv L)⟩
  have hgood_same (W : WeierstrassCurve Kv) [W.IsElliptic] [(W⁄L).IsElliptic] (C₀ : VariableChange Kv)
      (W_Rv : WeierstrassCurve Rv) (hW_Rv : W_Rv⁄Kv = C₀ • W)
      (hΔ₀ : (IsDiscreteValuationRing.maximalIdeal Rv).valuation Kv (C₀ • W).Δ = 1) :
      (W⁄L).localPolynomial Rw = W.localPolynomial Rv := by
    let : IsIntegral Rv (C₀ • W) := ⟨W_Rv, hW_Rv.symm⟩
    let W_Rw : WeierstrassCurve Rw := W_Rv.map (algebraMap Rv Rw)
    have hW_Rw : W_Rw⁄L = C₀.map (algebraMap Kv L) • (W⁄L) := by
      have h1 : W_Rw⁄L = (W_Rv⁄Kv).map (algebraMap Kv L) := by
        simp only [W_Rw, baseChange, WeierstrassCurve.map_map, hcomp_RL]
      rw [h1, hW_Rv, baseChange, ← WeierstrassCurve.map_variableChange]
    let : IsIntegral Rw (C₀.map (algebraMap Kv L) • (W⁄L)) := ⟨W_Rw, hW_Rw.symm⟩
    have hΔ_L : (IsDiscreteValuationRing.maximalIdeal Rw).valuation L (C₀.map (algebraMap Kv L) • (W⁄L)).Δ = 1 := by
      have h1 : (C₀.map (algebraMap Kv L) • (W⁄L)).Δ = algebraMap Kv L (C₀ • W).Δ := by
        rw [baseChange, WeierstrassCurve.map_variableChange, map_Δ]
      rw [h1, hval_sq, hΔ₀, one_pow]
    let : IsMinimal Rv (C₀ • W) := isMinimal_of_val_Δ_eq_one Rv (C₀ • W) hΔ₀
    let : IsMinimal Rw (C₀.map (algebraMap Kv L) • (W⁄L)) :=
      isMinimal_of_val_Δ_eq_one Rw (C₀.map (algebraMap Kv L) • (W⁄L)) hΔ_L
    have hPE := (localPolynomial_of_good_model (R := Rv) W C₀ hΔ₀).2
    have hPL := (localPolynomial_of_good_model (R := Rw) (W⁄L) (C₀.map (algebraMap Kv L)) hΔ_L).2
    rw [hPE, hPL]
    let i_vw := IsLocalRing.ResidueField.map (algebraMap Rv Rw)
    let e_vw : IsLocalRing.ResidueField Rv ≃+* IsLocalRing.ResidueField Rw :=
      RingEquiv.ofBijective i_vw ⟨i_vw.injective, hf1⟩
    have hred_v : ((C₀ • W).reduction Rv) = W_Rv.map (IsLocalRing.residue Rv) := by
      change ((C₀ • W).integralModel Rv).map (IsLocalRing.residue Rv) = _
      congr 1; apply WeierstrassCurve.map_injective (IsFractionRing.injective Rv Kv)
      change ((C₀ • W).integralModel Rv)⁄Kv = W_Rv⁄Kv
      rw [baseChange_integralModel_eq, hW_Rv]
    have hred_w : ((C₀.map (algebraMap Kv L) • (W⁄L)).reduction Rw) = W_Rw.map (IsLocalRing.residue Rw) := by
      change ((C₀.map (algebraMap Kv L) • (W⁄L)).integralModel Rw).map (IsLocalRing.residue Rw) = _
      congr 1; apply WeierstrassCurve.map_injective (IsFractionRing.injective Rw L)
      change ((C₀.map (algebraMap Kv L) • (W⁄L)).integralModel Rw)⁄L = W_Rw⁄L
      rw [baseChange_integralModel_eq, hW_Rw]
    have hbar : W_Rw.map (IsLocalRing.residue Rw) = (W_Rv.map (IsLocalRing.residue Rv)).map e_vw.toRingHom := by
      have hcomp : (IsLocalRing.residue Rw).comp (algebraMap Rv Rw) =
          e_vw.toRingHom.comp (IsLocalRing.residue Rv) := by
        ext a; exact (IsLocalRing.ResidueField.map_residue (algebraMap Rv Rw) a).symm
      simp only [W_Rw, WeierstrassCurve.map_map, hcomp]
    have hcard_f : Nat.card (IsLocalRing.ResidueField Rw) = Nat.card (IsLocalRing.ResidueField Rv) :=
      Nat.card_congr e_vw.symm.toEquiv
    have hcard_pt : Nat.card ((C₀.map (algebraMap Kv L) • (W⁄L)).reduction Rw).toAffine.Point =
        Nat.card ((C₀ • W).reduction Rv).toAffine.Point := by
      rw [hred_w, hred_v, hbar]
      exact card_point_ringEquiv e_vw (W_Rv.map (IsLocalRing.residue Rv))
    rw [hcard_f, hcard_pt]
  by_cases hEL_good : ∃ C : VariableChange L,
      IsIntegral Rw (C • (E⁄L)) ∧
      (IsDiscreteValuationRing.maximalIdeal Rw).valuation L (C • (E⁄L)).Δ = 1
  · obtain ⟨C, hC_int, hΔ_L⟩ := hEL_good
    let : IsIntegral Rw (C • (E⁄L)) := hC_int
    obtain ⟨W_Rw, hW_Rw⟩ := hC_int
    have hΔ_unit : IsUnit W_Rw.Δ := by
      rw [hW_Rw, show (W_Rw⁄L).Δ = algebraMap Rw L W_Rw.Δ from map_Δ ..,
        IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap,
        IsDedekindDomain.HeightOneSpectrum.intValuation_eq_one_iff] at hΔ_L
      exact IsLocalRing.notMem_maximalIdeal.mp hΔ_L
    have hdesc : (∃ C₀ : VariableChange Kv, IsIntegral Rv (C₀ • E) ∧
        (IsDiscreteValuationRing.maximalIdeal Rv).valuation Kv (C₀ • E).Δ = 1) ∨
      (∃ C₀ : VariableChange Kv, IsIntegral Rv (C₀ • T) ∧
        (IsDiscreteValuationRing.maximalIdeal Rv).valuation Kv (C₀ • T).Δ = 1) := by
      by_cases h2u : IsUnit (2 : Rv)
      · exact good_descent_ramified_odd hdeg2 hf1_sub hcomplete_v hval_sq hgal_int h2u hd_nsq hδ
          E C hΔ_L
      · rcases good_descent_ramified_even hdeg2 h2u hcomplete_v hcomplete_w hgal_int hval_sq hf1
          E d hd_nsq δ hδ C W_Rw hW_Rw.symm hΔ_unit with ⟨C₀, ⟨W_Rv, hW⟩, hΔ₀⟩ | ⟨C₀, ⟨W_Rv, hW⟩, hΔ₀⟩
        · exact Or.inl ⟨C₀, ⟨W_Rv, hW.symm⟩, hΔ₀⟩
        · exact Or.inr ⟨C₀, ⟨W_Rv, hW.symm⟩, hΔ₀⟩
    rcases hdesc with ⟨C₀, hC₀_int, hΔ₀⟩ | ⟨C₀, hC₀_int, hΔ₀⟩
    · let : IsIntegral Rv (C₀ • E) := hC₀_int
      obtain ⟨W_Rv, hW_Rv⟩ := hC₀_int
      have hT_bad : ¬ ∃ C₁ : VariableChange Kv, IsIntegral Rv (C₁ • T) ∧
          (IsDiscreteValuationRing.maximalIdeal Rv).valuation Kv (C₁ • T).Δ = 1 := by
        rintro ⟨C₁, hC₁_int, hΔ₁⟩
        let : IsIntegral Rv (C₁ • T) := hC₁_int
        exact not_both_good_ramified hf1_sub hval_sq hgal_int σ hd0 hδ0 hδ hσδ E C₀ hΔ₀ C₁ hΔ₁
      rw [localPolynomial_eq_one_of_potGood_not_good T hjT (val_Δ_lt_one_of_not_good T hT_bad), mul_one]
      exact hgood_same E C₀ W_Rv hW_Rv.symm hΔ₀
    · let : IsIntegral Rv (C₀ • T) := hC₀_int
      obtain ⟨W_Rv, hW_Rv⟩ := hC₀_int
      have hE_bad : ¬ ∃ C₁ : VariableChange Kv, IsIntegral Rv (C₁ • E) ∧
          (IsDiscreteValuationRing.maximalIdeal Rv).valuation Kv (C₁ • E).Δ = 1 := by
        rintro ⟨C₁, hC₁_int, hΔ₁⟩
        let : IsIntegral Rv (C₁ • E) := hC₁_int
        exact not_both_good_ramified hf1_sub hval_sq hgal_int σ hd0 hδ0 hδ hσδ E C₁ hΔ₁ C₀ hΔ₀
      rw [localPolynomial_eq_one_of_potGood_not_good E hj (val_Δ_lt_one_of_not_good E hE_bad), one_mul]
      have hET_L : (E⁄L).localPolynomial Rw = (T⁄L).localPolynomial Rw := by
        rw [← twistChange_smul E hδ0 hδ]
        exact (localPolynomial_change Rw (E⁄L) (twistChange E δ hδ0)).symm
      rw [hET_L]
      exact hgood_same T C₀ W_Rv hW_Rv.symm hΔ₀
  · have hE_bad : ¬ ∃ C₀ : VariableChange Kv, IsIntegral Rv (C₀ • E) ∧
        (IsDiscreteValuationRing.maximalIdeal Rv).valuation Kv (C₀ • E).Δ = 1 := by
      rintro ⟨C₀, ⟨W_Rv, hW_Rv⟩, hΔ₀⟩
      apply hEL_good
      refine ⟨C₀.map (algebraMap Kv L), ⟨W_Rv.map (algebraMap Rv Rw), ?_⟩, ?_⟩
      · have h1 : (W_Rv.map (algebraMap Rv Rw))⁄L = (W_Rv⁄Kv).map (algebraMap Kv L) := by
          simp only [baseChange, WeierstrassCurve.map_map, hcomp_RL]
        rw [h1, ← hW_Rv, baseChange, WeierstrassCurve.map_variableChange]
      · have h1 : (C₀.map (algebraMap Kv L) • (E⁄L)).Δ = algebraMap Kv L (C₀ • E).Δ := by
          rw [baseChange, WeierstrassCurve.map_variableChange, map_Δ]
        rw [h1, hval_sq, hΔ₀, one_pow]
    have hT_bad : ¬ ∃ C₀ : VariableChange Kv, IsIntegral Rv (C₀ • T) ∧
        (IsDiscreteValuationRing.maximalIdeal Rv).valuation Kv (C₀ • T).Δ = 1 := by
      rintro ⟨C₀, ⟨W_Rv, hW_Rv⟩, hΔ₀⟩
      apply hEL_good
      refine ⟨C₀.map (algebraMap Kv L) * twistChange E δ hδ0, ⟨W_Rv.map (algebraMap Rv Rw), ?_⟩, ?_⟩
      · rw [mul_smul, twistChange_smul E hδ0 hδ]
        have h1 : (W_Rv.map (algebraMap Rv Rw))⁄L = (W_Rv⁄Kv).map (algebraMap Kv L) := by
          simp only [baseChange, WeierstrassCurve.map_map, hcomp_RL]
        rw [h1, ← hW_Rv, baseChange, WeierstrassCurve.map_variableChange]
      · rw [mul_smul, twistChange_smul E hδ0 hδ]
        have h1 : (C₀.map (algebraMap Kv L) • (T⁄L)).Δ = algebraMap Kv L (C₀ • T).Δ := by
          rw [baseChange, WeierstrassCurve.map_variableChange, map_Δ]
        rw [h1, hval_sq, hΔ₀, one_pow]
    rw [localPolynomial_eq_one_of_potGood_not_good (E⁄L) hjL (val_Δ_lt_one_of_not_good (E⁄L) hEL_good),
      localPolynomial_eq_one_of_potGood_not_good E hj (val_Δ_lt_one_of_not_good E hE_bad),
      localPolynomial_eq_one_of_potGood_not_good T hjT (val_Δ_lt_one_of_not_good T hT_bad), mul_one]

end PotentialGoodAndRamified

section GlobalAssembly

open IsDedekindDomain NumberField WithZero

private lemma valued_ball_mem_nhds
    {R : Type*} [Ring R] [Valued R ℤᵐ⁰] (x z : R) (hz : Valued.v z ≠ 0) :
    {y : R | Valued.v (y - x) < Valued.v z} ∈ nhds x := by
  rw [Valued.mem_nhds]
  have hzr : Valued.v.restrict z ≠ 0 := by
    intro h
    apply hz
    have := congrArg MonoidWithZeroHom.ValueGroup₀.embedding h
    simpa [Valuation.embedding_restrict] using this
  refine ⟨Units.mk0 (Valued.v.restrict z) hzr, fun y hy ↦ ?_⟩
  rw [Set.mem_ofPred_eq] at hy ⊢
  have hlt := MonoidWithZeroHom.ValueGroup₀.embedding_strictMono hy
  simpa [Valuation.embedding_restrict] using hlt

private lemma valued_eq_maxIdeal_valuation
    {K : Type*} [Field K] [NumberField K] (v : HeightOneSpectrum (𝓞 K))
    (x : v.adicCompletion K) :
    (IsDiscreteValuationRing.maximalIdeal (v.adicCompletionIntegers K)).valuation
      (v.adicCompletion K) x = Valued.v x := by
  let R := v.adicCompletionIntegers K
  let Kv := v.adicCompletion K
  let m := IsDiscreteValuationRing.maximalIdeal R
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible R
  have hϖ_ne : ϖ ≠ 0 := hϖ.ne_zero
  have hm_span : IsLocalRing.maximalIdeal R = Ideal.span {ϖ} := hϖ.maximalIdeal_eq
  have hϖ_val : Valued.v (ϖ : Kv) = WithZero.exp (-1 : ℤ) := by
    have hlt1 : Valued.v (ϖ : Kv) < 1 := by
      have hmem : ϖ ∈ IsLocalRing.maximalIdeal R := by rw [hm_span]; exact Ideal.subset_span rfl
      exact (Valuation.mem_maximalIdeal_iff (v := (Valued.v : Valuation Kv ℤᵐ⁰))).mp hmem
    have hne0 : Valued.v (ϖ : Kv) ≠ 0 := by
      rw [Valuation.ne_zero_iff]; exact fun h ↦ hϖ_ne (Subtype.ext h)
    obtain ⟨k0, hk0⟩ := WithZero.ne_zero_iff_exists.mp hne0
    let k : ℤ := Multiplicative.toAdd k0
    have hk : WithZero.exp k = Valued.v (ϖ : Kv) := hk0
    have hk_lt : k < 0 := by
      have hlt' : WithZero.exp k < WithZero.exp (0 : ℤ) := by
        rw [hk]; simpa [WithZero.exp_zero] using hlt1
      exact WithZero.exp_lt_exp.mp hlt'
    obtain ⟨y, hy⟩ := v.valuedAdicCompletion_surjective K (WithZero.exp (-1 : ℤ))
    have hy_lt : Valued.v y < 1 := by
      rw [hy, ← WithZero.exp_zero]; exact WithZero.exp_lt_exp.mpr (by omega)
    have hy_mem : (⟨y, le_of_lt hy_lt⟩ : R) ∈ Ideal.span {ϖ} := by
      rw [← hm_span]
      exact (Valuation.mem_maximalIdeal_iff (v := (Valued.v : Valuation Kv ℤᵐ⁰))).mpr hy_lt
    obtain ⟨z, hz⟩ := Ideal.mem_span_singleton.mp hy_mem
    have hy_eq : y = (ϖ : Kv) * (z : Kv) := congrArg Subtype.val hz
    have hle : WithZero.exp (-1 : ℤ) ≤ Valued.v (ϖ : Kv) := by
      rw [← hy, hy_eq, map_mul]
      exact mul_le_of_le_one_right _root_.zero_le z.2
    have hk_ge : (-1 : ℤ) ≤ k := by
      rw [← hk] at hle
      exact WithZero.exp_le_exp.mp hle
    have hk_eq : k = -1 := by omega
    rw [← hk, hk_eq]
  have hϖ_mval : m.valuation Kv (algebraMap R Kv ϖ) = WithZero.exp (-1 : ℤ) := by
    rw [HeightOneSpectrum.valuation_of_algebraMap,
      HeightOneSpectrum.intValuation_if_neg _ hϖ_ne]
    congr 1
    have hspan_eq : Ideal.span {ϖ} = m.asIdeal := hm_span.symm
    have hcnt : (Associates.mk m.asIdeal).count (Associates.mk (Ideal.span {ϖ})).factors = 1 := by
      rw [hspan_eq]
      exact Associates.count_self m.associates_irreducible
    simp [hcnt]
  have hring : ∀ r : R, m.valuation Kv (algebraMap R Kv r) = Valued.v (r : Kv) := by
    intro r
    by_cases hr : r = 0
    · subst hr; simp
    · obtain ⟨n, u, hru⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hr hϖ
      have hu1 : Valued.v ((u : R) : Kv) = 1 :=
        HeightOneSpectrum.adicCompletionIntegers.isUnit_iff_valued_eq_one.mp u.isUnit
      have hu2 : m.valuation Kv (algebraMap R Kv (u : R)) = 1 := by
        rw [HeightOneSpectrum.valuation_of_algebraMap]
        exact HeightOneSpectrum.intValuation_eq_one_iff.mpr (by
          intro hmem
          have hmem' : (u : R) ∈ IsLocalRing.maximalIdeal R := hmem
          exact (IsLocalRing.notMem_maximalIdeal.mpr u.isUnit) hmem')
      have hL : m.valuation Kv (algebraMap R Kv r) =
          m.valuation Kv (algebraMap R Kv (u : R)) * m.valuation Kv (algebraMap R Kv ϖ) ^ n := by
        rw [hru, map_mul, map_pow, map_mul, map_pow]
      have hR : Valued.v (r : Kv) = Valued.v ((u : R) : Kv) * Valued.v (ϖ : Kv) ^ n := by
        rw [hru]
        change Valued.v (((u : R) : Kv) * (ϖ : Kv) ^ n) = _
        rw [map_mul, map_pow]
      rw [hL, hR, hu1, hu2, hϖ_val, hϖ_mval]
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := R) x
  rw [map_div₀, map_div₀]
  exact congrArg₂ (· / ·) (hring a) (hring b)

private lemma mem_maxIdeal_pow_iff_valued_le
    {K : Type*} [Field K] [NumberField K] (v : HeightOneSpectrum (𝓞 K))
    (r : v.adicCompletionIntegers K) (n : ℕ) :
    r ∈ (IsLocalRing.maximalIdeal (v.adicCompletionIntegers K)) ^ n ↔
      Valued.v (r : v.adicCompletion K) ≤ WithZero.exp (-(n : ℤ)) := by
  let R := v.adicCompletionIntegers K
  let Kv := v.adicCompletion K
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible R
  have hϖ_ne : ϖ ≠ 0 := hϖ.ne_zero
  have hm_span : IsLocalRing.maximalIdeal R = Ideal.span {ϖ} := hϖ.maximalIdeal_eq
  have hϖ_val : Valued.v (ϖ : Kv) = WithZero.exp (-1 : ℤ) := by
    rw [← valued_eq_maxIdeal_valuation v (ϖ : Kv)]
    change (IsDiscreteValuationRing.maximalIdeal R).valuation Kv (algebraMap R Kv ϖ) = _
    rw [HeightOneSpectrum.valuation_of_algebraMap,
      HeightOneSpectrum.intValuation_if_neg _ hϖ_ne]
    congr 1
    have hspan_eq : Ideal.span {ϖ} = (IsDiscreteValuationRing.maximalIdeal R).asIdeal :=
      hm_span.symm
    have hcnt : (Associates.mk (IsDiscreteValuationRing.maximalIdeal R).asIdeal).count
        (Associates.mk (Ideal.span {ϖ})).factors = 1 := by
      rw [hspan_eq]
      exact Associates.count_self (IsDiscreteValuationRing.maximalIdeal R).associates_irreducible
    simp [hcnt]
  have hpow_span : (IsLocalRing.maximalIdeal R) ^ n = Ideal.span {ϖ ^ n} := by
    rw [hm_span, Ideal.span_singleton_pow]
  rw [hpow_span, Ideal.mem_span_singleton]
  constructor
  · rintro ⟨z, rfl⟩
    change Valued.v (((ϖ : Kv) ^ n) * (z : Kv)) ≤ _
    rw [map_mul, map_pow, hϖ_val, ← WithZero.exp_nsmul, nsmul_eq_mul, mul_neg, mul_one]
    exact mul_le_of_le_one_right _root_.zero_le z.2
  · intro hle
    have hϖn_ne : (ϖ : Kv) ^ n ≠ 0 := pow_ne_zero n (fun h ↦ hϖ_ne (Subtype.ext h))
    have hq_le : Valued.v ((r : Kv) / (ϖ : Kv) ^ n) ≤ 1 := by
      rw [map_div₀, map_pow, hϖ_val, ← WithZero.exp_nsmul, nsmul_eq_mul, mul_neg, mul_one]
      exact div_le_one_of_le₀ hle _root_.zero_le
    refine ⟨⟨(r : Kv) / (ϖ : Kv) ^ n, hq_le⟩, Subtype.ext ?_⟩
    change (r : Kv) = (ϖ : Kv) ^ n * ((r : Kv) / (ϖ : Kv) ^ n)
    field_simp [hϖn_ne]

private lemma adicCompletionIntegers_complete
    {K : Type*} [Field K] [NumberField K] (v : HeightOneSpectrum (𝓞 K))
    (u : ℕ → v.adicCompletionIntegers K)
    (hu : ∀ n, u (n + 1) - u n ∈ (IsLocalRing.maximalIdeal (v.adicCompletionIntegers K)) ^ n) :
    ∃ x : v.adicCompletionIntegers K,
      ∀ n, x - u n ∈ (IsLocalRing.maximalIdeal (v.adicCompletionIntegers K)) ^ n := by
  let R := v.adicCompletionIntegers K
  let Kv := v.adicCompletion K
  have hstep : ∀ n, Valued.v ((u (n + 1) : Kv) - (u n : Kv)) ≤ WithZero.exp (-(n : ℤ)) := fun n ↦
    (mem_maxIdeal_pow_iff_valued_le v (u (n + 1) - u n) n).mp (hu n)
  have hdiff : ∀ n m, n ≤ m → Valued.v ((u m : Kv) - (u n : Kv)) ≤ WithZero.exp (-(n : ℤ)) := by
    intro n m hnm
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hnm
    induction k with
    | zero => simp
    | succ k ih =>
      have h1 : (u (n + (k + 1)) : Kv) - (u n : Kv) =
          ((u (n + k + 1) : Kv) - (u (n + k) : Kv)) + ((u (n + k) : Kv) - (u n : Kv)) := by
        rw [← add_assoc]; ring
      rw [h1]
      refine le_trans (Valuation.map_add _ _ _) (max_le ?_ (ih (Nat.le_add_right n k)))
      exact le_trans (hstep (n + k)) (WithZero.exp_le_exp.mpr (by omega))
  have hcauchy : CauchySeq (fun n ↦ (u n : Kv)) := by
    rw [(Valued.hasBasis_uniformity Kv ℤᵐ⁰).cauchySeq_iff]
    intro γ _
    have hγ_ne : MonoidWithZeroHom.ValueGroup₀.embedding γ.1 ≠ 0 := by
      intro h
      exact γ.ne_zero (MonoidWithZeroHom.ValueGroup₀.embedding_strictMono.injective
        (by rw [map_zero]; exact h))
    obtain ⟨k0, hk0⟩ := WithZero.ne_zero_iff_exists.mp hγ_ne
    let k : ℤ := Multiplicative.toAdd k0
    have hk : WithZero.exp k = MonoidWithZeroHom.ValueGroup₀.embedding γ.1 := hk0
    let N : ℕ := Int.toNat (-k + 1)
    refine ⟨N, fun a ha b hb ↦ ?_⟩
    change Valued.v.restrict ((u b : Kv) - (u a : Kv)) < (γ : _)
    rw [← MonoidWithZeroHom.ValueGroup₀.embedding_strictMono.lt_iff_lt,
      Valuation.embedding_restrict]
    have hsplit : (u b : Kv) - (u a : Kv) =
        ((u b : Kv) - (u N : Kv)) - ((u a : Kv) - (u N : Kv)) := by ring
    rw [hsplit]
    have hle : Valued.v (((u b : Kv) - (u N : Kv)) - ((u a : Kv) - (u N : Kv))) ≤
        WithZero.exp (-(N : ℤ)) :=
      le_trans (Valuation.map_sub _ _ _) (max_le (hdiff N b hb) (hdiff N a ha))
    refine lt_of_le_of_lt hle ?_
    rw [← hk]
    exact WithZero.exp_lt_exp.mpr (by omega)
  obtain ⟨x, hx⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hclose : ∀ n, Valued.v (x - (u n : Kv)) ≤ WithZero.exp (-(n : ℤ)) := by
    intro n
    obtain ⟨zn, hzn⟩ := v.valuedAdicCompletion_surjective K (WithZero.exp (-(n : ℤ)))
    have hball : {y : Kv | Valued.v (y - x) < WithZero.exp (-(n : ℤ))} ∈ nhds x := by
      rw [← hzn]
      exact valued_ball_mem_nhds x zn (by rw [hzn]; exact WithZero.exp_ne_zero)
    obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp (hx hball)
    let m := max n M
    have hm_ball : Valued.v ((u m : Kv) - x) < WithZero.exp (-(n : ℤ)) := hM m (le_max_right n M)
    have hxm : Valued.v (x - (u m : Kv)) < WithZero.exp (-(n : ℤ)) := by
      rwa [Valuation.map_sub_swap]
    have hsplit : x - (u n : Kv) = (x - (u m : Kv)) + ((u m : Kv) - (u n : Kv)) := by ring
    rw [hsplit]
    exact le_trans (Valuation.map_add _ _ _)
      (max_le (le_of_lt hxm) (hdiff n m (le_max_left n M)))
  have hx_mem : Valued.v x ≤ 1 := by
    have h0 := hclose 0
    simp only [Nat.cast_zero, neg_zero, WithZero.exp_zero] at h0
    have hsplit : x = (x - (u 0 : Kv)) + (u 0 : Kv) := by ring
    rw [hsplit]
    exact le_trans (Valuation.map_add _ _ _) (max_le h0 (u 0).2)
  refine ⟨⟨x, hx_mem⟩, fun n ↦ (mem_maxIdeal_pow_iff_valued_le v (⟨x, hx_mem⟩ - u n) n).mpr ?_⟩
  exact hclose n

private lemma comap_maximalIdeal_adicCompletionIntegers
    {K : Type*} [Field K] [NumberField K] (v : HeightOneSpectrum (𝓞 K)) :
    (IsLocalRing.maximalIdeal (v.adicCompletionIntegers K)).comap
      (algebraMap (𝓞 K) (v.adicCompletionIntegers K)) = v.asIdeal := by
  ext x
  rw [Ideal.mem_comap, ← HeightOneSpectrum.valuation_lt_one_iff_mem (K := K)]
  refine (Valuation.mem_maximalIdeal_iff
    (v := (Valued.v : Valuation (v.adicCompletion K) ℤᵐ⁰))).trans ?_
  rw [show ((algebraMap (𝓞 K) (v.adicCompletionIntegers K) x : v.adicCompletionIntegers K) :
      v.adicCompletion K) = ((algebraMap (𝓞 K) K x : K) : v.adicCompletion K) from rfl,
    v.valuedAdicCompletion_eq_valuation']

private lemma exists_valued_sub_lt_one
    {K : Type*} [Field K] [NumberField K] (v : HeightOneSpectrum (𝓞 K))
    (x : v.adicCompletionIntegers K) :
    ∃ a : 𝓞 K, Valued.v ((x : v.adicCompletion K) - algebraMap (𝓞 K) (v.adicCompletion K) a) < 1 := by
  have hball : {y : v.adicCompletion K | Valued.v (y - (x : v.adicCompletion K)) < 1} ∈
      nhds (x : v.adicCompletion K) := by
    simpa [map_one] using valued_ball_mem_nhds (x : v.adicCompletion K) (1 : v.adicCompletion K)
      (by simp)
  obtain ⟨_, hwball, z, rfl⟩ :=
    mem_closure_iff_nhds.mp (v.denseRange_algebraMap (K := K) _) _ hball
  rw [Set.mem_ofPred_eq] at hwball
  have hz1 : v.valuation K z ≤ 1 := by
    rw [show v.valuation K z = Valued.v (algebraMap K (v.adicCompletion K) z) from
      (v.valuedAdicCompletion_eq_valuation' z).symm]
    have hsplit : algebraMap K (v.adicCompletion K) z =
        (algebraMap K (v.adicCompletion K) z - (x : v.adicCompletion K)) +
          (x : v.adicCompletion K) := by ring
    rw [hsplit]
    exact le_trans (Valuation.map_add _ _ _) (max_le hwball.le x.2)
  obtain ⟨a, ha⟩ := v.exists_valuation_sub_lt_of_integer hz1 1
  refine ⟨a, ?_⟩
  have ha' : Valued.v (algebraMap K (v.adicCompletion K) z -
      algebraMap (𝓞 K) (v.adicCompletion K) a) < 1 := by
    rw [IsScalarTower.algebraMap_apply (𝓞 K) K (v.adicCompletion K), ← map_sub,
      show Valued.v (algebraMap K (v.adicCompletion K) (z - algebraMap (𝓞 K) K a)) =
        v.valuation K (z - algebraMap (𝓞 K) K a) from v.valuedAdicCompletion_eq_valuation' _,
      Valuation.map_sub_swap]
    simpa using ha
  have hsplit : (x : v.adicCompletion K) - algebraMap (𝓞 K) (v.adicCompletion K) a =
      ((x : v.adicCompletion K) - algebraMap K (v.adicCompletion K) z) +
        (algebraMap K (v.adicCompletion K) z - algebraMap (𝓞 K) (v.adicCompletion K) a) := by ring
  rw [hsplit]
  exact lt_of_le_of_lt (Valuation.map_add _ _ _)
    (max_lt (by rwa [Valuation.map_sub_swap] at hwball) ha')

private noncomputable def adicCompletionIntegers_residueEquiv
    {K : Type*} [Field K] [NumberField K] (v : HeightOneSpectrum (𝓞 K)) :
    (𝓞 K ⧸ v.asIdeal) ≃+*
      (v.adicCompletionIntegers K ⧸ IsLocalRing.maximalIdeal (v.adicCompletionIntegers K)) := by
  refine RingEquiv.ofBijective (Ideal.quotientMap (IsLocalRing.maximalIdeal _)
    (algebraMap (𝓞 K) (v.adicCompletionIntegers K))
    (le_of_eq (comap_maximalIdeal_adicCompletionIntegers v).symm)) ⟨?_, ?_⟩
  · exact Ideal.quotientMap_injective'
      (le_of_eq (comap_maximalIdeal_adicCompletionIntegers v))
  · intro y
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
    obtain ⟨a, ha⟩ := exists_valued_sub_lt_one v x
    refine ⟨Ideal.Quotient.mk _ a, ?_⟩
    rw [Ideal.quotientMap_mk]
    refine (Ideal.Quotient.eq).mpr ?_
    refine (Valuation.mem_maximalIdeal_iff
      (v := (Valued.v : Valuation (v.adicCompletion K) ℤᵐ⁰))).mpr ?_
    rw [show ((algebraMap (𝓞 K) (v.adicCompletionIntegers K) a - x : v.adicCompletionIntegers K) :
        v.adicCompletion K) = algebraMap (𝓞 K) (v.adicCompletion K) a - (x : v.adicCompletion K)
        from rfl, Valuation.map_sub_swap]
    exact ha

private lemma adicCompletionIntegers_card_residue
    {K : Type*} [Field K] [NumberField K] (v : HeightOneSpectrum (𝓞 K)) :
    Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers K)) = v.asIdeal.absNorm :=
  Nat.card_congr (adicCompletionIntegers_residueEquiv v).symm.toEquiv

private lemma adicCompletionIntegers_finite_residue
    {K : Type*} [Field K] [NumberField K] (v : HeightOneSpectrum (𝓞 K)) :
    Finite (IsLocalRing.ResidueField (v.adicCompletionIntegers K)) := by
  have hfin : Finite (𝓞 K ⧸ v.asIdeal) :=
    Ideal.finiteQuotientOfFreeOfNeBot v.asIdeal v.ne_bot
  exact Finite.of_equiv (𝓞 K ⧸ v.asIdeal) (adicCompletionIntegers_residueEquiv v).toEquiv

private lemma adicCompletionIntegers_northcott
    {K : Type*} [Field K] [NumberField K] :
    Northcott (fun v : HeightOneSpectrum (𝓞 K) ↦
      Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers K))) := by
  simp only [adicCompletionIntegers_card_residue]
  exact inferInstance

private lemma valuation_algebraMap_of_liesOver
    {K F : Type*} [Field K] [NumberField K] [Field F] [NumberField F] [Algebra K F]
    (v : HeightOneSpectrum (𝓞 K)) (w : HeightOneSpectrum (𝓞 F)) [w.asIdeal.LiesOver v.asIdeal] :
    ∀ x : K, w.valuation F (algebraMap K F x) =
      (v.valuation K x) ^ (w.asIdeal.ramificationIdx (𝓞 K)) := by
  let e := w.asIdeal.ramificationIdx (𝓞 K)
  have hF_fin : Module.Finite (𝓞 K) (𝓞 F) :=
    Module.Finite.of_restrictScalars_finite ℤ (𝓞 K) (𝓞 F)
  have hring : ∀ r : 𝓞 K, w.intValuation (algebraMap (𝓞 K) (𝓞 F) r) = (v.intValuation r) ^ e := by
    intro r
    by_cases hr : r = 0
    · subst hr
      have he_pos : 0 < e := Ideal.ramificationIdx_pos w.asIdeal (𝓞 K)
      simp [zero_pow he_pos.ne']
    · have hrF : algebraMap (𝓞 K) (𝓞 F) r ≠ 0 := by
        intro h
        have h' : algebraMap K F (algebraMap (𝓞 K) K r) = 0 := by
          rw [← IsScalarTower.algebraMap_apply (𝓞 K) K F,
            IsScalarTower.algebraMap_apply (𝓞 K) (𝓞 F) F, h, map_zero]
        exact hr (FaithfulSMul.algebraMap_injective (𝓞 K) K
          ((algebraMap K F).injective (by simpa using h')))
      rw [HeightOneSpectrum.intValuation_if_neg _ hr,
        HeightOneSpectrum.intValuation_if_neg _ hrF,
        ← WithZero.exp_nsmul, nsmul_eq_mul, mul_neg]
      congr 1
      have hspan_K : Ideal.span {r} ≠ ⊥ := mt Ideal.span_singleton_eq_bot.mp hr
      have hspan_F : Ideal.span {algebraMap (𝓞 K) (𝓞 F) r} ≠ ⊥ :=
        mt Ideal.span_singleton_eq_bot.mp hrF
      have hmap_span : Ideal.map (algebraMap (𝓞 K) (𝓞 F)) (Ideal.span {r}) =
          Ideal.span {algebraMap (𝓞 K) (𝓞 F) r} := by
        rw [Ideal.map_span, Set.image_singleton]
      set m : ℕ := (Associates.mk v.asIdeal).count (Associates.mk (Ideal.span {r})).factors
      have hv_pow_dvd : v.asIdeal ^ m ∣ Ideal.span {r} := by
        rw [← Associates.mk_le_mk_iff_dvd, Associates.mk_pow,
          Associates.prime_pow_dvd_iff_le (Associates.mk_ne_zero.mpr hspan_K) v.associates_irreducible]
      obtain ⟨J, hJ_eq⟩ := hv_pow_dvd
      have hJ_ne : J ≠ ⊥ := by
        intro hJ0; rw [hJ0, Ideal.mul_bot] at hJ_eq; exact hspan_K hJ_eq
      have hv_ndvd_J : ¬ v.asIdeal ∣ J := by
        intro hvd
        have hpow1 : v.asIdeal ^ (m + 1) ∣ Ideal.span {r} := by
          rw [hJ_eq, pow_succ]
          exact mul_dvd_mul_left (v.asIdeal ^ m) hvd
        have hle : m + 1 ≤ m := by
          rw [← Associates.mk_le_mk_iff_dvd, Associates.mk_pow,
            Associates.prime_pow_dvd_iff_le (Associates.mk_ne_zero.mpr hspan_K)
              v.associates_irreducible] at hpow1
          exact hpow1
        omega
      have hw_ndvd_JF : ¬ w.asIdeal ∣ Ideal.map (algebraMap (𝓞 K) (𝓞 F)) J := by
        intro hwd
        have hle : Ideal.map (algebraMap (𝓞 K) (𝓞 F)) J ≤ w.asIdeal := Ideal.le_of_dvd hwd
        have hleK : J ≤ v.asIdeal := by
          rw [Ideal.LiesOver.over (P := w.asIdeal) (p := v.asIdeal)]
          exact Ideal.map_le_iff_le_comap.mp hle
        exact hv_ndvd_J (Ideal.dvd_iff_le.mpr hleK)
      have hv_map_ne : Ideal.map (algebraMap (𝓞 K) (𝓞 F)) v.asIdeal ≠ ⊥ := by
        intro hbot
        have hbot' : v.asIdeal = ⊥ := by
          rw [Ideal.map_eq_bot_iff_le_ker] at hbot
          have hinj : Function.Injective (algebraMap (𝓞 K) (𝓞 F)) := by
            intro a b hab
            apply FaithfulSMul.algebraMap_injective (𝓞 K) K
            apply (algebraMap K F).injective
            rw [← IsScalarTower.algebraMap_apply (𝓞 K) K F,
              ← IsScalarTower.algebraMap_apply (𝓞 K) K F,
              IsScalarTower.algebraMap_apply (𝓞 K) (𝓞 F) F,
              IsScalarTower.algebraMap_apply (𝓞 K) (𝓞 F) F, hab]
          rw [(RingHom.injective_iff_ker_eq_bot _).mp hinj] at hbot
          exact le_bot_iff.mp hbot
        exact v.ne_bot hbot'
      have hJ_map_ne : Ideal.map (algebraMap (𝓞 K) (𝓞 F)) J ≠ ⊥ := by
        intro hbot
        rw [hJ_eq, Ideal.map_mul, hbot, Ideal.mul_bot] at hmap_span
        exact hspan_F hmap_span.symm
      have hfac : Ideal.span {algebraMap (𝓞 K) (𝓞 F) r} =
          (Ideal.map (algebraMap (𝓞 K) (𝓞 F)) v.asIdeal) ^ m *
            Ideal.map (algebraMap (𝓞 K) (𝓞 F)) J := by
        rw [← hmap_span, hJ_eq, Ideal.map_mul, Ideal.map_pow]
      have hw_count_J : (Associates.mk w.asIdeal).count
          (Associates.mk (Ideal.map (algebraMap (𝓞 K) (𝓞 F)) J)).factors = 0 := by
        by_contra hpos
        have h1 : 1 ≤ (Associates.mk w.asIdeal).count
            (Associates.mk (Ideal.map (algebraMap (𝓞 K) (𝓞 F)) J)).factors := by omega
        have hdvd := (Associates.prime_pow_dvd_iff_le
          (Associates.mk_ne_zero.mpr hJ_map_ne) w.associates_irreducible).mpr h1
        rw [pow_one, Associates.mk_le_mk_iff_dvd] at hdvd
        exact hw_ndvd_JF hdvd
      have hw_count_v : (Associates.mk w.asIdeal).count
          (Associates.mk (Ideal.map (algebraMap (𝓞 K) (𝓞 F)) v.asIdeal)).factors = e := by
        have hfin : FiniteMultiplicity w.asIdeal (Ideal.map (algebraMap (𝓞 K) (𝓞 F)) v.asIdeal) := by
          rw [finiteMultiplicity_iff_emultiplicity_ne_top,
            UniqueFactorizationMonoid.emultiplicity_eq_count_normalizedFactors w.irreducible hv_map_ne]
          exact ENat.natCast_ne_top _
        have he_mult : e = multiplicity w.asIdeal (Ideal.map (algebraMap (𝓞 K) (𝓞 F)) v.asIdeal) :=
          Ideal.IsDedekindDomain.ramificationIdx_eq_multiplicity v.asIdeal w.asIdeal hv_map_ne
        set kv := (Associates.mk w.asIdeal).count
          (Associates.mk (Ideal.map (algebraMap (𝓞 K) (𝓞 F)) v.asIdeal)).factors
        have h1 : kv ≤ e := by
          rw [he_mult]
          refine hfin.le_multiplicity_of_pow_dvd ?_
          rw [← Associates.mk_le_mk_iff_dvd, Associates.mk_pow,
            Associates.prime_pow_dvd_iff_le (Associates.mk_ne_zero.mpr hv_map_ne)
              w.associates_irreducible]
        have h2 : e ≤ kv := by
          have hdvd : w.asIdeal ^ e ∣ Ideal.map (algebraMap (𝓞 K) (𝓞 F)) v.asIdeal := by
            rw [he_mult]; exact pow_multiplicity_dvd _ _
          rw [← Associates.mk_le_mk_iff_dvd, Associates.mk_pow,
            Associates.prime_pow_dvd_iff_le (Associates.mk_ne_zero.mpr hv_map_ne)
              w.associates_irreducible] at hdvd
          exact hdvd
        omega
      have hw_count_pow : ∀ k : ℕ, (Associates.mk w.asIdeal).count
          ((Associates.mk (Ideal.map (algebraMap (𝓞 K) (𝓞 F)) v.asIdeal)) ^ k).factors = k * e := by
        intro k
        induction k with
        | zero =>
          simp only [pow_zero, Associates.factors_one, zero_mul]
          exact Associates.count_zero w.associates_irreducible
        | succ k ih =>
          rw [pow_succ, Associates.count_mul
              (pow_ne_zero k (Associates.mk_ne_zero.mpr hv_map_ne))
              (Associates.mk_ne_zero.mpr hv_map_ne) w.associates_irreducible,
            ih, hw_count_v]
          ring
      have hw_count_span : (Associates.mk w.asIdeal).count
          (Associates.mk (Ideal.span {algebraMap (𝓞 K) (𝓞 F) r})).factors = m * e := by
        rw [hfac, ← Associates.mk_mul_mk, Associates.mk_pow,
          Associates.count_mul (pow_ne_zero m (Associates.mk_ne_zero.mpr hv_map_ne))
            (Associates.mk_ne_zero.mpr hJ_map_ne) w.associates_irreducible,
          hw_count_pow m, hw_count_J, add_zero]
      change -(↑((Associates.mk w.asIdeal).count
          (Associates.mk (Ideal.span {algebraMap (𝓞 K) (𝓞 F) r})).factors) : ℤ) =
        -(↑e * ↑m : ℤ)
      rw [hw_count_span, Nat.cast_mul, mul_comm]
  intro x
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := 𝓞 K) x
  rw [map_div₀, map_div₀, map_div₀, div_pow,
    ← IsScalarTower.algebraMap_apply (𝓞 K) K F, ← IsScalarTower.algebraMap_apply (𝓞 K) K F,
    IsScalarTower.algebraMap_apply (𝓞 K) (𝓞 F) F, IsScalarTower.algebraMap_apply (𝓞 K) (𝓞 F) F,
    HeightOneSpectrum.valuation_of_algebraMap, HeightOneSpectrum.valuation_of_algebraMap,
    HeightOneSpectrum.valuation_of_algebraMap, HeightOneSpectrum.valuation_of_algebraMap,
    hring a, hring b]

private lemma completionMap_continuous_aux
    {K F : Type*} [Field K] [NumberField K] [Field F] [NumberField F] [Algebra K F]
    (v : HeightOneSpectrum (𝓞 K)) (w : HeightOneSpectrum (𝓞 F)) [w.asIdeal.LiesOver v.asIdeal] :
    Continuous (((algebraMap F (w.adicCompletion F)).comp (algebraMap K F)).comp
      (WithVal.equiv (v.valuation K)).toRingHom) := by
  let f : WithVal (v.valuation K) →+* w.adicCompletion F :=
    ((algebraMap F (w.adicCompletion F)).comp (algebraMap K F)).comp
      (WithVal.equiv (v.valuation K)).toRingHom
  have hF_fin : Module.Finite (𝓞 K) (𝓞 F) :=
    Module.Finite.of_restrictScalars_finite ℤ (𝓞 K) (𝓞 F)
  have he_pos : 0 < w.asIdeal.ramificationIdx (𝓞 K) := Ideal.ramificationIdx_pos w.asIdeal (𝓞 K)
  have hf_val : ∀ x : WithVal (v.valuation K),
      Valued.v (f x) = (Valued.v x) ^ (w.asIdeal.ramificationIdx (𝓞 K)) := fun x ↦ by
    change Valued.v (algebraMap F (w.adicCompletion F) (algebraMap K F (WithVal.equiv _ x))) = _
    rw [HeightOneSpectrum.algebraMap_adicCompletion, Function.comp_apply,
      Algebra.algebraMap_self, RingHom.id_apply,
      w.valuedAdicCompletion_eq_valuation', valuation_algebraMap_of_liesOver v w]
    rfl
  refine continuous_of_continuousAt_zero f.toAddMonoidHom ?_
  rw [ContinuousAt, map_zero, Filter.tendsto_def]
  intro s hs
  rw [Valued.mem_nhds_zero] at hs
  obtain ⟨γ, hγ⟩ := hs
  let γVal : ℤᵐ⁰ := MonoidWithZeroHom.ValueGroup₀.embedding γ.1
  have hγ_ne : γVal ≠ 0 := by
    intro h
    exact γ.ne_zero (MonoidWithZeroHom.ValueGroup₀.embedding_strictMono.injective
      (by rw [map_zero]; exact h))
  let δ : ℤᵐ⁰ := min γVal 1
  have hδ_ne : δ ≠ 0 := by
    rcases min_cases γVal 1 with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [show δ = _ from h]
    · exact hγ_ne
    · exact one_ne_zero
  obtain ⟨z0, hz0⟩ := v.valuation_surjective K δ
  let z : WithVal (v.valuation K) := (WithVal.equiv (v.valuation K)).symm z0
  have hz_val : Valued.v z = δ := hz0
  have hmem : {x : WithVal (v.valuation K) | Valued.v (x - 0) < Valued.v z} ∈
      nhds (0 : WithVal (v.valuation K)) :=
    valued_ball_mem_nhds (0 : WithVal (v.valuation K)) z (by rw [hz_val]; exact hδ_ne)
  refine Filter.mem_of_superset hmem fun x hx ↦ hγ ?_
  rw [Set.mem_ofPred_eq, sub_zero, hz_val] at hx
  rw [Set.mem_ofPred_eq, ← MonoidWithZeroHom.ValueGroup₀.embedding_strictMono.lt_iff_lt,
    Valuation.embedding_restrict]
  change Valued.v (f x) < γVal
  rw [hf_val]
  have hx_lt1 : Valued.v x < 1 := lt_of_lt_of_le hx (min_le_right _ _)
  have hx_ltγ : Valued.v x < γVal := lt_of_lt_of_le hx (min_le_left _ _)
  exact lt_of_le_of_lt (pow_le_of_le_one _root_.zero_le hx_lt1.le he_pos.ne') hx_ltγ

private noncomputable def completionMapOfLiesOver
    {K F : Type*} [Field K] [NumberField K] [Field F] [NumberField F] [Algebra K F]
    (v : HeightOneSpectrum (𝓞 K)) (w : HeightOneSpectrum (𝓞 F)) [w.asIdeal.LiesOver v.asIdeal] :
    v.adicCompletion K →+* w.adicCompletion F :=
  (UniformSpace.Completion.extensionHom
    (((algebraMap F (w.adicCompletion F)).comp (algebraMap K F)).comp
      (WithVal.equiv (v.valuation K)).toRingHom)
    (completionMap_continuous_aux v w)).comp
    (HeightOneSpectrum.adicCompletion.equiv K v).toRingHom

private lemma completionMapOfLiesOver_continuous
    {K F : Type*} [Field K] [NumberField K] [Field F] [NumberField F] [Algebra K F]
    (v : HeightOneSpectrum (𝓞 K)) (w : HeightOneSpectrum (𝓞 F)) [w.asIdeal.LiesOver v.asIdeal] :
    Continuous (completionMapOfLiesOver v w) :=
  (UniformSpace.Completion.continuous_extension).comp
    (HeightOneSpectrum.adicCompletion.continuous_toCompletion K v)

private lemma completionMapOfLiesOver_algebraMap
    {K F : Type*} [Field K] [NumberField K] [Field F] [NumberField F] [Algebra K F]
    (v : HeightOneSpectrum (𝓞 K)) (w : HeightOneSpectrum (𝓞 F)) [w.asIdeal.LiesOver v.asIdeal]
    (x : K) :
    completionMapOfLiesOver v w (algebraMap K (v.adicCompletion K) x) =
      algebraMap F (w.adicCompletion F) (algebraMap K F x) := by
  let f := (((algebraMap F (w.adicCompletion F)).comp (algebraMap K F)).comp
    (WithVal.equiv (v.valuation K)).toRingHom)
  change UniformSpace.Completion.extensionHom f (completionMap_continuous_aux v w)
    (((WithVal.equiv (v.valuation K)).symm x : WithVal (v.valuation K)) :
      (v.valuation K).Completion) = _
  rw [UniformSpace.Completion.extensionHom_coe]
  simp [f]

private lemma completionMapOfLiesOver_valued
    {K F : Type*} [Field K] [NumberField K] [Field F] [NumberField F] [Algebra K F]
    (v : HeightOneSpectrum (𝓞 K)) (w : HeightOneSpectrum (𝓞 F)) [w.asIdeal.LiesOver v.asIdeal]
    (x : v.adicCompletion K) :
    Valued.v (completionMapOfLiesOver v w x) =
      (Valued.v x) ^ (w.asIdeal.ramificationIdx (𝓞 K)) := by
  have hF_fin : Module.Finite (𝓞 K) (𝓞 F) :=
    Module.Finite.of_restrictScalars_finite ℤ (𝓞 K) (𝓞 F)
  have he_pos : 0 < w.asIdeal.ramificationIdx (𝓞 K) := Ideal.ramificationIdx_pos w.asIdeal (𝓞 K)
  by_cases hx : x = 0
  · subst hx; simp [zero_pow he_pos.ne']
  · have hix : completionMapOfLiesOver v w x ≠ 0 :=
      fun h ↦ hx ((completionMapOfLiesOver v w).injective (by simpa using h))
    have hvx : Valued.v x ≠ 0 := (Valuation.ne_zero_iff _).mpr hx
    have hvix : Valued.v (completionMapOfLiesOver v w x) ≠ 0 := (Valuation.ne_zero_iff _).mpr hix
    have hball1 : {y : v.adicCompletion K | Valued.v (y - x) < Valued.v x} ∈ nhds x :=
      valued_ball_mem_nhds x x hvx
    have hball2 : {y : v.adicCompletion K |
        Valued.v (completionMapOfLiesOver v w y - completionMapOfLiesOver v w x) <
          Valued.v (completionMapOfLiesOver v w x)} ∈ nhds x :=
      (completionMapOfLiesOver_continuous v w).continuousAt
        (valued_ball_mem_nhds (completionMapOfLiesOver v w x) (completionMapOfLiesOver v w x) hvix)
    obtain ⟨_, ⟨h1, h2⟩, a, rfl⟩ :=
      mem_closure_iff_nhds.mp (v.denseRange_algebraMap (K := K) x) _ (Filter.inter_mem hball1 hball2)
    rw [Set.mem_ofPred_eq] at h1 h2
    have hax : Valued.v (algebraMap K (v.adicCompletion K) a) = Valued.v x := by
      have hsplit : algebraMap K (v.adicCompletion K) a =
          (algebraMap K (v.adicCompletion K) a - x) + x := by ring
      rw [hsplit]
      exact Valuation.map_add_eq_of_lt_right _ h1
    have hiax : Valued.v (completionMapOfLiesOver v w (algebraMap K (v.adicCompletion K) a)) =
        Valued.v (completionMapOfLiesOver v w x) := by
      have hsplit : completionMapOfLiesOver v w (algebraMap K (v.adicCompletion K) a) =
          (completionMapOfLiesOver v w (algebraMap K (v.adicCompletion K) a) -
            completionMapOfLiesOver v w x) + completionMapOfLiesOver v w x := by ring
      rw [hsplit]
      exact Valuation.map_add_eq_of_lt_right _ h2
    rw [← hiax, ← hax, completionMapOfLiesOver_algebraMap,
      HeightOneSpectrum.algebraMap_adicCompletion, HeightOneSpectrum.algebraMap_adicCompletion,
      Function.comp_apply, Function.comp_apply, Algebra.algebraMap_self, Algebra.algebraMap_self,
      RingHom.id_apply, RingHom.id_apply,
      w.valuedAdicCompletion_eq_valuation', v.valuedAdicCompletion_eq_valuation',
      valuation_algebraMap_of_liesOver v w]

private noncomputable def completionIntMapOfLiesOver
    {K F : Type*} [Field K] [NumberField K] [Field F] [NumberField F] [Algebra K F]
    (v : HeightOneSpectrum (𝓞 K)) (w : HeightOneSpectrum (𝓞 F)) [w.asIdeal.LiesOver v.asIdeal] :
    v.adicCompletionIntegers K →+* w.adicCompletionIntegers F where
  toFun r := ⟨completionMapOfLiesOver v w r.1, by
    rw [HeightOneSpectrum.mem_adicCompletionIntegers, completionMapOfLiesOver_valued]
    exact pow_le_one₀ _root_.zero_le r.2⟩
  map_one' := Subtype.ext (map_one _)
  map_mul' _ _ := Subtype.ext (map_mul _ _ _)
  map_zero' := Subtype.ext (map_zero _)
  map_add' _ _ := Subtype.ext (map_add _ _ _)

private lemma completionIntMapOfLiesOver_isLocalHom
    {K F : Type*} [Field K] [NumberField K] [Field F] [NumberField F] [Algebra K F]
    (v : HeightOneSpectrum (𝓞 K)) (w : HeightOneSpectrum (𝓞 F)) [w.asIdeal.LiesOver v.asIdeal] :
    IsLocalHom (completionIntMapOfLiesOver v w) where
  map_nonunit r hr := by
    have hF_fin : Module.Finite (𝓞 K) (𝓞 F) :=
      Module.Finite.of_restrictScalars_finite ℤ (𝓞 K) (𝓞 F)
    have he_pos : 0 < w.asIdeal.ramificationIdx (𝓞 K) := Ideal.ramificationIdx_pos w.asIdeal (𝓞 K)
    rw [HeightOneSpectrum.adicCompletionIntegers.isUnit_iff_valued_eq_one] at hr ⊢
    change Valued.v (completionMapOfLiesOver v w r.1) = 1 at hr
    rw [completionMapOfLiesOver_valued] at hr
    by_contra hne
    have hlt : Valued.v r.1 < 1 := lt_of_le_of_ne r.2 hne
    have hpow_lt : (Valued.v r.1) ^ (w.asIdeal.ramificationIdx (𝓞 K)) < 1 :=
      lt_of_le_of_lt (pow_le_of_le_one _root_.zero_le r.2 he_pos.ne') hlt
    exact hpow_lt.ne hr

private noncomputable def adicCompletionIntegers_residueFieldEquiv
    {K : Type*} [Field K] [NumberField K] (v : HeightOneSpectrum (𝓞 K)) :
    (𝓞 K ⧸ v.asIdeal) ≃+* IsLocalRing.ResidueField (v.adicCompletionIntegers K) :=
  adicCompletionIntegers_residueEquiv v

private lemma completionResidue_finrank_and_card
    {K F : Type*} [Field K] [NumberField K] [Field F] [NumberField F] [Algebra K F]
    (v : HeightOneSpectrum (𝓞 K)) (w : HeightOneSpectrum (𝓞 F)) [w.asIdeal.LiesOver v.asIdeal] :
    let _ : IsLocalHom (completionIntMapOfLiesOver v w) := completionIntMapOfLiesOver_isLocalHom v w
    let _ : Algebra (IsLocalRing.ResidueField (v.adicCompletionIntegers K))
        (IsLocalRing.ResidueField (w.adicCompletionIntegers F)) :=
      (IsLocalRing.ResidueField.map (completionIntMapOfLiesOver v w)).toAlgebra
    Module.finrank (IsLocalRing.ResidueField (v.adicCompletionIntegers K))
        (IsLocalRing.ResidueField (w.adicCompletionIntegers F)) =
      w.asIdeal.inertiaDeg (𝓞 K) ∧
    Nat.card (IsLocalRing.ResidueField (w.adicCompletionIntegers F)) =
      Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers K)) ^
        (w.asIdeal.inertiaDeg (𝓞 K)) := by
  let _ : IsLocalHom (completionIntMapOfLiesOver v w) := completionIntMapOfLiesOver_isLocalHom v w
  let _ : Algebra (IsLocalRing.ResidueField (v.adicCompletionIntegers K))
      (IsLocalRing.ResidueField (w.adicCompletionIntegers F)) :=
    (IsLocalRing.ResidueField.map (completionIntMapOfLiesOver v w)).toAlgebra
  have hv_max : v.asIdeal.IsMaximal := v.isMaximal
  have hw_max : w.asIdeal.IsMaximal := w.isMaximal
  have hcomm : (algebraMap (IsLocalRing.ResidueField (v.adicCompletionIntegers K))
        (IsLocalRing.ResidueField (w.adicCompletionIntegers F))).comp
      (adicCompletionIntegers_residueFieldEquiv v).toRingHom =
      (adicCompletionIntegers_residueFieldEquiv w).toRingHom.comp
        (algebraMap (𝓞 K ⧸ v.asIdeal) (𝓞 F ⧸ w.asIdeal)) := by
    ext a
    change Ideal.Quotient.mk (IsLocalRing.maximalIdeal (w.adicCompletionIntegers F))
        (completionIntMapOfLiesOver v w (algebraMap (𝓞 K) (v.adicCompletionIntegers K) a)) =
      Ideal.Quotient.mk (IsLocalRing.maximalIdeal (w.adicCompletionIntegers F))
        (algebraMap (𝓞 F) (w.adicCompletionIntegers F) (algebraMap (𝓞 K) (𝓞 F) a))
    congr 1
    apply Subtype.ext
    change completionMapOfLiesOver v w (algebraMap (𝓞 K) (v.adicCompletion K) a) =
      algebraMap (𝓞 F) (w.adicCompletion F) (algebraMap (𝓞 K) (𝓞 F) a)
    rw [IsScalarTower.algebraMap_apply (𝓞 K) K (v.adicCompletion K),
      completionMapOfLiesOver_algebraMap,
      IsScalarTower.algebraMap_apply (𝓞 F) F (w.adicCompletion F),
      ← IsScalarTower.algebraMap_apply (𝓞 K) (𝓞 F) F,
      IsScalarTower.algebraMap_apply (𝓞 K) K F]
  have hfr : Module.finrank (IsLocalRing.ResidueField (v.adicCompletionIntegers K))
      (IsLocalRing.ResidueField (w.adicCompletionIntegers F)) = w.asIdeal.inertiaDeg (𝓞 K) := by
    rw [Ideal.inertiaDeg_eq_of_isMaximal v.asIdeal w.asIdeal]
    exact (Algebra.finrank_eq_of_equiv_equiv (adicCompletionIntegers_residueFieldEquiv v)
      (adicCompletionIntegers_residueFieldEquiv w) hcomm).symm
  refine ⟨hfr, ?_⟩
  have hfin_v : Finite (IsLocalRing.ResidueField (v.adicCompletionIntegers K)) :=
    adicCompletionIntegers_finite_residue v
  have hfin_w : Finite (IsLocalRing.ResidueField (w.adicCompletionIntegers F)) :=
    adicCompletionIntegers_finite_residue w
  let _ : Fintype (IsLocalRing.ResidueField (v.adicCompletionIntegers K)) := Fintype.ofFinite _
  let _ : Fintype (IsLocalRing.ResidueField (w.adicCompletionIntegers F)) := Fintype.ofFinite _
  have hfd : FiniteDimensional (IsLocalRing.ResidueField (v.adicCompletionIntegers K))
      (IsLocalRing.ResidueField (w.adicCompletionIntegers F)) :=
    Module.Finite.of_finite
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ← hfr]
  exact Module.card_eq_pow_finrank (K := IsLocalRing.ResidueField (v.adicCompletionIntegers K))
    (V := IsLocalRing.ResidueField (w.adicCompletionIntegers F))

private lemma completionResidue_surj_of_inertiaDeg_one
    {K F : Type*} [Field K] [NumberField K] [Field F] [NumberField F] [Algebra K F]
    (v : HeightOneSpectrum (𝓞 K)) (w : HeightOneSpectrum (𝓞 F)) [w.asIdeal.LiesOver v.asIdeal]
    (hf1 : w.asIdeal.inertiaDeg (𝓞 K) = 1) :
    let _ : IsLocalHom (completionIntMapOfLiesOver v w) := completionIntMapOfLiesOver_isLocalHom v w
    Function.Surjective (IsLocalRing.ResidueField.map (completionIntMapOfLiesOver v w)) := by
  let _ : IsLocalHom (completionIntMapOfLiesOver v w) := completionIntMapOfLiesOver_isLocalHom v w
  have hcard := (completionResidue_finrank_and_card v w).2
  rw [hf1, pow_one] at hcard
  have hfin_v : Finite (IsLocalRing.ResidueField (v.adicCompletionIntegers K)) :=
    adicCompletionIntegers_finite_residue v
  have hfin_w : Finite (IsLocalRing.ResidueField (w.adicCompletionIntegers F)) :=
    adicCompletionIntegers_finite_residue w
  let _ : Fintype (IsLocalRing.ResidueField (v.adicCompletionIntegers K)) := Fintype.ofFinite _
  let _ : Fintype (IsLocalRing.ResidueField (w.adicCompletionIntegers F)) := Fintype.ofFinite _
  have hcard' : Fintype.card (IsLocalRing.ResidueField (v.adicCompletionIntegers K)) =
      Fintype.card (IsLocalRing.ResidueField (w.adicCompletionIntegers F)) := by
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, hcard]
  exact (Fintype.bijective_iff_injective_and_card _).mpr
    ⟨(IsLocalRing.ResidueField.map (completionIntMapOfLiesOver v w)).injective, hcard'⟩ |>.2

private lemma completionMap_bijective_of_ef_one
    {K F : Type*} [Field K] [NumberField K] [Field F] [NumberField F] [Algebra K F]
    (v : HeightOneSpectrum (𝓞 K)) (w : HeightOneSpectrum (𝓞 F)) [w.asIdeal.LiesOver v.asIdeal]
    (he1 : w.asIdeal.ramificationIdx (𝓞 K) = 1) (hf1 : w.asIdeal.inertiaDeg (𝓞 K) = 1) :
    Function.Bijective (completionIntMapOfLiesOver v w) ∧
    Function.Bijective (completionMapOfLiesOver v w) := by
  let Rv := v.adicCompletionIntegers K
  let Rw := w.adicCompletionIntegers F
  let Kv := v.adicCompletion K
  let Fw := w.adicCompletion F
  let ι := completionMapOfLiesOver v w
  let ιR := completionIntMapOfLiesOver v w
  let _ : IsLocalHom ιR := completionIntMapOfLiesOver_isLocalHom v w
  have hinj : Function.Injective ι := ι.injective
  have hinjR : Function.Injective ιR := fun a b hab ↦
    Subtype.ext (hinj (congrArg Subtype.val hab))
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible Rv
  have hϖ_ne : ϖ ≠ 0 := hϖ.ne_zero
  have hm_v : IsLocalRing.maximalIdeal Rv = Ideal.span {ϖ} := hϖ.maximalIdeal_eq
  have hϖ_val : Valued.v (ϖ : Kv) = WithZero.exp (-1 : ℤ) := by
    have h1 := (mem_maxIdeal_pow_iff_valued_le v ϖ 1).mp (by
      rw [pow_one, hm_v]; exact Ideal.subset_span rfl)
    have h2 : ¬ Valued.v (ϖ : Kv) ≤ WithZero.exp (-(2 : ℕ) : ℤ) := by
      intro hle
      have hmem := (mem_maxIdeal_pow_iff_valued_le v ϖ 2).mpr hle
      rw [hm_v, Ideal.span_singleton_pow, Ideal.mem_span_singleton] at hmem
      obtain ⟨c, hc⟩ := hmem
      have hc1 : ϖ * (ϖ * c) = ϖ * 1 := by
        calc ϖ * (ϖ * c) = ϖ ^ 2 * c := by ring
          _ = ϖ := hc.symm
          _ = ϖ * 1 := (mul_one _).symm
      have hu : IsUnit ϖ := IsUnit.of_mul_eq_one c (mul_left_cancel₀ hϖ_ne hc1)
      exact hϖ.not_isUnit hu
    have hne0 : Valued.v (ϖ : Kv) ≠ 0 := (Valuation.ne_zero_iff _).mpr (fun h ↦ hϖ_ne (Subtype.ext h))
    obtain ⟨k0, hk0⟩ := WithZero.ne_zero_iff_exists.mp hne0
    let k : ℤ := Multiplicative.toAdd k0
    have hk : WithZero.exp k = Valued.v (ϖ : Kv) := hk0
    rw [← hk] at h1 h2
    have hk1 : k ≤ -1 := WithZero.exp_le_exp.mp h1
    have hk2 : ¬ k ≤ -2 := fun h ↦ h2 (WithZero.exp_le_exp.mpr h)
    have hkeq : k = -1 := by omega
    rw [← hk, hkeq]
  have hιϖ_val : Valued.v ((ιR ϖ : Rw) : Fw) = WithZero.exp (-1 : ℤ) := by
    change Valued.v (ι (ϖ : Kv)) = _
    rw [completionMapOfLiesOver_valued v w, he1, pow_one, hϖ_val]
  have hιϖ_irr : Irreducible (ιR ϖ) := by
    rw [IsDiscreteValuationRing.irreducible_iff_uniformizer]
    ext z
    rw [Ideal.mem_span_singleton]
    constructor
    · intro hz
      have hz_lt : Valued.v (z : Fw) < 1 :=
        (Valuation.mem_maximalIdeal_iff (v := (Valued.v : Valuation Fw ℤᵐ⁰))).mp hz
      have hz_le : Valued.v (z : Fw) ≤ WithZero.exp (-1 : ℤ) := by
        have hmem1 : z ∈ (IsLocalRing.maximalIdeal Rw) ^ 1 := by rwa [pow_one]
        exact (mem_maxIdeal_pow_iff_valued_le w z 1).mp hmem1
      have hne : ((ιR ϖ : Rw) : Fw) ≠ 0 := fun h ↦ hϖ_ne (hinjR (Subtype.ext (by simpa using h)))
      have hq : Valued.v ((z : Fw) / ((ιR ϖ : Rw) : Fw)) ≤ 1 := by
        rw [map_div₀, hιϖ_val]
        exact div_le_one_of_le₀ hz_le _root_.zero_le
      refine ⟨⟨(z : Fw) / ((ιR ϖ : Rw) : Fw), hq⟩, Subtype.ext ?_⟩
      change (z : Fw) = ((ιR ϖ : Rw) : Fw) * ((z : Fw) / ((ιR ϖ : Rw) : Fw))
      field_simp [hne]
    · rintro ⟨c, rfl⟩
      refine (Valuation.mem_maximalIdeal_iff (v := (Valued.v : Valuation Fw ℤᵐ⁰))).mpr ?_
      change Valued.v (((ιR ϖ : Rw) : Fw) * (c : Fw)) < 1
      rw [map_mul, hιϖ_val]
      refine lt_of_le_of_lt (mul_le_of_le_one_right _root_.zero_le c.2) ?_
      rw [← WithZero.exp_zero]; exact WithZero.exp_lt_exp.mpr (by omega)
  have hm_w : IsLocalRing.maximalIdeal Rw = Ideal.span {ιR ϖ} := hιϖ_irr.maximalIdeal_eq
  have hstep : ∀ r : Rw, ∃ (a : Rv) (r' : Rw), r - ιR a = ιR ϖ * r' := by
    intro r
    obtain ⟨q, hq⟩ := completionResidue_surj_of_inertiaDeg_one v w hf1 (IsLocalRing.residue Rw r)
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective q
    have hdiff : r - ιR a ∈ IsLocalRing.maximalIdeal Rw := by
      have h0 : IsLocalRing.residue Rw (r - ιR a) = 0 := by
        rw [map_sub, sub_eq_zero]
        exact hq.symm
      exact (IsLocalRing.residue_eq_zero_iff (r - ιR a)).mp h0
    rw [hm_w, Ideal.mem_span_singleton] at hdiff
    obtain ⟨r', hr'⟩ := hdiff
    exact ⟨a, r', hr'⟩
  have hsurjR : Function.Surjective ιR := by
    intro y
    let seq : ℕ → Rv × Rw := Nat.rec (0, y) fun n p ↦
      let a := (hstep p.2).choose
      let r' := (hstep p.2).choose_spec.choose
      (p.1 + a * ϖ ^ n, r')
    have hseq : ∀ n, y - ιR (seq n).1 = (ιR ϖ) ^ n * (seq n).2 := by
      intro n
      induction n with
      | zero => simp [seq]
      | succ n ih =>
        dsimp only [seq]
        set p := seq n
        set a := (hstep p.2).choose
        set r' := (hstep p.2).choose_spec.choose
        have hspec : p.2 - ιR a = ιR ϖ * r' := (hstep p.2).choose_spec.choose_spec
        rw [map_add, map_mul, map_pow]
        calc y - (ιR p.1 + ιR a * ιR ϖ ^ n) = (y - ιR p.1) - ιR ϖ ^ n * ιR a := by ring
          _ = ιR ϖ ^ n * p.2 - ιR ϖ ^ n * ιR a := by rw [ih]
          _ = ιR ϖ ^ n * (p.2 - ιR a) := by ring
          _ = ιR ϖ ^ n * (ιR ϖ * r') := by rw [hspec]
          _ = ιR ϖ ^ (n + 1) * r' := by ring
    have hu_cauchy : ∀ n, (seq (n + 1)).1 - (seq n).1 ∈ (IsLocalRing.maximalIdeal Rv) ^ n := by
      intro n
      dsimp only [seq]
      rw [hm_v, Ideal.span_singleton_pow, Ideal.mem_span_singleton]
      exact ⟨(hstep (seq n).2).choose, by ring⟩
    obtain ⟨x, hx⟩ := adicCompletionIntegers_complete v (fun n ↦ (seq n).1) hu_cauchy
    refine ⟨x, ?_⟩
    have hmem_all : ∀ n, y - ιR x ∈ (IsLocalRing.maximalIdeal Rw) ^ n := by
      intro n
      rw [hm_w, Ideal.span_singleton_pow, Ideal.mem_span_singleton]
      have hxn := hx n
      rw [hm_v, Ideal.span_singleton_pow, Ideal.mem_span_singleton] at hxn
      obtain ⟨c, hc⟩ := hxn
      refine ⟨(seq n).2 - ιR c, ?_⟩
      calc y - ιR x = (y - ιR (seq n).1) - ιR (x - (seq n).1) := by rw [map_sub]; ring
        _ = ιR ϖ ^ n * (seq n).2 - ιR (ϖ ^ n * c) := by rw [hseq n, hc]
        _ = ιR ϖ ^ n * ((seq n).2 - ιR c) := by rw [map_mul, map_pow]; ring
    have hzero : y - ιR x = 0 := dvr_hausdorff hmem_all
    exact (sub_eq_zero.mp hzero).symm
  refine ⟨⟨hinjR, hsurjR⟩, ⟨hinj, ?_⟩⟩
  intro z
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := Rw) z
  obtain ⟨a0, rfl⟩ := hsurjR a
  obtain ⟨b0, rfl⟩ := hsurjR b
  refine ⟨(a0 : Kv) / (b0 : Kv), ?_⟩
  rw [map_div₀]
  rfl

private lemma adicCompletionIntegers_uniformizer_val
    {K : Type*} [Field K] [NumberField K] (v : HeightOneSpectrum (𝓞 K))
    {ϖ : v.adicCompletionIntegers K} (hϖ : Irreducible ϖ) :
    Valued.v (ϖ : v.adicCompletion K) = WithZero.exp (-1 : ℤ) := by
  let Rv := v.adicCompletionIntegers K
  let Kv := v.adicCompletion K
  rw [← valued_eq_maxIdeal_valuation v (ϖ : Kv)]
  change (IsDiscreteValuationRing.maximalIdeal Rv).valuation Kv (algebraMap Rv Kv ϖ) = _
  rw [HeightOneSpectrum.valuation_of_algebraMap,
    HeightOneSpectrum.intValuation_if_neg _ hϖ.ne_zero]
  have hcnt : (Associates.mk (IsDiscreteValuationRing.maximalIdeal Rv).asIdeal).count
      (Associates.mk (Ideal.span {ϖ})).factors = 1 := by
    rw [show Ideal.span {ϖ} = (IsDiscreteValuationRing.maximalIdeal Rv).asIdeal from
      hϖ.maximalIdeal_eq.symm]
    exact Associates.count_self (IsDiscreteValuationRing.maximalIdeal Rv).associates_irreducible
  rw [hcnt]
  rfl

private lemma completion_step_of_ef_two
    {K F : Type*} [Field K] [NumberField K] [Field F] [NumberField F] [Algebra K F]
    (v : HeightOneSpectrum (𝓞 K)) (w : HeightOneSpectrum (𝓞 F)) [w.asIdeal.LiesOver v.asIdeal]
    (hef : w.asIdeal.ramificationIdx (𝓞 K) * w.asIdeal.inertiaDeg (𝓞 K) = 2)
    (ϖ : v.adicCompletionIntegers K) (hϖ : Irreducible ϖ) :
    ∃ α : w.adicCompletionIntegers F, ∀ r : w.adicCompletionIntegers F,
      ∃ (a b : v.adicCompletionIntegers K) (r' : w.adicCompletionIntegers F),
        r - (completionIntMapOfLiesOver v w a + completionIntMapOfLiesOver v w b * α) =
          completionIntMapOfLiesOver v w ϖ * r' := by
  let Rv := v.adicCompletionIntegers K
  let Rw := w.adicCompletionIntegers F
  let Kv := v.adicCompletion K
  let Fw := w.adicCompletion F
  let ι := completionMapOfLiesOver v w
  let ιR := completionIntMapOfLiesOver v w
  let _ : IsLocalHom ιR := completionIntMapOfLiesOver_isLocalHom v w
  have hϖ_ne : ϖ ≠ 0 := hϖ.ne_zero
  have hϖ_val : Valued.v (ϖ : Kv) = WithZero.exp (-1 : ℤ) :=
    adicCompletionIntegers_uniformizer_val v hϖ
  have hιϖ_ne : ((ιR ϖ : Rw) : Fw) ≠ 0 := by
    intro h
    change ι (ϖ : Kv) = 0 at h
    exact hϖ_ne (Subtype.ext (ι.injective (by rw [ZeroMemClass.coe_zero, map_zero]; exact h)))
  have hF_fin : Module.Finite (𝓞 K) (𝓞 F) :=
    Module.Finite.of_restrictScalars_finite ℤ (𝓞 K) (𝓞 F)
  have he_pos : 0 < w.asIdeal.ramificationIdx (𝓞 K) := Ideal.ramificationIdx_pos w.asIdeal (𝓞 K)
  have hf_pos : 0 < w.asIdeal.inertiaDeg (𝓞 K) := Ideal.inertiaDeg_pos w.asIdeal (𝓞 K)
  have hcases : (w.asIdeal.ramificationIdx (𝓞 K) = 1 ∧ w.asIdeal.inertiaDeg (𝓞 K) = 2) ∨
      (w.asIdeal.ramificationIdx (𝓞 K) = 2 ∧ w.asIdeal.inertiaDeg (𝓞 K) = 1) := by
    have he_le : w.asIdeal.ramificationIdx (𝓞 K) ≤ 2 := by nlinarith
    interval_cases (w.asIdeal.ramificationIdx (𝓞 K))
    · left; exact ⟨rfl, by omega⟩
    · right; exact ⟨rfl, by omega⟩
  rcases hcases with ⟨he1, hf2⟩ | ⟨he2, hf1⟩
  · let _ : Algebra (IsLocalRing.ResidueField Rv) (IsLocalRing.ResidueField Rw) :=
      (IsLocalRing.ResidueField.map ιR).toAlgebra
    have hfr2 : Module.finrank (IsLocalRing.ResidueField Rv) (IsLocalRing.ResidueField Rw) = 2 := by
      rw [(completionResidue_finrank_and_card v w).1, hf2]
    have hnot_surj : ¬ Function.Surjective (IsLocalRing.ResidueField.map ιR) := by
      intro hsurj
      have h1 : Module.finrank (IsLocalRing.ResidueField Rv) (IsLocalRing.ResidueField Rw) = 1 := by
        let e := RingEquiv.ofBijective (IsLocalRing.ResidueField.map ιR)
          ⟨(IsLocalRing.ResidueField.map ιR).injective, hsurj⟩
        let eL : IsLocalRing.ResidueField Rv ≃ₗ[IsLocalRing.ResidueField Rv]
            IsLocalRing.ResidueField Rw :=
          { e with map_smul' := fun c x ↦ map_mul (IsLocalRing.ResidueField.map ιR) c x }
        rw [← eL.finrank_eq, Module.finrank_self]
      omega
    have hex_bar : ∃ αbar : IsLocalRing.ResidueField Rw,
        αbar ∉ Set.range (IsLocalRing.ResidueField.map ιR) := by
      by_contra hall
      apply hnot_surj
      intro z
      by_contra hz
      exact hall ⟨z, hz⟩
    obtain ⟨αbar, hαbar⟩ := hex_bar
    obtain ⟨α, hα_eq⟩ := Ideal.Quotient.mk_surjective αbar
    have hspan_res : ∀ z : IsLocalRing.ResidueField Rw,
        ∃ (c d : IsLocalRing.ResidueField Rv),
          z = IsLocalRing.ResidueField.map ιR c + IsLocalRing.ResidueField.map ιR d * αbar := by
      let S : Submodule (IsLocalRing.ResidueField Rv) (IsLocalRing.ResidueField Rw) :=
        Submodule.span (IsLocalRing.ResidueField Rv) ({1, αbar} : Set _)
      have hS_top : S = ⊤ := by
        have hfin_v : Finite (IsLocalRing.ResidueField Rv) := adicCompletionIntegers_finite_residue v
        have hfin_w : Finite (IsLocalRing.ResidueField Rw) := adicCompletionIntegers_finite_residue w
        have hfd : FiniteDimensional (IsLocalRing.ResidueField Rv) (IsLocalRing.ResidueField Rw) :=
          Module.Finite.of_finite
        apply Submodule.eq_top_of_finrank_eq
        have hle : Module.finrank (IsLocalRing.ResidueField Rv) S ≤ 2 := by
          rw [← hfr2]; exact Submodule.finrank_le S
        have hge : 2 ≤ Module.finrank (IsLocalRing.ResidueField Rv) S := by
          let v2 : Fin 2 → IsLocalRing.ResidueField Rw := ![1, αbar]
          have hli : LinearIndependent (IsLocalRing.ResidueField Rv) v2 := by
            rw [Fintype.linearIndependent_iff]
            intro g hg
            simp only [Fin.sum_univ_two, v2, Matrix.cons_val_zero, Matrix.cons_val_one,
              Algebra.smul_def, mul_one] at hg
            have hg1 : g 1 = 0 := by
              by_contra h1
              apply hαbar
              refine ⟨-(g 1)⁻¹ * g 0, ?_⟩
              have hg1' : IsLocalRing.ResidueField.map ιR (g 1) ≠ 0 :=
                fun h ↦ h1 ((IsLocalRing.ResidueField.map ιR).injective (by simpa using h))
              change IsLocalRing.ResidueField.map ιR (-(g 1)⁻¹ * g 0) = αbar
              rw [map_mul, map_neg, map_inv₀]
              have hmul : IsLocalRing.ResidueField.map ιR (g 1) * αbar =
                  -IsLocalRing.ResidueField.map ιR (g 0) := eq_neg_of_add_eq_zero_right hg
              calc -(IsLocalRing.ResidueField.map ιR (g 1))⁻¹ *
                    IsLocalRing.ResidueField.map ιR (g 0)
                  = (IsLocalRing.ResidueField.map ιR (g 1))⁻¹ *
                      (-IsLocalRing.ResidueField.map ιR (g 0)) := by ring
                _ = (IsLocalRing.ResidueField.map ιR (g 1))⁻¹ *
                      (IsLocalRing.ResidueField.map ιR (g 1) * αbar) := by rw [hmul]
                _ = αbar := inv_mul_cancel_left₀ hg1' αbar
            have hg0 : g 0 = 0 := by
              rw [hg1, map_zero, zero_mul, add_zero] at hg
              exact (IsLocalRing.ResidueField.map ιR).injective (by simpa using hg)
            intro i; fin_cases i <;> assumption
          have hleS : Submodule.span (IsLocalRing.ResidueField Rv) (Set.range v2) ≤ S := by
            rw [Submodule.span_le]
            rintro _ ⟨i, rfl⟩
            fin_cases i
            · exact Submodule.subset_span (Set.mem_insert 1 _)
            · exact Submodule.subset_span (Set.mem_insert_of_mem 1 (Set.mem_singleton αbar))
          calc 2 = Fintype.card (Fin 2) := by simp
            _ = Module.finrank (IsLocalRing.ResidueField Rv)
                  (Submodule.span (IsLocalRing.ResidueField Rv) (Set.range v2)) :=
                (finrank_span_eq_card hli).symm
            _ ≤ Module.finrank (IsLocalRing.ResidueField Rv) S := Submodule.finrank_mono hleS
        omega
      intro z
      have hz : z ∈ S := by rw [hS_top]; trivial
      rw [Submodule.mem_span_pair] at hz
      obtain ⟨c, d, hcd⟩ := hz
      refine ⟨c, d, ?_⟩
      rw [Algebra.smul_def, Algebra.smul_def, mul_one] at hcd
      exact hcd.symm
    have hιϖ_val : Valued.v ((ιR ϖ : Rw) : Fw) = WithZero.exp (-1 : ℤ) := by
      change Valued.v (ι (ϖ : Kv)) = _
      rw [completionMapOfLiesOver_valued v w, he1, pow_one, hϖ_val]
    refine ⟨α, fun r ↦ ?_⟩
    obtain ⟨c, d, hcd⟩ := hspan_res (IsLocalRing.residue Rw r)
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective c
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective d
    have hdiff : r - (ιR a + ιR b * α) ∈ IsLocalRing.maximalIdeal Rw := by
      have h0 : IsLocalRing.residue Rw (r - (ιR a + ιR b * α)) = 0 := by
        rw [map_sub, map_add, map_mul, hcd]
        have hαr : IsLocalRing.residue Rw α = αbar := hα_eq
        have ha_res : IsLocalRing.ResidueField.map ιR
            (Ideal.Quotient.mk (IsLocalRing.maximalIdeal Rv) a) = IsLocalRing.residue Rw (ιR a) :=
          IsLocalRing.ResidueField.map_residue ιR a
        have hb_res : IsLocalRing.ResidueField.map ιR
            (Ideal.Quotient.mk (IsLocalRing.maximalIdeal Rv) b) = IsLocalRing.residue Rw (ιR b) :=
          IsLocalRing.ResidueField.map_residue ιR b
        rw [hαr, ha_res, hb_res]; ring
      exact (IsLocalRing.residue_eq_zero_iff _).mp h0
    have hdiff_le : Valued.v ((r - (ιR a + ιR b * α) : Rw) : Fw) ≤ WithZero.exp (-1 : ℤ) :=
      (mem_maxIdeal_pow_iff_valued_le w (r - (ιR a + ιR b * α)) 1).mp (by rwa [pow_one])
    have hq_le : Valued.v (((r - (ιR a + ιR b * α) : Rw) : Fw) / ((ιR ϖ : Rw) : Fw)) ≤ 1 := by
      rw [map_div₀, hιϖ_val]
      exact div_le_one_of_le₀ hdiff_le _root_.zero_le
    refine ⟨a, b, ⟨_, hq_le⟩, Subtype.ext ?_⟩
    change ((r - (ιR a + ιR b * α) : Rw) : Fw) =
      ((ιR ϖ : Rw) : Fw) * (((r - (ιR a + ιR b * α) : Rw) : Fw) / ((ιR ϖ : Rw) : Fw))
    field_simp [hιϖ_ne]
  · obtain ⟨α, hα⟩ := IsDiscreteValuationRing.exists_irreducible Rw
    have hm_w : IsLocalRing.maximalIdeal Rw = Ideal.span {α} := hα.maximalIdeal_eq
    have hα_val : Valued.v (α : Fw) = WithZero.exp (-1 : ℤ) :=
      adicCompletionIntegers_uniformizer_val w hα
    have hιϖ_val : Valued.v ((ιR ϖ : Rw) : Fw) = WithZero.exp (-2 : ℤ) := by
      change Valued.v (ι (ϖ : Kv)) = _
      rw [completionMapOfLiesOver_valued v w, he2, hϖ_val, ← WithZero.exp_nsmul]
      simp
    have hres1 : ∀ z : Rw, ∃ (a : Rv) (z' : Rw), z - ιR a = α * z' := by
      intro z
      obtain ⟨q, hq⟩ := completionResidue_surj_of_inertiaDeg_one v w hf1 (IsLocalRing.residue Rw z)
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective q
      have hdiff : z - ιR a ∈ IsLocalRing.maximalIdeal Rw := by
        have h0 : IsLocalRing.residue Rw (z - ιR a) = 0 := by
          rw [map_sub, sub_eq_zero]; exact hq.symm
        exact (IsLocalRing.residue_eq_zero_iff _).mp h0
      rw [hm_w, Ideal.mem_span_singleton] at hdiff
      obtain ⟨z', hz'⟩ := hdiff
      exact ⟨a, z', hz'⟩
    refine ⟨α, fun r ↦ ?_⟩
    obtain ⟨a, z1, hz1⟩ := hres1 r
    obtain ⟨b, z2, hz2⟩ := hres1 z1
    have hdiff_eq : r - (ιR a + ιR b * α) = α ^ 2 * z2 := by
      calc r - (ιR a + ιR b * α) = (r - ιR a) - α * ιR b := by ring
        _ = α * (z1 - ιR b) := by rw [hz1]; ring
        _ = α * (α * z2) := by rw [hz2]
        _ = α ^ 2 * z2 := by ring
    have hq_le : Valued.v (((α ^ 2 * z2 : Rw) : Fw) / ((ιR ϖ : Rw) : Fw)) ≤ 1 := by
      change Valued.v (((α : Fw) ^ 2 * (z2 : Fw)) / ((ιR ϖ : Rw) : Fw)) ≤ 1
      rw [map_div₀, map_mul, map_pow, hα_val, hιϖ_val, ← WithZero.exp_nsmul]
      simp only [nsmul_eq_mul, Nat.cast_ofNat, mul_neg, mul_one]
      exact div_le_one_of_le₀ (mul_le_of_le_one_right _root_.zero_le z2.2) _root_.zero_le
    refine ⟨a, b, ⟨_, hq_le⟩, Subtype.ext ?_⟩
    rw [hdiff_eq]
    change ((α ^ 2 * z2 : Rw) : Fw) =
      ((ιR ϖ : Rw) : Fw) * (((α ^ 2 * z2 : Rw) : Fw) / ((ιR ϖ : Rw) : Fw))
    field_simp [hιϖ_ne]

private lemma dvr_span_pair_of_step
    {Rv Rw : Type*} [CommRing Rv] [IsDomain Rv] [IsDiscreteValuationRing Rv]
    [CommRing Rw] [IsDomain Rw] [IsDiscreteValuationRing Rw]
    (ιR : Rv →+* Rw) (ϖ : Rv) (hϖ : Irreducible ϖ)
    (hιϖ_mem : ιR ϖ ∈ IsLocalRing.maximalIdeal Rw)
    (hcomp : ∀ (u : ℕ → Rv),
      (∀ n, u (n + 1) - u n ∈ (IsLocalRing.maximalIdeal Rv) ^ n) →
        ∃ x : Rv, ∀ n, x - u n ∈ (IsLocalRing.maximalIdeal Rv) ^ n)
    (α : Rw) (hstep : ∀ r : Rw, ∃ (a b : Rv) (r' : Rw), r - (ιR a + ιR b * α) = ιR ϖ * r')
    (y : Rw) :
    ∃ a b : Rv, y = ιR a + ιR b * α := by
  have hm_v : IsLocalRing.maximalIdeal Rv = Ideal.span {ϖ} := hϖ.maximalIdeal_eq
  let pickA : Rw → Rv := fun r ↦ (hstep r).choose
  let pickB : Rw → Rv := fun r ↦ (hstep r).choose_spec.choose
  let pickR : Rw → Rw := fun r ↦ (hstep r).choose_spec.choose_spec.choose
  have hpick : ∀ r : Rw, r - (ιR (pickA r) + ιR (pickB r) * α) = ιR ϖ * pickR r :=
    fun r ↦ (hstep r).choose_spec.choose_spec.choose_spec
  let seq : ℕ → Rv × Rv × Rw := Nat.rec (0, 0, y) fun n t ↦
    (t.1 + pickA t.2.2 * ϖ ^ n, t.2.1 + pickB t.2.2 * ϖ ^ n, pickR t.2.2)
  have hseq : ∀ n, y - (ιR (seq n).1 + ιR (seq n).2.1 * α) = (ιR ϖ) ^ n * (seq n).2.2 := by
    intro n
    induction n with
    | zero => simp [seq]
    | succ n ih =>
      change y - (ιR ((seq n).1 + pickA (seq n).2.2 * ϖ ^ n) +
          ιR ((seq n).2.1 + pickB (seq n).2.2 * ϖ ^ n) * α) =
        (ιR ϖ) ^ (n + 1) * pickR (seq n).2.2
      rw [map_add, map_add, map_mul, map_mul, map_pow]
      calc y - (ιR (seq n).1 + ιR (pickA (seq n).2.2) * ιR ϖ ^ n +
              (ιR (seq n).2.1 + ιR (pickB (seq n).2.2) * ιR ϖ ^ n) * α)
          = (y - (ιR (seq n).1 + ιR (seq n).2.1 * α)) -
              ιR ϖ ^ n * (ιR (pickA (seq n).2.2) + ιR (pickB (seq n).2.2) * α) := by ring
        _ = ιR ϖ ^ n * (seq n).2.2 -
              ιR ϖ ^ n * (ιR (pickA (seq n).2.2) + ιR (pickB (seq n).2.2) * α) := by rw [ih]
        _ = ιR ϖ ^ n * ((seq n).2.2 -
              (ιR (pickA (seq n).2.2) + ιR (pickB (seq n).2.2) * α)) := by ring
        _ = ιR ϖ ^ n * (ιR ϖ * pickR (seq n).2.2) := by rw [hpick]
        _ = ιR ϖ ^ (n + 1) * pickR (seq n).2.2 := by ring
  have hu_c : ∀ n, (seq (n + 1)).1 - (seq n).1 ∈ (IsLocalRing.maximalIdeal Rv) ^ n := by
    intro n
    change ((seq n).1 + pickA (seq n).2.2 * ϖ ^ n) - (seq n).1 ∈ (IsLocalRing.maximalIdeal Rv) ^ n
    rw [hm_v, Ideal.span_singleton_pow, Ideal.mem_span_singleton]
    exact ⟨pickA (seq n).2.2, by ring⟩
  have hv_c : ∀ n, (seq (n + 1)).2.1 - (seq n).2.1 ∈ (IsLocalRing.maximalIdeal Rv) ^ n := by
    intro n
    change ((seq n).2.1 + pickB (seq n).2.2 * ϖ ^ n) - (seq n).2.1 ∈ (IsLocalRing.maximalIdeal Rv) ^ n
    rw [hm_v, Ideal.span_singleton_pow, Ideal.mem_span_singleton]
    exact ⟨pickB (seq n).2.2, by ring⟩
  obtain ⟨a, ha⟩ := hcomp (fun n ↦ (seq n).1) hu_c
  obtain ⟨b, hb⟩ := hcomp (fun n ↦ (seq n).2.1) hv_c
  refine ⟨a, b, ?_⟩
  have hmem_all : ∀ n, y - (ιR a + ιR b * α) ∈ (IsLocalRing.maximalIdeal Rw) ^ n := by
    intro n
    have han := ha n; have hbn := hb n
    rw [hm_v, Ideal.span_singleton_pow, Ideal.mem_span_singleton] at han hbn
    obtain ⟨ca, hca⟩ := han; obtain ⟨cb, hcb⟩ := hbn
    have hpow_mem : (ιR ϖ) ^ n ∈ (IsLocalRing.maximalIdeal Rw) ^ n :=
      Ideal.pow_mem_pow hιϖ_mem n
    have hfact : y - (ιR a + ιR b * α) = (ιR ϖ) ^ n * ((seq n).2.2 - ιR ca - ιR cb * α) := by
      calc y - (ιR a + ιR b * α)
          = (y - (ιR (seq n).1 + ιR (seq n).2.1 * α)) -
              ιR (a - (seq n).1) - ιR (b - (seq n).2.1) * α := by
            rw [map_sub, map_sub]; ring
        _ = ιR ϖ ^ n * (seq n).2.2 - ιR (ϖ ^ n * ca) - ιR (ϖ ^ n * cb) * α := by
            rw [hseq n, hca, hcb]
        _ = ιR ϖ ^ n * ((seq n).2.2 - ιR ca - ιR cb * α) := by
            rw [map_mul, map_mul, map_pow]; ring
    rw [hfact]
    exact Ideal.mul_mem_right _ _ hpow_mem
  exact sub_eq_zero.mp (dvr_hausdorff hmem_all)

private lemma completion_finrank_le_two
    {K F : Type*} [Field K] [NumberField K] [Field F] [NumberField F] [Algebra K F]
    (v : HeightOneSpectrum (𝓞 K)) (w : HeightOneSpectrum (𝓞 F)) [w.asIdeal.LiesOver v.asIdeal]
    (hef : w.asIdeal.ramificationIdx (𝓞 K) * w.asIdeal.inertiaDeg (𝓞 K) = 2) :
    let _ : Algebra (v.adicCompletion K) (w.adicCompletion F) :=
      (completionMapOfLiesOver v w).toAlgebra
    FiniteDimensional (v.adicCompletion K) (w.adicCompletion F) ∧
      Module.finrank (v.adicCompletion K) (w.adicCompletion F) ≤ 2 := by
  classical
  let Rv := v.adicCompletionIntegers K
  let Rw := w.adicCompletionIntegers F
  let Kv := v.adicCompletion K
  let Fw := w.adicCompletion F
  let ι := completionMapOfLiesOver v w
  let ιR := completionIntMapOfLiesOver v w
  let _ : Algebra Kv Fw := ι.toAlgebra
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible Rv
  have hϖ_ne : ϖ ≠ 0 := hϖ.ne_zero
  have hϖ_val : Valued.v (ϖ : Kv) = WithZero.exp (-1 : ℤ) :=
    adicCompletionIntegers_uniformizer_val v hϖ
  have hιϖ_ne : ((ιR ϖ : Rw) : Fw) ≠ 0 := fun h ↦ by
    change ι (ϖ : Kv) = 0 at h
    exact hϖ_ne (Subtype.ext (ι.injective (by rw [ZeroMemClass.coe_zero, map_zero]; exact h)))
  have hιϖ_mem : ιR ϖ ∈ IsLocalRing.maximalIdeal Rw := by
    refine (Valuation.mem_maximalIdeal_iff (v := (Valued.v : Valuation Fw ℤᵐ⁰))).mpr ?_
    change Valued.v (ι (ϖ : Kv)) < 1
    rw [completionMapOfLiesOver_valued v w, hϖ_val]
    have hF_fin : Module.Finite (𝓞 K) (𝓞 F) :=
      Module.Finite.of_restrictScalars_finite ℤ (𝓞 K) (𝓞 F)
    have he_pos : 0 < w.asIdeal.ramificationIdx (𝓞 K) := Ideal.ramificationIdx_pos w.asIdeal (𝓞 K)
    rw [← WithZero.exp_nsmul, nsmul_eq_mul, mul_neg, mul_one, ← WithZero.exp_zero]
    exact WithZero.exp_lt_exp.mpr (by omega)
  obtain ⟨α, hstep⟩ := completion_step_of_ef_two v w hef ϖ hϖ
  have hspan_R : ∀ y : Rw, ∃ a b : Rv, y = ιR a + ιR b * α :=
    dvr_span_pair_of_step ιR ϖ hϖ hιϖ_mem (adicCompletionIntegers_complete v) α hstep
  have hspan_top : Submodule.span Kv ({(1 : Fw), (α : Fw)} : Set Fw) = ⊤ := by
    rw [eq_top_iff]
    intro z _
    have hexk : ∃ k : ℕ, Valued.v (((ιR ϖ : Rw) : Fw) ^ k * z) ≤ 1 := by
      by_cases hz : Valued.v z ≤ 1
      · exact ⟨0, by simpa using hz⟩
      · have hz0 : Valued.v z ≠ 0 := fun h ↦ hz (by rw [h]; exact _root_.zero_le)
        obtain ⟨kz0, hkz0⟩ := WithZero.ne_zero_iff_exists.mp hz0
        let kz : ℤ := Multiplicative.toAdd kz0
        have hkz : WithZero.exp kz = Valued.v z := hkz0
        have hkz_pos : 0 < kz := by
          have : WithZero.exp (0 : ℤ) < WithZero.exp kz := by
            rw [hkz, WithZero.exp_zero]; exact lt_of_not_ge hz
          exact WithZero.exp_lt_exp.mp this
        refine ⟨Int.toNat kz, ?_⟩
        rw [map_mul, map_pow]
        have hιϖ_le : Valued.v ((ιR ϖ : Rw) : Fw) ≤ WithZero.exp (-1 : ℤ) :=
          (mem_maxIdeal_pow_iff_valued_le w (ιR ϖ) 1).mp (by rwa [pow_one])
        have hpow_le : Valued.v ((ιR ϖ : Rw) : Fw) ^ (Int.toNat kz) ≤
            WithZero.exp (-(Int.toNat kz : ℤ)) := by
          calc Valued.v ((ιR ϖ : Rw) : Fw) ^ (Int.toNat kz)
              ≤ (WithZero.exp (-1 : ℤ)) ^ (Int.toNat kz) := pow_le_pow_left' hιϖ_le _
            _ = WithZero.exp (-(Int.toNat kz : ℤ)) := by
                rw [← WithZero.exp_nsmul, nsmul_eq_mul, mul_neg, mul_one]
        rw [← hkz]
        calc Valued.v ((ιR ϖ : Rw) : Fw) ^ Int.toNat kz * WithZero.exp kz
            ≤ WithZero.exp (-(Int.toNat kz : ℤ)) * WithZero.exp kz :=
              mul_le_mul_of_nonneg_right hpow_le _root_.zero_le
          _ = WithZero.exp (-(Int.toNat kz : ℤ) + kz) := (WithZero.exp_add _ _).symm
          _ ≤ WithZero.exp (0 : ℤ) := WithZero.exp_le_exp.mpr (by omega)
          _ = 1 := WithZero.exp_zero
    obtain ⟨k, hk⟩ := hexk
    obtain ⟨a, b, hab⟩ := hspan_R ⟨((ιR ϖ : Rw) : Fw) ^ k * z, hk⟩
    have hval_eq : ((ιR ϖ : Rw) : Fw) ^ k * z = ι (a : Kv) + ι (b : Kv) * (α : Fw) :=
      congrArg Subtype.val hab
    have hz_eq : z = ((a : Kv) / (ϖ : Kv) ^ k) • (1 : Fw) +
        ((b : Kv) / (ϖ : Kv) ^ k) • (α : Fw) := by
      change z = ι ((a : Kv) / (ϖ : Kv) ^ k) * 1 + ι ((b : Kv) / (ϖ : Kv) ^ k) * (α : Fw)
      rw [map_div₀, map_div₀, map_pow, mul_one]
      have hιϖk : ι (ϖ : Kv) ^ k ≠ 0 := pow_ne_zero k hιϖ_ne
      apply mul_left_cancel₀ hιϖk
      change ((ιR ϖ : Rw) : Fw) ^ k * z = _
      rw [hval_eq]
      field_simp [hιϖk]
    rw [hz_eq]
    exact Submodule.add_mem _
      (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert 1 _)))
      (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert_of_mem 1 (Set.mem_singleton _))))
  let _ : Module.Finite Kv (⊤ : Submodule Kv Fw) :=
    Module.Finite.iff_fg.mpr ⟨{(1 : Fw), (α : Fw)}, by simpa using hspan_top⟩
  have hfd : FiniteDimensional Kv Fw :=
    Module.Finite.equiv (Submodule.topEquiv (R := Kv) (M := Fw))
  refine ⟨hfd, ?_⟩
  have hle := finrank_span_le_card (R := Kv) ({(1 : Fw), (α : Fw)} : Set Fw)
  rw [hspan_top, finrank_top] at hle
  exact le_trans hle (by simpa using Finset.card_le_two (a := (1 : Fw)) (b := (α : Fw)))

private lemma completion_unique_galois
    {K F : Type*} [Field K] [NumberField K] [Field F] [NumberField F] [Algebra K F]
    [Algebra.IsQuadraticExtension K F]
    (v : HeightOneSpectrum (𝓞 K)) (w : HeightOneSpectrum (𝓞 F)) [w.asIdeal.LiesOver v.asIdeal]
    (huniq : ∀ w' : HeightOneSpectrum (𝓞 F), w'.asIdeal.LiesOver v.asIdeal → w' = w)
    (hef : w.asIdeal.ramificationIdx (𝓞 K) * w.asIdeal.inertiaDeg (𝓞 K) = 2)
    (d : K) (hnd : ¬ IsSquare d) (δ : F) (hδ2 : δ ^ 2 = algebraMap K F d) :
    let _ : Algebra (v.adicCompletion K) (w.adicCompletion F) :=
      (completionMapOfLiesOver v w).toAlgebra
    ∃ (_ : FiniteDimensional (v.adicCompletion K) (w.adicCompletion F))
      (_ : IsGalois (v.adicCompletion K) (w.adicCompletion F))
      (σ : w.adicCompletion F ≃ₐ[v.adicCompletion K] w.adicCompletion F),
      Module.finrank (v.adicCompletion K) (w.adicCompletion F) = 2 ∧
      σ ≠ 1 ∧
      σ (algebraMap F (w.adicCompletion F) δ) = -(algebraMap F (w.adicCompletion F) δ) ∧
      ¬ IsSquare (algebraMap K (v.adicCompletion K) d) ∧
      (∀ (g : w.adicCompletion F ≃ₐ[v.adicCompletion K] w.adicCompletion F)
          (r : w.adicCompletionIntegers F),
        ∃ r' : w.adicCompletionIntegers F, (r' : w.adicCompletion F) = g (r : w.adicCompletion F)) := by
  classical
  let Kv := v.adicCompletion K
  let Fw := w.adicCompletion F
  let _ : CharZero Fw := charZero_of_injective_algebraMap (algebraMap F Fw).injective
  let ι := completionMapOfLiesOver v w
  let _ : Algebra Kv Fw := ι.toAlgebra
  have hfd_le := completion_finrank_le_two v w hef
  let _ : FiniteDimensional Kv Fw := hfd_le.1
  have hgal_global : IsGalois K F := Algebra.IsQuadraticExtension.isGalois K F
  have hcard_gal : Nat.card (F ≃ₐ[K] F) = 2 := by
    rw [IsGalois.card_aut_eq_finrank, Algebra.IsQuadraticExtension.finrank_eq_two K F]
  have hexists_τ : ∃ τ : F ≃ₐ[K] F, τ ≠ 1 := by
    by_contra hall
    have hall' : ∀ τ : F ≃ₐ[K] F, τ = 1 := fun τ ↦ by
      by_contra hne; exact hall ⟨τ, hne⟩
    have hsub : Subsingleton (F ≃ₐ[K] F) := ⟨fun a b ↦ by rw [hall' a, hall' b]⟩
    have h1 : Nat.card (F ≃ₐ[K] F) = 1 := Nat.card_unique
    omega
  obtain ⟨τ, hτ_ne⟩ := hexists_τ
  have hd_ne : d ≠ 0 := fun h ↦ hnd ⟨0, by simp [h]⟩
  have hδ_ne : δ ≠ 0 := fun h ↦ hd_ne ((algebraMap K F).injective (by simpa [h] using hδ2.symm))
  have hτδ : τ δ = -δ := by
    have hsq : (τ δ) ^ 2 = δ ^ 2 := by
      rw [← map_pow, hδ2, AlgEquiv.commutes]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with hpos | hneg
    · exfalso
      apply hτ_ne
      have hδ_nmem : δ ∉ Set.range (algebraMap K F) := by
        rintro ⟨c, hc⟩
        apply hnd
        exact ⟨c, (algebraMap K F).injective (by rw [map_mul, hc, ← sq, hδ2])⟩
      have hspan_F : Submodule.span K ({(1 : F), δ} : Set F) = ⊤ := by
        apply Submodule.eq_top_of_finrank_eq
        have hle : Module.finrank K (Submodule.span K ({(1 : F), δ} : Set F)) ≤ 2 := by
          rw [← Algebra.IsQuadraticExtension.finrank_eq_two K F]; exact Submodule.finrank_le _
        have hge : 2 ≤ Module.finrank K (Submodule.span K ({(1 : F), δ} : Set F)) := by
          let v2 : Fin 2 → F := ![1, δ]
          have hli : LinearIndependent K v2 := by
            rw [Fintype.linearIndependent_iff]
            intro g hg
            simp only [Fin.sum_univ_two, v2, Matrix.cons_val_zero, Matrix.cons_val_one,
              Algebra.smul_def, mul_one] at hg
            have hg1 : g 1 = 0 := by
              by_contra h1
              apply hδ_nmem
              refine ⟨-(g 1)⁻¹ * g 0, ?_⟩
              rw [map_mul, map_neg, map_inv₀]
              have h1' : algebraMap K F (g 1) ≠ 0 :=
                fun h ↦ h1 ((algebraMap K F).injective (by simpa using h))
              have hmul : algebraMap K F (g 1) * δ = -algebraMap K F (g 0) :=
                eq_neg_of_add_eq_zero_right hg
              calc -(algebraMap K F (g 1))⁻¹ * algebraMap K F (g 0)
                  = (algebraMap K F (g 1))⁻¹ * (-algebraMap K F (g 0)) := by ring
                _ = (algebraMap K F (g 1))⁻¹ * (algebraMap K F (g 1) * δ) := by rw [hmul]
                _ = δ := inv_mul_cancel_left₀ h1' δ
            have hg0 : g 0 = 0 := by
              rw [hg1, map_zero, zero_mul, add_zero] at hg
              exact (algebraMap K F).injective (by simpa using hg)
            intro i; fin_cases i <;> assumption
          have hleS : Submodule.span K (Set.range v2) ≤ Submodule.span K ({(1 : F), δ} : Set F) := by
            rw [Submodule.span_le]
            rintro _ ⟨i, rfl⟩
            fin_cases i
            · exact Submodule.subset_span (Set.mem_insert 1 _)
            · exact Submodule.subset_span (Set.mem_insert_of_mem 1 (Set.mem_singleton δ))
          calc 2 = Fintype.card (Fin 2) := by simp
            _ = Module.finrank K (Submodule.span K (Set.range v2)) := (finrank_span_eq_card hli).symm
            _ ≤ Module.finrank K (Submodule.span K ({(1 : F), δ} : Set F)) :=
                Submodule.finrank_mono hleS
        rw [Algebra.IsQuadraticExtension.finrank_eq_two K F]; omega
      ext y
      have hy : y ∈ Submodule.span K ({(1 : F), δ} : Set F) := by rw [hspan_F]; trivial
      rw [Submodule.mem_span_pair] at hy
      obtain ⟨a, b, rfl⟩ := hy
      simp [Algebra.smul_def, map_add, map_mul, AlgEquiv.commutes, hpos]
    · exact hneg
  let τO : 𝓞 F ≃ₐ[𝓞 K] 𝓞 F := RingOfIntegers.mapAlgEquiv τ
  have hτO_ideal : w.asIdeal.comap τO.toRingHom = w.asIdeal := by
    let I' : Ideal (𝓞 F) := w.asIdeal.comap τO.toRingHom
    have hI'_prime : I'.IsPrime := Ideal.comap_isPrime τO.toRingHom w.asIdeal
    have hI'_ne : I' ≠ ⊥ := by
      intro hbot
      apply w.ne_bot
      rw [eq_bot_iff]
      intro x hx
      have hx' : τO.symm x ∈ I' := by
        show τO (τO.symm x) ∈ w.asIdeal
        simpa using hx
      rw [hbot, Ideal.mem_bot] at hx'
      have hx0 : x = 0 := by simpa using congrArg τO hx'
      simp [hx0]
    let w' : HeightOneSpectrum (𝓞 F) := ⟨I', hI'_prime, hI'_ne⟩
    have hw'_over : w'.asIdeal.LiesOver v.asIdeal := by
      constructor
      ext a
      change a ∈ v.asIdeal ↔ τO (algebraMap (𝓞 K) (𝓞 F) a) ∈ w.asIdeal
      rw [AlgEquiv.commutes]
      have hvo := Ideal.LiesOver.over (P := w.asIdeal) (p := v.asIdeal)
      exact SetLike.ext_iff.mp hvo a
    exact congrArg HeightOneSpectrum.asIdeal (huniq w' hw'_over)
  have hτ_val : ∀ y : F, w.valuation F (τ y) = w.valuation F y := by
    have hring : ∀ r : 𝓞 F, w.intValuation (τO r) = w.intValuation r := by
      intro r
      by_cases hr : r = 0
      · subst hr; simp
      · have hr' : τO r ≠ 0 := fun h ↦ hr (τO.injective (by simpa using h))
        rw [HeightOneSpectrum.intValuation_if_neg _ hr, HeightOneSpectrum.intValuation_if_neg _ hr']
        congr 2
        have hdvd_iff : ∀ n : ℕ, w.asIdeal ^ n ∣ Ideal.span {τO r} ↔ w.asIdeal ^ n ∣ Ideal.span {r} := by
          intro n
          rw [Ideal.dvd_span_singleton, Ideal.dvd_span_singleton]
          have hmap_w : Ideal.map τO.toRingEquiv.toRingHom w.asIdeal = w.asIdeal := by
            ext x
            rw [Ideal.mem_map_iff_of_surjective τO.toRingEquiv.toRingHom τO.surjective]
            constructor
            · rintro ⟨y, hy, rfl⟩
              have hy' : y ∈ w.asIdeal.comap τO.toRingEquiv.toRingHom := by
                rwa [hτO_ideal]
              exact hy'
            · intro hx
              refine ⟨τO.symm x, ?_, by simp⟩
              rw [← hτO_ideal, Ideal.mem_comap]
              simpa using hx
          have hmap_pow : Ideal.map τO.toRingEquiv.toRingHom (w.asIdeal ^ n) = w.asIdeal ^ n := by
            rw [Ideal.map_pow, hmap_w]
          conv_lhs => rw [← hmap_pow]
          rw [Ideal.mem_map_iff_of_surjective τO.toRingEquiv.toRingHom τO.surjective]
          constructor
          · rintro ⟨y, hy, hyr⟩
            have hEq : y = r := τO.injective hyr
            rwa [← hEq]
          · intro hrn
            exact ⟨r, hrn, rfl⟩
        have hsp1 : Ideal.span {τO r} ≠ ⊥ := mt Ideal.span_singleton_eq_bot.mp hr'
        have hsp2 : Ideal.span {r} ≠ ⊥ := mt Ideal.span_singleton_eq_bot.mp hr
        set c1 := (Associates.mk w.asIdeal).count (Associates.mk (Ideal.span {τO r})).factors
        set c2 := (Associates.mk w.asIdeal).count (Associates.mk (Ideal.span {r})).factors
        have h12 : c1 ≤ c2 := by
          have hd1 : w.asIdeal ^ c1 ∣ Ideal.span {τO r} := by
            rw [← Associates.mk_le_mk_iff_dvd, Associates.mk_pow,
              Associates.prime_pow_dvd_iff_le (Associates.mk_ne_zero.mpr hsp1)
                w.associates_irreducible]
          have hd2 := (hdvd_iff c1).mp hd1
          rw [← Associates.mk_le_mk_iff_dvd, Associates.mk_pow,
            Associates.prime_pow_dvd_iff_le (Associates.mk_ne_zero.mpr hsp2)
              w.associates_irreducible] at hd2
          exact hd2
        have h21 : c2 ≤ c1 := by
          have hd2 : w.asIdeal ^ c2 ∣ Ideal.span {r} := by
            rw [← Associates.mk_le_mk_iff_dvd, Associates.mk_pow,
              Associates.prime_pow_dvd_iff_le (Associates.mk_ne_zero.mpr hsp2)
                w.associates_irreducible]
          have hd1 := (hdvd_iff c2).mpr hd2
          rw [← Associates.mk_le_mk_iff_dvd, Associates.mk_pow,
            Associates.prime_pow_dvd_iff_le (Associates.mk_ne_zero.mpr hsp1)
              w.associates_irreducible] at hd1
          exact hd1
        omega
    intro y
    obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := 𝓞 F) y
    have hτa : τ (algebraMap (𝓞 F) F a) = algebraMap (𝓞 F) F (τO a) := rfl
    have hτb : τ (algebraMap (𝓞 F) F b) = algebraMap (𝓞 F) F (τO b) := rfl
    rw [map_div₀, map_div₀, map_div₀, hτa, hτb,
      HeightOneSpectrum.valuation_of_algebraMap, HeightOneSpectrum.valuation_of_algebraMap,
      HeightOneSpectrum.valuation_of_algebraMap, HeightOneSpectrum.valuation_of_algebraMap,
      hring a, hring b]
  have hτ_inv_val : ∀ y : F, w.valuation F (τ.symm y) = w.valuation F y := fun y ↦ by
    have h := hτ_val (τ.symm y)
    simpa using h.symm
  have hmk_ext : ∀ (φ : F →+* F) (hφ : ∀ y : F, w.valuation F (φ y) = w.valuation F y),
      ∃ (Φ : Fw →+* Fw), Continuous Φ ∧
        (∀ y : F, Φ (algebraMap F Fw y) = algebraMap F Fw (φ y)) ∧
        (∀ z : Fw, Valued.v (Φ z) = Valued.v z) := by
    intro φ hφ
    let f : WithVal (w.valuation F) →+* Fw :=
      ((algebraMap F Fw).comp φ).comp (WithVal.equiv (w.valuation F)).toRingHom
    have hf_val : ∀ x : WithVal (w.valuation F), Valued.v (f x) = Valued.v x := fun x ↦ by
      change Valued.v (algebraMap F Fw (φ (WithVal.equiv _ x))) = _
      rw [HeightOneSpectrum.algebraMap_adicCompletion, Function.comp_apply,
        Algebra.algebraMap_self, RingHom.id_apply, w.valuedAdicCompletion_eq_valuation', hφ]
      rfl
    have hf_cont : Continuous f := by
      refine continuous_of_continuousAt_zero f.toAddMonoidHom ?_
      rw [ContinuousAt, map_zero, Filter.tendsto_def]
      intro s hs
      rw [Valued.mem_nhds_zero] at hs
      obtain ⟨γ, hγ⟩ := hs
      let γVal : ℤᵐ⁰ := MonoidWithZeroHom.ValueGroup₀.embedding γ.1
      have hγ_ne : γVal ≠ 0 := by
        intro h
        exact γ.ne_zero (MonoidWithZeroHom.ValueGroup₀.embedding_strictMono.injective
          (by rw [map_zero]; exact h))
      obtain ⟨z0, hz0⟩ := w.valuation_surjective F γVal
      let z : WithVal (w.valuation F) := (WithVal.equiv (w.valuation F)).symm z0
      have hmem := valued_ball_mem_nhds (0 : WithVal (w.valuation F)) z (by change w.valuation F z0 ≠ 0; rw [hz0]; exact hγ_ne)
      refine Filter.mem_of_superset hmem fun x hx ↦ hγ ?_
      rw [Set.mem_ofPred_eq, sub_zero] at hx
      rw [Set.mem_ofPred_eq, ← MonoidWithZeroHom.ValueGroup₀.embedding_strictMono.lt_iff_lt,
        Valuation.embedding_restrict]
      change Valued.v (f x) < γVal
      rw [hf_val]
      simpa [z, hz0] using hx
    let Φ : Fw →+* Fw :=
      (UniformSpace.Completion.extensionHom f hf_cont).comp
        (HeightOneSpectrum.adicCompletion.equiv F w).toRingHom
    have hΦ_cont : Continuous Φ :=
      (UniformSpace.Completion.continuous_extension).comp
        (HeightOneSpectrum.adicCompletion.continuous_toCompletion F w)
    have hΦ_alg : ∀ y : F, Φ (algebraMap F Fw y) = algebraMap F Fw (φ y) := fun y ↦ by
      change UniformSpace.Completion.extensionHom f hf_cont
        (((WithVal.equiv (w.valuation F)).symm y : WithVal (w.valuation F)) :
          (w.valuation F).Completion) = _
      rw [UniformSpace.Completion.extensionHom_coe]
      simp [f]
    refine ⟨Φ, hΦ_cont, hΦ_alg, fun z ↦ ?_⟩
    by_cases hz : z = 0
    · subst hz; simp
    · have hΦz : Φ z ≠ 0 := fun h ↦ hz (Φ.injective (by simpa using h))
      have hvz : Valued.v z ≠ 0 := (Valuation.ne_zero_iff _).mpr hz
      have hvΦz : Valued.v (Φ z) ≠ 0 := (Valuation.ne_zero_iff _).mpr hΦz
      have hb1 := valued_ball_mem_nhds z z hvz
      have hb2 := hΦ_cont.continuousAt (valued_ball_mem_nhds (Φ z) (Φ z) hvΦz)
      obtain ⟨_, ⟨h1, h2⟩, y, rfl⟩ :=
        mem_closure_iff_nhds.mp (w.denseRange_algebraMap (K := F) z) _ (Filter.inter_mem hb1 hb2)
      rw [Set.mem_ofPred_eq] at h1
      rw [Set.mem_preimage, Set.mem_ofPred_eq] at h2
      have hyz : Valued.v (algebraMap F Fw y) = Valued.v z := by
        have hsp : algebraMap F Fw y = (algebraMap F Fw y - z) + z := by ring
        rw [hsp]; exact Valuation.map_add_eq_of_lt_right _ h1
      have hΦyz : Valued.v (Φ (algebraMap F Fw y)) = Valued.v (Φ z) := by
        have hsp : Φ (algebraMap F Fw y) = (Φ (algebraMap F Fw y) - Φ z) + Φ z := by ring
        rw [hsp]; exact Valuation.map_add_eq_of_lt_right _ h2
      rw [← hΦyz, ← hyz, hΦ_alg]
      have hvalF : ∀ a : F, Valued.v (algebraMap F Fw a) = w.valuation F a := fun a ↦
        w.valuedAdicCompletion_eq_valuation' a
      rw [hvalF, hvalF, hφ]
  obtain ⟨Φ, hΦ_cont, hΦ_alg, hΦ_val⟩ := hmk_ext τ.toRingHom hτ_val
  obtain ⟨Ψ, hΨ_cont, hΨ_alg, _⟩ := hmk_ext τ.symm.toRingHom hτ_inv_val
  have hΦΨ : ∀ z : Fw, Φ (Ψ z) = z := fun z ↦
    congrFun (Continuous.ext_on (w.denseRange_algebraMap (K := F))
      (hΦ_cont.comp hΨ_cont) continuous_id (by
        rintro _ ⟨y, rfl⟩
        change Φ (Ψ (algebraMap F Fw y)) = algebraMap F Fw y
        rw [hΨ_alg, hΦ_alg]; exact congrArg (algebraMap F Fw) (τ.apply_symm_apply y))) z
  have hΨΦ : ∀ z : Fw, Ψ (Φ z) = z := fun z ↦
    congrFun (Continuous.ext_on (w.denseRange_algebraMap (K := F))
      (hΨ_cont.comp hΦ_cont) continuous_id (by
        rintro _ ⟨y, rfl⟩
        change Ψ (Φ (algebraMap F Fw y)) = algebraMap F Fw y
        rw [hΦ_alg, hΨ_alg]; exact congrArg (algebraMap F Fw) (τ.symm_apply_apply y))) z
  have hΦ_comm : ∀ x : Kv, Φ (ι x) = ι x := fun x ↦
    congrFun (Continuous.ext_on (v.denseRange_algebraMap (K := K))
      (hΦ_cont.comp (completionMapOfLiesOver_continuous v w))
      (completionMapOfLiesOver_continuous v w) (by
        rintro _ ⟨a, rfl⟩
        change Φ (ι (algebraMap K Kv a)) = ι (algebraMap K Kv a)
        rw [completionMapOfLiesOver_algebraMap, hΦ_alg]
        exact congrArg (algebraMap F Fw) (τ.commutes a))) x
  let σ : Fw ≃ₐ[Kv] Fw :=
    { Φ with
      invFun := Ψ
      left_inv := hΨΦ
      right_inv := hΦΨ
      commutes' := hΦ_comm }
  have hσδ : σ (algebraMap F Fw δ) = -(algebraMap F Fw δ) := by
    change Φ (algebraMap F Fw δ) = _
    rw [hΦ_alg, show τ.toRingHom δ = τ δ from rfl, hτδ, map_neg]
  have hδw_ne : algebraMap F Fw δ ≠ 0 :=
    fun h ↦ hδ_ne ((algebraMap F Fw).injective (by simpa using h))
  have hσ_ne : σ ≠ 1 := by
    intro h1
    have hEq := hσδ
    rw [h1, AlgEquiv.one_apply] at hEq
    have h2 : (2 : Fw) * algebraMap F Fw δ = 0 := by
      rw [two_mul]
      calc algebraMap F Fw δ + algebraMap F Fw δ = algebraMap F Fw δ + (-(algebraMap F Fw δ)) :=
            congrArg (algebraMap F Fw δ + ·) hEq
        _ = 0 := add_neg_cancel _
    exact hδw_ne ((mul_eq_zero.mp h2).resolve_left (by norm_num))
  have hdeg2 : Module.finrank Kv Fw = 2 := by
    have hpos : 0 < Module.finrank Kv Fw := Module.finrank_pos
    have hne1 : Module.finrank Kv Fw ≠ 1 := by
      intro h1
      apply hσ_ne
      apply AlgEquiv.ext
      intro z
      have hsurj : Function.Surjective (algebraMap Kv Fw) := by
        have htop : (Algebra.linearMap Kv Fw).range = ⊤ := by
          apply Submodule.eq_top_of_finrank_eq
          rw [LinearMap.finrank_range_of_inj (algebraMap Kv Fw).injective, Module.finrank_self, h1]
        intro y
        have hy : y ∈ (Algebra.linearMap Kv Fw).range := by rw [htop]; trivial
        exact hy
      obtain ⟨x, rfl⟩ := hsurj z
      exact σ.commutes x
    have hle2 : Module.finrank Kv Fw ≤ 2 := hfd_le.2
    omega
  let _ : CharZero Kv := charZero_of_injective_algebraMap (algebraMap K Kv).injective
  have hquad : Algebra.IsQuadraticExtension Kv Fw := ⟨hdeg2⟩
  have hgal : IsGalois Kv Fw := Algebra.IsQuadraticExtension.isGalois Kv Fw
  have hnd_v : ¬ IsSquare (algebraMap K Kv d) := by
    rintro ⟨c, hc⟩
    have hsq : (ι c) ^ 2 = (algebraMap F Fw δ) ^ 2 := by
      rw [← map_pow, sq, ← hc, completionMapOfLiesOver_algebraMap, ← map_pow, hδ2]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with hpos | hneg
    · have hfix : σ (algebraMap F Fw δ) = algebraMap F Fw δ := by
        rw [← hpos]; exact σ.commutes c
      rw [hσδ] at hfix
      have h2 : (2 : Fw) * algebraMap F Fw δ = 0 := by
        rw [two_mul]
        calc algebraMap F Fw δ + algebraMap F Fw δ = (-(algebraMap F Fw δ)) + algebraMap F Fw δ :=
              congrArg (· + algebraMap F Fw δ) hfix.symm
          _ = 0 := neg_add_cancel _
      exact hδw_ne ((mul_eq_zero.mp h2).resolve_left (by norm_num))
    · have hfix : σ (algebraMap F Fw δ) = algebraMap F Fw δ := by
        have hδeq : algebraMap F Fw δ = -(ι c) := by
          calc algebraMap F Fw δ = -(-(algebraMap F Fw δ)) := (neg_neg _).symm
            _ = -(ι c) := congrArg Neg.neg hneg.symm
        rw [hδeq, map_neg]; exact congrArg Neg.neg (σ.commutes c)
      rw [hσδ] at hfix
      have h2 : (2 : Fw) * algebraMap F Fw δ = 0 := by
        rw [two_mul]
        calc algebraMap F Fw δ + algebraMap F Fw δ = (-(algebraMap F Fw δ)) + algebraMap F Fw δ :=
              congrArg (· + algebraMap F Fw δ) hfix.symm
          _ = 0 := neg_add_cancel _
      exact hδw_ne ((mul_eq_zero.mp h2).resolve_left (by norm_num))
  have hgal_int : ∀ (g : Fw ≃ₐ[Kv] Fw) (r : w.adicCompletionIntegers F),
      ∃ r' : w.adicCompletionIntegers F, (r' : Fw) = g (r : Fw) := by
    have hcard2 : Nat.card (Fw ≃ₐ[Kv] Fw) = 2 := by
      rw [IsGalois.card_aut_eq_finrank, hdeg2]
    intro g r
    have hg_cases : g = 1 ∨ g = σ := by
      let _ : Fintype (Fw ≃ₐ[Kv] Fw) := Fintype.ofFinite _
      have hfc : Fintype.card (Fw ≃ₐ[Kv] Fw) = 2 := by rw [← Nat.card_eq_fintype_card, hcard2]
      have huniv : ({(1 : Fw ≃ₐ[Kv] Fw), σ} : Finset (Fw ≃ₐ[Kv] Fw)) = Finset.univ := by
        apply Finset.eq_univ_of_card
        rw [Finset.card_pair hσ_ne.symm, hfc]
      have hmem : g ∈ ({(1 : Fw ≃ₐ[Kv] Fw), σ} : Finset (Fw ≃ₐ[Kv] Fw)) := by
        rw [huniv]; exact Finset.mem_univ g
      simpa using hmem
    rcases hg_cases with rfl | rfl
    · exact ⟨r, rfl⟩
    · refine ⟨⟨σ (r : Fw), ?_⟩, rfl⟩
      rw [HeightOneSpectrum.mem_adicCompletionIntegers]
      change Valued.v (Φ (r : Fw)) ≤ 1
      rw [hΦ_val]
      exact r.2
  exact ⟨hfd_le.1, hgal, σ, hdeg2, hσ_ne, hσδ, hnd_v, hgal_int⟩

private lemma localPolynomial_coeff_zero
    {R Kv : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [Field Kv] [Algebra R Kv] [IsFractionRing R Kv] (W : WeierstrassCurve Kv) :
    (W.localPolynomial R).coeff 0 = 1 := by
  unfold WeierstrassCurve.localPolynomial
  split_ifs <;> simp

private lemma invOfUnit_mul_of_coeff_zero_one {P Q : ℤ[X]}
    (hP0 : P.coeff 0 = 1) (hQ0 : Q.coeff 0 = 1) :
    PowerSeries.invOfUnit (((P * Q : ℤ[X]) : PowerSeries ℤ)) 1 =
      PowerSeries.invOfUnit (P : PowerSeries ℤ) 1 * PowerSeries.invOfUnit (Q : PowerSeries ℤ) 1 := by
  have hP : (P : PowerSeries ℤ) * PowerSeries.invOfUnit (P : PowerSeries ℤ) 1 = 1 :=
    PowerSeries.mul_invOfUnit _ 1 (by simpa using hP0)
  have hQ : (Q : PowerSeries ℤ) * PowerSeries.invOfUnit (Q : PowerSeries ℤ) 1 = 1 :=
    PowerSeries.mul_invOfUnit _ 1 (by simpa using hQ0)
  have hPQ0 : (P * Q).coeff 0 = 1 := by rw [Polynomial.mul_coeff_zero, hP0, hQ0, mul_one]
  have hPQ : (((P * Q : ℤ[X]) : PowerSeries ℤ)) *
      PowerSeries.invOfUnit (((P * Q : ℤ[X]) : PowerSeries ℤ)) 1 = 1 :=
    PowerSeries.mul_invOfUnit _ 1 (by simpa using hPQ0)
  calc PowerSeries.invOfUnit (((P * Q : ℤ[X]) : PowerSeries ℤ)) 1
      = PowerSeries.invOfUnit (((P * Q : ℤ[X]) : PowerSeries ℤ)) 1 *
          (((P : PowerSeries ℤ) * PowerSeries.invOfUnit (P : PowerSeries ℤ) 1) *
            ((Q : PowerSeries ℤ) * PowerSeries.invOfUnit (Q : PowerSeries ℤ) 1)) := by
        rw [hP, hQ, mul_one, mul_one]
    _ = ((((P * Q : ℤ[X]) : PowerSeries ℤ)) *
          PowerSeries.invOfUnit (((P * Q : ℤ[X]) : PowerSeries ℤ)) 1) *
          (PowerSeries.invOfUnit (P : PowerSeries ℤ) 1 *
            PowerSeries.invOfUnit (Q : PowerSeries ℤ) 1) := by
        rw [Polynomial.coe_mul]; ring
    _ = PowerSeries.invOfUnit (P : PowerSeries ℤ) 1 *
          PowerSeries.invOfUnit (Q : PowerSeries ℤ) 1 := by rw [hPQ, one_mul]

private lemma coe_comp_X_pow_two (P : ℤ[X]) :
    (((P.comp (X ^ 2) : ℤ[X]) : PowerSeries ℤ)) =
      (P : PowerSeries ℤ).subst (PowerSeries.X ^ 2) := by
  have hsub : PowerSeries.HasSubst (PowerSeries.X ^ 2 : PowerSeries ℤ) :=
    PowerSeries.HasSubst.X_pow (by norm_num : 2 ≠ 0)
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [Polynomial.add_comp, Polynomial.coe_add, Polynomial.coe_add,
      PowerSeries.subst_add hsub, hp, hq]
  | monomial n a =>
    rw [Polynomial.monomial_comp, ← Polynomial.C_mul_X_pow_eq_monomial,
      Polynomial.coe_mul, Polynomial.coe_C, Polynomial.coe_pow, Polynomial.coe_pow, Polynomial.coe_X,
      Polynomial.coe_mul, Polynomial.coe_C, Polynomial.coe_pow, Polynomial.coe_X,
      PowerSeries.subst_mul hsub, PowerSeries.subst_C,
      PowerSeries.subst_pow hsub, PowerSeries.subst_X hsub]
    rfl

private lemma invOfUnit_comp_X_pow_two {P : ℤ[X]} (hP0 : P.coeff 0 = 1) :
    PowerSeries.invOfUnit (((P.comp (X ^ 2) : ℤ[X]) : PowerSeries ℤ)) 1 =
      (PowerSeries.invOfUnit (P : PowerSeries ℤ) 1).subst (PowerSeries.X ^ 2) := by
  have hsub : PowerSeries.HasSubst (PowerSeries.X ^ 2 : PowerSeries ℤ) :=
    PowerSeries.HasSubst.X_pow (by norm_num : 2 ≠ 0)
  have hP : (P : PowerSeries ℤ) * PowerSeries.invOfUnit (P : PowerSeries ℤ) 1 = 1 :=
    PowerSeries.mul_invOfUnit _ 1 (by simpa using hP0)
  have hPsub : ((P : PowerSeries ℤ).subst (PowerSeries.X ^ 2 : PowerSeries ℤ)) *
      ((PowerSeries.invOfUnit (P : PowerSeries ℤ) 1).subst (PowerSeries.X ^ 2 : PowerSeries ℤ)) = 1 := by
    rw [← PowerSeries.subst_mul hsub, hP]
    simpa [map_one] using PowerSeries.subst_C (a := (PowerSeries.X ^ 2 : PowerSeries ℤ)) (1 : ℤ)
  have hPc0 : (P.comp (X ^ 2)).coeff 0 = 1 := by
    rw [Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_comp, Polynomial.eval_pow,
      Polynomial.eval_X, zero_pow (by norm_num : 2 ≠ 0), ← Polynomial.coeff_zero_eq_eval_zero, hP0]
  have hPc : (((P.comp (X ^ 2) : ℤ[X]) : PowerSeries ℤ)) *
      PowerSeries.invOfUnit (((P.comp (X ^ 2) : ℤ[X]) : PowerSeries ℤ)) 1 = 1 :=
    PowerSeries.mul_invOfUnit _ 1 (by simpa using hPc0)
  calc PowerSeries.invOfUnit (((P.comp (X ^ 2) : ℤ[X]) : PowerSeries ℤ)) 1
      = PowerSeries.invOfUnit (((P.comp (X ^ 2) : ℤ[X]) : PowerSeries ℤ)) 1 *
          (((P : PowerSeries ℤ).subst (PowerSeries.X ^ 2)) *
            ((PowerSeries.invOfUnit (P : PowerSeries ℤ) 1).subst (PowerSeries.X ^ 2))) := by
        rw [hPsub, mul_one]
    _ = ((((P.comp (X ^ 2) : ℤ[X]) : PowerSeries ℤ)) *
          PowerSeries.invOfUnit (((P.comp (X ^ 2) : ℤ[X]) : PowerSeries ℤ)) 1) *
          ((PowerSeries.invOfUnit (P : PowerSeries ℤ) 1).subst (PowerSeries.X ^ 2)) := by
        rw [coe_comp_X_pow_two]; ring
    _ = (PowerSeries.invOfUnit (P : PowerSeries ℤ) 1).subst (PowerSeries.X ^ 2) := by
        rw [hPc, one_mul]

private lemma inert_he1_and_htr
    {K F : Type*} [Field K] [NumberField K] [Field F] [NumberField F] [Algebra K F]
    (v : HeightOneSpectrum (𝓞 K)) (w : HeightOneSpectrum (𝓞 F)) [w.asIdeal.LiesOver v.asIdeal]
    (he1_idx : w.asIdeal.ramificationIdx (𝓞 K) = 1) (hf2 : w.asIdeal.inertiaDeg (𝓞 K) = 2)
    [Algebra (v.adicCompletion K) (w.adicCompletion F)]
    (hAlg : algebraMap (v.adicCompletion K) (w.adicCompletion F) = completionMapOfLiesOver v w)
    [FiniteDimensional (v.adicCompletion K) (w.adicCompletion F)]
    [IsGalois (v.adicCompletion K) (w.adicCompletion F)]
    (hdeg2 : Module.finrank (v.adicCompletion K) (w.adicCompletion F) = 2)
    (σ : w.adicCompletion F ≃ₐ[v.adicCompletion K] w.adicCompletion F)
    (hσ_ne : σ ≠ 1)
    (hgal_int : ∀ (g : w.adicCompletion F ≃ₐ[v.adicCompletion K] w.adicCompletion F)
        (r : w.adicCompletionIntegers F),
      ∃ r' : w.adicCompletionIntegers F, (r' : w.adicCompletion F) = g (r : w.adicCompletion F)) :
    (∀ x : w.adicCompletion F, x ≠ 0 →
      ∃ (a : v.adicCompletion K) (u : (w.adicCompletionIntegers F)ˣ),
        x = algebraMap (v.adicCompletion K) (w.adicCompletion F) a *
          algebraMap (w.adicCompletionIntegers F) (w.adicCompletion F) u) ∧
    (∃ θ : w.adicCompletionIntegers F,
      ∑ g : w.adicCompletion F ≃ₐ[v.adicCompletion K] w.adicCompletion F,
        g (algebraMap (w.adicCompletionIntegers F) (w.adicCompletion F) θ) = 1) := by
  classical
  let Rv := v.adicCompletionIntegers K
  let Rw := w.adicCompletionIntegers F
  let Kv := v.adicCompletion K
  let Fw := w.adicCompletion F
  let ι := completionMapOfLiesOver v w
  let ιR := completionIntMapOfLiesOver v w
  let _ : IsLocalHom ιR := completionIntMapOfLiesOver_isLocalHom v w
  have hval_eq : ∀ a : Kv, Valued.v (ι a) = Valued.v a := fun a ↦ by
    rw [completionMapOfLiesOver_valued v w, he1_idx, pow_one]
  refine ⟨?_, ?_⟩
  · intro x hx
    obtain ⟨a, ha⟩ := v.valuedAdicCompletion_surjective K (Valued.v x)
    have ha_ne : a ≠ 0 := by
      intro ha0; subst ha0
      have h0 : Valued.v x = 0 := ha.symm.trans (map_zero _)
      exact hx ((Valuation.zero_iff _).mp h0)
    have hιa_ne : ι a ≠ 0 := fun h ↦ ha_ne (ι.injective (by rw [map_zero]; exact h))
    have hu_val : Valued.v (x / ι a) = 1 := by
      rw [map_div₀, hval_eq, ha, div_self ((Valuation.ne_zero_iff _).mpr hx)]
    have hu_unit : IsUnit (⟨x / ι a, le_of_eq hu_val⟩ : Rw) :=
      HeightOneSpectrum.adicCompletionIntegers.isUnit_iff_valued_eq_one.mpr hu_val
    obtain ⟨u, hu⟩ := hu_unit
    refine ⟨a, u, ?_⟩
    have hu' : ((u : Rw) : Fw) = x / ι a := congrArg Subtype.val hu
    rw [hAlg]
    change x = ι a * ((u : Rw) : Fw)
    rw [hu']; field_simp [hιa_ne]
  · have hcard2 : Nat.card (Fw ≃ₐ[Kv] Fw) = 2 := by
      rw [IsGalois.card_aut_eq_finrank, hdeg2]
    have hfc2 : Fintype.card (Fw ≃ₐ[Kv] Fw) = 2 := by rw [← Nat.card_eq_fintype_card, hcard2]
    have huniv : (Finset.univ : Finset (Fw ≃ₐ[Kv] Fw)) = {1, σ} := by
      symm; apply Finset.eq_univ_of_card; rw [Finset.card_pair hσ_ne.symm, hfc2]
    have hsum_eq : ∀ z : Fw, (∑ g : Fw ≃ₐ[Kv] Fw, g z) = z + σ z := fun z ↦ by
      rw [huniv, Finset.sum_pair hσ_ne.symm]; rfl
    have hσ_sq : σ * σ = 1 := by
      have hmem : σ * σ ∈ ({(1 : Fw ≃ₐ[Kv] Fw), σ} : Finset _) := by
        rw [← huniv]; exact Finset.mem_univ _
      rcases Finset.mem_insert.mp hmem with h1 | h2
      · exact h1
      · exfalso
        have h2' : σ * σ = σ := Finset.mem_singleton.mp h2
        exact hσ_ne (mul_left_cancel (a := σ) (by rw [h2', mul_one]))
    have hfix_descend : ∀ t : Fw, σ t = t → ∃ t0 : Kv, ι t0 = t := by
      intro t ht
      have hfix_all : ∀ g : Fw ≃ₐ[Kv] Fw, g t = t := by
        intro g
        have hg : g ∈ ({(1 : Fw ≃ₐ[Kv] Fw), σ} : Finset _) := by
          rw [← huniv]; exact Finset.mem_univ _
        rcases Finset.mem_insert.mp hg with rfl | hg2
        · rfl
        · rw [Finset.mem_singleton.mp hg2]; exact ht
      have hmem : t ∈ IntermediateField.fixedField (⊤ : Subgroup (Fw ≃ₐ[Kv] Fw)) :=
        fun ⟨g, _⟩ ↦ hfix_all g
      rw [IsGalois.fixedField_top] at hmem
      obtain ⟨t0, ht0⟩ := IntermediateField.mem_bot.mp hmem
      exact ⟨t0, by change completionMapOfLiesOver v w t0 = t; rw [← hAlg]; exact ht0⟩
    have hex_unit_tr : ∃ θ0 : Rw, Valued.v ((θ0 : Fw) + σ (θ0 : Fw)) = 1 := by
      by_cases h2 : Valued.v (2 : Fw) = 1
      · refine ⟨1, ?_⟩
        change Valued.v ((1 : Fw) + σ 1) = 1
        rw [map_one, one_add_one_eq_two, h2]
      · have h2_lt : Valued.v (2 : Fw) < 1 := by
          have h2_le : Valued.v (2 : Fw) ≤ 1 := by
            have h2mem : (2 : Rw).1 = (2 : Fw) := rfl
            rw [← h2mem]; exact (2 : Rw).2
          exact lt_of_le_of_ne h2_le h2
        have hex_diff : ∃ θ0 : Rw, Valued.v ((θ0 : Fw) - σ (θ0 : Fw)) = 1 := by
          by_contra hall
          have hall_lt : ∀ r : Rw, Valued.v ((r : Fw) - σ (r : Fw)) < 1 := by
            intro r
            obtain ⟨r', hr'⟩ := hgal_int σ r
            have hle : Valued.v ((r : Fw) - σ (r : Fw)) ≤ 1 := by
              rw [← hr']
              exact le_trans (Valuation.map_sub _ _ _) (max_le r.2 r'.2)
            exact lt_of_le_of_ne hle (fun heq ↦ hall ⟨r, heq⟩)
          let _ : Algebra (IsLocalRing.ResidueField Rv) (IsLocalRing.ResidueField Rw) :=
            (IsLocalRing.ResidueField.map ιR).toAlgebra
          have hfr2 : Module.finrank (IsLocalRing.ResidueField Rv) (IsLocalRing.ResidueField Rw) = 2 := by
            rw [(completionResidue_finrank_and_card v w).1, hf2]
          have hnot_surj : ¬ Function.Surjective (IsLocalRing.ResidueField.map ιR) := by
            intro hsurj
            have h1 : Module.finrank (IsLocalRing.ResidueField Rv) (IsLocalRing.ResidueField Rw) = 1 := by
              let e := RingEquiv.ofBijective (IsLocalRing.ResidueField.map ιR)
                ⟨(IsLocalRing.ResidueField.map ιR).injective, hsurj⟩
              let eL : IsLocalRing.ResidueField Rv ≃ₗ[IsLocalRing.ResidueField Rv]
                  IsLocalRing.ResidueField Rw :=
                { e with map_smul' := fun c x ↦ map_mul (IsLocalRing.ResidueField.map ιR) c x }
              rw [← eL.finrank_eq, Module.finrank_self]
            omega
          have hex_bar : ∃ αbar : IsLocalRing.ResidueField Rw,
              αbar ∉ Set.range (IsLocalRing.ResidueField.map ιR) := by
            by_contra hno; apply hnot_surj; intro z; by_contra hz; exact hno ⟨z, hz⟩
          obtain ⟨αbar, hαbar⟩ := hex_bar
          obtain ⟨α, hα_eq⟩ := Ideal.Quotient.mk_surjective αbar
          have hσα_fix : σ ((α : Fw) * σ (α : Fw)) = (α : Fw) * σ (α : Fw) := by
            rw [map_mul, show σ (σ (α : Fw)) = (σ * σ) (α : Fw) from rfl, hσ_sq, AlgEquiv.one_apply,
              mul_comm]
          obtain ⟨p0, hp0⟩ := hfix_descend _ hσα_fix
          obtain ⟨α', hα'⟩ := hgal_int σ α
          have hp0_le : Valued.v p0 ≤ 1 := by
            rw [← hval_eq, hp0, ← hα', map_mul]
            exact mul_le_one₀ α.2 _root_.zero_le α'.2
          let p0R : Rv := ⟨p0, hp0_le⟩
          have hchar2_w : (2 : IsLocalRing.ResidueField Rw) = 0 := by
            change IsLocalRing.residue Rw (2 : Rw) = 0
            rw [IsLocalRing.residue_eq_zero_iff]
            exact (Valuation.mem_maximalIdeal_iff (v := (Valued.v : Valuation Fw ℤᵐ⁰))).mpr h2_lt
          have hchar2_v : (2 : IsLocalRing.ResidueField Rv) = 0 := by
            apply (IsLocalRing.ResidueField.map ιR).injective
            rw [map_ofNat, map_zero]; exact hchar2_w
          have hfin_v : Finite (IsLocalRing.ResidueField Rv) := adicCompletionIntegers_finite_residue v
          let _ : Fintype (IsLocalRing.ResidueField Rv) := Fintype.ofFinite _
          have hsq_inj : Function.Injective (fun x : IsLocalRing.ResidueField Rv ↦ x ^ 2) := by
            intro x y hxy
            dsimp only at hxy
            have h0 : (x - y) ^ 2 = 0 := by
              calc (x - y) ^ 2 = x ^ 2 - 2 * x * y + y ^ 2 := by ring
                _ = x ^ 2 - 0 * x * y + y ^ 2 := by rw [hchar2_v]
                _ = x ^ 2 + y ^ 2 := by ring
                _ = y ^ 2 + y ^ 2 := by rw [hxy]
                _ = 2 * y ^ 2 := by ring
                _ = 0 * y ^ 2 := by rw [hchar2_v]
                _ = 0 := zero_mul _
            exact sub_eq_zero.mp (eq_zero_of_pow_eq_zero h0)
          have hsq_surj : Function.Surjective (fun x : IsLocalRing.ResidueField Rv ↦ x ^ 2) :=
            (Fintype.bijective_iff_injective_and_card _).mpr ⟨hsq_inj, rfl⟩ |>.2
          obtain ⟨cbar, hcbar⟩ := hsq_surj (IsLocalRing.residue Rv p0R)
          dsimp only at hcbar
          have hα_sub_eq : IsLocalRing.residue Rw α = IsLocalRing.residue Rw α' := by
            rw [← sub_eq_zero, ← map_sub, IsLocalRing.residue_eq_zero_iff]
            refine (Valuation.mem_maximalIdeal_iff (v := (Valued.v : Valuation Fw ℤᵐ⁰))).mpr ?_
            change Valued.v ((α : Fw) - (α' : Fw)) < 1
            rw [hα']
            exact hall_lt α
          have hsq_eq : αbar ^ 2 = (IsLocalRing.ResidueField.map ιR cbar) ^ 2 := by
            rw [← map_pow, hcbar, IsLocalRing.ResidueField.map_residue]
            have hp0_eq : ιR p0R = α * α' := Subtype.ext (by
              change ι p0 = (α : Fw) * (α' : Fw); rw [hp0, hα'])
            rw [hp0_eq, map_mul, ← hα_sub_eq, show IsLocalRing.residue Rw α = αbar from hα_eq, sq]
          have hdiff0 : (αbar - IsLocalRing.ResidueField.map ιR cbar) ^ 2 = 0 := by
            calc (αbar - IsLocalRing.ResidueField.map ιR cbar) ^ 2
                = αbar ^ 2 - 2 * αbar * IsLocalRing.ResidueField.map ιR cbar +
                    (IsLocalRing.ResidueField.map ιR cbar) ^ 2 := by ring
              _ = αbar ^ 2 - 0 * αbar * IsLocalRing.ResidueField.map ιR cbar +
                    (IsLocalRing.ResidueField.map ιR cbar) ^ 2 := by rw [hchar2_w]
              _ = αbar ^ 2 + (IsLocalRing.ResidueField.map ιR cbar) ^ 2 := by ring
              _ = 2 * (IsLocalRing.ResidueField.map ιR cbar) ^ 2 := by rw [hsq_eq]; ring
              _ = 0 * (IsLocalRing.ResidueField.map ιR cbar) ^ 2 := by rw [hchar2_w]
              _ = 0 := zero_mul _
          exact hαbar ⟨cbar, (sub_eq_zero.mp (eq_zero_of_pow_eq_zero hdiff0)).symm⟩
        obtain ⟨θ0, hθ0⟩ := hex_diff
        obtain ⟨θ0', hθ0'⟩ := hgal_int σ θ0
        refine ⟨θ0, ?_⟩
        have h2σ : Valued.v (2 * σ (θ0 : Fw)) < 1 := by
          rw [map_mul, ← hθ0']
          exact lt_of_le_of_lt (mul_le_of_le_one_right _root_.zero_le θ0'.2) h2_lt
        have hsp : (θ0 : Fw) + σ (θ0 : Fw) = ((θ0 : Fw) - σ (θ0 : Fw)) + 2 * σ (θ0 : Fw) := by ring
        rw [hsp, Valuation.map_add_eq_of_lt_left _ (by rw [hθ0]; exact h2σ), hθ0]
    obtain ⟨θ0, hθ0⟩ := hex_unit_tr
    have ht_fix : σ ((θ0 : Fw) + σ (θ0 : Fw)) = (θ0 : Fw) + σ (θ0 : Fw) := by
      rw [map_add, show σ (σ (θ0 : Fw)) = (σ * σ) (θ0 : Fw) from rfl, hσ_sq, AlgEquiv.one_apply,
        add_comm]
    obtain ⟨t0, ht0⟩ := hfix_descend _ ht_fix
    have ht0_val : Valued.v t0 = 1 := by rw [← hval_eq, ht0, hθ0]
    have ht0_ne : t0 ≠ 0 := (Valuation.ne_zero_iff _).mp (by rw [ht0_val]; exact one_ne_zero)
    have ht0_inv_le : Valued.v t0⁻¹ ≤ 1 := by rw [map_inv₀, ht0_val, inv_one]
    let θ : Rw := ιR ⟨t0⁻¹, ht0_inv_le⟩ * θ0
    refine ⟨θ, ?_⟩
    rw [hsum_eq]
    have hθ_coe : algebraMap Rw Fw θ = ι t0⁻¹ * (θ0 : Fw) := rfl
    have hσt : σ (ι t0⁻¹) = ι t0⁻¹ := by
      change σ (completionMapOfLiesOver v w t0⁻¹) = completionMapOfLiesOver v w t0⁻¹
      rw [← hAlg]
      exact σ.commutes t0⁻¹
    rw [hθ_coe, map_mul, hσt]
    calc ι t0⁻¹ * (θ0 : Fw) + ι t0⁻¹ * σ (θ0 : Fw)
        = (ι t0)⁻¹ * ((θ0 : Fw) + σ (θ0 : Fw)) := by rw [map_inv₀]; ring
      _ = (ι t0)⁻¹ * ι t0 := by rw [ht0]
      _ = 1 := inv_mul_cancel₀ (fun h ↦ ht0_ne (ι.injective (by rw [map_zero]; exact h)))

private noncomputable def underPrime
    {K F : Type*} [Field K] [NumberField K] [Field F] [NumberField F] [Algebra K F]
    (w : HeightOneSpectrum (𝓞 F)) : HeightOneSpectrum (𝓞 K) where
  asIdeal := w.asIdeal.comap (algebraMap (𝓞 K) (𝓞 F))
  isPrime := Ideal.comap_isPrime (algebraMap (𝓞 K) (𝓞 F)) w.asIdeal
  ne_bot := Ideal.under_ne_bot (𝓞 K) w.ne_bot

private lemma underPrime_liesOver
    {K F : Type*} [Field K] [NumberField K] [Field F] [NumberField F] [Algebra K F]
    (w : HeightOneSpectrum (𝓞 F)) :
    w.asIdeal.LiesOver (underPrime (K := K) w).asIdeal :=
  ⟨rfl⟩

private lemma fiber_finite_and_sum
    {K F : Type*} [Field K] [NumberField K] [Field F] [NumberField F] [Algebra K F]
    [Algebra.IsQuadraticExtension K F]
    (v : HeightOneSpectrum (𝓞 K)) :
    ∃ fib : Finset (HeightOneSpectrum (𝓞 F)),
      (∀ w : HeightOneSpectrum (𝓞 F), w ∈ fib ↔ underPrime w = v) ∧
      (∑ w ∈ fib, w.asIdeal.ramificationIdx (𝓞 K) * w.asIdeal.inertiaDeg (𝓞 K) = 2) := by
  classical
  have hF_fin : Module.Finite (𝓞 K) (𝓞 F) :=
    Module.Finite.of_restrictScalars_finite ℤ (𝓞 K) (𝓞 F)
  have hF_tf : Module.IsTorsionFree (𝓞 K) (𝓞 F) := by
    refine Module.IsTorsionFree.of_smul_eq_zero fun {r x} hrx ↦ ?_
    have hmul : algebraMap (𝓞 K) (𝓞 F) r * x = 0 := by rwa [Algebra.smul_def] at hrx
    rcases mul_eq_zero.mp hmul with hr | hx
    · left
      apply FaithfulSMul.algebraMap_injective (𝓞 K) K
      apply (algebraMap K F).injective
      rw [← IsScalarTower.algebraMap_apply (𝓞 K) K F,
        IsScalarTower.algebraMap_apply (𝓞 K) (𝓞 F) F, hr, map_zero, map_zero, map_zero]
    · right; exact hx
  have hF_flat : Module.Flat (𝓞 K) (𝓞 F) := inferInstance
  have hp_fin : (v.asIdeal.primesOver (𝓞 F)).Finite :=
    (PrimeSpectrum.primesOverOrderIsoFiber (𝓞 K) (𝓞 F) v.asIdeal).finite_iff.mpr inferInstance
  let _ : Fintype (v.asIdeal.primesOver (𝓞 F)) := hp_fin.fintype
  have hne_bot : ∀ q : v.asIdeal.primesOver (𝓞 F), q.1 ≠ ⊥ := fun q ↦ by
    intro hbot
    have hlo : q.1.LiesOver v.asIdeal := q.2.2
    have hvbot : v.asIdeal = ⊥ := by
      rw [Ideal.LiesOver.over (P := q.1) (p := v.asIdeal), hbot]
      ext a
      simp only [Ideal.mem_comap, Ideal.mem_bot]
      constructor
      · intro ha
        apply FaithfulSMul.algebraMap_injective (𝓞 K) K
        apply (algebraMap K F).injective
        rw [← IsScalarTower.algebraMap_apply (𝓞 K) K F,
          IsScalarTower.algebraMap_apply (𝓞 K) (𝓞 F) F, ha, map_zero, map_zero, map_zero]
      · intro ha; rw [ha, map_zero]
    exact v.ne_bot hvbot
  let toH : v.asIdeal.primesOver (𝓞 F) → HeightOneSpectrum (𝓞 F) :=
    fun q ↦ ⟨q.1, q.2.1, hne_bot q⟩
  have htoH_inj : Function.Injective toH := fun q1 q2 h ↦
    Subtype.ext (congrArg HeightOneSpectrum.asIdeal h)
  let fib : Finset (HeightOneSpectrum (𝓞 F)) := Finset.univ.image toH
  refine ⟨fib, ?_, ?_⟩
  · intro w
    simp only [fib, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨q, hq⟩
      apply HeightOneSpectrum.ext
      rw [← hq]
      exact (Ideal.LiesOver.over (P := q.1) (p := v.asIdeal)).symm
    · intro hw
      have hlo : w.asIdeal.LiesOver v.asIdeal := ⟨congrArg HeightOneSpectrum.asIdeal hw.symm⟩
      exact ⟨⟨w.asIdeal, w.isPrime, hlo⟩, HeightOneSpectrum.ext rfl⟩
  · rw [Finset.sum_image (fun a _ b _ h ↦ htoH_inj h)]
    change ∑ q : v.asIdeal.primesOver (𝓞 F),
      q.1.ramificationIdx (𝓞 K) * q.1.inertiaDeg (𝓞 K) = 2
    rw [Ideal.sum_ramification_inertia_eq_finrank v.asIdeal (𝓞 F),
      ← IsFractionRing.finrank_eq (𝓞 K) K (𝓞 F) F,
      Algebra.IsQuadraticExtension.finrank_eq_two K F]

private lemma localEulerFactor_fiber_prod
    {K F : Type*} [Field K] [NumberField K] [Field F] [NumberField F] [Algebra K F]
    [Algebra.IsQuadraticExtension K F]
    (E : WeierstrassCurve K) [E.IsElliptic] (d : K) (hnd : ¬ IsSquare d)
    (δ : F) (hδ2 : δ ^ 2 = algebraMap K F d)
    (v : HeightOneSpectrum (𝓞 K))
    (fib : Finset (HeightOneSpectrum (𝓞 F)))
    (hfib : ∀ w : HeightOneSpectrum (𝓞 F), w ∈ fib ↔ underPrime w = v)
    (hsum : ∑ w ∈ fib, w.asIdeal.ramificationIdx (𝓞 K) * w.asIdeal.inertiaDeg (𝓞 K) = 2) :
    let T : WeierstrassCurve K := quadTwist E d
    (∏ w ∈ fib, ((E⁄F).baseChange (w.adicCompletion F)).localEulerFactor
        (w.adicCompletionIntegers F)) =
      (E.baseChange (v.adicCompletion K)).localEulerFactor (v.adicCompletionIntegers K) *
        (T.baseChange (v.adicCompletion K)).localEulerFactor (v.adicCompletionIntegers K) := by
  classical
  let T : WeierstrassCurve K := quadTwist E d
  let Kv := v.adicCompletion K
  let Rv := v.adicCompletionIntegers K
  let _ : CharZero Kv := charZero_of_injective_algebraMap (algebraMap K Kv).injective
  let _ : (E.baseChange Kv).IsElliptic :=
    ⟨by rw [baseChange, map_Δ]; exact E.isUnit_Δ.map _⟩
  have hF_fin : Module.Finite (𝓞 K) (𝓞 F) :=
    Module.Finite.of_restrictScalars_finite ℤ (𝓞 K) (𝓞 F)
  have hpos_term : ∀ w ∈ fib, 1 ≤ w.asIdeal.ramificationIdx (𝓞 K) * w.asIdeal.inertiaDeg (𝓞 K) :=
    fun w _ ↦ Nat.one_le_iff_ne_zero.mpr (mul_ne_zero
      (Ideal.ramificationIdx_pos w.asIdeal (𝓞 K)).ne'
      (Ideal.inertiaDeg_pos w.asIdeal (𝓞 K)).ne')
  have hcard_le : fib.card ≤ 2 := by
    calc fib.card = ∑ _ ∈ fib, 1 := by simp
      _ ≤ ∑ w ∈ fib, w.asIdeal.ramificationIdx (𝓞 K) * w.asIdeal.inertiaDeg (𝓞 K) :=
          Finset.sum_le_sum hpos_term
      _ = 2 := hsum
  have hcard_pos : 0 < fib.card := by
    by_contra h0
    have hemp : fib = ∅ := Finset.card_eq_zero.mp (by omega)
    rw [hemp, Finset.sum_empty] at hsum
    omega
  have hd_ne : d ≠ 0 := fun h ↦ hnd ⟨0, by simp [h]⟩
  have hT_ell : T.IsElliptic := quadTwist_isElliptic E hd_ne
  let _ : (T.baseChange Kv).IsElliptic :=
    ⟨by rw [baseChange, map_Δ]; exact hT_ell.isUnit.map _⟩
  have hET_v : (T.baseChange Kv) = quadTwist (E.baseChange Kv) (algebraMap K Kv d) :=
    quadTwist_map (algebraMap K Kv) E d
  have hcard_cases : fib.card = 2 ∨ fib.card = 1 := by omega
  rcases hcard_cases with hc2 | hc1
  · obtain ⟨w1, w2, hne12, rfl⟩ := Finset.card_eq_two.mp hc2
    have hw1_lo : w1.asIdeal.LiesOver v.asIdeal := by
      have h1 : underPrime (K := K) w1 = v := (hfib w1).mp (by simp)
      rw [← h1]; exact underPrime_liesOver (K := K) w1
    have hw2_lo : w2.asIdeal.LiesOver v.asIdeal := by
      have h2 : underPrime (K := K) w2 = v := (hfib w2).mp (by simp)
      rw [← h2]; exact underPrime_liesOver (K := K) w2
    rw [Finset.sum_pair hne12] at hsum
    have hp1 : 1 ≤ w1.asIdeal.ramificationIdx (𝓞 K) * w1.asIdeal.inertiaDeg (𝓞 K) :=
      hpos_term w1 (by simp)
    have hp2 : 1 ≤ w2.asIdeal.ramificationIdx (𝓞 K) * w2.asIdeal.inertiaDeg (𝓞 K) :=
      hpos_term w2 (by simp)
    have hef1 : w1.asIdeal.ramificationIdx (𝓞 K) = 1 ∧ w1.asIdeal.inertiaDeg (𝓞 K) = 1 := by
      have h11 : w1.asIdeal.ramificationIdx (𝓞 K) * w1.asIdeal.inertiaDeg (𝓞 K) = 1 := by omega
      exact mul_eq_one.mp h11
    have hef2 : w2.asIdeal.ramificationIdx (𝓞 K) = 1 ∧ w2.asIdeal.inertiaDeg (𝓞 K) = 1 := by
      have h22 : w2.asIdeal.ramificationIdx (𝓞 K) * w2.asIdeal.inertiaDeg (𝓞 K) = 1 := by omega
      exact mul_eq_one.mp h22
    have hfac_eq : ∀ (w : HeightOneSpectrum (𝓞 F)) [w.asIdeal.LiesOver v.asIdeal],
        w.asIdeal.ramificationIdx (𝓞 K) = 1 → w.asIdeal.inertiaDeg (𝓞 K) = 1 →
        ((E⁄F).baseChange (w.adicCompletion F)).localEulerFactor (w.adicCompletionIntegers F) =
          (E.baseChange Kv).localEulerFactor Rv := by
      intro w _ he1 hf1
      have hbij := completionMap_bijective_of_ef_one v w he1 hf1
      let eR : Rv ≃+* w.adicCompletionIntegers F := RingEquiv.ofBijective _ hbij.1
      let eK : Kv ≃+* w.adicCompletion F := RingEquiv.ofBijective _ hbij.2
      have hcomm : ∀ r : Rv, eK (algebraMap Rv Kv r) =
          algebraMap (w.adicCompletionIntegers F) (w.adicCompletion F) (eR r) := fun _ ↦ rfl
      have hmapE : (E⁄F).baseChange (w.adicCompletion F) = (E.baseChange Kv).map eK.toRingHom := by
        simp only [baseChange, WeierstrassCurve.map_map]
        congr 1
        exact RingHom.ext fun a ↦ (completionMapOfLiesOver_algebraMap v w a).symm
      have hpoly : ((E⁄F).baseChange (w.adicCompletion F)).localPolynomial
          (w.adicCompletionIntegers F) = (E.baseChange Kv).localPolynomial Rv := by
        rw [hmapE]
        exact localPolynomial_ringEquiv eR eK hcomm (E.baseChange Kv)
      have hq : Nat.card (IsLocalRing.ResidueField (w.adicCompletionIntegers F)) =
          Nat.card (IsLocalRing.ResidueField Rv) := by
        rw [(completionResidue_finrank_and_card v w).2, hf1, pow_one]
      rw [localEulerFactor, localEulerFactor, localPowerSeries, localPowerSeries, hq, hpoly]
    have hT_eq_E : (T.baseChange Kv).localEulerFactor Rv = (E.baseChange Kv).localEulerFactor Rv := by
      have hbij1 := completionMap_bijective_of_ef_one v w1 hef1.1 hef1.2
      let eK1 : Kv ≃+* w1.adicCompletion F := RingEquiv.ofBijective _ hbij1.2
      let δv : Kv := eK1.symm (algebraMap F (w1.adicCompletion F) δ)
      have hδv2 : δv ^ 2 = algebraMap K Kv d := by
        apply eK1.injective
        rw [map_pow, eK1.apply_symm_apply, ← map_pow, hδ2]
        exact (completionMapOfLiesOver_algebraMap v w1 d).symm
      have hδv_ne : δv ≠ 0 := by
        intro h0
        have : algebraMap K Kv d = 0 := by rw [← hδv2, h0, zero_pow (by norm_num : 2 ≠ 0)]
        exact hd_ne ((algebraMap K Kv).injective (by rw [map_zero]; exact this))
      have hch : twistChange (E.baseChange Kv) δv hδv_ne • (E.baseChange Kv) = T.baseChange Kv := by
        rw [hET_v]
        have hsm := twistChange_smul (K := Kv) (L := Kv) (E.baseChange Kv)
          (d := algebraMap K Kv d) hδv_ne (by simpa using hδv2)
        have hself : ∀ W : WeierstrassCurve Kv, W⁄Kv = W := fun W ↦ by
          rw [baseChange, Algebra.algebraMap_self, WeierstrassCurve.map_id]
        rw [hself, hself] at hsm
        exact hsm
      have hpoly : (T.baseChange Kv).localPolynomial Rv = (E.baseChange Kv).localPolynomial Rv := by
        rw [← hch]
        exact localPolynomial_change Rv (E.baseChange Kv) (twistChange (E.baseChange Kv) δv hδv_ne)
      rw [localEulerFactor, localEulerFactor, localPowerSeries, localPowerSeries, hpoly]
    change (∏ w ∈ ({w1, w2} : Finset _), ((E⁄F).baseChange (w.adicCompletion F)).localEulerFactor
        (w.adicCompletionIntegers F)) =
      (E.baseChange Kv).localEulerFactor Rv * (T.baseChange Kv).localEulerFactor Rv
    rw [Finset.prod_pair hne12, hfac_eq w1 hef1.1 hef1.2, hfac_eq w2 hef2.1 hef2.2, hT_eq_E]
  · obtain ⟨w, rfl⟩ := Finset.card_eq_one.mp hc1
    rw [Finset.sum_singleton] at hsum
    rw [Finset.prod_singleton]
    change ((E⁄F).baseChange (w.adicCompletion F)).localEulerFactor (w.adicCompletionIntegers F) =
      (E.baseChange Kv).localEulerFactor Rv * (T.baseChange Kv).localEulerFactor Rv
    have hw_lo : w.asIdeal.LiesOver v.asIdeal := by
      have hw1 : underPrime (K := K) w = v := (hfib w).mp (Finset.mem_singleton_self w)
      rw [← hw1]; exact underPrime_liesOver (K := K) w
    have huniq : ∀ w' : HeightOneSpectrum (𝓞 F), w'.asIdeal.LiesOver v.asIdeal → w' = w := by
      intro w' hw'
      have hw'_in : w' ∈ ({w} : Finset (HeightOneSpectrum (𝓞 F))) := (hfib w').mpr (by
        apply HeightOneSpectrum.ext
        exact (Ideal.LiesOver.over (P := w'.asIdeal) (p := v.asIdeal)).symm)
      exact Finset.mem_singleton.mp hw'_in
    let Rw := w.adicCompletionIntegers F
    let Fw := w.adicCompletion F
    let _ : CharZero Fw := charZero_of_injective_algebraMap (algebraMap F Fw).injective
    let _ : Algebra Kv Fw := (completionMapOfLiesOver v w).toAlgebra
    let _ : Algebra Rv Rw := (completionIntMapOfLiesOver v w).toAlgebra
    let _ : Algebra Rv Fw := ((algebraMap Rw Fw).comp (completionIntMapOfLiesOver v w)).toAlgebra
    let _ : IsScalarTower Rv Rw Fw := IsScalarTower.of_algebraMap_eq (fun _ ↦ rfl)
    let _ : IsScalarTower Rv Kv Fw := IsScalarTower.of_algebraMap_eq (fun _ ↦ rfl)
    let _ : IsLocalHom (algebraMap Rv Rw) := completionIntMapOfLiesOver_isLocalHom v w
    obtain ⟨hfd, hgal, σ, hdeg2, hσ_ne, hσδ, hnd_v, hgal_int⟩ :=
      completion_unique_galois v w huniq hsum d hnd δ hδ2
    let _ : FiniteDimensional Kv Fw := hfd
    let _ : IsGalois Kv Fw := hgal
    have hfin_v : Finite (IsLocalRing.ResidueField Rv) := adicCompletionIntegers_finite_residue v
    have hfin_w : Finite (IsLocalRing.ResidueField Rw) := adicCompletionIntegers_finite_residue w
    let _ : Fintype (IsLocalRing.ResidueField Rv) := Fintype.ofFinite _
    let _ : Fintype (IsLocalRing.ResidueField Rw) := Fintype.ofFinite _
    have hδw2 : (algebraMap F Fw δ) ^ 2 = algebraMap Kv Fw (algebraMap K Kv d) := by
      rw [← map_pow, hδ2]
      exact (completionMapOfLiesOver_algebraMap v w d).symm
    have hEF_eq : (E⁄F).baseChange Fw = (E.baseChange Kv)⁄Fw := by
      simp only [baseChange, WeierstrassCurve.map_map]
      congr 1
      exact RingHom.ext fun a ↦ (completionMapOfLiesOver_algebraMap v w a).symm
    have hcard_rel := (completionResidue_finrank_and_card v w).2
    have hcases : (w.asIdeal.ramificationIdx (𝓞 K) = 1 ∧ w.asIdeal.inertiaDeg (𝓞 K) = 2) ∨
        (w.asIdeal.ramificationIdx (𝓞 K) = 2 ∧ w.asIdeal.inertiaDeg (𝓞 K) = 1) := by
      have he_pos : 0 < w.asIdeal.ramificationIdx (𝓞 K) := Ideal.ramificationIdx_pos w.asIdeal (𝓞 K)
      have he_le : w.asIdeal.ramificationIdx (𝓞 K) ≤ 2 := by
        have hf_pos : 0 < w.asIdeal.inertiaDeg (𝓞 K) := Ideal.inertiaDeg_pos w.asIdeal (𝓞 K)
        nlinarith
      interval_cases (w.asIdeal.ramificationIdx (𝓞 K))
      · left; exact ⟨rfl, by omega⟩
      · right; exact ⟨rfl, by omega⟩
    rcases hcases with ⟨he1, hf2⟩ | ⟨he2, hf1⟩
    · have hval_eq : ∀ x : Kv,
          (IsDiscreteValuationRing.maximalIdeal Rw).valuation Fw (algebraMap Kv Fw x) =
            (IsDiscreteValuationRing.maximalIdeal Rv).valuation Kv x := fun x ↦ by
        rw [valued_eq_maxIdeal_valuation w, valued_eq_maxIdeal_valuation v]
        change Valued.v (completionMapOfLiesOver v w x) = Valued.v x
        rw [completionMapOfLiesOver_valued v w, he1, pow_one]
      have hres_card : Fintype.card (IsLocalRing.ResidueField Rw) =
          Fintype.card (IsLocalRing.ResidueField Rv) ^ 2 := by
        rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, hcard_rel, hf2]
      obtain ⟨he1_unit, htr⟩ :=
        inert_he1_and_htr v w he1 hf2 rfl hdeg2 σ hσ_ne hgal_int
      have hpoly : (((E.baseChange Kv)⁄Fw).localPolynomial Rw).comp (X ^ 2) =
          (E.baseChange Kv).localPolynomial Rv *
            (quadTwist (E.baseChange Kv) (algebraMap K Kv d)).localPolynomial Rv := by
        rcases lt_or_ge ((IsDiscreteValuationRing.maximalIdeal Rv).valuation Kv (E.baseChange Kv).Δ)
            ((IsDiscreteValuationRing.maximalIdeal Rv).valuation Kv ((E.baseChange Kv).c₄ ^ 3)) with
          hj | hj
        · exact localPoly_inert_potMult hdeg2 hres_card
            (adicCompletionIntegers_complete v) (adicCompletionIntegers_complete w)
            hval_eq hgal_int he1_unit htr σ hσ_ne hnd_v hδw2 hσδ (E.baseChange Kv) hj
        · exact localPoly_inert_potGood hdeg2 hres_card
            hval_eq hgal_int he1_unit htr σ hσ_ne hnd_v hδw2 hσδ (E.baseChange Kv) hj
      change ((E⁄F).baseChange Fw).localEulerFactor Rw =
        (E.baseChange Kv).localEulerFactor Rv * (T.baseChange Kv).localEulerFactor Rv
      rw [hEF_eq, hET_v, localEulerFactor, localEulerFactor, localEulerFactor,
        localPowerSeries, localPowerSeries, localPowerSeries, hcard_rel, hf2,
        ArithmeticFunction.ofPowerSeries_pow _ (by norm_num : 2 ≠ 0),
        ← invOfUnit_comp_X_pow_two (localPolynomial_coeff_zero _), hpoly,
        invOfUnit_mul_of_coeff_zero_one (localPolynomial_coeff_zero _) (localPolynomial_coeff_zero _),
        map_mul]
    · have hval_sq : ∀ x : Kv,
          (IsDiscreteValuationRing.maximalIdeal Rw).valuation Fw (algebraMap Kv Fw x) =
            ((IsDiscreteValuationRing.maximalIdeal Rv).valuation Kv x) ^ 2 := fun x ↦ by
        rw [valued_eq_maxIdeal_valuation w, valued_eq_maxIdeal_valuation v]
        change Valued.v (completionMapOfLiesOver v w x) = (Valued.v x) ^ 2
        rw [completionMapOfLiesOver_valued v w, he2]
      have hf1_surj : Function.Surjective (IsLocalRing.ResidueField.map (algebraMap Rv Rw)) :=
        completionResidue_surj_of_inertiaDeg_one v w hf1
      have hf1_elem : ∀ r : Rw, ∃ a : Rv, r - algebraMap Rv Rw a ∈ IsLocalRing.maximalIdeal Rw := by
        intro r
        obtain ⟨q, hq⟩ := hf1_surj (IsLocalRing.residue Rw r)
        obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective q
        refine ⟨a, (IsLocalRing.residue_eq_zero_iff _).mp ?_⟩
        rw [map_sub, sub_eq_zero]
        exact hq.symm.trans (IsLocalRing.ResidueField.map_residue (algebraMap Rv Rw) a)
      have hpoly : ((E.baseChange Kv)⁄Fw).localPolynomial Rw =
          (E.baseChange Kv).localPolynomial Rv *
            (quadTwist (E.baseChange Kv) (algebraMap K Kv d)).localPolynomial Rv := by
        rcases lt_or_ge ((IsDiscreteValuationRing.maximalIdeal Rv).valuation Kv (E.baseChange Kv).Δ)
            ((IsDiscreteValuationRing.maximalIdeal Rv).valuation Kv ((E.baseChange Kv).c₄ ^ 3)) with
          hj | hj
        · exact localPoly_ramified_potMult hdeg2 hf1_elem
            (adicCompletionIntegers_complete v) (adicCompletionIntegers_complete w)
            hval_sq σ hσ_ne hnd_v hδw2 hσδ (E.baseChange Kv) hj
        · have hTw_ell : (quadTwist (E.baseChange Kv) (algebraMap K Kv d)).IsElliptic := by
            rw [← hET_v]; exact inferInstance
          exact localPoly_ramified_potGood hdeg2
            (adicCompletionIntegers_complete v) (adicCompletionIntegers_complete w)
            hgal_int hval_sq hf1_surj (E.baseChange Kv) (algebraMap K Kv d) hnd_v
            (algebraMap F Fw δ) hδw2 hj
      change ((E⁄F).baseChange Fw).localEulerFactor Rw =
        (E.baseChange Kv).localEulerFactor Rv * (T.baseChange Kv).localEulerFactor Rv
      rw [hEF_eq, hET_v, localEulerFactor, localEulerFactor, localEulerFactor,
        localPowerSeries, localPowerSeries, localPowerSeries, hcard_rel, hf1, pow_one, hpoly,
        invOfUnit_mul_of_coeff_zero_one (localPolynomial_coeff_zero _) (localPolynomial_coeff_zero _),
        map_mul]

private theorem quadratic_twist_LFunction
    (K F : Type) [Field K] [NumberField K] [Field F] [NumberField F]
    [Algebra K F] [Algebra.IsQuadraticExtension K F]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic] (d : K)
    (hnd : ¬ IsSquare d) (hsq : IsSquare (algebraMap K F d)) :
    let T : WeierstrassCurve K := ⟨0, E.b₂ * d, 0, 8 * E.b₄ * d ^ 2, 16 * E.b₆ * d ^ 3⟩
    (E⁄F).LFunction = E.LFunction * T.LFunction := by
  classical
  obtain ⟨δ, hδ⟩ := hsq
  have hδ2 : δ ^ 2 = algebraMap K F d := by rw [sq, hδ]
  let T : WeierstrassCurve K := quadTwist E d
  change (E⁄F).LFunction = E.LFunction * T.LFunction
  let fE : HeightOneSpectrum (𝓞 K) → ArithmeticFunction ℤ :=
    fun v ↦ (E.baseChange (v.adicCompletion K)).localEulerFactor (v.adicCompletionIntegers K)
  let fT : HeightOneSpectrum (𝓞 K) → ArithmeticFunction ℤ :=
    fun v ↦ (T.baseChange (v.adicCompletion K)).localEulerFactor (v.adicCompletionIntegers K)
  let fF : HeightOneSpectrum (𝓞 F) → ArithmeticFunction ℤ :=
    fun w ↦ ((E⁄F).baseChange (w.adicCompletion F)).localEulerFactor (w.adicCompletionIntegers F)
  let _ : Northcott (fun v : HeightOneSpectrum (𝓞 K) ↦
      Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers K))) :=
    adicCompletionIntegers_northcott
  let _ : Northcott (fun w : HeightOneSpectrum (𝓞 F) ↦
      Nat.card (IsLocalRing.ResidueField (w.adicCompletionIntegers F))) :=
    adicCompletionIntegers_northcott
  have hconvE : ∀ k : ℕ, ∃ S : Finset (HeightOneSpectrum (𝓞 K)),
      ∀ s : Finset (HeightOneSpectrum (𝓞 K)), S ⊆ s → (∏ v ∈ s, fE v) k = E.LFunction k := by
    intro k
    have h := ArithmeticFunction.tendsTo_eulerProduct_ofPowerSeries
      (fun v : HeightOneSpectrum (𝓞 K) ↦
        Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers K)))
      (fun v : HeightOneSpectrum (𝓞 K) ↦
        (E.baseChange (v.adicCompletion K)).localPowerSeries (v.adicCompletionIntegers K))
      (fun v ↦ by
        rw [localPowerSeries, PowerSeries.constantCoeff_invOfUnit]
        rfl) k
    exact Filter.eventually_atTop.mp h
  have hconvT : ∀ k : ℕ, ∃ S : Finset (HeightOneSpectrum (𝓞 K)),
      ∀ s : Finset (HeightOneSpectrum (𝓞 K)), S ⊆ s → (∏ v ∈ s, fT v) k = T.LFunction k := by
    intro k
    have h := ArithmeticFunction.tendsTo_eulerProduct_ofPowerSeries
      (fun v : HeightOneSpectrum (𝓞 K) ↦
        Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers K)))
      (fun v : HeightOneSpectrum (𝓞 K) ↦
        (T.baseChange (v.adicCompletion K)).localPowerSeries (v.adicCompletionIntegers K))
      (fun v ↦ by
        rw [localPowerSeries, PowerSeries.constantCoeff_invOfUnit]
        rfl) k
    exact Filter.eventually_atTop.mp h
  have hconvF : ∀ k : ℕ, ∃ S : Finset (HeightOneSpectrum (𝓞 F)),
      ∀ s : Finset (HeightOneSpectrum (𝓞 F)), S ⊆ s → (∏ w ∈ s, fF w) k = (E⁄F).LFunction k := by
    intro k
    have h := ArithmeticFunction.tendsTo_eulerProduct_ofPowerSeries
      (fun w : HeightOneSpectrum (𝓞 F) ↦
        Nat.card (IsLocalRing.ResidueField (w.adicCompletionIntegers F)))
      (fun w : HeightOneSpectrum (𝓞 F) ↦
        ((E⁄F).baseChange (w.adicCompletion F)).localPowerSeries (w.adicCompletionIntegers F))
      (fun w ↦ by
        rw [localPowerSeries, PowerSeries.constantCoeff_invOfUnit]
        rfl) k
    exact Filter.eventually_atTop.mp h
  ext n
  let fib : HeightOneSpectrum (𝓞 K) → Finset (HeightOneSpectrum (𝓞 F)) :=
    fun v ↦ (fiber_finite_and_sum (K := K) (F := F) v).choose
  have hfib_mem : ∀ v w, w ∈ fib v ↔ underPrime w = v :=
    fun v ↦ (fiber_finite_and_sum (K := K) (F := F) v).choose_spec.1
  have hfib_sum : ∀ v, ∑ w ∈ fib v, w.asIdeal.ramificationIdx (𝓞 K) * w.asIdeal.inertiaDeg (𝓞 K) = 2 :=
    fun v ↦ (fiber_finite_and_sum (K := K) (F := F) v).choose_spec.2
  let SF0 : Finset (HeightOneSpectrum (𝓞 F)) := (hconvF n).choose
  have hSF0 : ∀ s, SF0 ⊆ s → (∏ w ∈ s, fF w) n = (E⁄F).LFunction n := (hconvF n).choose_spec
  let SK : Finset (HeightOneSpectrum (𝓞 K)) :=
    ((Finset.range (n + 1)).biUnion (fun k ↦ (hconvE k).choose)) ∪
    ((Finset.range (n + 1)).biUnion (fun k ↦ (hconvT k).choose)) ∪
    (SF0.image underPrime)
  let SF : Finset (HeightOneSpectrum (𝓞 F)) := SK.biUnion fib
  have hSF_sub : SF0 ⊆ SF := by
    intro w hw
    rw [Finset.mem_biUnion]
    refine ⟨underPrime w, ?_, (hfib_mem _ _).mpr rfl⟩
    exact Finset.mem_union_right _ (Finset.mem_image_of_mem underPrime hw)
  have hdisj : Set.PairwiseDisjoint (↑SK : Set (HeightOneSpectrum (𝓞 K))) fib := by
    intro v1 _ v2 _ hne
    change Disjoint (fib v1) (fib v2)
    rw [Finset.disjoint_left]
    intro w hw1 hw2
    exact hne (((hfib_mem v1 w).mp hw1).symm.trans ((hfib_mem v2 w).mp hw2))
  have hprod_eq : (∏ w ∈ SF, fF w) = (∏ v ∈ SK, fE v) * (∏ v ∈ SK, fT v) := by
    rw [Finset.prod_biUnion hdisj, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun v _ ↦ ?_
    exact localEulerFactor_fiber_prod E d hnd δ hδ2 v (fib v)
      (hfib_mem v) (hfib_sum v)
  rw [← hSF0 SF hSF_sub, hprod_eq, ArithmeticFunction.mul_apply, ArithmeticFunction.mul_apply]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  have hp1 : p.1 ≤ n := Nat.divisor_le (Nat.fst_mem_divisors_of_mem_antidiagonal hp)
  have hp2 : p.2 ≤ n := Nat.divisor_le (Nat.snd_mem_divisors_of_mem_antidiagonal hp)
  have hE_eq : (∏ v ∈ SK, fE v) p.1 = E.LFunction p.1 := by
    apply (hconvE p.1).choose_spec SK
    refine Finset.Subset.trans ?_ (Finset.subset_union_left.trans Finset.subset_union_left)
    exact Finset.subset_biUnion_of_mem (fun k ↦ (hconvE k).choose) (Finset.mem_range.mpr (by omega))
  have hT_eq : (∏ v ∈ SK, fT v) p.2 = T.LFunction p.2 := by
    apply (hconvT p.2).choose_spec SK
    refine Finset.Subset.trans ?_ (Finset.subset_union_right.trans Finset.subset_union_left)
    exact Finset.subset_biUnion_of_mem (fun k ↦ (hconvT k).choose) (Finset.mem_range.mpr (by omega))
  rw [hE_eq, hT_eq]

end GlobalAssembly

end QuadTwistLFunction

namespace QuadTwistLFunction

section FarRightLSeries

open IsDedekindDomain NumberField ArithmeticFunction Filter Polynomial WeierstrassCurve

private lemma card_point_le_sq_add_one
    {κ : Type*} [Field κ] [Finite κ] (W : WeierstrassCurve κ) :
    Nat.card W.toAffine.Point ≤ Nat.card κ ^ 2 + 1 := by
  let _ : Fintype κ := Fintype.ofFinite κ
  let f : W.toAffine.Point → Option (κ × κ) := fun P ↦
    match P with
    | .zero => none
    | .some x y _ => some (x, y)
  have hf : Function.Injective f := by
    intro P Q hPQ
    cases P <;> cases Q <;> simp [f] at hPQ ⊢
    exact hPQ
  have hle : Nat.card W.toAffine.Point ≤ Nat.card (Option (κ × κ)) :=
    Nat.card_le_card_of_injective f hf
  have hcard : Nat.card (Option (κ × κ)) = Nat.card κ ^ 2 + 1 := by
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_option,
      Fintype.card_prod, sq]
  exact hcard ▸ hle

private lemma localPowerSeries_coeff_bound
    {R Kv : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [Field Kv] [Algebra R Kv] [IsFractionRing R Kv]
    [Finite (IsLocalRing.ResidueField R)]
    (W : WeierstrassCurve Kv) (m : ℕ) :
    |((W.localPowerSeries R).coeff m : ℝ)| ≤
      (Nat.card (IsLocalRing.ResidueField R) : ℝ) ^ (3 * m) := by
  classical
  let q : ℕ := Nat.card (IsLocalRing.ResidueField R)
  have hq2 : 2 ≤ q := by
    let _ : Fintype (IsLocalRing.ResidueField R) := Fintype.ofFinite _
    rw [show q = Fintype.card (IsLocalRing.ResidueField R) from Nat.card_eq_fintype_card]
    exact Fintype.one_lt_card
  have hq_real : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq2
  let P : ℤ[X] := W.localPolynomial R
  let G : PowerSeries ℤ := W.localPowerSeries R
  have hPG : (P : PowerSeries ℤ) * G = 1 :=
    PowerSeries.mul_invOfUnit _ 1 (by simpa [P] using localPolynomial_coeff_zero W)
  have hG0 : G.coeff 0 = 1 := by
    rw [show G = PowerSeries.invOfUnit (P : PowerSeries ℤ) 1 from rfl,
      PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.constantCoeff_invOfUnit]
    rfl
  change |(G.coeff m : ℝ)| ≤ (q : ℝ) ^ (3 * m)
  have hP_def : P = W.localPolynomial R := rfl
  unfold WeierstrassCurve.localPolynomial at hP_def
  split_ifs at hP_def with hgood hsplit hmult
  · set a : ℤ := (q : ℤ) + 1 - (Nat.card ((W.minimal R).reduction R).toAffine.Point : ℤ)
    have ha_abs : |(a : ℝ)| ≤ (q : ℝ) ^ 2 + (q : ℝ) + 1 := by
      have hcard := card_point_le_sq_add_one ((W.minimal R).reduction R)
      have hcardR : (Nat.card ((W.minimal R).reduction R).toAffine.Point : ℝ) ≤ (q : ℝ) ^ 2 + 1 := by
        exact_mod_cast hcard
      have ha_eq : (a : ℝ) = (q : ℝ) + 1 - (Nat.card ((W.minimal R).reduction R).toAffine.Point : ℝ) := by
        simp only [a, Int.cast_sub, Int.cast_add, Int.cast_natCast, Int.cast_one]
      have hcard_nn : (0 : ℝ) ≤ (Nat.card ((W.minimal R).reduction R).toAffine.Point : ℝ) := by
        positivity
      have hq_sq : (0 : ℝ) ≤ (q : ℝ) ^ 2 := by positivity
      rw [ha_eq, abs_le]
      constructor <;> linarith
    have hPG_eq : G - PowerSeries.C a * (PowerSeries.X * G) +
        PowerSeries.C (q : ℤ) * (PowerSeries.X * (PowerSeries.X * G)) = 1 := by
      have hP_ps : (P : PowerSeries ℤ) =
          1 - PowerSeries.C a * PowerSeries.X +
            PowerSeries.C (q : ℤ) * (PowerSeries.X * PowerSeries.X) := by
        rw [hP_def]
        simp only [Polynomial.coe_add, Polynomial.coe_sub, Polynomial.coe_mul, Polynomial.coe_one,
          Polynomial.coe_C, Polynomial.coe_X, sq]
        rfl
      rw [hP_ps] at hPG
      calc G - PowerSeries.C a * (PowerSeries.X * G) +
            PowerSeries.C (q : ℤ) * (PowerSeries.X * (PowerSeries.X * G))
          = (1 - PowerSeries.C a * PowerSeries.X +
              PowerSeries.C (q : ℤ) * (PowerSeries.X * PowerSeries.X)) * G := by ring
        _ = 1 := hPG
    have hcoeff1 : G.coeff 1 = a := by
      have h1 := congrArg (PowerSeries.coeff 1) hPG_eq
      simp only [map_add, map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul,
        PowerSeries.coeff_zero_X_mul, mul_zero, add_zero, PowerSeries.coeff_one, one_ne_zero,
        ite_false, hG0, mul_one] at h1
      linarith
    have hrec : ∀ k : ℕ, G.coeff (k + 2) = a * G.coeff (k + 1) - (q : ℤ) * G.coeff k := by
      intro k
      have hk := congrArg (PowerSeries.coeff (k + 2)) hPG_eq
      simp only [map_add, map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul,
        PowerSeries.coeff_one, show k + 2 ≠ 0 by omega, ite_false] at hk
      linarith
    induction m using Nat.strong_induction_on with
    | h n ih =>
      rcases n with _ | _ | k
      · simp [hG0]
      · rw [hcoeff1]
        have h1 : (q : ℝ) ^ 2 + (q : ℝ) + 1 ≤ (q : ℝ) ^ 3 := by nlinarith
        simpa using le_trans ha_abs h1
      · rw [hrec k, Int.cast_sub, Int.cast_mul, Int.cast_mul, Int.cast_natCast]
        have ih1 := ih (k + 1) (by omega)
        have ih0 := ih k (by omega)
        have htri : |(a : ℝ) * (G.coeff (k + 1) : ℝ) - (q : ℝ) * (G.coeff k : ℝ)| ≤
            |(a : ℝ)| * |(G.coeff (k + 1) : ℝ)| + (q : ℝ) * |(G.coeff k : ℝ)| := by
          calc |(a : ℝ) * (G.coeff (k + 1) : ℝ) - (q : ℝ) * (G.coeff k : ℝ)|
              ≤ |(a : ℝ) * (G.coeff (k + 1) : ℝ)| + |(q : ℝ) * (G.coeff k : ℝ)| := abs_sub _ _
            _ = |(a : ℝ)| * |(G.coeff (k + 1) : ℝ)| + |(q : ℝ)| * |(G.coeff k : ℝ)| := by
                rw [abs_mul, abs_mul]
            _ = |(a : ℝ)| * |(G.coeff (k + 1) : ℝ)| + (q : ℝ) * |(G.coeff k : ℝ)| := by
                rw [show |(q : ℝ)| = (q : ℝ) from abs_of_nonneg (Nat.cast_nonneg q)]
        have hstep1 : |(a : ℝ)| * |(G.coeff (k + 1) : ℝ)| + (q : ℝ) * |(G.coeff k : ℝ)| ≤
            ((q : ℝ) ^ 2 + (q : ℝ) + 1) * (q : ℝ) ^ (3 * (k + 1)) + (q : ℝ) * (q : ℝ) ^ (3 * k) :=
          add_le_add (mul_le_mul ha_abs ih1 (abs_nonneg _)
              (by linarith [hq_real, show (0 : ℝ) ≤ (q : ℝ) ^ 2 by positivity]))
            (mul_le_mul_of_nonneg_left ih0 (by positivity))
        have hpoly_le : ((q : ℝ) ^ 2 + (q : ℝ) + 1) * (q : ℝ) ^ 3 + (q : ℝ) ≤ (q : ℝ) ^ 6 := by
          have h1 : (q : ℝ) ^ 3 - (q : ℝ) ^ 2 - (q : ℝ) - 1 =
              ((q : ℝ) - 2) * ((q : ℝ) ^ 2 + (q : ℝ) + 1) + 1 := by ring
          have h2 : (1 : ℝ) ≤ (q : ℝ) ^ 3 - (q : ℝ) ^ 2 - (q : ℝ) - 1 := by
            rw [h1]
            have : (0 : ℝ) ≤ ((q : ℝ) - 2) * ((q : ℝ) ^ 2 + (q : ℝ) + 1) :=
              mul_nonneg (by linarith) (by nlinarith)
            linarith
          have h3 : (q : ℝ) ≤ (q : ℝ) ^ 3 := by nlinarith
          have h4 : (q : ℝ) ^ 6 - (((q : ℝ) ^ 2 + (q : ℝ) + 1) * (q : ℝ) ^ 3 + (q : ℝ)) =
              (q : ℝ) ^ 3 * ((q : ℝ) ^ 3 - (q : ℝ) ^ 2 - (q : ℝ) - 1) - (q : ℝ) := by ring
          have h5 : (q : ℝ) ^ 3 ≤ (q : ℝ) ^ 3 * ((q : ℝ) ^ 3 - (q : ℝ) ^ 2 - (q : ℝ) - 1) := by
            nlinarith
          linarith
        have hstep2 : ((q : ℝ) ^ 2 + (q : ℝ) + 1) * (q : ℝ) ^ (3 * (k + 1)) +
            (q : ℝ) * (q : ℝ) ^ (3 * k) ≤ (q : ℝ) ^ (3 * (k + 2)) := by
          have hpow1 : (q : ℝ) ^ (3 * (k + 1)) = (q : ℝ) ^ 3 * (q : ℝ) ^ (3 * k) := by
            rw [← pow_add]; congr 1; omega
          have hpow2 : (q : ℝ) ^ (3 * (k + 2)) = (q : ℝ) ^ 6 * (q : ℝ) ^ (3 * k) := by
            rw [← pow_add]; congr 1; omega
          rw [hpow1, hpow2]
          calc ((q : ℝ) ^ 2 + (q : ℝ) + 1) * ((q : ℝ) ^ 3 * (q : ℝ) ^ (3 * k)) +
                (q : ℝ) * (q : ℝ) ^ (3 * k)
              = (((q : ℝ) ^ 2 + (q : ℝ) + 1) * (q : ℝ) ^ 3 + (q : ℝ)) * (q : ℝ) ^ (3 * k) := by ring
            _ ≤ (q : ℝ) ^ 6 * (q : ℝ) ^ (3 * k) :=
                mul_le_mul_of_nonneg_right hpoly_le (by positivity)
        exact le_trans htri (le_trans hstep1 hstep2)
  · have hPG_eq : G - PowerSeries.X * G = 1 := by
      have hP_ps : (P : PowerSeries ℤ) = 1 - PowerSeries.X := by
        rw [hP_def]; simp [Polynomial.coe_sub, Polynomial.coe_X]
      rw [hP_ps] at hPG
      calc G - PowerSeries.X * G = (1 - PowerSeries.X) * G := by ring
        _ = 1 := hPG
    have hGm : ∀ k : ℕ, G.coeff k = 1 := by
      intro k
      induction k with
      | zero => exact hG0
      | succ k ih =>
        have hk := congrArg (PowerSeries.coeff (k + 1)) hPG_eq
        simp only [map_sub, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_one,
          Nat.succ_ne_zero, ite_false] at hk
        linarith
    rw [hGm m, Int.cast_one, abs_one]
    exact one_le_pow₀ (by linarith)
  · have hPG_eq : G + PowerSeries.X * G = 1 := by
      have hP_ps : (P : PowerSeries ℤ) = 1 + PowerSeries.X := by
        rw [hP_def]; simp [Polynomial.coe_add, Polynomial.coe_X]
      rw [hP_ps] at hPG
      calc G + PowerSeries.X * G = (1 + PowerSeries.X) * G := by ring
        _ = 1 := hPG
    have hGm : ∀ k : ℕ, |G.coeff k| = 1 := by
      intro k
      induction k with
      | zero => simp [hG0]
      | succ k ih =>
        have hk := congrArg (PowerSeries.coeff (k + 1)) hPG_eq
        simp only [map_add, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_one,
          Nat.succ_ne_zero, ite_false] at hk
        have heq : G.coeff (k + 1) = -G.coeff k := by linarith
        rw [heq, abs_neg, ih]
    have h1 : |(G.coeff m : ℝ)| = 1 := by exact_mod_cast hGm m
    rw [h1]
    exact one_le_pow₀ (by linarith)
  · have hG1 : G = 1 := by
      have h1 : (1 : PowerSeries ℤ) * G = 1 := by
        simpa [hP_def] using hPG
      simpa using h1
    rw [hG1, PowerSeries.coeff_one]
    split_ifs
    · simp only [Int.cast_one, abs_one]; exact one_le_pow₀ (by linarith)
    · simp only [Int.cast_zero, abs_zero]; positivity

private lemma prime_norm_rpow_summable
    {K : Type*} [Field K] [NumberField K] {u : ℝ} (hu : 1 < u) :
    Summable (fun v : HeightOneSpectrum (𝓞 K) ↦ ((v.asIdeal.absNorm : ℝ) ^ u)⁻¹) := by
  classical
  let dK : ℕ := Module.finrank ℚ K
  let pOf : HeightOneSpectrum (𝓞 K) → ℕ := fun v ↦ ringChar (𝓞 K ⧸ v.asIdeal)
  have hp_prime : ∀ v : HeightOneSpectrum (𝓞 K), Nat.Prime (pOf v) := fun v ↦ by
    have hfin : Finite (𝓞 K ⧸ v.asIdeal) := Ideal.finiteQuotientOfFreeOfNeBot v.asIdeal v.ne_bot
    let _ : Field (𝓞 K ⧸ v.asIdeal) := Ideal.Quotient.field v.asIdeal
    have hpos : ringChar (𝓞 K ⧸ v.asIdeal) ≠ 0 := by
      intro h0
      have hcp : CharP (𝓞 K ⧸ v.asIdeal) 0 := h0 ▸ ringChar.charP _
      let _ : CharZero (𝓞 K ⧸ v.asIdeal) := CharP.charP_to_charZero _
      exact not_infinite_iff_finite.mpr hfin inferInstance
    exact (CharP.char_is_prime_or_zero (𝓞 K ⧸ v.asIdeal) (pOf v)).resolve_right hpos
  have hp_le_norm : ∀ v : HeightOneSpectrum (𝓞 K), pOf v ≤ v.asIdeal.absNorm := fun v ↦ by
    have hfin : Finite (𝓞 K ⧸ v.asIdeal) := Ideal.finiteQuotientOfFreeOfNeBot v.asIdeal v.ne_bot
    let _ : Fintype (𝓞 K ⧸ v.asIdeal) := Fintype.ofFinite _
    let _ : Field (𝓞 K ⧸ v.asIdeal) := Ideal.Quotient.field v.asIdeal
    have hdvd : pOf v ∣ Fintype.card (𝓞 K ⧸ v.asIdeal) := by
      have horder : addOrderOf (1 : 𝓞 K ⧸ v.asIdeal) = pOf v := by
        rw [addOrderOf_eq_iff (hp_prime v).pos]
        refine ⟨by simp [pOf], fun m hm hmp ↦ ?_⟩
        intro hm0
        have hd : pOf v ∣ m := (ringChar.spec (𝓞 K ⧸ v.asIdeal) m).mp (by simpa using hm0)
        exact Nat.not_lt_of_ge (Nat.le_of_dvd hmp hd) hm
      rw [← horder]
      exact addOrderOf_dvd_card
    have hcard_eq : Fintype.card (𝓞 K ⧸ v.asIdeal) = v.asIdeal.absNorm := by
      rw [← Nat.card_eq_fintype_card]; rfl
    rw [hcard_eq] at hdvd
    exact Nat.le_of_dvd (lt_trans Nat.zero_lt_one (NumberField.HeightOneSpectrum.one_lt_absNorm v)) hdvd
  have hfib_card : ∀ (p : ℕ) (S : Finset (HeightOneSpectrum (𝓞 K))),
      Nat.Prime p → (∀ v ∈ S, pOf v = p) → S.card ≤ dK := by
    intro p S hp hS
    have hdvd_each : ∀ v ∈ S, v.asIdeal ∣ Ideal.span {(p : 𝓞 K)} := by
      intro v hv
      rw [Ideal.dvd_span_singleton]
      have h0 : Ideal.Quotient.mk v.asIdeal (p : 𝓞 K) = 0 := by
        rw [map_natCast, ← hS v hv]
        exact ringChar.Nat.cast_ringChar
      exact Ideal.Quotient.eq_zero_iff_mem.mp h0
    have hprod_dvd : (∏ v ∈ S, v.asIdeal) ∣ Ideal.span {(p : 𝓞 K)} := by
      refine Finset.prod_dvd_of_coprime ?_ hdvd_each
      intro v1 _ v2 _ hne
      have hmax1 : v1.asIdeal.IsMaximal := v1.isMaximal
      have hmax2 : v2.asIdeal.IsMaximal := v2.isMaximal
      have hne_id : v1.asIdeal ≠ v2.asIdeal := fun h ↦ hne (HeightOneSpectrum.ext h)
      exact Ideal.isCoprime_iff_sup_eq.mpr (hmax1.coprime_of_ne hmax2 hne_id)
    have hnorm_span : (Ideal.span {(p : 𝓞 K)}).absNorm = p ^ dK := by
      rw [Ideal.absNorm_span_singleton]
      have hnorm_p : Algebra.norm ℤ (p : 𝓞 K) = (p : ℤ) ^ dK := by
        have hcast : (p : 𝓞 K) = algebraMap ℤ (𝓞 K) (p : ℤ) := by simp
        rw [hcast, Algebra.norm_algebraMap, NumberField.RingOfIntegers.rank]
      rw [hnorm_p, ← Int.natCast_pow, Int.natAbs_natCast]
    have hnorm_le : (∏ v ∈ S, v.asIdeal).absNorm ≤ (Ideal.span {(p : 𝓞 K)}).absNorm := by
      have hsp_pos : 0 < (Ideal.span {(p : 𝓞 K)}).absNorm := by
        rw [hnorm_span]; exact pow_pos hp.pos dK
      exact Nat.le_of_dvd hsp_pos (map_dvd Ideal.absNorm hprod_dvd)
    have hnorm_prod : p ^ S.card ≤ (∏ v ∈ S, v.asIdeal).absNorm := by
      rw [map_prod]
      calc p ^ S.card = ∏ _ ∈ S, p := (Finset.prod_const p).symm
        _ ≤ ∏ v ∈ S, v.asIdeal.absNorm := Finset.prod_le_prod' fun v hv ↦ by
            rw [← hS v hv]; exact hp_le_norm v
    have hpow_le : p ^ S.card ≤ p ^ dK := le_trans hnorm_prod (hnorm_span ▸ hnorm_le)
    exact (Nat.pow_le_pow_iff_right hp.one_lt).mp hpow_le
  have hnat_sum : Summable (fun n : ℕ ↦ ((n : ℝ) ^ u)⁻¹) :=
    Real.summable_nat_rpow_inv.mpr hu
  refine summable_of_sum_le (fun _ ↦ by positivity) (c := (dK : ℝ) * ∑' n : ℕ, ((n : ℝ) ^ u)⁻¹) ?_
  intro S
  calc ∑ v ∈ S, ((v.asIdeal.absNorm : ℝ) ^ u)⁻¹
      = ∑ p ∈ S.image pOf, ∑ v ∈ S.filter (fun v ↦ pOf v = p), ((v.asIdeal.absNorm : ℝ) ^ u)⁻¹ :=
        (Finset.sum_fiberwise_of_maps_to (fun v hv ↦ Finset.mem_image_of_mem pOf hv) _).symm
    _ ≤ ∑ p ∈ S.image pOf, (dK : ℝ) * ((p : ℝ) ^ u)⁻¹ := by
        refine Finset.sum_le_sum fun p hp ↦ ?_
        obtain ⟨v0, -, rfl⟩ := Finset.mem_image.mp hp
        have hprime := hp_prime v0
        have hcard := hfib_card (pOf v0) (S.filter (fun v ↦ pOf v = pOf v0)) hprime
          (fun v hv ↦ (Finset.mem_filter.mp hv).2)
        calc ∑ v ∈ S.filter (fun v ↦ pOf v = pOf v0), ((v.asIdeal.absNorm : ℝ) ^ u)⁻¹
            ≤ ∑ _ ∈ S.filter (fun v ↦ pOf v = pOf v0), ((pOf v0 : ℝ) ^ u)⁻¹ := by
              refine Finset.sum_le_sum fun v hv ↦ ?_
              have hpv : pOf v = pOf v0 := (Finset.mem_filter.mp hv).2
              have hle : (pOf v0 : ℝ) ≤ (v.asIdeal.absNorm : ℝ) := by
                exact_mod_cast (hpv ▸ hp_le_norm v)
              exact inv_anti₀ (Real.rpow_pos_of_pos (by exact_mod_cast hprime.pos) u)
                (Real.rpow_le_rpow (by positivity) hle (by linarith))
          _ = ((S.filter (fun v ↦ pOf v = pOf v0)).card : ℝ) * ((pOf v0 : ℝ) ^ u)⁻¹ := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (dK : ℝ) * ((pOf v0 : ℝ) ^ u)⁻¹ :=
              mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
    _ = (dK : ℝ) * ∑ p ∈ S.image pOf, ((p : ℝ) ^ u)⁻¹ := (Finset.mul_sum ..).symm
    _ ≤ (dK : ℝ) * ∑' n : ℕ, ((n : ℝ) ^ u)⁻¹ :=
        mul_le_mul_of_nonneg_left (hnat_sum.sum_le_tsum _ (fun _ _ ↦ by positivity)) (by positivity)

private noncomputable def lWeight (t : ℝ) (f : ArithmeticFunction ℤ) (n : ℕ) : ℝ :=
  |(f n : ℝ)| / (n : ℝ) ^ t

private lemma lWeight_nonneg (t : ℝ) (f : ArithmeticFunction ℤ) (n : ℕ) : 0 ≤ lWeight t f n := by
  unfold lWeight; positivity

private def lBounded (t : ℝ) (f : ArithmeticFunction ℤ) (B : ℝ) : Prop :=
  ∀ S : Finset ℕ, ∑ n ∈ S, lWeight t f n ≤ B

private lemma lBounded_one (t : ℝ) : lBounded t 1 1 := by
  intro S
  have he : ∀ n : ℕ, lWeight t 1 n = if n = 1 then 1 else 0 := fun n ↦ by
    by_cases h : n = 1 <;> simp [lWeight, h]
  simp_rw [he]
  rw [Finset.sum_ite_eq']
  split_ifs <;> norm_num

private lemma lBounded_mul {t B D : ℝ} {f g : ArithmeticFunction ℤ}
    (hf : lBounded t f B) (hg : lBounded t g D) : lBounded t (f * g) (B * D) := by
  classical
  intro S
  let H : ℕ × ℕ → ℝ := fun p ↦ lWeight t f p.1 * lWeight t g p.2
  have hterm : ∀ n : ℕ, lWeight t (f * g) n ≤ ∑ p ∈ n.divisorsAntidiagonal, H p := by
    intro n
    unfold lWeight
    rw [ArithmeticFunction.mul_apply, Int.cast_sum]
    calc |(∑ p ∈ n.divisorsAntidiagonal, (f p.1 * g p.2 : ℤ) : ℝ)| / (n : ℝ) ^ t
        ≤ (∑ p ∈ n.divisorsAntidiagonal, |((f p.1 * g p.2 : ℤ) : ℝ)|) / (n : ℝ) ^ t :=
          div_le_div_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) (by positivity)
      _ = ∑ p ∈ n.divisorsAntidiagonal, H p := by
          rw [Finset.sum_div]
          refine Finset.sum_congr rfl fun p hp ↦ ?_
          have he := (Nat.mem_divisorsAntidiagonal.mp hp).1
          rw [← he, Nat.cast_mul, Real.mul_rpow (by positivity) (by positivity),
            Int.cast_mul, abs_mul]
          unfold H lWeight; ring
  let pairs := S.biUnion Nat.divisorsAntidiagonal
  have hdis : (S : Set ℕ).PairwiseDisjoint Nat.divisorsAntidiagonal := by
    intro i _ j _ h
    change Disjoint i.divisorsAntidiagonal j.divisorsAntidiagonal
    exact Finset.disjoint_left.mpr fun _ hi hj ↦
      h ((Nat.mem_divisorsAntidiagonal.mp hi).1.symm.trans (Nat.mem_divisorsAntidiagonal.mp hj).1)
  have hsub : pairs ⊆ (pairs.image Prod.fst) ×ˢ (pairs.image Prod.snd) := fun p hp ↦
    Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ hp, Finset.mem_image_of_mem _ hp⟩
  calc ∑ n ∈ S, lWeight t (f * g) n
      ≤ ∑ n ∈ S, ∑ p ∈ n.divisorsAntidiagonal, H p := Finset.sum_le_sum fun n _ ↦ hterm n
    _ = ∑ p ∈ pairs, H p := (Finset.sum_biUnion hdis).symm
    _ ≤ ∑ p ∈ (pairs.image Prod.fst) ×ˢ (pairs.image Prod.snd), H p :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun p _ _ ↦
          mul_nonneg (lWeight_nonneg ..) (lWeight_nonneg ..)
    _ = (∑ i ∈ pairs.image Prod.fst, lWeight t f i) *
          (∑ j ∈ pairs.image Prod.snd, lWeight t g j) := by
        rw [Finset.sum_product, Finset.sum_mul_sum]
    _ ≤ B * D := mul_le_mul (hf _) (hg _) (Finset.sum_nonneg fun _ _ ↦ lWeight_nonneg ..)
        (by simpa using hf ∅)

private lemma lBounded_local (G : PowerSeries ℤ) (t : ℝ) (q : ℕ) (hq2 : 1 < q)
    (hG : ∀ m : ℕ, |(G.coeff m : ℝ)| ≤ (q : ℝ) ^ (3 * m))
    (hr : (q : ℝ) ^ 3 / (q : ℝ) ^ t < 1) :
    lBounded t (ofPowerSeries q G) (1 - (q : ℝ) ^ 3 / (q : ℝ) ^ t)⁻¹ := by
  classical
  let w := lWeight t (ofPowerSeries q G)
  let r := (q : ℝ) ^ 3 / (q : ℝ) ^ t
  have hgeom := hasSum_geometric_of_lt_one (by positivity : 0 ≤ r) hr
  have hcoeff : ∀ m : ℕ, w (q ^ m) ≤ r ^ m := fun m ↦ by
    simp only [w, lWeight, ofPowerSeries_apply_pow hq2, Nat.cast_pow, r, div_pow]
    rw [← Real.rpow_natCast_mul (by positivity), mul_comm (m : ℝ) t,
      Real.rpow_mul_natCast (by positivity), ← pow_mul]
    exact div_le_div_of_nonneg_right (hG m) (by positivity)
  have hoff : ∀ n : ℕ, n ∉ Set.range (q ^ ·) → w n = 0 := fun n hn ↦ by
    simp [w, lWeight, ofPowerSeries_apply hq2, Function.extend_apply' _ _ _ hn]
  have hinj := Nat.pow_right_injective hq2
  have hsub : Function.support w ⊆ Set.range (q ^ ·) := fun n hn ↦ by
    by_contra he; exact hn (hoff n he)
  have hcomp : Summable (w ∘ (q ^ ·)) :=
    hgeom.summable.of_nonneg_of_le (fun _ ↦ lWeight_nonneg ..) hcoeff
  have hw := (hinj.summable_iff hoff).mp hcomp
  intro S
  calc ∑ n ∈ S, w n ≤ ∑' n, w n := hw.sum_le_tsum S (fun _ _ ↦ lWeight_nonneg ..)
    _ = ∑' m : ℕ, w (q ^ m) := (hinj.tsum_eq hsub).symm
    _ ≤ ∑' m : ℕ, r ^ m := hcomp.tsum_le_tsum hcoeff hgeom.summable
    _ = (1 - r)⁻¹ := hgeom.tsum_eq

private lemma lFunction_farRight_bound
    {K : Type*} [Field K] [NumberField K] (W : WeierstrassCurve K)
    {t : ℝ} (ht : 5 ≤ t) :
    let S2 : ℝ := ∑' v : HeightOneSpectrum (𝓞 K), ((v.asIdeal.absNorm : ℝ) ^ (2 : ℝ))⁻¹
    lBounded t W.LFunction (Real.exp (2 * ((2 : ℝ) ^ (t - 5))⁻¹ * S2)) := by
  classical
  let S2 : ℝ := ∑' v : HeightOneSpectrum (𝓞 K), ((v.asIdeal.absNorm : ℝ) ^ (2 : ℝ))⁻¹
  let b : HeightOneSpectrum (𝓞 K) → ℝ :=
    fun v ↦ 2 * ((2 : ℝ) ^ (t - 5))⁻¹ * ((v.asIdeal.absNorm : ℝ) ^ (2 : ℝ))⁻¹
  have hS2_sum : Summable (fun v : HeightOneSpectrum (𝓞 K) ↦ ((v.asIdeal.absNorm : ℝ) ^ (2 : ℝ))⁻¹) :=
    prime_norm_rpow_summable (by norm_num : (1 : ℝ) < 2)
  have hb_sum : Summable b := hS2_sum.mul_left _
  have hb_nonneg : ∀ v, 0 ≤ b v := fun v ↦ by dsimp [b]; positivity
  let F : HeightOneSpectrum (𝓞 K) → ArithmeticFunction ℤ :=
    fun v ↦ (W.baseChange (v.adicCompletion K)).localEulerFactor (v.adicCompletionIntegers K)
  let _ : Northcott (fun v : HeightOneSpectrum (𝓞 K) ↦
      Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers K))) :=
    adicCompletionIntegers_northcott
  have hstable : ∀ n, ∀ᶠ T : Finset (HeightOneSpectrum (𝓞 K)) in atTop,
      (∏ v ∈ T, F v) n = W.LFunction n := fun n ↦
    tendsTo_eulerProduct_ofPowerSeries
      (fun v : HeightOneSpectrum (𝓞 K) ↦
        Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers K)))
      (fun v : HeightOneSpectrum (𝓞 K) ↦
        (W.baseChange (v.adicCompletion K)).localPowerSeries (v.adicCompletionIntegers K))
      (fun v ↦ by rw [localPowerSeries, PowerSeries.constantCoeff_invOfUnit]; rfl) n
  have hbound_v : ∀ v : HeightOneSpectrum (𝓞 K), lBounded t (F v) (1 + b v) := by
    intro v
    have hfin := adicCompletionIntegers_finite_residue v
    let q : ℕ := Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers K))
    have hq_norm : q = v.asIdeal.absNorm := adicCompletionIntegers_card_residue v
    have hq2 : 1 < q := by
      let _ : Fintype (IsLocalRing.ResidueField (v.adicCompletionIntegers K)) := Fintype.ofFinite _
      rw [show q = Fintype.card (IsLocalRing.ResidueField (v.adicCompletionIntegers K)) from
        Nat.card_eq_fintype_card]
      exact Fintype.one_lt_card
    have hq_real : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq2
    have hq_pos : (0 : ℝ) < (q : ℝ) := by linarith
    have hr_eq : (q : ℝ) ^ 3 / (q : ℝ) ^ t = ((q : ℝ) ^ (t - 5))⁻¹ * ((q : ℝ) ^ (2 : ℝ))⁻¹ := by
      have h3 : (q : ℝ) ^ (3 : ℕ) = (q : ℝ) ^ (3 : ℝ) := (Real.rpow_natCast _ 3).symm
      rw [h3, ← Real.rpow_sub hq_pos, ← Real.rpow_neg hq_pos.le, ← Real.rpow_neg hq_pos.le,
        ← Real.rpow_add hq_pos]
      congr 1; ring
    have hr_le_half : (q : ℝ) ^ 3 / (q : ℝ) ^ t ≤ 1 / 2 := by
      rw [hr_eq]
      have h1 : ((q : ℝ) ^ (t - 5))⁻¹ ≤ 1 := by
        exact inv_le_one_of_one_le₀ (Real.one_le_rpow (by linarith) (by linarith))
      have h2 : ((q : ℝ) ^ (2 : ℝ))⁻¹ ≤ 1 / 4 := by
        have hq4 : (4 : ℝ) ≤ (q : ℝ) ^ (2 : ℝ) := by
          rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) from rfl, Real.rpow_natCast]; nlinarith
        calc ((q : ℝ) ^ (2 : ℝ))⁻¹ ≤ (4 : ℝ)⁻¹ := inv_anti₀ (by norm_num) hq4
          _ = 1 / 4 := by norm_num
      have h1_nn : 0 ≤ ((q : ℝ) ^ (t - 5))⁻¹ := by positivity
      have h2_nn : 0 ≤ ((q : ℝ) ^ (2 : ℝ))⁻¹ := by positivity
      nlinarith
    have hr_le_b : (q : ℝ) ^ 3 / (q : ℝ) ^ t ≤ ((2 : ℝ) ^ (t - 5))⁻¹ * ((q : ℝ) ^ (2 : ℝ))⁻¹ := by
      rw [hr_eq]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      exact inv_anti₀ (by positivity) (Real.rpow_le_rpow (by norm_num) hq_real (by linarith))
    have hloc := lBounded_local
      ((W.baseChange (v.adicCompletion K)).localPowerSeries (v.adicCompletionIntegers K))
      t q hq2 (localPowerSeries_coeff_bound (W.baseChange (v.adicCompletion K)))
      (lt_of_le_of_lt hr_le_half (by norm_num))
    intro S
    refine le_trans (hloc S) ?_
    set r := (q : ℝ) ^ 3 / (q : ℝ) ^ t
    have hr_nonneg : 0 ≤ r := by positivity
    have h1r : 0 < 1 - r := by linarith
    have hinv_le : (1 - r)⁻¹ ≤ 1 + 2 * r := by
      rw [inv_le_iff_one_le_mul₀ h1r]
      nlinarith
    refine le_trans hinv_le ?_
    dsimp [b]
    rw [← hq_norm]
    linarith
  have hprod : ∀ T : Finset (HeightOneSpectrum (𝓞 K)),
      lBounded t (∏ v ∈ T, F v) (∏ v ∈ T, (1 + b v)) := by
    intro T
    induction T using Finset.induction_on with
    | empty => simpa using lBounded_one t
    | insert v T hv ih =>
      rw [Finset.prod_insert hv, Finset.prod_insert hv]
      exact lBounded_mul (hbound_v v) ih
  have htsum_b : ∑' v, b v = 2 * ((2 : ℝ) ^ (t - 5))⁻¹ * S2 := tsum_mul_left
  dsimp only
  rw [← htsum_b]
  intro S
  obtain ⟨T, hT⟩ := ((S.eventually_all).mpr fun n _ ↦ hstable n).exists
  calc ∑ n ∈ S, lWeight t W.LFunction n
      = ∑ n ∈ S, lWeight t (∏ v ∈ T, F v) n :=
        Finset.sum_congr rfl fun n hn ↦ by simp only [lWeight, hT n hn]
    _ ≤ ∏ v ∈ T, (1 + b v) := hprod T S
    _ ≤ Real.exp (∑ v ∈ T, b v) := Real.prod_one_add_le_exp_sum T hb_nonneg
    _ ≤ Real.exp (∑' v, b v) := Real.exp_le_exp.mpr (hb_sum.sum_le_tsum T (fun v _ ↦ hb_nonneg v))

private lemma lFunction_apply_one
    {K : Type*} [Field K] [NumberField K] (W : WeierstrassCurve K) :
    W.LFunction 1 = 1 := by
  classical
  let _ : Northcott (fun v : HeightOneSpectrum (𝓞 K) ↦
      Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers K))) :=
    adicCompletionIntegers_northcott
  have h := tendsTo_eulerProduct_ofPowerSeries
    (fun v : HeightOneSpectrum (𝓞 K) ↦
      Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers K)))
    (fun v : HeightOneSpectrum (𝓞 K) ↦
      (W.baseChange (v.adicCompletion K)).localPowerSeries (v.adicCompletionIntegers K))
    (fun v ↦ by rw [localPowerSeries, PowerSeries.constantCoeff_invOfUnit]; rfl) 1
  obtain ⟨T, hT⟩ := h.exists
  unfold WeierstrassCurve.LFunction WeierstrassCurve.localEulerFactor
  rw [← hT]
  have h1 : ∀ S : Finset (HeightOneSpectrum (𝓞 K)),
      (∏ v ∈ S, (W.baseChange (v.adicCompletion K)).localEulerFactor
        (v.adicCompletionIntegers K)) 1 = 1 := by
    intro S
    induction S using Finset.induction_on with
    | empty => simp
    | insert v S hv ih =>
      rw [Finset.prod_insert hv, ArithmeticFunction.mul_apply]
      simp only [Nat.divisorsAntidiagonal_one, Finset.sum_singleton, ih, mul_one]
      rw [localEulerFactor, ofPowerSeries_apply_one, localPowerSeries,
        PowerSeries.constantCoeff_invOfUnit]
      rfl
  exact h1 T

private lemma lFunction_farRight_summable_and_ne_zero
    {K : Type*} [Field K] [NumberField K] (W : WeierstrassCurve K) :
    ∃ B : ℝ, 5 ≤ B ∧ ∀ z : ℂ, B < z.re →
      LSeriesSummable ((↑) ∘ W.LFunction) z ∧ W.LSeries z ≠ 0 := by
  let S2 : ℝ := ∑' v : HeightOneSpectrum (𝓞 K), ((v.asIdeal.absNorm : ℝ) ^ (2 : ℝ))⁻¹
  have hS2_nonneg : 0 ≤ S2 := tsum_nonneg fun _ ↦ by positivity
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt (div_pos hlog2_pos (by linarith : 0 < 2 * (S2 + 1)))
  refine ⟨5 + (k + 1 : ℝ), by linarith [show (0 : ℝ) ≤ (k : ℝ) by positivity], fun z hz ↦ ?_⟩
  have h5 : 5 ≤ z.re := by linarith
  have hbd := lFunction_farRight_bound W h5
  have hpow_ge : ((k : ℝ) + 1) ≤ (2 : ℝ) ^ (z.re - 5) := by
    have hk1 : (k + 1 : ℕ) ≤ 2 ^ (k + 1) := le_of_lt (Nat.lt_two_pow_self)
    have hk1R : ((k : ℝ) + 1) ≤ (2 : ℝ) ^ (k + 1 : ℕ) := by exact_mod_cast hk1
    have hpow2 : (2 : ℝ) ^ (k + 1 : ℕ) ≤ (2 : ℝ) ^ (z.re - 5) := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by push_cast; linarith)
    exact le_trans hk1R hpow2
  have hexp_lt : 2 * ((2 : ℝ) ^ (z.re - 5))⁻¹ * S2 < Real.log 2 := by
    have hinv : ((2 : ℝ) ^ (z.re - 5))⁻¹ ≤ 1 / ((k : ℝ) + 1) := by
      rw [one_div]; exact inv_anti₀ (by positivity) hpow_ge
    have hk_pos : (0 : ℝ) ≤ 1 / ((k : ℝ) + 1) := by positivity
    have h1 : 2 * ((2 : ℝ) ^ (z.re - 5))⁻¹ * S2 ≤ 2 * (1 / ((k : ℝ) + 1)) * (S2 + 1) := by
      nlinarith
    have h2 : 2 * (1 / ((k : ℝ) + 1)) * (S2 + 1) < Real.log 2 := by
      have := (lt_div_iff₀ (by linarith : 0 < 2 * (S2 + 1))).mp hk
      linarith
    exact lt_of_le_of_lt h1 h2
  have hB_lt2 : Real.exp (2 * ((2 : ℝ) ^ (z.re - 5))⁻¹ * S2) < 2 := by
    calc Real.exp (2 * ((2 : ℝ) ^ (z.re - 5))⁻¹ * S2)
        < Real.exp (Real.log 2) := Real.exp_lt_exp.mpr hexp_lt
      _ = 2 := Real.exp_log (by norm_num)
  have hw_sum : Summable (lWeight z.re W.LFunction) :=
    summable_of_sum_le (lWeight_nonneg z.re W.LFunction) hbd
  have hnorm_eq : ∀ n : ℕ, ‖LSeries.term ((↑) ∘ W.LFunction) z n‖ = lWeight z.re W.LFunction n := by
    intro n
    rw [LSeries.norm_term_eq]
    by_cases hn : n = 0
    · simp [lWeight, hn]
    · simp [lWeight, hn]
  have hLsum : LSeriesSummable ((↑) ∘ W.LFunction) z := by
    change Summable (LSeries.term _ z)
    exact summable_norm_iff.mp (hw_sum.congr fun n ↦ (hnorm_eq n).symm)
  refine ⟨hLsum, ?_⟩
  have htsum_le : ∑' n : ℕ, lWeight z.re W.LFunction n ≤
      Real.exp (2 * ((2 : ℝ) ^ (z.re - 5))⁻¹ * S2) :=
    hw_sum.tsum_le_of_sum_le hbd
  have htsum_lt2 : ∑' n : ℕ, ‖LSeries.term ((↑) ∘ W.LFunction) z n‖ < 2 := by
    simp_rw [hnorm_eq]; exact lt_of_le_of_lt htsum_le hB_lt2
  have hterm1 : LSeries.term ((↑) ∘ W.LFunction) z 1 = 1 := by
    rw [LSeries.term_of_ne_zero one_ne_zero, Function.comp_apply, lFunction_apply_one W,
      Int.cast_one, Nat.cast_one, Complex.one_cpow, div_one]
  intro hzero
  have htail : Summable (fun n : ℕ ↦ if n = 1 then (0 : ℂ) else LSeries.term ((↑) ∘ W.LFunction) z n) :=
    hLsum.congr_cofinite (by
      rw [Filter.EventuallyEq, Filter.eventually_cofinite]
      refine (Set.finite_singleton 1).subset fun n hn ↦ ?_
      rw [Set.mem_ofPred_eq] at hn
      by_contra h1; exact hn (if_neg h1).symm)
  have hsplit : W.LSeries z = 1 +
      ∑' n : ℕ, if n = 1 then (0 : ℂ) else LSeries.term ((↑) ∘ W.LFunction) z n := by
    change ∑' n : ℕ, LSeries.term ((↑) ∘ W.LFunction) z n = _
    have hadd : ∀ n : ℕ, LSeries.term ((↑) ∘ W.LFunction) z n =
        (if n = 1 then (1 : ℂ) else 0) +
          (if n = 1 then (0 : ℂ) else LSeries.term ((↑) ∘ W.LFunction) z n) := fun n ↦ by
      by_cases hn : n = 1
      · subst hn; rw [hterm1]; simp only [ite_true, add_zero]
      · simp only [hn, ite_false, zero_add]
    rw [show (fun n ↦ LSeries.term ((↑) ∘ W.LFunction) z n) =
        (fun n ↦ (if n = 1 then (1 : ℂ) else 0) +
          (if n = 1 then (0 : ℂ) else LSeries.term ((↑) ∘ W.LFunction) z n)) from funext hadd]
    rw [Summable.tsum_add (summable_of_ne_finset_zero (s := {1}) (fun n hn ↦ by
        exact if_neg (Finset.mem_singleton.not.mp hn))) htail, tsum_ite_eq]
  have htail_eq : ∑' n : ℕ, (if n = 1 then (0 : ℂ) else LSeries.term ((↑) ∘ W.LFunction) z n) = -1 := by
    rw [hzero] at hsplit
    exact eq_neg_of_add_eq_zero_right hsplit.symm
  have htail_norm : 1 ≤ ∑' n : ℕ, ‖if n = 1 then (0 : ℂ) else LSeries.term ((↑) ∘ W.LFunction) z n‖ := by
    calc (1 : ℝ) = ‖(-1 : ℂ)‖ := by simp
      _ = ‖∑' n : ℕ, if n = 1 then (0 : ℂ) else LSeries.term ((↑) ∘ W.LFunction) z n‖ := by rw [htail_eq]
      _ ≤ ∑' n : ℕ, ‖if n = 1 then (0 : ℂ) else LSeries.term ((↑) ∘ W.LFunction) z n‖ :=
          norm_tsum_le_tsum_norm htail.norm
  have hsum_split : (∑' n : ℕ, ‖LSeries.term ((↑) ∘ W.LFunction) z n‖) =
      1 + ∑' n : ℕ, ‖if n = 1 then (0 : ℂ) else LSeries.term ((↑) ∘ W.LFunction) z n‖ := by
    have hadd : ∀ n : ℕ, ‖LSeries.term ((↑) ∘ W.LFunction) z n‖ =
        (if n = 1 then (1 : ℝ) else 0) +
          ‖if n = 1 then (0 : ℂ) else LSeries.term ((↑) ∘ W.LFunction) z n‖ := fun n ↦ by
      by_cases hn : n = 1
      · subst hn; rw [hterm1]; simp only [ite_true, norm_one, norm_zero, add_zero]
      · simp only [hn, ite_false, zero_add]
    rw [show (fun n ↦ ‖LSeries.term ((↑) ∘ W.LFunction) z n‖) =
        (fun n ↦ (if n = 1 then (1 : ℝ) else 0) +
          ‖if n = 1 then (0 : ℂ) else LSeries.term ((↑) ∘ W.LFunction) z n‖) from funext hadd]
    rw [Summable.tsum_add (summable_of_ne_finset_zero (s := {1}) (fun n hn ↦ by
        exact if_neg (Finset.mem_singleton.not.mp hn))) htail.norm, tsum_ite_eq]
  linarith

end FarRightLSeries

end QuadTwistLFunction

theorem OMA.solution :
    OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R4_H2_R1_H2_R1_H2_R1.H1 := by
  intro K F _ _ _ _ _ _ E _ d hnd hsq T
  obtain ⟨BE, hBE5, hBE⟩ := QuadTwistLFunction.lFunction_farRight_summable_and_ne_zero E
  obtain ⟨BT, hBT5, hBT⟩ := QuadTwistLFunction.lFunction_farRight_summable_and_ne_zero T
  refine ⟨max BE BT, fun z hz ↦ ?_⟩
  have hE := hBE z (lt_of_le_of_lt (le_max_left _ _) hz)
  have hT := hBT z (lt_of_le_of_lt (le_max_right _ _) hz)
  have hLF := QuadTwistLFunction.quadratic_twist_LFunction K F E d hnd hsq
  have hprod : (WeierstrassCurve.baseChange E F).LSeries z = E.LSeries z * T.LSeries z := by
    change LSeries ((↑) ∘ (WeierstrassCurve.baseChange E F).LFunction) z =
      LSeries ((↑) ∘ E.LFunction) z * LSeries ((↑) ∘ T.LFunction) z
    rw [hLF]
    have hconv : ((↑) ∘ (E.LFunction * T.LFunction) : ℕ → ℂ) =
        LSeries.convolution ((↑) ∘ E.LFunction) ((↑) ∘ T.LFunction) := by
      ext n
      simp only [Function.comp_apply, ArithmeticFunction.mul_apply, Int.cast_sum, Int.cast_mul,
        LSeries.convolution_def]
    rw [hconv]
    exact LSeries_convolution' hE.1 hT.1
  rw [hprod, mul_div_cancel_left₀ _ hE.2]
