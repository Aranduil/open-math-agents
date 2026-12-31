-- Adapted from constantterm/gln (Apache 2.0, PCurvature.EquivalentForms.Variants / Grothendieck.fieldForm).
-- Author: Xavier Butler (with AI research assistance).
import OMAReductions.R_wp_grothendieck_katz_p_curvature_conjecture_R1_H2_R2
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.Perfect
import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.FieldTheory.RatFunc.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.RingTheory.Algebraic.Integral
import Mathlib.RingTheory.Etale.Field
import Mathlib.RingTheory.Etale.Kaehler
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.Inverse

noncomputable section

namespace PCurvatureFieldFormR2H2

open Polynomial Matrix NumberField
open scoped PowerSeries

private def sol {R ι : Type*} [CommRing R] [Algebra ℚ R] [Fintype ι] [DecidableEq ι]
    (B : ℕ → Matrix ι ι R) : ℕ → Matrix ι ι R
  | 0 => 1
  | n + 1 => (n + 1 : ℚ)⁻¹ • ∑ k ∈ Finset.range (n + 1), B k * sol B (n - k)

private theorem exists_solution {R ι : Type*} [CommRing R] [Algebra ℚ R] [Fintype ι] [DecidableEq ι]
    (B : Matrix ι ι R⟦X⟧) :
    ∃ Y : Matrix ι ι R⟦X⟧,
      Y.map (PowerSeries.derivative (R := R)) = B * Y ∧
      Y.map (PowerSeries.constantCoeff (R := R)) = 1 := by
  refine ⟨.of fun i j => .mk fun n => sol (fun k => B.map (PowerSeries.coeff k)) n i j, ?_, by
    ext i j; simp [sol]⟩
  ext i j n
  have h (a : R) : (n + 1 : ℚ)⁻¹ • a * (n + 1) = a := by
    rw [mul_comm, show (n + 1 : R) = algebraMap ℚ R (n + 1) by simp, ← Algebra.smul_def,
      smul_inv_smul₀ (by positivity)]
  rw [map_apply, PowerSeries.coeff_derivative, of_apply, PowerSeries.coeff_mk, sol,
    Matrix.smul_apply, h]
  simp only [Matrix.sum_apply, mul_apply, map_sum, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  rw [Finset.sum_comm]
  simp

private def Leibniz {R : Type*} [CommRing R] (D : R →+ R) : Prop :=
  ∀ a b, D (a * b) = a * D b + b * D a

private theorem Leibniz.etale {R F : Type} [CommRing R] [CommRing F] [Algebra R F]
    [Algebra.FormallyEtale R F] {d : R →+ R} (hd : Leibniz d) :
    ∃ D : F →+ F, Leibniz D ∧ ∀ a, D (algebraMap R F a) = algebraMap R F (d a) := by
  let e : Derivation ℤ R F :=
    .mk' ((algebraMap R F).toAddMonoidHom.comp d).toIntLinearMap fun a b => by
      simp [hd a b, Algebra.smul_def]
  have h := KaehlerDifferential.isBaseChange_of_formallyEtale ℤ R F
  let D := (h.lift e.liftKaehlerDifferential).compDer (KaehlerDifferential.D ℤ F)
  refine ⟨D.toLinearMap.toAddMonoidHom, D.leibniz, fun a => ?_⟩
  have := h.lift_eq e.liftKaehlerDifferential (KaehlerDifferential.D ℤ R a)
  rwa [KaehlerDifferential.map_D, Derivation.liftKaehlerDifferential_comp_D] at this

private theorem Leibniz.extend {R : Type} [CommRing R] [IsDomain R] [CharZero R]
    (F : Type) [Field F] [Algebra R F] [FaithfulSMul R F] [Algebra.IsAlgebraic R F]
    {d : R →+ R} (hd : Leibniz d) :
    ∃ D : F →+ F, Leibniz D ∧ ∀ a, D (algebraMap R F a) = algebraMap R F (d a) := by
  let _ := FractionRing.liftAlgebra R F
  have : CharZero (FractionRing R) := IsFractionRing.charZero_of_isFractionRing R
  have := Algebra.FormallyEtale.of_isLocalization (Rₘ := FractionRing R) (nonZeroDivisors R)
  have : Algebra.IsAlgebraic (FractionRing R) F := .extendScalars (IsFractionRing.injective R _)
  have := Algebra.FormallyEtale.of_isSeparable (FractionRing R) F
  obtain ⟨e, he, h⟩ := hd.etale (F := FractionRing R)
  obtain ⟨D, hD, h'⟩ := he.etale (F := F)
  exact ⟨D, hD, fun a => by simp only [IsScalarTower.algebraMap_apply R (FractionRing R) F, h, h']⟩

private theorem Leibniz.unique {R F Ω : Type} [CommRing R] [IsDomain R] [CharZero R]
    [Field F] [Field Ω] [Algebra R F] [FaithfulSMul R F] [Algebra.IsAlgebraic R F]
    {D : F →+ F} {E : Ω →+ Ω} (hD : Leibniz D) (hE : Leibniz E) (φ : F →+* Ω)
    (h : ∀ a, E (φ (algebraMap R F a)) = φ (D (algebraMap R F a))) (z : F) :
    E (φ z) = φ (D z) := by
  have key (p : R[X]) :
      E (φ (aeval z p)) - φ (D (aeval z p)) = φ (aeval z (derivative p)) * (E (φ z) - φ (D z)) := by
    induction p using Polynomial.induction_on with
    | C a => simp [h]
    | add p q hp hq => simp only [map_add]; linear_combination hp + hq
    | monomial n a hp =>
      rw [pow_succ, ← mul_assoc]
      generalize C a * X ^ n = p at hp
      simp only [derivative_mul, derivative_X, map_add, map_mul, aeval_X, mul_one, hD _ _, hE _ _]
      linear_combination φ z * hp
  obtain ⟨p, ⟨h0, hp⟩, hm⟩ :=
    degree_lt_wf.has_min {p : R[X] | p ≠ 0 ∧ aeval z p = 0} (Algebra.IsAlgebraic.isAlgebraic z)
  have hn := natDegree_pos_of_aeval_root h0 hp fun a => (FaithfulSMul.algebraMap_eq_zero_iff R F).1
  have : aeval z (derivative p) ≠ 0 :=
    fun h => hm _ ⟨by simpa using hn.ne', h⟩ (degree_derivative_lt h0)
  simpa [hp, this, sub_eq_zero] using key p

private theorem exists_closure (L : Type) [Field L] [CharZero L] :
    ∃ (Ω : Type) (_ : Field Ω) (_ : IsAlgClosed Ω) (_ : Algebra L⟦X⟧ Ω)
      (_ : FaithfulSMul L⟦X⟧ Ω) (_ : Algebra.IsAlgebraic L⟦X⟧ Ω) (D : Ω →+ Ω),
      Leibniz D ∧ ∀ y, D (algebraMap L⟦X⟧ Ω y) = algebraMap L⟦X⟧ Ω (PowerSeries.derivative (R := L) y) := by
  have : CharZero L⟦X⟧ := (PowerSeries.constantCoeff (R := L)).charZero
  have := IsLocalization.isAlgebraic (FractionRing L⟦X⟧) (nonZeroDivisors L⟦X⟧)
  have h := Algebra.IsAlgebraic.trans L⟦X⟧ (FractionRing L⟦X⟧) (AlgebraicClosure (FractionRing L⟦X⟧))
  have h' := FaithfulSMul.trans L⟦X⟧ (FractionRing L⟦X⟧) (AlgebraicClosure (FractionRing L⟦X⟧))
  exact ⟨AlgebraicClosure (FractionRing L⟦X⟧), _, inferInstance, _, h', h,
    Leibniz.extend _ (d := (PowerSeries.derivative (R := L)).toLinearMap.toAddMonoidHom)
      (PowerSeries.derivative (R := L)).leibniz⟩

private def expansion {K L : Type} [Field K] [Field L] (φ : K →+* L) (a : L) : K[X] →+* L[X] :=
  (taylorAlgHom a).toRingHom.comp (mapRingHom φ)

private theorem expansion_apply {K L : Type} [Field K] [Field L] (φ : K →+* L) (a : L) (f : K[X]) :
    expansion φ a f = taylor a (f.map φ) := rfl

private theorem expansion_injective {K L : Type} [Field K] [Field L] (φ : K →+* L) (a : L) :
    Function.Injective (expansion φ a) :=
  (taylor_injective a).comp (map_injective φ φ.injective)

private theorem exists_embedding {K L : Type} [Field K] [Field L] (φ : K →+* L) (a : L)
    {Ω : Type} [Field Ω] [Algebra L⟦X⟧ Ω] [FaithfulSMul L⟦X⟧ Ω] {E : Ω →+ Ω}
    (hE : ∀ y, E (algebraMap L⟦X⟧ Ω y) = algebraMap L⟦X⟧ Ω (PowerSeries.derivative (R := L) y)) :
    ∃ _ : Algebra (RatFunc K) Ω,
      (∀ f, algebraMap (RatFunc K) Ω (algebraMap K[X] _ f) =
        algebraMap L⟦X⟧ Ω (taylor a (f.map φ) : L[X])) ∧
      ∀ f, E (algebraMap (RatFunc K) Ω (algebraMap K[X] _ f)) =
        algebraMap (RatFunc K) Ω (algebraMap K[X] _ (derivative f)) := by
  have h : Function.Injective
      ((algebraMap L⟦X⟧ Ω).comp (coeToPowerSeries.ringHom.comp (expansion φ a))) :=
    (FaithfulSMul.algebraMap_injective L⟦X⟧ Ω).comp
      ((Polynomial.coe_injective L).comp (expansion_injective φ a))
  let i := (IsFractionRing.lift (K := RatFunc K) h).toAlgebra
  have hmap (f : K[X]) : algebraMap (RatFunc K) Ω (algebraMap K[X] _ f) =
      algebraMap L⟦X⟧ Ω (taylor a (f.map φ) : L[X]) := IsFractionRing.lift_algebraMap h f
  refine ⟨i, hmap, fun f => ?_⟩
  rw [hmap, hmap, hE, PowerSeries.derivative_coe]
  simp [taylor_apply, derivative_comp]

private theorem exists_algebra (K F : Type) [Field K] [Field F]
    [Algebra (RatFunc K) F] [FiniteDimensional (RatFunc K) F] :
    ∃ (_ : Algebra K[X] F) (_ : FaithfulSMul K[X] F) (_ : Algebra.IsAlgebraic K[X] F),
      ∀ f, algebraMap K[X] F f = algebraMap (RatFunc K) F (algebraMap K[X] _ f) := by
  let i := ((algebraMap (RatFunc K) F).comp (algebraMap K[X] (RatFunc K))).toAlgebra
  have : IsScalarTower K[X] (RatFunc K) F := .of_algebraMap_eq' rfl
  have := IsLocalization.isAlgebraic (RatFunc K) (nonZeroDivisors K[X])
  exact ⟨i, .trans _ (RatFunc K) _, .trans _ (RatFunc K) _, fun _ => rfl⟩

private theorem algebraicBasis_of_series {K ι : Type} [Field K] [CharZero K]
    [Fintype ι] [DecidableEq ι] {q : K[X]} {A : Matrix ι ι K[X]} (a : K)
    {Y : Matrix ι ι K⟦X⟧} (hd : Y.det ≠ 0) (ha : ∀ i j, IsAlgebraic K[X] (Y i j))
    (hY : ∀ i k, (taylor a q : K[X]) * PowerSeries.derivative (R := K) (Y i k) =
      ∑ j, (taylor a (A i j) : K[X]) * Y j k) :
    ∃ (F : Type) (_ : Field F) (_ : Algebra (RatFunc K) F) (_ : FiniteDimensional (RatFunc K) F)
      (D : Derivation ℤ F F) (Z : Matrix ι ι F),
      let j : K[X] →+* F := (algebraMap (RatFunc K) F).comp (algebraMap K[X] (RatFunc K))
      (∀ f, D (j f) = j (derivative f)) ∧ Z.det ≠ 0 ∧ j q • Z.map D = A.map j * Z := by
  obtain ⟨Ω, _, _, _, _, _, E, lE, hE⟩ := exists_closure K
  obtain ⟨_, hj, dj⟩ := exists_embedding (.id K) a hE
  obtain ⟨F, _, _, _, ψ, Z, hZ⟩ :
      ∃ (F : Type) (_ : Field F) (_ : Algebra (RatFunc K) F) (_ : FiniteDimensional (RatFunc K) F)
        (ψ : F →ₐ[RatFunc K] Ω) (Z : Matrix ι ι F), ∀ i j, ψ (Z i j) = algebraMap _ Ω (Y i j) := by
    let F := IntermediateField.adjoin (RatFunc K)
      (Set.range fun ij : ι × ι => algebraMap _ Ω (Y ij.1 ij.2))
    refine ⟨F, inferInstance, inferInstance, IntermediateField.finiteDimensional_adjoin ?_, F.val,
      fun i j => ⟨_, IntermediateField.subset_adjoin _ _ ⟨(i, j), rfl⟩⟩, fun _ _ => rfl⟩
    rintro _ ⟨ij, rfl⟩
    refine ((ha ij.1 ij.2).ringHom_of_comp_eq
      ((algebraMap K[X] (RatFunc K)).comp (expansion (.id K) (-a))) (algebraMap K⟦X⟧ Ω)
      ((IsFractionRing.injective K[X] (RatFunc K)).comp (expansion_injective _ _))
      (RingHom.ext fun f => ?_)).isIntegral
    simp [hj, expansion_apply, taylor_taylor, PowerSeries.algebraMap_apply']
  obtain ⟨_, _, _, hF⟩ := exists_algebra K F
  obtain ⟨D, lD, hD⟩ := Leibniz.extend F
    (d := (derivative (R := K)).toAddMonoidHom) (derivative' (R := K)).leibniz
  simp only [hF, LinearMap.toAddMonoidHom_coe] at hD
  have hψ : ∀ z, E (ψ z) = ψ (D z) :=
    lD.unique (R := K[X]) lE ψ fun f => by simp only [hF, hD, RingHom.coe_coe, ψ.commutes, dj]
  refine ⟨F, _, _, ‹_›, .mk' D.toIntLinearMap lD, Z, hD,
    fun h => hd (FaithfulSMul.algebraMap_injective _ Ω ?_), Matrix.ext fun i k => ψ.injective ?_⟩
  · rw [map_zero, ← map_zero ψ, ← h, RingHom.map_det, AlgHom.map_det]
    exact congrArg det (Matrix.ext hZ).symm
  · change ψ (_ * D (Z i k)) = _
    simpa [mul_apply, ← hψ, hZ, hj, hE] using congrArg (algebraMap _ Ω) (hY i k)

theorem fieldForm_of_grothendieck :
    OMA.R_wp_grothendieck_katz_p_curvature_conjecture_R1_H2_R2.H2 := by
  intro h K _ _ r q A hq hp
  have hqK : q.map (algebraMap (𝓞 K) K) ≠ 0 :=
    (Polynomial.map_ne_zero_iff (FaithfulSMul.algebraMap_injective (𝓞 K) K)).mpr hq
  obtain ⟨a, ha⟩ : ∃ a : K, (q.map (algebraMap (𝓞 K) K)).eval a ≠ 0 :=
    not_forall.1 fun hall => hqK (Polynomial.funext (by simpa using hall))
  let q' : K[X] := taylor a (q.map (algebraMap (𝓞 K) K))
  let A' : Matrix (Fin r) (Fin r) K[X] :=
    A.map fun p => taylor a (p.map (algebraMap (𝓞 K) K))
  have hq'_unit : IsUnit (q' : K⟦X⟧) := PowerSeries.isUnit_iff_constantCoeff.2 <| by
    simpa [q', taylor_coeff_zero] using ha.isUnit
  obtain ⟨u, hu⟩ := hq'_unit.exists_right_inv
  obtain ⟨S, hS_eq, hS_const⟩ :=
    exists_solution (u • A'.map fun p : K[X] => (p : K⟦X⟧))
  have hS_solves : ∀ i k, (taylor a (q.map (algebraMap (𝓞 K) K)) : K⟦X⟧) *
      PowerSeries.derivative (R := K) (S i k) =
      ∑ j, (taylor a ((A i j).map (algebraMap (𝓞 K) K)) : K⟦X⟧) * S j k := by
    have hmul : (q' : K⟦X⟧) • S.map (PowerSeries.derivative (R := K)) =
        A'.map (fun p : K[X] => (p : K⟦X⟧)) * S := by
      rw [hS_eq, Matrix.smul_mul, smul_smul, hu, one_smul]
    intro i k
    simpa only [q', A', Matrix.smul_apply, smul_eq_mul, mul_apply, map_apply] using
      congrFun (congrFun hmul i) k
  have hS_det : S.det ≠ 0 := by
    have h1 : PowerSeries.constantCoeff (R := K) S.det = 1 := by
      rw [RingHom.map_det, RingHom.mapMatrix_apply, hS_const, det_one]
    intro h0
    rw [h0, map_zero] at h1
    exact zero_ne_one h1
  obtain ⟨F, _, _, _, D, Y, hD, hd, hY⟩ :=
    algebraicBasis_of_series (q := q.map (algebraMap (𝓞 K) K))
      (A := A.map (Polynomial.map (algebraMap (𝓞 K) K))) a hS_det
      (fun i k => h K r q A hq hp K a (fun j => S j k) (fun j => hS_solves j k) i)
      (fun i k => hS_solves i k)
  obtain ⟨_, _⟩ : ∃ _ : Algebra K F, IsScalarTower K (RatFunc K) F :=
    let i := ((algebraMap (RatFunc K) F).comp (algebraMap K _)).toAlgebra
    ⟨i, .of_algebraMap_eq' rfl⟩
  have hj (f : K[X]) : (algebraMap (RatFunc K) F).comp (algebraMap K[X] _) f =
      aeval (algebraMap (RatFunc K) F RatFunc.X) f := by
    rw [aeval_algebraMap_apply, RatFunc.aeval_X_left_eq_algebraMap, RingHom.comp_apply]
  simp only [funext hj] at hD hY
  have hC (c : K) : D (algebraMap K F c) = 0 := by simpa using hD (C c)
  refine ⟨F, _, _, _, ‹_›, ‹_›,
    .mk' ⟨⟨D, map_add D⟩, fun c z => by simp [Algebra.smul_def, hC]⟩ D.leibniz, Y, ?_,
    (Matrix.isUnit_iff_isUnit_det Y).2 hd.isUnit, ?_⟩
  · exact show D _ = 1 by simpa using hD X
  · simp only [Matrix.map_map, Function.comp_def, aeval_map_algebraMap] at hY
    exact hY

end PCurvatureFieldFormR2H2

theorem OMA.solution : OMA.R_wp_grothendieck_katz_p_curvature_conjecture_R1_H2_R2.H2 :=
  PCurvatureFieldFormR2H2.fieldForm_of_grothendieck
