import OMAReductions.R_wp_for_which_number_fields_does_hilbert_s_tenth_problem_hold_R2_H4_R1
import Mathlib
/-
本文件改编自 dgaz52/manin72 的 Mathproof，按 Apache License 2.0 发布。
原始源码见 https://github.com/dgaz52/manin72 。已调整依赖、定理接口和 Lean 版本。
-/

/-
Copyright (c) 2026 Kevin Buzzard. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Stoll, Claude
-/


section
namespace ManinKP

open WeierstrassCurve WeierstrassCurve.Affine
open scoped NumberField

def MordellWeilNumberField : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K] (W : WeierstrassCurve K)
    [W.IsElliptic], Module.Finite ℤ W.toAffine.Point

def KoymansPaganoRankStability : Prop :=
  ∀ (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
    [DecidableEq K] [DecidableEq L], Module.finrank K L = 2 →
    ∃ W : WeierstrassCurve K, W.IsElliptic ∧
      Module.finrank ℤ (W.baseChange L).toAffine.Point = Module.finrank ℤ W.toAffine.Point ∧
      0 < Module.finrank ℤ W.toAffine.Point


end ManinKP
end
-- ManinKPInvolutionRank

section
namespace ManinKP

section QuadraticRank

variable {M : Type*} [AddCommGroup M]

def involutionFixed (s : M →ₗ[ℤ] M) : Submodule ℤ M :=
  LinearMap.ker (s - LinearMap.id)

def involutionAnti (s : M →ₗ[ℤ] M) : Submodule ℤ M :=
  LinearMap.ker (s + LinearMap.id)

theorem range_sub_id_le_involutionAnti (s : M →ₗ[ℤ] M) (hs : Function.Involutive s) :
    LinearMap.range (s - LinearMap.id) ≤ involutionAnti s := by
  rintro _ ⟨x, rfl⟩
  change s (s x - x) + (s x - x) = 0
  rw [map_sub, hs x]
  abel

theorem neg_double_mem_involutionRange (s : M →ₗ[ℤ] M)
    (x : involutionAnti s) :
    (-2 : ℤ) • (x : M) ∈ LinearMap.range (s - LinearMap.id) := by
  refine ⟨x, ?_⟩
  have hx : s (x : M) + (x : M) = 0 := x.property
  have he : s (x : M) = -(x : M) := eq_neg_of_add_eq_zero_left hx
  change s (x : M) - (x : M) = (-2 : ℤ) • (x : M)
  rw [he]
  abel

theorem finrank_range_sub_id_eq_involutionAnti [Module.Finite ℤ M]
    (s : M →ₗ[ℤ] M) (hs : Function.Involutive s) :
    Module.finrank ℤ (LinearMap.range (s - LinearMap.id)) =
      Module.finrank ℤ (involutionAnti s) := by
  let A := involutionAnti s
  let R := LinearMap.range (s - LinearMap.id)
  have hle : R ≤ A := range_sub_id_le_involutionAnti s hs
  let T : Submodule ℤ A := R.comap A.subtype
  have ht : Module.IsTorsion ℤ (A ⧸ T) := by
    intro y
    refine ⟨⟨-2, mem_nonZeroDivisors_of_ne_zero (by decide)⟩, ?_⟩
    obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective T y
    change (-2 : ℤ) • T.mkQ x = 0
    rw [← map_smul]
    apply (Submodule.Quotient.mk_eq_zero T).2
    change (-2 : ℤ) • (x : M) ∈ R
    exact neg_double_mem_involutionRange s x
  have he := T.finrank_quotient_add_finrank
  rw [ht.finrank_eq_zero, zero_add] at he
  exact (Submodule.comapSubtypeEquivOfLe hle).finrank_eq.symm.trans he

theorem finrank_involution_fixed_add_anti [Module.Finite ℤ M]
    (s : M →ₗ[ℤ] M) (hs : Function.Involutive s) :
    Module.finrank ℤ (involutionFixed s) + Module.finrank ℤ (involutionAnti s) =
      Module.finrank ℤ M := by
  let f : M →ₗ[ℤ] M := s - LinearMap.id
  have h := (LinearMap.ker f).finrank_quotient_add_finrank
  rw [f.quotKerEquivRange.finrank_eq] at h
  rw [← finrank_range_sub_id_eq_involutionAnti s hs]
  change Module.finrank ℤ (LinearMap.ker f) + Module.finrank ℤ (LinearMap.range f) = _
  exact (add_comm _ _).trans h

theorem finrank_involution_fixed_eq_iff_anti_torsion [Module.Finite ℤ M]
    (s : M →ₗ[ℤ] M) (hs : Function.Involutive s) :
    Module.finrank ℤ (involutionFixed s) = Module.finrank ℤ M ↔
      Module.IsTorsion ℤ (involutionAnti s) := by
  have h := finrank_involution_fixed_add_anti s hs
  rw [← Module.finrank_eq_zero_iff_isTorsion]
  omega

theorem finrank_eq_add_of_involution_ranges
    {P Q : Type*} [AddCommGroup P] [AddCommGroup Q] [Module.Finite ℤ M]
    (s : M →ₗ[ℤ] M) (hs : Function.Involutive s)
    (f : P →ₗ[ℤ] M) (g : Q →ₗ[ℤ] M)
    (hf : Function.Injective f) (hg : Function.Injective g)
    (hF : LinearMap.range f = involutionFixed s)
    (hA : LinearMap.range g = involutionAnti s) :
    Module.finrank ℤ P + Module.finrank ℤ Q = Module.finrank ℤ M := by
  have h := finrank_involution_fixed_add_anti s hs
  rw [← hF, ← hA, ← (LinearEquiv.ofInjective f hf).finrank_eq,
    ← (LinearEquiv.ofInjective g hg).finrank_eq] at h
  exact h

end QuadraticRank

end ManinKP
end

-- ManinKPEllipticFixed

section
namespace ManinKP

open WeierstrassCurve.Affine
open scoped WeierstrassCurve.Affine

section QuadraticPoints

variable {K L : Type*} [Field K] [Field L] [Algebra K L] [DecidableEq K] [DecidableEq L]
variable (W : WeierstrassCurve.Affine K)

noncomputable def ellipticGaloisAction (s : L ≃ₐ[K] L) :
    (W⁄L).Point →ₗ[ℤ] (W⁄L).Point :=
  (Point.map (W' := W) s.toAlgHom).toIntLinearMap

noncomputable def ellipticBasePoints :
    (W⁄K).Point →ₗ[ℤ] (W⁄L).Point :=
  (Point.baseChange (W' := W) K L).toIntLinearMap

theorem ellipticBasePoints_injective : Function.Injective (ellipticBasePoints W (L := L)) :=
  Point.map_injective (W' := W) (Algebra.ofId K L)

omit [DecidableEq K] in
theorem ellipticGaloisAction_involutive (s : L ≃ₐ[K] L) (hs : Function.Involutive s) :
    Function.Involutive (ellipticGaloisAction W s) := by
  intro P
  change Point.map s.toAlgHom (Point.map s.toAlgHom P) = P
  rw [Point.map_map]
  have h : s.toAlgHom.comp s.toAlgHom = AlgHom.id K L := by
    ext x
    exact hs x
  rw [h]
  cases P <;> rfl

omit [DecidableEq K] [DecidableEq L] in

theorem mem_range_of_quadraticAut_fixed [FiniteDimensional K L] [IsGalois K L]
    (hd : Module.finrank K L = 2) (s : L ≃ₐ[K] L) (hs : s ≠ 1)
    (x : L) (hx : s x = x) : x ∈ Set.range (algebraMap K L) := by
  have hc := (IsGalois.card_aut_eq_finrank K L).trans hd
  have hu := (Nat.card_eq_two_iff' (1 : L ≃ₐ[K] L)).mp hc
  apply (IsGalois.mem_range_algebraMap_iff_fixed x).mpr
  intro t
  by_cases ht : t = 1
  · simp [ht]
  · rwa [ExistsUnique.unique hu ht hs]

theorem ellipticBasePoints_range_eq_fixed [FiniteDimensional K L] [IsGalois K L]
    (hd : Module.finrank K L = 2) (s : L ≃ₐ[K] L) (hs : s ≠ 1) :
    LinearMap.range (ellipticBasePoints W (L := L)) =
      involutionFixed (ellipticGaloisAction W s) := by
  have hcoord := mem_range_of_quadraticAut_fixed hd s hs
  ext P
  change (∃ Q, ellipticBasePoints W (L := L) Q = P) ↔ ellipticGaloisAction W s P - P = 0
  rw [sub_eq_zero]
  constructor
  · rintro ⟨Q, rfl⟩
    exact Point.map_baseChange s.toAlgHom Q
  · intro hP
    cases P with
    | zero => exact ⟨0, rfl⟩
    | some x y hxy =>
      change Point.map s.toAlgHom (Point.some x y hxy) = Point.some x y hxy at hP
      have hxy' : s.toAlgHom x = x ∧ s.toAlgHom y = y := by
        simpa only [Point.map_some, Point.some.injEq] using hP
      obtain ⟨a, rfl⟩ := hcoord x hxy'.1
      obtain ⟨b, rfl⟩ := hcoord y hxy'.2
      have hab := (W.baseChange_nonsingular (Algebra.ofId K L).injective a b).mp hxy
      exact ⟨Point.some a b hab, rfl⟩

theorem elliptic_finrank_quadratic [FiniteDimensional K L] [IsGalois K L]
    [Module.Finite ℤ (W⁄L).Point]
    (hd : Module.finrank K L = 2) (s : L ≃ₐ[K] L) (hs : s ≠ 1) :
    Module.finrank ℤ (W⁄K).Point +
        Module.finrank ℤ (involutionAnti (ellipticGaloisAction W s)) =
      Module.finrank ℤ (W⁄L).Point := by
  have hc := (IsGalois.card_aut_eq_finrank K L).trans hd
  have hs2 : s ^ 2 = 1 := hc ▸ (pow_card_eq_one' (x := s))
  have hi : Function.Involutive s := by
    intro x
    simpa only [pow_two, AlgEquiv.mul_apply, AlgEquiv.one_apply] using
      congrArg (fun e : L ≃ₐ[K] L => e x) hs2
  have h := finrank_involution_fixed_add_anti _ (ellipticGaloisAction_involutive W s hi)
  rw [← ellipticBasePoints_range_eq_fixed W hd s hs,
    ← (LinearEquiv.ofInjective _ (ellipticBasePoints_injective W (L := L))).finrank_eq] at h
  exact h

theorem elliptic_finrank_quadratic_eq_iff [FiniteDimensional K L] [IsGalois K L]
    [Module.Finite ℤ (W⁄L).Point]
    (hd : Module.finrank K L = 2) (s : L ≃ₐ[K] L) (hs : s ≠ 1) :
    Module.finrank ℤ (W⁄K).Point = Module.finrank ℤ (W⁄L).Point ↔
      Module.IsTorsion ℤ (involutionAnti (ellipticGaloisAction W s)) := by
  have h := elliptic_finrank_quadratic W hd s hs
  rw [← Module.finrank_eq_zero_iff_isTorsion]
  omega

end QuadraticPoints

end ManinKP
end

-- GlueStollVariableChange

section
namespace WeierstrassCurve.Affine

variable {F : Type*} [Field F] (W : WeierstrassCurve F) (C : VariableChange F)

lemma variableChange_negY (x y : F) :
    W.toAffine.negY ((C.u : F) ^ 2 * x + C.r)
        ((C.u : F) ^ 3 * y + (C.u : F) ^ 2 * C.s * x + C.t)
      = (C.u : F) ^ 3 * (C • W).toAffine.negY x y + (C.u : F) ^ 2 * C.s * x + C.t := by
  simp [negY, variableChange_a₁, variableChange_a₃]
  field

lemma variableChange_negY_ne {x₁ x₂ y₁ y₂ : F}
    (hxy : ¬(x₁ = x₂ ∧ y₁ = (C • W).toAffine.negY x₂ y₂)) :
    ¬((C.u : F) ^ 2 * x₁ + C.r = (C.u : F) ^ 2 * x₂ + C.r ∧
      (C.u : F) ^ 3 * y₁ + (C.u : F) ^ 2 * C.s * x₁ + C.t = W.toAffine.negY
        ((C.u : F) ^ 2 * x₂ + C.r) ((C.u : F) ^ 3 * y₂ + (C.u : F) ^ 2 * C.s * x₂ + C.t)) := by
  have hu : (C.u : F) ≠ 0 := C.u.ne_zero
  intro ⟨hX, hY⟩
  have hx : x₁ = x₂ := mul_left_cancel₀ (pow_ne_zero 2 hu) (by linear_combination hX)
  subst hx
  rw [variableChange_negY] at hY
  exact hxy ⟨rfl, mul_left_cancel₀ (pow_ne_zero 3 hu) (by linear_combination hY)⟩

lemma variableChange_addX (x₁ x₂ ℓ : F) :
    W.toAffine.addX ((C.u : F) ^ 2 * x₁ + C.r) ((C.u : F) ^ 2 * x₂ + C.r) ((C.u : F) * ℓ + C.s)
      = (C.u : F) ^ 2 * (C • W).toAffine.addX x₁ x₂ ℓ + C.r := by
  simp [addX, variableChange_a₁, variableChange_a₂]
  field

lemma variableChange_negAddY (x₁ x₂ y₁ ℓ : F) :
    W.toAffine.negAddY ((C.u : F) ^ 2 * x₁ + C.r) ((C.u : F) ^ 2 * x₂ + C.r)
        ((C.u : F) ^ 3 * y₁ + (C.u : F) ^ 2 * C.s * x₁ + C.t) ((C.u : F) * ℓ + C.s)
      = (C.u : F) ^ 3 * (C • W).toAffine.negAddY x₁ x₂ y₁ ℓ
        + (C.u : F) ^ 2 * C.s * (C • W).toAffine.addX x₁ x₂ ℓ + C.t := by
  simp [negAddY, addX, variableChange_a₁, variableChange_a₂]
  field

lemma variableChange_addY (x₁ x₂ y₁ ℓ : F) :
    W.toAffine.addY ((C.u : F) ^ 2 * x₁ + C.r) ((C.u : F) ^ 2 * x₂ + C.r)
        ((C.u : F) ^ 3 * y₁ + (C.u : F) ^ 2 * C.s * x₁ + C.t) ((C.u : F) * ℓ + C.s)
      = (C.u : F) ^ 3 * (C • W).toAffine.addY x₁ x₂ y₁ ℓ
        + (C.u : F) ^ 2 * C.s * (C • W).toAffine.addX x₁ x₂ ℓ + C.t := by
  simp only [addY, variableChange_negAddY, variableChange_addX, variableChange_negY]

lemma variableChange_slope [DecidableEq F] {x₁ x₂ y₁ y₂ : F}
    (h₁ : (C • W).toAffine.Equation x₁ y₁) (h₂ : (C • W).toAffine.Equation x₂ y₂)
    (hxy : ¬(x₁ = x₂ ∧ y₁ = (C • W).toAffine.negY x₂ y₂)) :
    W.toAffine.slope ((C.u : F) ^ 2 * x₁ + C.r) ((C.u : F) ^ 2 * x₂ + C.r)
        ((C.u : F) ^ 3 * y₁ + (C.u : F) ^ 2 * C.s * x₁ + C.t)
        ((C.u : F) ^ 3 * y₂ + (C.u : F) ^ 2 * C.s * x₂ + C.t)
      = (C.u : F) * (C • W).toAffine.slope x₁ x₂ y₁ y₂ + C.s := by
  have hu : (C.u : F) ≠ 0 := C.u.ne_zero
  rcases eq_or_ne x₁ x₂ with rfl | hx
  · have hy : y₁ ≠ (C • W).toAffine.negY x₁ y₂ := fun h ↦ hxy ⟨rfl, h⟩
    obtain rfl := Y_eq_of_Y_ne h₁ h₂ rfl hy
    have hΦy : (C.u : F) ^ 3 * y₁ + (C.u : F) ^ 2 * C.s * x₁ + C.t
        ≠ W.toAffine.negY ((C.u : F) ^ 2 * x₁ + C.r)
            ((C.u : F) ^ 3 * y₁ + (C.u : F) ^ 2 * C.s * x₁ + C.t) := by
      rw [variableChange_negY]
      exact fun h ↦ hy (mul_left_cancel₀ (pow_ne_zero 3 hu) (by linear_combination h))
    rw [W.toAffine.slope_of_Y_ne rfl hΦy, (C • W).toAffine.slope_of_Y_ne rfl hy,
      ← mul_div_assoc, div_add' _ _ _ (sub_ne_zero.mpr hy),
      div_eq_div_iff (sub_ne_zero.mpr hΦy) (sub_ne_zero.mpr hy)]
    simp [negY, variableChange_a₁, variableChange_a₂, variableChange_a₃, variableChange_a₄]
    field
  · have hΦx : (C.u : F) ^ 2 * x₁ + C.r ≠ (C.u : F) ^ 2 * x₂ + C.r := by
      simpa [mul_right_inj' (pow_ne_zero 2 hu)] using hx
    rw [W.toAffine.slope_of_X_ne hΦx, (C • W).toAffine.slope_of_X_ne hx]
    have h1 := sub_ne_zero.mpr hΦx
    have h2 := sub_ne_zero.mpr hx
    field

lemma variableChange_equation (x y : F) :
    W.toAffine.Equation ((C.u : F) ^ 2 * x + C.r)
        ((C.u : F) ^ 3 * y + (C.u : F) ^ 2 * C.s * x + C.t)
      ↔ (C • W).toAffine.Equation x y := by
  have hu : (C.u : F) ≠ 0 := C.u.ne_zero
  simp only [equation_iff', variableChange_a₁, variableChange_a₂, variableChange_a₃,
    variableChange_a₄, variableChange_a₆, Units.val_inv_eq_inv_val, field]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩ <;> linear_combination h

namespace Point

variable [W.IsElliptic]

def mapVariableChangeFun : (C • W).toAffine.Point → W.toAffine.Point
  | .zero => .zero
  | .some x y h => .some ((C.u : F) ^ 2 * x + C.r)
      ((C.u : F) ^ 3 * y + (C.u : F) ^ 2 * C.s * x + C.t)
      (equation_iff_nonsingular.mp
        ((variableChange_equation W C x y).mpr (equation_iff_nonsingular.mpr h)))

@[simp] lemma mapVariableChangeFun_zero : mapVariableChangeFun W C 0 = 0 := rfl

lemma mapVariableChangeFun_some {x y : F} (h : (C • W).toAffine.Nonsingular x y) :
    mapVariableChangeFun W C (.some x y h)
      = .some ((C.u : F) ^ 2 * x + C.r) ((C.u : F) ^ 3 * y + (C.u : F) ^ 2 * C.s * x + C.t)
          (equation_iff_nonsingular.mp
            ((variableChange_equation W C x y).mpr (equation_iff_nonsingular.mpr h))) := rfl

lemma some_eq_some (W : WeierstrassCurve F) {x₁ x₂ y₁ y₂ : F} (hx : x₁ = x₂) (hy : y₁ = y₂)
    {h₁ : W.toAffine.Nonsingular x₁ y₁} {h₂ : W.toAffine.Nonsingular x₂ y₂} :
    (some x₁ y₁ h₁ : W.toAffine.Point) = some x₂ y₂ h₂ := by
  subst hx hy; rfl

lemma mapVariableChangeFun_injective :
    Function.Injective (mapVariableChangeFun W C) := by
  have hu : (C.u : F) ≠ 0 := C.u.ne_zero
  rintro (_ | ⟨x₁, y₁, h₁⟩) (_ | ⟨x₂, y₂, h₂⟩) h
  · rfl
  · simp [mapVariableChangeFun] at h
  · simp [mapVariableChangeFun] at h
  · rw [mapVariableChangeFun_some, mapVariableChangeFun_some] at h
    injection h with hX hY
    have hx : x₁ = x₂ := mul_left_cancel₀ (pow_ne_zero 2 hu) (by linear_combination hX)
    exact some_eq_some (C • W) hx
      (mul_left_cancel₀ (pow_ne_zero 3 hu) (by linear_combination hY - (C.u : F) ^ 2 * C.s * hx))

variable [DecidableEq F]

def equivOfEq {V V' : WeierstrassCurve F} (h : V = V') :
    V.toAffine.Point ≃+ V'.toAffine.Point := by
  subst h; exact AddEquiv.refl _

@[simp] lemma equivOfEq_some {V V' : WeierstrassCurve F} (h : V = V') {x y : F}
    (hns : V.toAffine.Nonsingular x y) :
    equivOfEq h (some x y hns) = some x y (h ▸ hns) := by
  subst h; rfl

def mapVariableChange : (C • W).toAffine.Point →+ W.toAffine.Point where
  toFun := mapVariableChangeFun W C
  map_zero' := rfl
  map_add' := by
    rintro (_ | ⟨x₁, y₁, h₁⟩) (_ | ⟨x₂, y₂, h₂⟩)
    any_goals rfl
    simp only [mapVariableChangeFun_some]
    have e₁ : (C • W).toAffine.Equation x₁ y₁ := equation_iff_nonsingular.mpr h₁
    have e₂ : (C • W).toAffine.Equation x₂ y₂ := equation_iff_nonsingular.mpr h₂
    by_cases hxy : x₁ = x₂ ∧ y₁ = (C • W).toAffine.negY x₂ y₂
    · rw [add_of_Y_eq hxy.1 hxy.2, mapVariableChangeFun_zero]
      refine (add_of_Y_eq ?_ ?_).symm
      · rw [hxy.1]
      · rw [variableChange_negY, hxy.2, hxy.1]
    · rw [add_some hxy, mapVariableChangeFun_some, add_some (variableChange_negY_ne W C hxy)]
      simp only [variableChange_slope W C e₁ e₂ hxy, variableChange_addX, variableChange_addY]

def equivVariableChange : (C • W).toAffine.Point ≃+ W.toAffine.Point :=
  have hright : ∀ P, mapVariableChangeFun W C
      (mapVariableChangeFun (C • W) C⁻¹ (equivOfEq (inv_smul_smul C W).symm P)) = P := by
    have hu : (C.u : F) ≠ 0 := C.u.ne_zero
    rintro (_ | ⟨X, Y, h⟩)
    · simp [← zero_def]
    · rw [equivOfEq_some, mapVariableChangeFun_some, mapVariableChangeFun_some]
      refine some_eq_some W ?_ ?_ <;>
        (simp only [VariableChange.inv_def, Units.val_inv_eq_inv_val]; field)
  { toFun := mapVariableChangeFun W C
    invFun := fun P ↦ mapVariableChangeFun (C • W) C⁻¹ (equivOfEq (inv_smul_smul C W).symm P)
    left_inv := Function.RightInverse.leftInverse_of_injective hright
      (mapVariableChangeFun_injective W C)
    right_inv := hright
    map_add' := (mapVariableChange W C).map_add' }

lemma equivVariableChange_some {x y : F} (h : (C • W).toAffine.Nonsingular x y) :
    equivVariableChange W C (.some x y h)
      = .some ((C.u : F) ^ 2 * x + C.r) ((C.u : F) ^ 3 * y + (C.u : F) ^ 2 * C.s * x + C.t)
          (equation_iff_nonsingular.mp
            ((variableChange_equation W C x y).mpr (equation_iff_nonsingular.mpr h))) := rfl

end Point

end WeierstrassCurve.Affine

end

-- GlueStollBasic

section
section Group

variable {G H : Type*} [Group G] [Group H]

def MonoidHom.ofMapMulMulEqOne {f : G → H} (hf₁ : f 1 = 1)
    (hf : ∀ a b c, a * b * c = 1 → f a * f b * f c = 1) :
    G →* H :=
  .ofMapMulInv f fun x y ↦ by
    have (x : G) : f x⁻¹ = (f x)⁻¹ := by
      rw [← mul_eq_one_iff_eq_inv', ← mul_one (_ * _)]
      nth_rewrite 1 [← hf₁]
      exact hf _ _ _ <| by group
    rw [eq_mul_inv_iff_mul_eq, eq_comm, ← inv_mul_eq_one, ← mul_assoc, ← this]
    exact hf _ _ _ <| by group

lemma MonoidHom.coe_ofMapMulMulEqOne {f : G → H} (hf₁ : f 1 = 1)
    (hf : ∀ a b c, a * b * c = 1 → f a * f b * f c = 1) :
    ⇑(ofMapMulMulEqOne hf₁ hf) = f :=
  rfl

lemma Subgroup.finite_comap_of_injective {f : G →* H} (hf : Function.Injective f)
    (S : Subgroup H) [Finite S] : Finite (S.comap f) :=
  .of_injective (fun x ↦ (⟨f x, x.2⟩ : S)) fun _ _ h ↦
    Subtype.ext <| hf <| congrArg Subtype.val h

instance Subgroup.instFinitePi {ι : Type*} [Finite ι] {G : ι → Type*} [(i : ι) → Group (G i)]
    {S : (i : ι) → Subgroup (G i)} [(i : ι) → Finite (S i)] :
    Finite (Subgroup.pi Set.univ S) :=
  .of_injective (fun x i ↦ (⟨x.1 i, x.2 i (Set.mem_univ i)⟩ : S i)) fun _ _ h ↦
    Subtype.ext <| funext fun i ↦ congrArg Subtype.val (congrFun h i)

end Group

section Units

variable {α : Type*} [Monoid α]

lemma IsUnit.exists_pow_eq_unit_iff {a : α} (h : IsUnit a) (n : ℕ) :
    (∃ x, x ^ n = h.unit) ↔ ∃ x, x ^ n = a := by
  refine ⟨fun ⟨x, hx⟩ ↦ ⟨x, ?_⟩, fun ⟨x, hx⟩ ↦ ?_⟩
  · simpa using congrArg Units.val hx
  · cases n with
    | zero => exact ⟨1, Units.ext (by simpa using hx)⟩
    | succ _ => exact ⟨(isUnit_pow_succ_iff.mp (hx ▸ h)).unit, Units.ext hx⟩

theorem Squarefree.map {β : Type*} [Monoid β] (e : α ≃* β) {r : α} (h : Squarefree r) :
    Squarefree (e r) := by
  intro x ⟨c, hc⟩
  have hd : e.symm x * e.symm x ∣ r :=
    ⟨e.symm c, by simpa [mul_assoc] using congrArg e.symm hc⟩
  simpa using (h _ hd).map e

end Units

section modPow

lemma IsAlgClosed.of_ringEquiv' {k K : Type*} [Field k] [Field K] [IsAlgClosed k]
    (e : k ≃+* K) : IsAlgClosed K := by
  refine IsAlgClosed.of_exists_root _ fun p _ hpi ↦ ?_
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_root (p.map (e.symm : K →+* k))
    (by rw [Polynomial.degree_map]; exact (Polynomial.degree_pos_of_irreducible hpi).ne')
  refine ⟨e z, (map_eq_zero_iff (e.symm : K →+* k) e.symm.injective).mp ?_⟩
  rw [← Polynomial.eval₂_at_apply, ← Polynomial.eval_map,
    show (e.symm : K →+* k) (e z) = z from e.symm_apply_apply z]
  exact hz

abbrev Units.modPow (α : Type*) [CommMonoid α] (n : ℕ) : Type _ :=
  αˣ ⧸ (powMonoidHom n : αˣ →* αˣ).range

def QuotientGroup.congrRangePowMonoidHom {G H : Type*} [CommGroup G] [CommGroup H]
    (e : G ≃* H) (n : ℕ) :
    G ⧸ (powMonoidHom n : G →* G).range ≃* H ⧸ (powMonoidHom n : H →* H).range :=
  QuotientGroup.congr _ _ e <| by
    ext x
    simp only [Subgroup.mem_map, MonoidHom.mem_range, powMonoidHom_apply]
    refine ⟨?_, ?_⟩
    · rintro ⟨_, ⟨u, rfl⟩, rfl⟩
      exact ⟨e u, by simp⟩
    · rintro ⟨u, rfl⟩
      exact ⟨e.symm u ^ n, ⟨_, rfl⟩, by simp⟩

namespace Units.modPow

variable {α β : Type*} [CommMonoid α] [CommMonoid β] {a b c : α}

open QuotientGroup

lemma unit_eq_one_iff (ha : IsUnit a) (n : ℕ) :
    (ha.unit : Units.modPow α n) = 1 ↔ ∃ z, z ^ n = a := by
  simp [IsUnit.exists_pow_eq_unit_iff]

lemma unit_mul_unit_mul_unit_eq_one_iff (ha : IsUnit a) (hb : IsUnit b) (hc : IsUnit c) (n : ℕ) :
    (ha.unit : Units.modPow α n) * hb.unit * hc.unit = 1 ↔ ∃ z, z ^ n = a * b * c := by
  simp only [← mk_mul, ← IsUnit.unit_mul]
  exact unit_eq_one_iff ((ha.mul hb).mul hc) n

lemma mk_eq_one_iff {u : αˣ} (n : ℕ) :
    (QuotientGroup.mk u : Units.modPow α n) = 1 ↔ ∃ w : αˣ, w ^ n = u := by
  simp

lemma mk_eq_mk_iff {u v : αˣ} (n : ℕ) :
    (QuotientGroup.mk u : Units.modPow α n) = QuotientGroup.mk v ↔ ∃ w : αˣ, v = u * w ^ n := by
  simp only [QuotientGroup.eq, MonoidHom.mem_range, powMonoidHom_apply]
  exact ⟨fun ⟨w, hw⟩ ↦ ⟨w, by rw [hw]; group⟩, fun ⟨w, hw⟩ ↦ ⟨w, by rw [hw]; group⟩⟩

lemma mk_eq_one_iff_isSquare {u : αˣ} :
    (QuotientGroup.mk u : Units.modPow α 2) = 1 ↔ IsSquare (u : α) := by
  rw [mk_eq_one_iff]
  refine ⟨fun ⟨w, hw⟩ ↦ ⟨w, by rw [← hw]; push_cast [sq]; rfl⟩, fun ⟨s, hs⟩ ↦ ?_⟩
  have hsu : IsUnit s := isUnit_of_mul_isUnit_left (hs ▸ u.isUnit)
  exact ⟨hsu.unit, Units.ext (by rw [Units.val_pow_eq_pow_val, IsUnit.unit_spec, sq, ← hs])⟩

@[simp]
lemma pow_eq_one {n : ℕ} (m : Units.modPow α n) : m ^ n = 1 := by
  obtain ⟨u, rfl⟩ := mk'_surjective _ m
  rw [mk'_apply, ← mk_pow]
  exact (mk_eq_one_iff n).mpr ⟨u, rfl⟩

lemma subsingleton_of_forall_exists_pow {n : ℕ} (h : ∀ u : αˣ, ∃ w : αˣ, w ^ n = u) :
    Subsingleton (Units.modPow α n) := by
  refine ⟨fun a b ↦ ?_⟩
  induction a using QuotientGroup.induction_on with
  | H u =>
    induction b using QuotientGroup.induction_on with
    | H w => rw [(mk_eq_one_iff n).mpr (h u), (mk_eq_one_iff n).mpr (h w)]

lemma subsingleton_of_isAlgClosed (K : Type*) [Field K] [IsAlgClosed K] {n : ℕ} (hn : n ≠ 0) :
    Subsingleton (Units.modPow K n) := by
  refine subsingleton_of_forall_exists_pow fun u ↦ ?_
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (u : K) (Nat.pos_of_ne_zero hn)
  have hz0 : z ≠ 0 := fun h0 ↦ u.ne_zero (by rw [← hz, h0, zero_pow hn])
  exact ⟨Units.mk0 z hz0, Units.ext (by simp [hz])⟩

def map (φ : α →* β) (n : ℕ) : Units.modPow α n →* Units.modPow β n :=
  QuotientGroup.map _ _ (Units.map φ) <| by
    rintro _ ⟨u, rfl⟩
    exact ⟨Units.map φ u, by simp [powMonoidHom]⟩

@[simp]
lemma map_mk (φ : α →* β) (n : ℕ) (u : αˣ) :
    map φ n (QuotientGroup.mk u) = QuotientGroup.mk (Units.map φ u) :=
  rfl

@[simp]
lemma map_id (n : ℕ) : map (MonoidHom.id α) n = MonoidHom.id (Units.modPow α n) := by
  ext
  simp

lemma map_comp {γ : Type*} [CommMonoid γ] (ψ : β →* γ) (φ : α →* β) (n : ℕ) :
    (map ψ n).comp (map φ n) = map (ψ.comp φ) n := by
  ext
  simp

@[simp]
lemma map_unit (φ : α →* β) (n : ℕ) (ha : IsUnit a) :
    map φ n (ha.unit : Units.modPow α n) = ((ha.map φ).unit : Units.modPow β n) := by
  rw [map, ← mk'_apply, map_mk']
  exact congrArg _ (Units.ext rfl)

def congr (e : α ≃* β) (n : ℕ) : Units.modPow α n ≃* Units.modPow β n :=
  congrRangePowMonoidHom (Units.mapEquiv e) n

lemma subsingleton_of_isAlgClosed_of_isIntegral (k K : Type*) [Field k] [IsAlgClosed k]
    [CommRing K] [IsDomain K] [Algebra k K] [Algebra.IsIntegral k K] {n : ℕ} (hn : n ≠ 0) :
    Subsingleton (Units.modPow K n) :=
  have : Subsingleton (Units.modPow k n) := subsingleton_of_isAlgClosed k hn
  (congr (RingEquiv.ofBijective (algebraMap k K)
    IsAlgClosed.algebraMap_bijective_of_isIntegral).toMulEquiv n).symm.toEquiv.subsingleton

lemma bijective_map {φ : α →* β} (hφ : Function.Bijective φ) (n : ℕ) :
    Function.Bijective (map φ n) := by
  have h : ⇑(map φ n) = ⇑(congr (MulEquiv.ofBijective φ hφ) n) := by
    ext m
    induction m using QuotientGroup.induction_on with
    | H u => rfl
  rw [h]
  exact (congr (MulEquiv.ofBijective φ hφ) n).bijective

noncomputable def piEquiv {ι : Type*} (α : ι → Type*) [(i : ι) → CommMonoid (α i)] (n : ℕ) :
    Units.modPow ((i : ι) → α i) n ≃* ((i : ι) → Units.modPow (α i) n) :=
  (congrRangePowMonoidHom MulEquiv.piUnits n).trans <|
    mulEquivPiModRangePowMonoidHom (fun i ↦ (α i)ˣ) n

@[simp]
lemma piEquiv_mk {ι : Type*} (α : ι → Type*) [(i : ι) → CommMonoid (α i)] (n : ℕ)
    (u : ((i : ι) → α i)ˣ) (i : ι) :
    piEquiv α n (QuotientGroup.mk u) i = QuotientGroup.mk (MulEquiv.piUnits u i) := by
  simp [piEquiv, congrRangePowMonoidHom, mulEquivPiModRangePowMonoidHom_apply]

end Units.modPow

end modPow

section Ideal

lemma Ideal.comap_ne_bot_of_comap_comap_ne_bot {R S T : Type*} [CommRing R] [CommRing S]
    [CommRing T] {ρ : R →+* S} {φ : S →+* T} (hρ : Function.Injective ρ) {I : Ideal T}
    (h : (I.comap φ).comap ρ ≠ ⊥) : I.comap φ ≠ ⊥ := fun h0 ↦
  h (by rw [h0, ← RingHom.ker_eq_comap_bot, (RingHom.injective_iff_ker_eq_bot ρ).mp hρ])

end Ideal

section LinearAlgebra

lemma linearIndependent_of_diagonal {ι A : Type*} [CommRing A] [NoZeroDivisors A]
    {u : ι → ι → A} (hd : ∀ i, u i i ≠ 0) (ho : ∀ i j, j ≠ i → u i j = 0) :
    LinearIndependent A u := by
  rw [linearIndependent_iff']
  intro s g hg i hi
  have h := congrFun hg i
  rw [Finset.sum_apply, Pi.zero_apply,
    Finset.sum_eq_single i
      (fun j _ hji ↦ by rw [Pi.smul_apply, ho j i (fun hc ↦ hji (hc ▸ rfl)), smul_zero])
      (fun hni ↦ absurd hi hni),
    Pi.smul_apply, smul_eq_mul] at h
  exact (mul_eq_zero.mp h).resolve_right (hd i)

theorem Matrix.det_blockDiagonal' {ι : Type*} [Fintype ι] [DecidableEq ι] {η : ι → Type*}
    [(i : ι) → Fintype (η i)] [(i : ι) → DecidableEq (η i)] {R : Type*} [CommRing R]
    (M : (i : ι) → Matrix (η i) (η i) R) :
    (Matrix.blockDiagonal' M).det = ∏ i, (M i).det := by
  let : LinearOrder ι := LinearOrder.lift' _ (Fintype.equivFin ι).injective
  have hbt : (blockDiagonal' M).BlockTriangular Sigma.fst := by
    intro x y h
    obtain ⟨k, i⟩ := x
    obtain ⟨k', j⟩ := y
    exact blockDiagonal'_apply_ne _ _ _ h.ne'
  rw [hbt.det_fintype]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  let e : {x : Σ i, η i // x.fst = k} ≃ η k :=
    { toFun := fun x ↦ x.2 ▸ x.1.2
      invFun := fun j ↦ ⟨⟨k, j⟩, rfl⟩
      left_inv := fun ⟨⟨k', j⟩, h⟩ ↦ by subst h; rfl
      right_inv := fun j ↦ rfl }
  rw [← Matrix.det_reindex_self e]
  congr 1
  ext j j'
  simp [e, Matrix.toSquareBlock_def]

theorem LinearMap.det_pi' {R : Type*} [CommRing R] {ι : Type*} [Fintype ι] {S : ι → Type*}
    [(i : ι) → AddCommGroup (S i)] [(i : ι) → Module R (S i)]
    [(i : ι) → Module.Free R (S i)] [(i : ι) → Module.Finite R (S i)]
    (f : (i : ι) → S i →ₗ[R] S i) :
    (LinearMap.pi fun i ↦ (f i).comp (LinearMap.proj i)).det = ∏ i, (f i).det := by
  classical
  let b (i : ι) := Module.Free.chooseBasis R (S i)
  rw [← LinearMap.det_toMatrix (Pi.basis b)]
  have h : LinearMap.toMatrix (Pi.basis b) (Pi.basis b)
        (LinearMap.pi fun i ↦ (f i).comp (LinearMap.proj i))
      = Matrix.blockDiagonal' fun i ↦ LinearMap.toMatrix (b i) (b i) (f i) := by
    ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
    rcases eq_or_ne i₁ j₁ with rfl | hne
    · simp [LinearMap.toMatrix_apply']
    · simp [LinearMap.toMatrix_apply', Matrix.blockDiagonal'_apply_ne _ _ _ hne,
        Pi.single_eq_of_ne hne]
  rw [h, Matrix.det_blockDiagonal']
  simp [LinearMap.det_toMatrix]

end LinearAlgebra

section Valuation

open Polynomial

variable {L Γ : Type*} [CommRing L] [LinearOrderedCommGroupWithZero Γ] (ν : Valuation L Γ)
  {t a b : L}

lemma Valuation.map_natCast_le_one {R : Type*} [Ring R] (ν : Valuation R Γ) (n : ℕ) :
    ν (n : R) ≤ 1 := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Nat.cast_succ]
    exact (ν.map_add _ _).trans (max_le ih ν.map_one.le)

lemma Valuation.eq_one_of_mul_eq_one (ha : ν a ≤ 1) (hb : ν b ≤ 1) (hab : ν (a * b) = 1) :
    ν a = 1 := by
  refine le_antisymm ha ?_
  calc (1 : Γ) = ν a * ν b := by rw [← map_mul, hab]
    _ ≤ ν a * 1 := by gcongr
    _ = ν a := mul_one _

lemma Valuation.map_eval_eq_of_one_lt {p : L[X]} (hp : p.Monic)
    (hcoeff : ∀ i < p.natDegree, ν (p.coeff i) ≤ 1) (ht : 1 < ν t) :
    ν (p.eval t) = ν t ^ p.natDegree := by
  set n := p.natDegree with hn
  have h0 : ν t ≠ 0 := (zero_lt_one.trans ht).ne'
  have heval : p.eval t = (∑ i ∈ Finset.range n, p.coeff i * t ^ i) + t ^ n := by
    rw [eval_eq_sum_range, Finset.sum_range_succ, hp.coeff_natDegree, one_mul]
  have hlt : ν (∑ i ∈ Finset.range n, p.coeff i * t ^ i) < ν (t ^ n) := by
    rw [map_pow]
    refine ν.map_sum_lt (pow_ne_zero n h0) fun i hi ↦ ?_
    rw [Finset.mem_range] at hi
    calc ν (p.coeff i * t ^ i) ≤ 1 * ν t ^ i := by
          rw [map_mul, map_pow]; gcongr; exact hcoeff i hi
      _ = ν t ^ i := one_mul _
      _ < ν t ^ n := pow_lt_pow_right₀ ht hi
  rw [heval, ν.map_add_eq_of_lt_right hlt, map_pow]

lemma Valuation.le_one_of_root_monic {p : L[X]} (hp : p.Monic)
    (hcoeff : ∀ i < p.natDegree, ν (p.coeff i) ≤ 1) (hdeg : p.natDegree ≠ 0)
    (heq : p.eval t = 0) :
    ν t ≤ 1 := by
  by_contra! hlt
  have h := ν.map_eval_eq_of_one_lt hp hcoeff hlt
  rw [heq, map_zero] at h
  exact (zero_lt_one.trans hlt).ne' (pow_eq_zero_iff hdeg |>.mp h.symm)

end Valuation

section DedekindDomain

open IsDedekindDomain

variable {R : Type*} [CommRing R] [IsDedekindDomain R]
  {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]

lemma IsDedekindDomain.HeightOneSpectrum.finite_setOf_valuation_ne_one {x : K} (hx : x ≠ 0) :
    {v : HeightOneSpectrum R | v.valuation K x ≠ 1}.Finite := by
  refine ((Support.finite R x).union (Support.finite R x⁻¹)).subset fun v hv ↦ ?_
  rcases lt_or_gt_of_ne hv with h | h
  · refine .inr ?_
    rw [Support, Set.mem_ofPred_eq, map_inv₀,
      one_lt_inv₀ (zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr hx))]
    exact h
  · exact .inl h

lemma Set.integer_mono {S T : Set (HeightOneSpectrum R)} (hST : S ⊆ T) :
    S.integer K ≤ T.integer K :=
  fun _ hx v hv ↦ hx v fun hvS ↦ hv (hST hvS)

lemma Set.unit_mono {S T : Set (HeightOneSpectrum R)} (hST : S ⊆ T) : S.unit K ≤ T.unit K :=
  fun _ hx v hv ↦ hx v fun hvS ↦ hv (hST hvS)

lemma IsDedekindDomain.HeightOneSpectrum.le_count_iff_le {A : Type*} [CommRing A]
    [IsDedekindDomain A] (v : HeightOneSpectrum A) {J : Ideal A} (hJ : J ≠ ⊥) (k : ℕ) :
    k ≤ (Associates.mk v.asIdeal).count (Associates.mk J).factors ↔ J ≤ v.asIdeal ^ k := by
  rw [← Associates.prime_pow_dvd_iff_le (Associates.mk_ne_zero.mpr hJ) v.associates_irreducible,
    ← Associates.mk_pow, Associates.mk_le_mk_iff_dvd, Ideal.dvd_iff_le]

lemma IsDedekindDomain.HeightOneSpectrum.le_count_iff {A : Type*} [CommRing A]
    [IsDedekindDomain A] (v : HeightOneSpectrum A) {x : A} (hx : x ≠ 0) (k : ℕ) :
    k ≤ Associates.count (Associates.mk v.asIdeal) (Associates.mk (Ideal.span {x})).factors ↔
      x ∈ v.asIdeal ^ k := by
  rw [v.le_count_iff_le (fun h ↦ hx (Ideal.span_singleton_eq_bot.mp h)) k,
    Ideal.span_singleton_le_iff_mem]

lemma IsDedekindDomain.HeightOneSpectrum.valuationOfNeZero_eq_iff (v : HeightOneSpectrum R)
    (u : Kˣ) (m : Multiplicative ℤ) :
    v.valuationOfNeZero u = m ↔ v.valuation K (u : K) = (m : WithZero (Multiplicative ℤ)) := by
  rw [← WithZero.coe_inj, valuationOfNeZero_eq]

lemma IsDedekindDomain.HeightOneSpectrum.dvd_toAdd_valuationOfNeZero (v : HeightOneSpectrum R)
    {n : ℕ} {u z : Kˣ} (h : v.valuation K (u : K) = v.valuation K (z : K) ^ n) :
    (n : ℤ) ∣ Multiplicative.toAdd (v.valuationOfNeZero u) := by
  have hu : v.valuationOfNeZero u = v.valuationOfNeZero z ^ n := by
    rw [valuationOfNeZero_eq_iff]
    push_cast
    rw [valuationOfNeZero_eq, h]
  exact ⟨Multiplicative.toAdd (v.valuationOfNeZero z), by rw [hu]; simp [toAdd_pow]⟩

lemma IsDedekindDomain.HeightOneSpectrum.valuationOfNeZeroMod_mk (v : HeightOneSpectrum R)
    (n : ℕ) (u : Kˣ) :
    v.valuationOfNeZeroMod n (QuotientGroup.mk u) =
      Multiplicative.ofAdd ((Multiplicative.toAdd (v.valuationOfNeZero u) : ℤ) : ZMod n) :=
  rfl

lemma IsDedekindDomain.HeightOneSpectrum.valuationOfNeZeroMod_mk_eq_one_iff
    (v : HeightOneSpectrum R) (n : ℕ) (u : Kˣ) :
    v.valuationOfNeZeroMod n (QuotientGroup.mk u) = 1 ↔
      (n : ℤ) ∣ Multiplicative.toAdd (v.valuationOfNeZero u) := by
  rw [valuationOfNeZeroMod_mk, ofAdd_eq_one, ZMod.intCast_zmod_eq_zero_iff_dvd]

lemma IsDedekindDomain.HeightOneSpectrum.valuation_algebraMap_eq_one_of_pow_eq_span
    {v w : HeightOneSpectrum R} (hne : w ≠ v) {n : ℕ} {π : R}
    (h : v.asIdeal ^ n = Ideal.span {π}) :
    w.valuation K (algebraMap R K π) = 1 := by
  refine w.valuation_eq_one_iff_notMem.mpr fun hmem ↦ hne (HeightOneSpectrum.ext ?_).symm
  refine v.isMaximal.eq_of_le w.isPrime.ne_top (Ideal.IsPrime.le_of_pow_le (n := n) ?_)
  rwa [h, Ideal.span_le, Set.singleton_subset_iff]

open WithZero in

lemma IsDedekindDomain.HeightOneSpectrum.exp_neg_one_le_valuation_algebraMap
    {R : Type*} [CommRing R] [IsDedekindDomain R] {K : Type*} [Field K] [Algebra R K]
    [IsFractionRing R K] (v : HeightOneSpectrum R) {r : R} (hr : r ∉ v.asIdeal ^ 2) :
    exp (-1 : ℤ) ≤ v.valuation K (algebraMap R K r) := by
  rw [valuation_of_algebraMap]
  have h2 : ¬ v.intValuation r ≤ exp (-((2 : ℕ) : ℤ)) := fun hc ↦
    hr ((intValuation_le_pow_iff_mem v r 2).mp hc)
  rw [intValuation_le_exp_iff_le_emultiplicity, not_le] at h2
  rw [show (-1 : ℤ) = -((1 : ℕ) : ℤ) by norm_num,
    exp_le_intValuation_iff_emultiplicity_le]
  exact Order.le_of_lt_succ (by exact_mod_cast h2)

lemma IsDedekindDomain.HeightOneSpectrum.notMem_pow_two_of_squarefree
    {R : Type*} [CommRing R] [IsPrincipalIdealRing R] (v : HeightOneSpectrum R) {r : R}
    (hr : Squarefree r) : r ∉ v.asIdeal ^ 2 := by
  obtain ⟨p, hp⟩ := IsPrincipalIdealRing.principal v.asIdeal
  intro hmem
  rw [hp, Ideal.submodule_span_eq, Ideal.span_singleton_pow, Ideal.mem_span_singleton] at hmem
  have hunit : IsUnit p := hr p (by rwa [← sq])
  exact v.isPrime.ne_top <| by
    rw [hp, Ideal.submodule_span_eq, Ideal.span_singleton_eq_top]
    exact hunit

variable (R) (B : Type*) [CommRing B] [IsDedekindDomain B] [Algebra R B]

def IsDedekindDomain.HeightOneSpectrum.primesAbove (S : Set (HeightOneSpectrum R)) :
    Set (HeightOneSpectrum B) :=
  {w | ∃ v ∈ S, v.asIdeal = w.asIdeal.under R}

lemma IsDedekindDomain.HeightOneSpectrum.primesAbove_mono {S T : Set (HeightOneSpectrum R)}
    (hST : S ⊆ T) : primesAbove R B S ⊆ primesAbove R B T :=
  fun _ ⟨v, hv, hva⟩ ↦ ⟨v, hST hv, hva⟩

@[simp]
lemma IsDedekindDomain.HeightOneSpectrum.primesAbove_empty :
    primesAbove R B (∅ : Set (HeightOneSpectrum R)) = ∅ := by
  ext w
  simp [primesAbove]

def IsDedekindDomain.HeightOneSpectrum.below [Algebra.IsIntegral R B] (w : HeightOneSpectrum B) :
    HeightOneSpectrum R where
  asIdeal := w.asIdeal.under R
  isPrime := Ideal.IsPrime.under R w.asIdeal
  ne_bot := Ideal.IsIntegral.comap_ne_bot R w.ne_bot

@[simp]
lemma IsDedekindDomain.HeightOneSpectrum.below_asIdeal [Algebra.IsIntegral R B]
    (w : HeightOneSpectrum B) :
    (w.below R).asIdeal = w.asIdeal.under R :=
  rfl

instance IsDedekindDomain.HeightOneSpectrum.instLiesOverBelow [Algebra.IsIntegral R B]
    (w : HeightOneSpectrum B) :
    w.asIdeal.LiesOver (w.below R).asIdeal :=
  Ideal.over_under ..

lemma IsDedekindDomain.HeightOneSpectrum.mem_primesAbove_iff [Algebra.IsIntegral R B]
    (S : Set (HeightOneSpectrum R)) (w : HeightOneSpectrum B) :
    w ∈ primesAbove R B S ↔ w.below R ∈ S := by
  refine ⟨fun ⟨v, hv, hva⟩ ↦ ?_, fun hw ↦ ⟨w.below R, hw, rfl⟩⟩
  rwa [show w.below R = v from HeightOneSpectrum.ext hva.symm]

lemma IsDedekindDomain.HeightOneSpectrum.primesAbove_finite [Algebra.IsIntegral R B]
    [Module.IsTorsionFree R B] {S : Set (HeightOneSpectrum R)} (hS : S.Finite) :
    (primesAbove R B S).Finite := by
  have hsub : primesAbove R B S ⊆
      ⋃ v ∈ S, {w : HeightOneSpectrum B | w.asIdeal ∈ v.asIdeal.primesOver B} :=
    fun w ⟨v, hv, hva⟩ ↦ Set.mem_biUnion hv ⟨w.isPrime, ⟨hva⟩⟩
  refine (hS.biUnion fun v _ ↦ ?_).subset hsub
  have := v.isMaximal
  exact (IsDedekindDomain.primesOver_finite v.asIdeal B).preimage
    (fun a _ b _ hab ↦ HeightOneSpectrum.ext hab)

def IsDedekindDomain.selmerGroupAbove (L : Type*) [Field L] [Algebra B L] [IsFractionRing B L]
    (S : Set (HeightOneSpectrum R)) (n : ℕ) : Subgroup (Units.modPow L n) :=
  selmerGroup (R := B) (K := L) (S := HeightOneSpectrum.primesAbove R B S) (n := n)

lemma IsDedekindDomain.mem_selmerGroupAbove_iff (L : Type*) [Field L] [Algebra B L]
    [IsFractionRing B L] (S : Set (HeightOneSpectrum R)) (n : ℕ) (x : Units.modPow L n) :
    x ∈ selmerGroupAbove R B L S n ↔
      ∀ w ∉ HeightOneSpectrum.primesAbove R B S, w.valuationOfNeZeroMod n x = 1 :=
  Iff.rfl

lemma IsDedekindDomain.selmerGroupAbove_empty (L : Type*) [Field L] [Algebra B L]
    [IsFractionRing B L] (n : ℕ) :
    selmerGroupAbove R B L (∅ : Set (HeightOneSpectrum R)) n =
      selmerGroup (R := B) (K := L) (S := (∅ : Set (HeightOneSpectrum B))) (n := n) := by
  rw [selmerGroupAbove, HeightOneSpectrum.primesAbove_empty]

namespace IsDiscreteValuationRing

variable (A : Type*) [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]

@[simp]
lemma asIdeal_maximalIdeal : (maximalIdeal A).asIdeal = IsLocalRing.maximalIdeal A := rfl

variable {A}

lemma _root_.IsDedekindDomain.HeightOneSpectrum.eq_maximalIdeal (P : HeightOneSpectrum A) :
    P = maximalIdeal A :=
  HeightOneSpectrum.ext (IsLocalRing.eq_maximalIdeal P.isMaximal)

end IsDiscreteValuationRing

namespace IsDedekindDomain.HeightOneSpectrum

variable {B C : Type*} [CommRing B] [IsDedekindDomain B] [CommRing C] [IsDedekindDomain C]

def comapOfNeBot (ψ : B →+* C) (w : HeightOneSpectrum C) (hne : w.asIdeal.comap ψ ≠ ⊥) :
    HeightOneSpectrum B where
  asIdeal := w.asIdeal.comap ψ
  isPrime := w.isPrime.comap ψ
  ne_bot := hne

@[simp]
lemma comapOfNeBot_asIdeal (ψ : B →+* C) (w : HeightOneSpectrum C)
    (hne : w.asIdeal.comap ψ ≠ ⊥) :
    (comapOfNeBot ψ w hne).asIdeal = w.asIdeal.comap ψ :=
  rfl

variable {L N : Type*} [Field L] [Algebra B L] [IsFractionRing B L]
  [Field N] [Algebra C N] [IsFractionRing C N]

theorem exists_valuationOfNeZero_map_eq (φ : L →+* N) (ψ : B →+* C)
    (hcomp : (algebraMap C N).comp ψ = φ.comp (algebraMap B L))
    (w : HeightOneSpectrum C) (hne : w.asIdeal.comap ψ ≠ ⊥) :
    ∃ e : ℕ, ∀ u : Lˣ, w.valuationOfNeZero (Units.map (φ : L →* N) u) =
      (comapOfNeBot ψ w hne).valuationOfNeZero u ^ e := by
  let _ : Algebra B C := ψ.toAlgebra
  let _ : Algebra L N := φ.toAlgebra
  let _ : Algebra B N := (φ.comp (algebraMap B L)).toAlgebra
  have hψ : Function.Injective ψ := by
    have h : Function.Injective ((algebraMap C N).comp ψ) := by
      rw [hcomp]
      exact φ.injective.comp (IsFractionRing.injective B L)
    exact fun x y hxy ↦ h (by simp only [RingHom.comp_apply, hxy])
  have ht1 : IsScalarTower B L N := .of_algebraMap_eq' rfl
  have ht2 : IsScalarTower B C N := .of_algebraMap_eq fun x ↦ (RingHom.congr_fun hcomp x).symm
  have htf : Module.IsTorsionFree B C := Module.isTorsionFree_iff_algebraMap_injective.mpr hψ
  have hlie : w.asIdeal.LiesOver (comapOfNeBot ψ w hne).asIdeal := ⟨rfl⟩
  refine ⟨(comapOfNeBot ψ w hne).asIdeal.ramificationIdx' w.asIdeal, fun u ↦ ?_⟩
  rw [valuationOfNeZero_eq_iff, WithZero.coe_pow, valuationOfNeZero_eq, Units.coe_map,
    MonoidHom.coe_coe]
  exact (valuation_liesOver N (comapOfNeBot ψ w hne) w (u : L)).symm

theorem dvd_toAdd_valuationOfNeZero_map (φ : L →+* N) (ψ : B →+* C)
    (hcomp : (algebraMap C N).comp ψ = φ.comp (algebraMap B L))
    (w : HeightOneSpectrum C) (hne : w.asIdeal.comap ψ ≠ ⊥) {n : ℕ} (u : Lˣ)
    (h : (n : ℤ) ∣ Multiplicative.toAdd ((comapOfNeBot ψ w hne).valuationOfNeZero u)) :
    (n : ℤ) ∣ Multiplicative.toAdd (w.valuationOfNeZero (Units.map (φ : L →* N) u)) := by
  obtain ⟨e, he⟩ := exists_valuationOfNeZero_map_eq φ ψ hcomp w hne
  rw [he u, toAdd_pow, nsmul_eq_mul]
  exact h.mul_left _

theorem comap_maximalIdeal_adicCompletionIntegers (v : HeightOneSpectrum R) :
    (IsLocalRing.maximalIdeal (v.adicCompletionIntegers K)).comap
      (algebraMap R (v.adicCompletionIntegers K)) = v.asIdeal := by
  ext x
  rw [Ideal.mem_comap, ← valuation_lt_one_iff_mem (K := K)]
  refine (Valuation.mem_maximalIdeal_iff (v := (Valued.v : Valuation (v.adicCompletion K)
    (WithZero (Multiplicative ℤ))))).trans ?_
  rw [show ((algebraMap R (v.adicCompletionIntegers K) x : v.adicCompletionIntegers K) :
    v.adicCompletion K) = ((algebraMap R K x : K) : v.adicCompletion K) from rfl,
    valuedAdicCompletion_eq_valuation']

end IsDedekindDomain.HeightOneSpectrum

end DedekindDomain

namespace Polynomial

variable {R : Type*} [CommRing R] {g : R[X]}

lemma resultant_C_sub_X (f : R[X]) (x : R) (m : ℕ) (hm : f.natDegree ≤ m) :
    f.resultant (C x - X) m 1 = f.eval x := by
  have h : f.resultant (X - C x) m 1 = (-1) ^ m * f.eval x := by
    have := resultant_X_sub_C_pow_right f x m 1 hm
    rwa [pow_one, mul_one, pow_one] at this
  rw [show C x - X = C (-1 : R) * (X - C x) by simp, resultant_C_mul_right, h,
    ← mul_assoc, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_mul]

lemma Monic.resultant_one_right (hg : g.Monic) (n : ℕ) :
    g.resultant 1 g.natDegree n = 1 := by
  convert resultant_add_right_deg g 1 g.natDegree 0 n (by simp)
  · simp
  rw [← C_1, resultant_C_zero_right, one_pow, mul_one, hg.coeff_natDegree, one_pow]

lemma Monic.resultant_congr_right (hg : g.Monic) {p : R[X]} {n₁ n₂ : ℕ}
    (h₁ : p.natDegree ≤ n₁) (h₂ : n₁ ≤ n₂) :
    g.resultant p g.natDegree n₂ = g.resultant p g.natDegree n₁ := by
  rw [← Nat.add_sub_cancel' h₂, resultant_add_right_deg _ _ _ _ _ h₁, hg.coeff_natDegree,
    one_pow, one_mul]

private lemma succ_mul_div_two {n : ℕ} (hn : 0 < n) : (n + 1) * n / 2 = n * (n - 1) / 2 + n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  obtain ⟨k, hk⟩ := Nat.even_mul_succ_self m
  rw [mul_comm m] at hk
  simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel]
  rw [show (m + 1 + 1) * (m + 1) = (m + 1) * m + 2 * (m + 1) by ring, hk]
  lia

private lemma resultant_X_sub_C_add_mul_derivative (hdeg : 0 < g.natDegree) (x : R) :
    (X - C x).resultant (g + (X - C x) * derivative g) 1 g.natDegree = g.eval x := by
  have hd' : (derivative g).natDegree + 1 ≤ g.natDegree := by
    have := natDegree_derivative_le g; lia
  rw [resultant_add_mul_right _ _ _ _ _ hd' (natDegree_X_sub_C_le x),
    resultant_X_sub_C_left _ _ _ le_rfl]

private lemma resultant_add_mul_derivative [Nontrivial R] (hg : g.Monic)
    (hdeg : 0 < g.natDegree) (x : R) :
    g.resultant (g + (X - C x) * derivative g) g.natDegree g.natDegree =
      (-1) ^ g.natDegree * g.eval x *
        g.resultant (derivative g) g.natDegree (g.natDegree - 1) := by
  have hd' : (derivative g).natDegree + 1 ≤ g.natDegree := by
    have := natDegree_derivative_le g; lia
  rw [show g + (X - C x) * derivative g = (X - C x) * derivative g + g * 1 by ring,
    resultant_add_mul_right _ _ _ _ _ (by simp) le_rfl,
    hg.resultant_congr_right natDegree_mul_le (by rw [natDegree_X_sub_C]; lia),
    resultant_mul_right g (X - C x) (derivative g) g.natDegree le_rfl, natDegree_X_sub_C,
    resultant_X_sub_C_right _ _ _ le_rfl,
    ← hg.resultant_congr_right (n₂ := g.natDegree - 1) le_rfl (natDegree_derivative_le g)]

theorem discr_X_sub_C_mul (hg : g.Monic) (hdeg : 0 < g.natDegree) (x : R) :
    ((X - C x) * g).discr = g.discr * g.eval x ^ 2 := by
  nontriviality R
  have hmon : ((X - C x) * g).Monic := (monic_X_sub_C x).mul hg
  have hN : ((X - C x) * g).natDegree = g.natDegree + 1 := by
    rw [(monic_X_sub_C x).natDegree_mul hg, natDegree_X_sub_C, add_comm]
  have hder : derivative ((X - C x) * g) = g + (X - C x) * derivative g := by
    rw [derivative_mul, derivative_sub, derivative_X, derivative_C, sub_zero, one_mul]
  have hDle : (g + (X - C x) * derivative g).natDegree ≤ g.natDegree :=
    (natDegree_add_le _ _).trans (max_le le_rfl (natDegree_mul_le.trans
      (by rw [natDegree_X_sub_C]; have := natDegree_derivative_le g; lia)))

  have hsplit := resultant_mul_left (X - C x) g (g + (X - C x) * derivative g) g.natDegree hDle
  rw [natDegree_X_sub_C, add_comm 1 g.natDegree] at hsplit
  have hres := resultant_deriv (f := (X - C x) * g)
    (by rw [← natDegree_pos_iff_degree_pos, hN]; lia)
  rw [hN, hder, hmon.leadingCoeff, mul_one, Nat.add_sub_cancel, succ_mul_div_two hdeg,
    pow_add] at hres
  have hres2 := resultant_deriv (f := g) (natDegree_pos_iff_degree_pos.mp hdeg)
  rw [hg.leadingCoeff, mul_one] at hres2
  have hmain := hres.symm.trans hsplit
  rw [resultant_X_sub_C_add_mul_derivative hdeg x, resultant_add_mul_derivative hg hdeg x,
    hres2] at hmain

  have hpow (k : ℕ) : ((-1 : R) ^ k) * ((-1) ^ k) = 1 := by
    rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
  set s : R := (-1) ^ (g.natDegree * (g.natDegree - 1) / 2)
  set t : R := (-1) ^ g.natDegree
  have hs : s * s = 1 := hpow _
  have ht : t * t = 1 := hpow _
  calc ((X - C x) * g).discr
      = s * t * (s * t * ((X - C x) * g).discr) := by
        rw [← mul_assoc, mul_mul_mul_comm, hs, ht, one_mul, one_mul]
    _ = s * t * (g.eval x * (t * g.eval x * (s * g.discr))) := by rw [hmain]
    _ = s * s * (t * t) * (g.discr * g.eval x ^ 2) := by ring
    _ = g.discr * g.eval x ^ 2 := by rw [hs, ht, one_mul, one_mul]

lemma mem_degreeLT_natDegree_iff {q : R[X]} (hg : g ≠ 0) :
    q ∈ degreeLT R g.natDegree ↔ q.degree < g.degree := by
  rw [mem_degreeLT, degree_eq_natDegree hg]

theorem eval_pos_of_monic_of_irreducible_of_natDegree_eq_two {q : ℝ[X]}
    (hm : q.Monic) (hirr : Irreducible q) (hd : q.natDegree = 2) (x : ℝ) : 0 < q.eval x :=
  zero_lt_eval_of_roots_lt_of_leadingCoeff_nonneg
    (fun y hy ↦ absurd hy (hirr.not_isRoot_of_natDegree_ne_one (by lia)))
    (hm.leadingCoeff ▸ zero_le_one)

section

variable [Nontrivial R] {q : R[X]} {n : ℕ}

lemma exists_eq_C_mul_X_sub_C_of_natDegree_le_one {p : R[X]} (hdeg : p.natDegree ≤ 1)
    {x : R} (hx : p.IsRoot x) :
    ∃ γ, p = C γ * (X - C x) := by
  obtain ⟨q, rfl⟩ := dvd_iff_isRoot.mpr hx
  rcases eq_or_ne q 0 with rfl | hq
  · exact ⟨0, by simp⟩
  have h1 : (X - C x).leadingCoeff * q.leadingCoeff ≠ 0 := by
    rwa [(monic_X_sub_C x).leadingCoeff, one_mul, leadingCoeff_ne_zero]
  rw [natDegree_mul' h1, natDegree_X_sub_C] at hdeg
  refine ⟨q.coeff 0, ?_⟩
  nth_rw 1 [eq_C_of_natDegree_eq_zero (by lia : q.natDegree = 0), mul_comm]

lemma modByMonic_mem_degreeLT (hg : g.Monic) (q : R[X]) :
    q %ₘ g ∈ degreeLT R g.natDegree :=
  (mem_degreeLT_natDegree_iff hg.ne_zero).mpr <| degree_modByMonic_lt q hg

lemma divByMonic_mem_degreeLT (hg : g.Monic)
    (hq : q ∈ degreeLT R (g.natDegree + n)) : q /ₘ g ∈ degreeLT R n := by
  rw [mem_degreeLT] at hq ⊢
  rcases eq_or_ne (q /ₘ g) 0 with h | h
  · simp [h]
  have hq0 : q ≠ 0 := fun h0 ↦ h (by simp [h0])
  rw [← natDegree_lt_iff_degree_lt h, natDegree_divByMonic q hg]
  refine Nat.sub_lt_left_of_lt_add ?_ <| (natDegree_lt_iff_degree_lt hq0).mpr hq
  by_contra! hcon
  exact h <| (divByMonic_eq_zero_iff hg).mpr <| degree_lt_degree hcon

lemma eq_zero_of_monic_dvd_of_degree_lt (hg : g.Monic) (hdvd : g ∣ q)
    (hq : q.degree < g.degree) : q = 0 :=
  ((modByMonic_eq_self_iff hg).mpr hq).symm.trans <| (modByMonic_eq_zero_iff_dvd hg).mpr hdvd

private lemma Monic.divMod_mul_add (hg : g.Monic) (v u : R[X]) :
    (g * v + u) /ₘ g = v + u /ₘ g ∧ (g * v + u) %ₘ g = u %ₘ g := by
  refine div_modByMonic_unique _ _ hg ⟨?_, degree_modByMonic_lt u hg⟩
  conv_rhs => rw [← modByMonic_add_div u g]
  ring

lemma Monic.divByMonic_mul_add (hg : g.Monic) (v u : R[X]) :
    (g * v + u) /ₘ g = v + u /ₘ g :=
  (hg.divMod_mul_add v u).1

lemma Monic.modByMonic_mul_add (hg : g.Monic) (v u : R[X]) :
    (g * v + u) %ₘ g = u %ₘ g :=
  (hg.divMod_mul_add v u).2

end

section Sylvester

open Module LinearMap LinearEquiv

variable [Nontrivial R] {p : R[X]} {n : ℕ}

noncomputable def mulModByMonic (hg : g.Monic) (p : R[X]) :
    degreeLT R g.natDegree →ₗ[R] degreeLT R g.natDegree where
  toFun q := ⟨p * (q : R[X]) %ₘ g, modByMonic_mem_degreeLT hg _⟩
  map_add' q₁ q₂ := by ext1; simp [mul_add, add_modByMonic]
  map_smul' c q := by ext1; simp [smul_modByMonic]

@[simp]
lemma mulModByMonic_apply_coe (hg : g.Monic) (p : R[X])
    (q : degreeLT R g.natDegree) : (mulModByMonic hg p q : R[X]) = p * (q : R[X]) %ₘ g :=
  rfl

noncomputable def sylvesterEquivOne (hg : g.Monic) (n : ℕ) :
    (degreeLT R g.natDegree × degreeLT R n) ≃ₗ[R] degreeLT R (g.natDegree + n) :=
  ofBijective (sylvesterMap g 1 le_rfl (by simp)) <| by
    constructor
    · intro ⟨⟨u, hu⟩, ⟨v, hv⟩⟩ ⟨⟨u', hu'⟩, ⟨v', hv'⟩⟩ h
      replace h : g * v + u = g * v' + u' := by simpa using congrArg Subtype.val h
      rw [mem_degreeLT_natDegree_iff hg.ne_zero] at hu hu'
      have hmod {w : R[X]} (hw : w.degree < g.degree) : w %ₘ g = w :=
        (modByMonic_eq_self_iff hg).mpr hw
      have hdiv {w : R[X]} (hw : w.degree < g.degree) : w /ₘ g = 0 :=
        (divByMonic_eq_zero_iff hg).mpr hw
      have h₁ : u = u' := by
        rw [← hmod hu, ← hmod hu', ← hg.modByMonic_mul_add v u, ← hg.modByMonic_mul_add v' u', h]
      have h₂ : v = v' := by
        have := congrArg (· /ₘ g) h
        simpa [hg.divByMonic_mul_add, hdiv hu, hdiv hu'] using this
      simp only [Prod.mk.injEq, Subtype.mk.injEq]
      exact ⟨h₁, h₂⟩
    · intro ⟨q, hq⟩
      refine ⟨(⟨q %ₘ g, modByMonic_mem_degreeLT hg q⟩,
        ⟨q /ₘ g, divByMonic_mem_degreeLT hg hq⟩), ?_⟩
      ext1
      simpa [add_comm] using modByMonic_add_div q g

@[simp]
lemma coe_sylvesterEquivOne (hg : g.Monic) (n : ℕ) :
    (sylvesterEquivOne hg n).toLinearMap = sylvesterMap g 1 le_rfl (by simp) :=
  rfl

lemma coe_sylvesterEquivOne_symm (hg : g.Monic) (n : ℕ)
    (q : degreeLT R (g.natDegree + n)) :
    ((((sylvesterEquivOne hg n).symm q).1 : R[X]) = (q : R[X]) %ₘ g) ∧
      ((((sylvesterEquivOne hg n).symm q).2 : R[X]) = (q : R[X]) /ₘ g) := by
  obtain ⟨w, rfl⟩ : ∃ w, q = sylvesterEquivOne hg n w :=
    ⟨_, ((sylvesterEquivOne hg n).apply_symm_apply q).symm⟩
  have hq : ((sylvesterEquivOne hg n w : degreeLT R (g.natDegree + n)) : R[X]) =
      g * (w.2 : R[X]) + (w.1 : R[X]) := by
    change ((sylvesterMap g 1 le_rfl (show (1 : R[X]).natDegree ≤ n by simp) w : degreeLT R (g.natDegree+n)) : R[X]) = _
    simp
  have h : (w.1 : R[X]).degree < g.degree := (mem_degreeLT_natDegree_iff hg.ne_zero).mp w.1.2
  rw [symm_apply_apply, hq]
  refine ⟨?_, ?_⟩
  · rw [hg.modByMonic_mul_add, (modByMonic_eq_self_iff hg).mpr h]
  · rw [hg.divByMonic_mul_add, (divByMonic_eq_zero_iff hg).mpr h, add_zero]

noncomputable def sylvesterBlock (hg : g.Monic) (p : R[X]) (hp : p.natDegree ≤ n) :
    degreeLT R g.natDegree × degreeLT R n →ₗ[R] degreeLT R g.natDegree × degreeLT R n :=
  (sylvesterEquivOne hg n).symm.toLinearMap ∘ₗ sylvesterMap g p le_rfl hp

lemma coe_sylvesterBlock_apply_fst (hg : g.Monic) (p : R[X]) (hp : p.natDegree ≤ n)
    (u : degreeLT R g.natDegree) (v : degreeLT R n) :
    ((sylvesterBlock hg p hp (u, v)).1 : R[X]) = p * (u : R[X]) %ₘ g := by
  rw [sylvesterBlock, comp_apply, LinearEquiv.coe_coe,
    (coe_sylvesterEquivOne_symm hg n _).1, sylvesterMap_apply_coe, hg.modByMonic_mul_add]

lemma coe_sylvesterBlock_apply_snd (hg : g.Monic) (p : R[X]) (hp : p.natDegree ≤ n)
    (u : degreeLT R g.natDegree) (v : degreeLT R n) :
    ((sylvesterBlock hg p hp (u, v)).2 : R[X]) = (v : R[X]) + p * (u : R[X]) /ₘ g := by
  rw [sylvesterBlock, comp_apply, LinearEquiv.coe_coe,
    (coe_sylvesterEquivOne_symm hg n _).2, sylvesterMap_apply_coe, hg.divByMonic_mul_add]

open Matrix in

lemma det_sylvesterBlock (hg : g.Monic) (p : R[X]) (hp : p.natDegree ≤ n) :
    LinearMap.det (sylvesterBlock hg p hp) = LinearMap.det (mulModByMonic hg p) := by
  set bm := degreeLT.basis R g.natDegree
  set bn := degreeLT.basis R n
  have hinl j : (bm.prod bn) (Sum.inl j) = (bm j, 0) :=
    Prod.ext (Basis.prod_apply_inl_fst ..) (Basis.prod_apply_inl_snd ..)
  have hinr j : (bm.prod bn) (Sum.inr j) = (0, bn j) :=
    Prod.ext (Basis.prod_apply_inr_fst ..) (Basis.prod_apply_inr_snd ..)

  have hfst u : (sylvesterBlock hg p hp (u, 0)).1 = mulModByMonic hg p u :=
    Subtype.ext <| by rw [coe_sylvesterBlock_apply_fst, mulModByMonic_apply_coe]
  have hz (v : degreeLT R n) :
      sylvesterBlock hg p hp ((0 : degreeLT R g.natDegree), v) = (0, v) :=
    Prod.ext (Subtype.ext <| by simp [coe_sylvesterBlock_apply_fst])
      (Subtype.ext <| by simp [coe_sylvesterBlock_apply_snd])
  rw [← det_toMatrix (bm.prod bn), ← det_toMatrix bm]
  have hmat : toMatrix (bm.prod bn) (bm.prod bn) (sylvesterBlock hg p hp) =
      fromBlocks (toMatrix bm bm (mulModByMonic hg p)) 0
        (.of fun i j ↦ bn.repr (sylvesterBlock hg p hp (bm j, 0)).2 i) 1 := by
    ext i j
    rcases i with i | i <;> rcases j with j | j
    · rw [toMatrix_apply, hinl, Basis.prod_repr_inl, fromBlocks_apply₁₁, toMatrix_apply, hfst]
    · rw [toMatrix_apply, hinr, hz, Basis.prod_repr_inl, fromBlocks_apply₁₂]
      simp
    · rw [toMatrix_apply, hinl, Basis.prod_repr_inr, fromBlocks_apply₂₁, of_apply]
    · rw [toMatrix_apply, hinr, hz, Basis.prod_repr_inr, fromBlocks_apply₂₂,
        Basis.repr_self, one_apply, Finsupp.single_apply]
      exact if_congr eq_comm rfl rfl
  rw [hmat, det_fromBlocks_zero₁₂, det_one, mul_one]

end Sylvester

theorem Monic.irreducible_map_fraction_map_of_irreducible_map [IsIntegrallyClosed R]
    [IsDomain R] {S K : Type*} [CommRing S] [IsDomain S] [Field K] [Algebra R K]
    [IsFractionRing R K] (hg : g.Monic) (φ : R →+* S) (h : Irreducible (g.map φ)) :
    Irreducible (g.map (algebraMap R K)) :=
  (hg.irreducible_iff_irreducible_map_fraction_map (K := K)).mp
    (hg.irreducible_of_irreducible_map φ _ h)

end Polynomial

open Polynomial LinearMap LinearEquiv

namespace AdjoinRoot

variable {R : Type*} [CommRing R] {g : R[X]} {n : ℕ}

@[simp]
lemma mk_modByMonic (hg : g.Monic) (q : R[X]) : mk g (q %ₘ g) = mk g q := by
  simpa using mk_leftInverse hg (mk g q)

lemma exists_degree_lt_mk_eq [Nontrivial R] (hg : g.Monic) (a : AdjoinRoot g) :
    ∃ p, p.degree < g.degree ∧ a = mk g p := by
  obtain ⟨q, rfl⟩ := mk_surjective a
  exact ⟨q %ₘ g, degree_modByMonic_lt q hg, (mk_modByMonic hg q).symm⟩

lemma mk_eq_mk_iff_of_degree_lt [Nontrivial R] (hg : g.Monic) {p q : R[X]}
    (hp : p.degree < g.degree) (hq : q.degree < g.degree) :
    mk g p = mk g q ↔ p = q :=
  ⟨fun h ↦ sub_eq_zero.mp <| eq_zero_of_monic_dvd_of_degree_lt hg (mk_eq_mk.mp h) <|
    (degree_sub_le p q).trans_lt (max_lt hp hq), fun h ↦ h ▸ rfl⟩

noncomputable def degreeLTEquiv [Nontrivial R] (hg : g.Monic) :
    degreeLT R g.natDegree ≃ₗ[R] AdjoinRoot g :=
  ofBijective ((mkₐ g).toLinearMap ∘ₗ (degreeLT R g.natDegree).subtype) <| by
    constructor
    · intro ⟨q, hq⟩ ⟨q', hq'⟩ h
      replace h : mk g q = mk g q' := h
      rw [mk_eq_mk] at h
      rw [mem_degreeLT_natDegree_iff hg.ne_zero] at hq hq'
      refine Subtype.ext (sub_eq_zero.mp <| eq_zero_of_monic_dvd_of_degree_lt hg h ?_)
      exact (degree_sub_le q q').trans_lt (max_lt hq hq')
    · intro a
      obtain ⟨q, rfl⟩ := mk_surjective a
      exact ⟨⟨q %ₘ g, modByMonic_mem_degreeLT hg q⟩, mk_modByMonic hg q⟩

@[simp]
lemma degreeLTEquiv_apply [Nontrivial R] (hg : g.Monic)
    (q : degreeLT R g.natDegree) :
    degreeLTEquiv hg q = mk g (q : R[X]) :=
  rfl

theorem nonempty_algEquiv_complex {q : ℝ[X]} (hm : q.Monic) (hirr : Irreducible q)
    (hd : q.natDegree = 2) : Nonempty (AdjoinRoot q ≃ₐ[ℝ] ℂ) := by
  have : Fact (Irreducible q) := ⟨hirr⟩
  have : FiniteDimensional ℝ (AdjoinRoot q) := (powerBasis' hm).finite
  refine (Real.nonempty_algEquiv_or (AdjoinRoot q)).resolve_left fun ⟨e⟩ ↦
    absurd e.toLinearEquiv.finrank_eq (by
      rw [Module.finrank_self, (powerBasis' hm).finrank, powerBasis'_dim, hd]
      norm_num)

lemma norm_mk_eq_det_mulModByMonic [Nontrivial R] (hg : g.Monic) (p : R[X]) :
    Algebra.norm R (mk g p) = LinearMap.det (mulModByMonic hg p) := by
  rw [Algebra.norm_apply, ← det_conj (mulModByMonic hg p) (degreeLTEquiv hg)]
  congr 1
  refine ext fun a ↦ ?_
  obtain ⟨q, rfl⟩ := (degreeLTEquiv hg).surjective a
  simp only [comp_apply, LinearEquiv.coe_coe, symm_apply_apply]
  simp only [degreeLTEquiv_apply, mulModByMonic_apply_coe, Algebra.coe_lmul_eq_mul,
    mul_apply']
  rw [mk_modByMonic hg, map_mul]

lemma norm_mk_eq_resultant [Nontrivial R] (hg : g.Monic) (p : R[X]) :
    Algebra.norm R (mk g p) = g.resultant p g.natDegree p.natDegree := by
  set m := g.natDegree
  set k := p.natDegree
  set b₁ := ((degreeLT.basis R m).prod (degreeLT.basis R k)).reindex finSumFinEquiv
  set b₂ := degreeLT.basis R (m + k)
  have hΨ : (sylvesterMap g 1 le_rfl (by simp)) ∘ₗ sylvesterBlock hg p le_rfl =
      sylvesterMap g p le_rfl le_rfl := by
    rw [sylvesterBlock, ← LinearMap.comp_assoc, ← coe_sylvesterEquivOne hg k, comp_coe,
      symm_trans_self, refl_toLinearMap, id_comp]
  have key : (sylvesterMap g p le_rfl le_rfl).toMatrix b₁ b₂ =
      (sylvesterMap g 1 le_rfl (by simp)).toMatrix b₁ b₂ *
        (sylvesterBlock hg p le_rfl).toMatrix b₁ b₁ := by
    rw [← toMatrix_comp b₁ b₁ b₂, hΨ]
  rw [norm_mk_eq_det_mulModByMonic hg, ← det_sylvesterBlock hg p le_rfl,
    ← det_toMatrix b₁, resultant, ← toMatrix_sylvesterMap' g p le_rfl le_rfl, key,
    Matrix.det_mul, toMatrix_sylvesterMap' g 1 le_rfl (by simp), ← resultant,
    hg.resultant_one_right, one_mul]

theorem isIntegralElem_root_of_map {S : Type*} [CommRing S] (φ : R →+* S) {h : S[X]}
    (hg : g.Monic) (hmap : g.map φ = h) :
    ((algebraMap S (AdjoinRoot h)).comp φ).IsIntegralElem (root h) :=
  ⟨g, hg, by rw [← eval₂_map, hmap, ← aeval_def, aeval_eq, mk_self]⟩

section Map

variable {S : Type*} [CommRing S] (σ : R →+* S)

@[simp]
lemma map_mk {p : R[X]} {q : S[X]} (hq : q ∣ p.map σ) (g : R[X]) :
    AdjoinRoot.map σ p q hq (mk p g) = mk q (g.map σ) := by
  rw [AdjoinRoot.map, lift_mk, ← Polynomial.eval₂_map, ← algebraMap_eq, ← Polynomial.aeval_def,
    aeval_eq]

end Map

end AdjoinRoot

lemma AdjoinRoot.map_comp_algebraMap {R : Type*} [CommRing R] [IsDedekindDomain R]
    {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
    (v : IsDedekindDomain.HeightOneSpectrum R) {p : K[X]} {q : (v.adicCompletion K)[X]}
    (hq : q ∣ p.map (algebraMap K (v.adicCompletion K))) :
    (AdjoinRoot.map (algebraMap K (v.adicCompletion K)) p q hq).comp
        (algebraMap R (AdjoinRoot p)) =
      (algebraMap (v.adicCompletionIntegers K) (AdjoinRoot q)).comp
        (algebraMap R (v.adicCompletionIntegers K)) := by
  ext c
  simp only [RingHom.comp_apply]
  rw [IsScalarTower.algebraMap_apply R K (AdjoinRoot p), AdjoinRoot.algebraMap_eq, map_of,
    IsScalarTower.algebraMap_apply (v.adicCompletionIntegers K) (v.adicCompletion K)
      (AdjoinRoot q), AdjoinRoot.algebraMap_eq]
  rfl

theorem Algebra.norm_prod {R A B : Type*} [CommRing R] [CommRing A] [CommRing B] [Algebra R A]
    [Algebra R B] [Module.Free R A] [Module.Finite R A] [Module.Free R B] [Module.Finite R B]
    (x : A × B) : Algebra.norm R x = Algebra.norm R x.1 * Algebra.norm R x.2 := by
  have h : Algebra.lmul R (A × B) x = ((Algebra.lmul R A x.1).prodMap (Algebra.lmul R B x.2)) := by
    ext <;> simp
  rw [Algebra.norm_apply, Algebra.norm_apply, Algebra.norm_apply, h, LinearMap.det_prodMap]

theorem Algebra.norm_pi {R : Type*} [CommRing R] {ι : Type*} [Fintype ι] {S : ι → Type*}
    [(i : ι) → CommRing (S i)] [(i : ι) → Algebra R (S i)]
    [(i : ι) → Module.Free R (S i)] [(i : ι) → Module.Finite R (S i)]
    (g : (i : ι) → S i) :
    Algebra.norm R g = ∏ i, Algebra.norm R (g i) := by
  have h : Algebra.lmul R ((i : ι) → S i) g
      = LinearMap.pi fun i ↦ (Algebra.lmul R (S i) (g i)).comp (LinearMap.proj i) := by
    ext x j
    simp [Algebra.lmul]
  rw [Algebra.norm_apply, h, LinearMap.det_pi']
  simp_rw [← Algebra.norm_apply]

section EtaleDecomposition

open Polynomial UniqueFactorizationMonoid

namespace Polynomial

variable {K : Type*} [Field K] {f : K[X]}

abbrev Factors (f : K[X]) : Type _ := {p : K[X] // p.Monic ∧ Irreducible p ∧ p ∣ f}

namespace Factors

lemma monic (p : f.Factors) : (p : K[X]).Monic := p.2.1

lemma irreducible (p : f.Factors) : Irreducible (p : K[X]) := p.2.2.1

lemma dvd (p : f.Factors) : (p : K[X]) ∣ f := p.2.2.2

lemma coe_eq (hf : Irreducible f) (hmon : f.Monic) (p : f.Factors) : (p : K[X]) = f :=
  Polynomial.eq_of_monic_of_associated p.monic hmon (p.irreducible.associated_of_dvd hf p.dvd)

abbrev unique (hf : Irreducible f) (hmon : f.Monic) : Unique f.Factors where
  default := ⟨f, hmon, hf, dvd_rfl⟩
  uniq p := Subtype.ext (coe_eq hf hmon p)

lemma ne_zero (p : f.Factors) : (p : K[X]) ≠ 0 := p.irreducible.ne_zero

lemma prime (p : f.Factors) : Prime (p : K[X]) := p.irreducible.prime

lemma separable (hf : f.Separable) (p : f.Factors) : (p : K[X]).Separable :=
  hf.of_dvd p.dvd

lemma mem_normalizedFactors_iff [DecidableEq K] (hf : f ≠ 0) {p : K[X]} :
    p ∈ normalizedFactors f ↔ p.Monic ∧ Irreducible p ∧ p ∣ f := by
  rw [UniqueFactorizationMonoid.mem_normalizedFactors_iff' hf]
  exact ⟨fun ⟨h₁, h₂, h₃⟩ ↦ ⟨h₂ ▸ monic_normalize h₁.ne_zero, h₁, h₃⟩,
    fun ⟨h₁, h₂, h₃⟩ ↦ ⟨h₂, h₁.normalize_eq_self, h₃⟩⟩

lemma finite (hf : f ≠ 0) : Finite f.Factors := by
  classical
  have h : Finite {p : K[X] // p ∈ normalizedFactors f} :=
    (normalizedFactors f).finite_toSet.to_subtype
  exact .of_injective _
    (Subtype.impEmbedding _ (· ∈ normalizedFactors f)
      fun p hp ↦ (mem_normalizedFactors_iff hf).mpr hp).injective

lemma nonempty (hu : ¬ IsUnit f) : Nonempty f.Factors :=
  let ⟨p, hp⟩ := f.exists_monic_irreducible_factor hu
  ⟨⟨p, hp⟩⟩

noncomputable def linearEquivRoots :
    {p : f.Factors // (p : K[X]).natDegree = 1} ≃ {x : K // f.eval x = 0} where
  toFun p := ⟨-((p : f.Factors) : K[X]).coeff 0,
    eval_eq_zero_of_dvd_of_eval_eq_zero (p : f.Factors).dvd <| by
      conv_lhs => rw [(p : f.Factors).monic.eq_X_add_C p.2]
      simp⟩
  invFun x := ⟨⟨X - C (x : K), monic_X_sub_C _, irreducible_X_sub_C _,
    dvd_iff_isRoot.mpr x.2⟩, natDegree_X_sub_C _⟩
  left_inv p := by
    refine Subtype.ext (Subtype.ext ?_)
    show X - C (-((p : f.Factors) : K[X]).coeff 0) = _
    conv_rhs => rw [(p : f.Factors).monic.eq_X_add_C p.2]
    rw [map_neg, sub_neg_eq_add]
  right_inv x := by
    refine Subtype.ext ?_
    show -(X - C (x : K)).coeff 0 = _
    simp

lemma isCoprime {p q : f.Factors} (hne : p ≠ q) : IsCoprime (p : K[X]) (q : K[X]) :=
  (Ideal.isCoprime_span_singleton_iff _ _).mp <| Ideal.isCoprime_iff_sup_eq.mpr <|
    Ideal.IsMaximal.coprime_of_ne
      (PrincipalIdealRing.isMaximal_of_irreducible p.irreducible)
      (PrincipalIdealRing.isMaximal_of_irreducible q.irreducible)
      fun h ↦ hne <| Subtype.ext <| eq_of_monic_of_associated p.monic q.monic <|
        Ideal.span_singleton_eq_span_singleton.mp h

lemma isCoprime_span {p q : f.Factors} (hne : p ≠ q) :
    IsCoprime (Ideal.span {(p : K[X])}) (Ideal.span {(q : K[X])}) :=
  (Ideal.isCoprime_span_singleton_iff _ _).mpr (isCoprime hne)

lemma associated_prod [Fintype f.Factors] (hf : f ≠ 0) (hsq : Squarefree f) :
    Associated (∏ p : f.Factors, (p : K[X])) f := by
  classical

  have hprod : ∏ p : f.Factors, (p : K[X]) =
      ∏ p : {p : K[X] // p ∈ (normalizedFactors f).toFinset}, (p : K[X]) :=
    Fintype.prod_equiv (Equiv.subtypeEquivRight fun p ↦ by
        rw [Multiset.mem_toFinset, mem_normalizedFactors_iff hf]) _ _
      fun x ↦ by rw [Equiv.subtypeEquivRight_apply]
  have hcoe : ∏ p : {p : K[X] // p ∈ (normalizedFactors f).toFinset}, (p : K[X]) =
      ∏ p ∈ (normalizedFactors f).toFinset, p :=
    Finset.prod_coe_sort _ fun x ↦ x
  rw [hprod, hcoe, Finset.prod_eq_multiset_prod, Multiset.toFinset_val,
    Multiset.dedup_eq_self.mpr ((squarefree_iff_nodup_normalizedFactors hf).mp hsq),
    Multiset.map_id']
  exact prod_normalizedFactors hf

lemma sum_natDegree_le [Fintype f.Factors] (hf : f ≠ 0) :
    ∑ p : f.Factors, (p : K[X]).natDegree ≤ f.natDegree := by
  rw [← natDegree_prod _ _ fun p _ ↦ p.ne_zero]
  exact natDegree_le_of_dvd
    (Fintype.prod_dvd_of_coprime (fun p q hpq ↦ isCoprime hpq) fun p ↦ p.dvd) hf

lemma span_eq_iInf_span (hf : f ≠ 0) (hsq : Squarefree f) :
    Ideal.span {f} = ⨅ p : f.Factors, Ideal.span {(p : K[X])} := by
  have : Fintype f.Factors := @Fintype.ofFinite _ (finite hf)
  rw [Ideal.iInf_span_singleton fun _ _ hpq ↦ isCoprime hpq]
  exact (Ideal.span_singleton_eq_span_singleton.mpr (associated_prod hf hsq)).symm

lemma exists_dvd_map {L : Type*} [Field L] (σ : K →+* L) (hf : f ≠ 0)
    {q : L[X]} (hq : Prime q) (hdvd : q ∣ f.map σ) :
    ∃ p : f.Factors, q ∣ (p : K[X]).map σ := by
  classical
  have h1 : Associated ((normalizedFactors f).map (Polynomial.map σ)).prod (f.map σ) := by
    have h2 := (prod_normalizedFactors hf).map (mapRingHom σ)
    rwa [map_multiset_prod, coe_mapRingHom] at h2
  obtain ⟨g, hgmem, hgdvd⟩ := hq.exists_mem_multiset_dvd (hdvd.trans h1.symm.dvd)
  obtain ⟨p₀, hp₀, rfl⟩ := Multiset.mem_map.mp hgmem
  exact ⟨⟨p₀, (mem_normalizedFactors_iff hf).mp hp₀⟩, hgdvd⟩

end Factors

end Polynomial

namespace AdjoinRoot

variable {K : Type*} [Field K] {f : K[X]}

instance instFactIrreducible (p : f.Factors) : Fact (Irreducible (p : K[X])) := ⟨p.irreducible⟩

instance instFiniteDimensional (p : f.Factors) : FiniteDimensional K (AdjoinRoot (p : K[X])) :=
  (powerBasis p.irreducible.ne_zero).finite

instance instNumberField [NumberField K] (p : f.Factors) :
    NumberField (AdjoinRoot (p : K[X])) :=
  .of_module_finite K _

theorem finrank_eq_natDegree (hf : f ≠ 0) : Module.finrank K (AdjoinRoot f) = f.natDegree := by
  rw [(powerBasis hf).finrank, powerBasis_dim]

lemma minpoly_root_factor (p : f.Factors) : minpoly K (root (p : K[X])) = (p : K[X]) := by
  rw [minpoly_root p.irreducible.ne_zero, p.monic.leadingCoeff, inv_one, map_one, mul_one]

theorem discr_powerBasis_eq_discr [Fact (Irreducible f)] [Algebra.IsSeparable K (AdjoinRoot f)]
    (hf : f.Monic) (hd : f.derivative.natDegree = f.natDegree - 1) :
    Algebra.discr K (powerBasis hf.ne_zero).basis = f.discr := by
  have : Module.Finite K (AdjoinRoot f) := (powerBasis hf.ne_zero).finite
  rw [Algebra.discr_powerBasis_eq_norm, (powerBasis hf.ne_zero).finrank, powerBasis_dim,
    powerBasis_gen, minpoly_root hf.ne_zero, hf.leadingCoeff, inv_one, map_one, mul_one,
    aeval_eq, norm_mk_eq_resultant hf, hd, resultant_deriv (Fact.out : Irreducible f).degree_pos,
    hf.leadingCoeff, mul_one, ← mul_assoc, ← pow_add, Even.neg_one_pow ⟨_, rfl⟩, one_mul]

open IntermediateField in

lemma isSeparable_of_separable (hf : f.Separable) (p : f.Factors) :
    Algebra.IsSeparable K (AdjoinRoot (p : K[X])) := by
  have hsep : IsSeparable K (root (p : K[X])) := by
    rw [IsSeparable, minpoly_root_factor p]
    exact p.separable hf
  have htop : K⟮root (p : K[X])⟯ = ⊤ :=
    adjoin_eq_top_of_algebra (F := K) (S := {root (p : K[X])}) adjoinRoot_eq_top
  have h := (isSeparable_adjoin_simple_iff_isSeparable K (AdjoinRoot (p : K[X]))).2 hsep
  rw [htop] at h
  exact (isSeparable_top (F := K) (E := AdjoinRoot (p : K[X]))).mp h

noncomputable def equivPiFactors (hf : f ≠ 0) (hsq : Squarefree f) :
    AdjoinRoot f ≃ₐ[K] ((p : f.Factors) → AdjoinRoot (p : K[X])) :=
  have : Finite f.Factors := Factors.finite hf
  AlgEquiv.ofRingEquiv (f :=
    (Ideal.quotEquivOfEq (Factors.span_eq_iInf_span hf hsq)).trans <|
      Ideal.quotientInfRingEquivPiQuotient _ fun _ _ hpq ↦ Factors.isCoprime_span hpq)
    fun _ ↦ rfl

@[simp]
lemma equivPiFactors_mk (hf : f ≠ 0) (hsq : Squarefree f) (q : K[X]) (p : f.Factors) :
    equivPiFactors hf hsq (mk f q) p = mk (p : K[X]) q :=
  rfl

noncomputable def projFactor (hf : f ≠ 0) (hsq : Squarefree f) (p : f.Factors) :
    AdjoinRoot f →+* AdjoinRoot (p : K[X]) :=
  (Pi.evalRingHom _ p).comp (equivPiFactors hf hsq).toRingEquiv.toRingHom

@[simp]
lemma projFactor_mk (hf : f ≠ 0) (hsq : Squarefree f) (q : K[X]) (p : f.Factors) :
    projFactor hf hsq p (mk f q) = mk (p : K[X]) q :=
  rfl

noncomputable def modPowEquivPiFactors (hf : f ≠ 0) (hsq : Squarefree f) (n : ℕ) :
    Units.modPow (AdjoinRoot f) n ≃*
      ((p : f.Factors) → Units.modPow (AdjoinRoot (p : K[X])) n) :=
  (Units.modPow.congr (equivPiFactors hf hsq).toMulEquiv n).trans <|
    Units.modPow.piEquiv (fun p : f.Factors ↦ AdjoinRoot (p : K[X])) n

@[simp]
lemma modPowEquivPiFactors_unit (hf : f ≠ 0) (hsq : Squarefree f) (n : ℕ) {a : AdjoinRoot f}
    (ha : IsUnit a) (p : f.Factors) :
    modPowEquivPiFactors hf hsq n (ha.unit : Units.modPow (AdjoinRoot f) n) p =
      ((ha.map (projFactor hf hsq p)).unit :
        Units.modPow (AdjoinRoot (p : K[X])) n) := by
  simp only [modPowEquivPiFactors, MulEquiv.trans_apply, Units.modPow.congr,
    QuotientGroup.congrRangePowMonoidHom, QuotientGroup.congr_mk, Units.modPow.piEquiv,
    QuotientGroup.mulEquivPiModRangePowMonoidHom_apply]
  exact congrArg _ (Units.ext rfl)

@[simp]
lemma modPowEquivPiFactors_mk (hf : f ≠ 0) (hsq : Squarefree f) (n : ℕ)
    (u : (AdjoinRoot f)ˣ) (p : f.Factors) :
    modPowEquivPiFactors hf hsq n (QuotientGroup.mk u) p =
      QuotientGroup.mk (Units.map (projFactor hf hsq p).toMonoidHom u) := by
  have h := modPowEquivPiFactors_unit hf hsq n u.isUnit p
  rw [show u.isUnit.unit = u from Units.ext rfl] at h
  exact h.trans (congrArg QuotientGroup.mk (Units.ext rfl))

lemma modPow_mk_eq_one_iff_forall_factors (hf : f ≠ 0) (hsq : Squarefree f) (n : ℕ)
    (u : (AdjoinRoot f)ˣ) :
    (QuotientGroup.mk u : Units.modPow (AdjoinRoot f) n) = 1 ↔
      ∀ p : f.Factors,
        (QuotientGroup.mk (Units.map (projFactor hf hsq p).toMonoidHom u) :
          Units.modPow (AdjoinRoot (p : K[X])) n) = 1 := by
  rw [← map_eq_one_iff (modPowEquivPiFactors hf hsq n) (modPowEquivPiFactors hf hsq n).injective,
    funext_iff]
  exact forall_congr' fun p ↦ by rw [modPowEquivPiFactors_mk, Pi.one_apply]

theorem norm_eq_prod_norm_projFactor [Fintype f.Factors] (hf : f ≠ 0) (hsq : Squarefree f)
    (a : AdjoinRoot f) :
    Algebra.norm K a = ∏ p : f.Factors, Algebra.norm K (projFactor hf hsq p a) := by
  rw [← Algebra.norm_eq_of_algEquiv (equivPiFactors hf hsq) a, Algebra.norm_pi]
  rfl

lemma norm_projFactor_mk_C_sub_X (hf : f ≠ 0) (hsq : Squarefree f) (p : f.Factors) (x : K) :
    Algebra.norm K (projFactor hf hsq p (mk f (C x - X))) = (p : K[X]).eval x := by
  have hd : (C x - X).natDegree = 1 := by compute_degree!
  rw [projFactor_mk, norm_mk_eq_resultant p.monic, hd, resultant_C_sub_X _ _ _ le_rfl]

end AdjoinRoot

end EtaleDecomposition

section NumberField

open NumberField

variable (K L : Type*) [Field K] [Field L] [Algebra K L]

instance Rat.instIsPrincipalIdealRingRingOfIntegers : IsPrincipalIdealRing (𝓞 ℚ) :=
  .of_surjective (Rat.ringOfIntegersEquiv.symm : ℤ ≃+* 𝓞 ℚ) Rat.ringOfIntegersEquiv.symm.surjective

theorem isIntegralClosure_int_integralClosure :
    IsIntegralClosure (integralClosure (𝓞 K) L) ℤ L := by
  refine ⟨Subtype.val_injective, fun {x} ↦ ⟨fun hx ↦ ?_, fun ⟨y, hy⟩ ↦ ?_⟩⟩
  · exact ⟨⟨x, IsIntegral.tower_top (A := 𝓞 K) hx⟩, rfl⟩
  · have hyint : IsIntegral (𝓞 K) (y : L) := y.2
    have := isIntegral_trans (R := ℤ) (y : L) hyint
    rwa [show (y : L) = x from hy] at this

variable [NumberField K] [FiniteDimensional K L]

theorem NumberField.finite_classGroup_integralClosure :
    Finite (ClassGroup (integralClosure (𝓞 K) L)) := by
  have : NumberField L := .of_module_finite K L
  have := isIntegralClosure_int_integralClosure K L
  have := ClassGroup.fintypeOfAdmissibleOfFinite ℚ L
    (S := integralClosure (𝓞 K) L) AbsoluteValue.absIsAdmissible
  exact Finite.of_fintype _

theorem NumberField.fg_units_integralClosure :
    Group.FG (integralClosure (𝓞 K) L)ˣ := by
  have : NumberField L := .of_module_finite K L
  have e : integralClosure (𝓞 K) L ≃ₐ[𝓞 K] (𝓞 L) :=
    IsIntegralClosure.equiv (𝓞 K) (integralClosure (𝓞 K) L) L (𝓞 L)
  have : Group.FG (𝓞 L)ˣ := Group.fg_iff_monoid_fg.mpr inferInstance
  exact Group.fg_of_surjective
    (f := (Units.mapEquiv e.symm.toRingEquiv.toMulEquiv).toMonoidHom)
    (Units.mapEquiv e.symm.toRingEquiv.toMulEquiv).surjective

theorem NumberField.subsingleton_classGroup_integralClosure (h : IsPrincipalIdealRing (𝓞 L)) :
    Subsingleton (ClassGroup (integralClosure (𝓞 K) L)) := by
  have : NumberField L := .of_module_finite K L
  have e : integralClosure (𝓞 K) L ≃ₐ[𝓞 K] 𝓞 L :=
    IsIntegralClosure.equiv (𝓞 K) (integralClosure (𝓞 K) L) L (𝓞 L)
  have : IsPrincipalIdealRing (integralClosure (𝓞 K) L) :=
    IsPrincipalIdealRing.of_surjective e.symm.toRingEquiv.toRingHom e.symm.surjective
  exact Fintype.card_le_one_iff_subsingleton.mp card_classGroup_eq_one.le

theorem NumberField.finrank_additive_units_integralClosure :
    Module.finrank ℤ (Additive (integralClosure (𝓞 K) L)ˣ) =
      Module.finrank ℤ (Additive (𝓞 L)ˣ) := by
  have : NumberField L := .of_module_finite K L
  have e : integralClosure (𝓞 K) L ≃ₐ[𝓞 K] 𝓞 L :=
    IsIntegralClosure.equiv (𝓞 K) (integralClosure (𝓞 K) L) L (𝓞 L)
  exact (MulEquiv.toAdditive
    (Units.mapEquiv e.toRingEquiv.toMulEquiv)).toIntLinearEquiv.finrank_eq

end NumberField

section Discriminant

open NumberField Module

variable {K : Type*} [Field K] [NumberField K]

theorem NumberField.exists_eq_discr_mul_sq (pb : PowerBasis ℚ K)
    (hpb : IsIntegral ℤ pb.gen) {d : ℤ} (hd : Algebra.discr ℚ pb.basis = (d : ℚ)) :
    ∃ q : ℤ, d = discr K * q ^ 2 := by
  let b := (integralBasis K).reindex ((integralBasis K).indexEquiv pb.basis)
  have hP (i j : Fin pb.dim) : IsIntegral ℤ (b.toMatrix pb.basis i j) := by
    have hint : IsIntegral ℤ (pb.basis j) := by rw [pb.coe_basis]; exact hpb.pow _
    rw [Basis.toMatrix_apply, Basis.repr_reindex_apply,
      ← IsIntegralClosure.algebraMap_mk' (𝓞 K) (pb.basis j) hint, integralBasis_repr_apply]
    exact isIntegral_algebraMap
  obtain ⟨q, hq⟩ := IsIntegrallyClosed.isIntegral_iff.mp (IsIntegral.det hP)
  rw [eq_intCast (algebraMap ℤ ℚ)] at hq
  have key : Algebra.discr ℚ pb.basis = (b.toMatrix pb.basis).det ^ 2 * Algebra.discr ℚ b := by
    nth_rw 1 [← b.toMatrix_map_vecMul pb.basis]
    rw [Algebra.discr_of_matrix_vecMul]
  have hb : Algebra.discr ℚ ⇑b = (discr K : ℚ) := by
    rw [Basis.coe_reindex, Algebra.discr_reindex, ← coe_discr]
  refine ⟨q, ?_⟩
  have h : (d : ℚ) = ((discr K * q ^ 2 : ℤ) : ℚ) := by
    push_cast
    rw [← hd, key, hb, ← hq]
    ring
  exact_mod_cast h

theorem RingOfIntegers.finrank_additive_units_of_discr_neg (h3 : finrank ℚ K = 3)
    (hd : discr K < 0) : finrank ℤ (Additive (𝓞 K)ˣ) = 1 := by
  have hsign := sign_discr K
  rw [Int.sign_eq_neg_one_of_neg hd] at hsign
  have hodd : Odd (InfinitePlace.nrComplexPlaces K) := by
    by_contra hc
    rw [(Nat.not_odd_iff_even.mp hc).neg_one_pow] at hsign
    norm_num at hsign
  have h2 := InfinitePlace.card_add_two_mul_card_eq_rank K
  rw [h3] at h2
  rw [Units.finrank_eq]
  simp only [Units.rank, InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces]
  obtain ⟨k, hk⟩ := hodd
  lia

theorem RingOfIntegers.finrank_additive_units_of_discr_pos (h3 : finrank ℚ K = 3)
    (hd : 0 < discr K) : finrank ℤ (Additive (𝓞 K)ˣ) = 2 := by
  have hsign := sign_discr K
  rw [Int.sign_eq_one_of_pos hd] at hsign
  have heven : Even (InfinitePlace.nrComplexPlaces K) := by
    by_contra hc
    rw [(Nat.not_even_iff_odd.mp hc).neg_one_pow] at hsign
    norm_num at hsign
  have h2 := InfinitePlace.card_add_two_mul_card_eq_rank K
  rw [h3] at h2
  rw [Units.finrank_eq]
  simp only [Units.rank, InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces]
  obtain ⟨k, hk⟩ := heven
  lia

theorem RingOfIntegers.isPrincipalIdealRing_of_finrank_eq_three_of_abs_discr_le
    (h3 : finrank ℚ K = 3) (hd : |discr K| ≤ 49) : IsPrincipalIdealRing (𝓞 K) := by
  refine isPrincipalIdealRing_of_abs_discr_lt ?_
  have h2 := InfinitePlace.card_add_two_mul_card_eq_rank K
  rw [h3] at h2
  have hd' : (|discr K| : ℝ) ≤ 49 := by exact_mod_cast hd
  have hpi := Real.pi_gt_d4
  set s := InfinitePlace.nrComplexPlaces K
  have hs : s ≤ 1 := by lia
  rw [h3]
  interval_cases s <;> norm_num <;> nlinarith

end Discriminant

end

-- GlueStollFractionalIdeal

section
open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
open scoped nonZeroDivisors Classical

variable {R : Type*} [CommRing R] {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]

namespace FractionalIdeal

section PrincipalIdeal

variable [IsDomain R]

lemma spanSingleton_eq_one_iff {x : K} (hx : x ≠ 0) :
    spanSingleton R⁰ x = 1 ↔ ∃ a : Rˣ, algebraMap R K a = x := by
  constructor
  · intro h
    have hinv : spanSingleton R⁰ x⁻¹ = 1 := by rw [← spanSingleton_inv, h, inv_one]
    obtain ⟨a, ha⟩ := (mem_one_iff R⁰).mp (h ▸ mem_spanSingleton_self R⁰ x)
    obtain ⟨b, hb⟩ := (mem_one_iff R⁰).mp (hinv ▸ mem_spanSingleton_self R⁰ x⁻¹)
    have hab : a * b = 1 := IsFractionRing.injective R K (by
      rw [map_mul, ha, hb, mul_inv_cancel₀ hx, map_one])
    exact ⟨⟨a, b, hab, by rw [mul_comm]; exact hab⟩, ha⟩
  · rintro ⟨a, rfl⟩
    rw [← coeIdeal_span_singleton, Ideal.span_singleton_eq_top.mpr a.isUnit, coeIdeal_top]

lemma toPrincipalIdeal_eq_one_iff (u : Kˣ) :
    toPrincipalIdeal R K u = 1 ↔ ∃ a : Rˣ, Units.map (algebraMap R K : R →* K) a = u := by
  rw [← Units.val_inj, coe_toPrincipalIdeal, Units.val_one, spanSingleton_eq_one_iff u.ne_zero]
  exact ⟨fun ⟨a, ha⟩ ↦ ⟨a, Units.ext ha⟩, fun ⟨a, ha⟩ ↦ ⟨a, by rw [← ha]; rfl⟩⟩

lemma _root_.ClassGroup.mk_eq_one_iff_exists {I : (FractionalIdeal R⁰ K)ˣ} :
    ClassGroup.mk K I = 1 ↔ ∃ x : Kˣ, toPrincipalIdeal R K x = I := by
  rw [ClassGroup.mk_eq_one_iff]
  constructor
  · intro hI
    obtain ⟨x, hx⟩ := hI.principal
    have hx' : (I : FractionalIdeal R⁰ K) = spanSingleton R⁰ x := by
      apply Subtype.coe_injective
      simp only [val_eq_coe, hx, coe_spanSingleton]
    have hx0 : x ≠ 0 := fun h ↦ Units.ne_zero I (by rw [hx', h, spanSingleton_zero])
    exact ⟨Units.mk0 x hx0, by rw [← Units.val_inj, coe_toPrincipalIdeal, hx']; rfl⟩
  · rintro ⟨x, rfl⟩
    exact ⟨⟨(x : K), by rw [coe_toPrincipalIdeal, coe_spanSingleton]⟩⟩

@[simp]
lemma _root_.ClassGroup.mk_toPrincipalIdeal (x : Kˣ) :
    ClassGroup.mk K (toPrincipalIdeal R K x) = 1 :=
  ClassGroup.mk_eq_one_iff_exists.mpr ⟨x, rfl⟩

end PrincipalIdeal

variable [IsDedekindDomain R]

theorem prod_count {I : FractionalIdeal R⁰ K} (hI : I ≠ 0) :
    ∏ᶠ v : HeightOneSpectrum R, (v.asIdeal : FractionalIdeal R⁰ K) ^ count K v I = I := by
  obtain ⟨a, J, ha, haJ⟩ := exists_eq_spanSingleton_mul I
  simp_rw [fun v ↦ count_well_defined K v hI haJ]
  exact finprod_heightOneSpectrum_factorization hI haJ

noncomputable def unitOfPrime (v : HeightOneSpectrum R) : (FractionalIdeal R⁰ K)ˣ :=
  Units.mk0 (v.asIdeal : FractionalIdeal R⁰ K) (coeIdeal_ne_zero.mpr v.ne_bot)

@[simp] lemma coe_unitOfPrime (v : HeightOneSpectrum R) :
    ((unitOfPrime v : (FractionalIdeal R⁰ K)ˣ) : FractionalIdeal R⁰ K) = v.asIdeal := rfl

noncomputable def toFinsupp (I : (FractionalIdeal R⁰ K)ˣ) : HeightOneSpectrum R →₀ ℤ :=
  Finsupp.ofSupportFinite (fun v ↦ count K v (I : FractionalIdeal R⁰ K)) (by
    have := finite_factors (I : FractionalIdeal R⁰ K)
    simpa [Function.support, Filter.eventually_cofinite] using this)

@[simp] lemma toFinsupp_apply (I : (FractionalIdeal R⁰ K)ˣ) (v : HeightOneSpectrum R) :
    toFinsupp I v = count K v (I : FractionalIdeal R⁰ K) := rfl

noncomputable def ofFinsupp (g : HeightOneSpectrum R →₀ ℤ) : (FractionalIdeal R⁰ K)ˣ :=
  g.prod (fun v e ↦ unitOfPrime v ^ e)

lemma coe_ofFinsupp (g : HeightOneSpectrum R →₀ ℤ) :
    ((ofFinsupp g : (FractionalIdeal R⁰ K)ˣ) : FractionalIdeal R⁰ K)
      = g.prod (fun v e ↦ (v.asIdeal : FractionalIdeal R⁰ K) ^ e) := by
  rw [ofFinsupp, ← Units.coeHom_apply, map_finsuppProd]
  simp [Units.coeHom]

lemma count_ofFinsupp (g : HeightOneSpectrum R →₀ ℤ) (v : HeightOneSpectrum R) :
    count K v ((ofFinsupp g : (FractionalIdeal R⁰ K)ˣ) : FractionalIdeal R⁰ K) = g v := by
  rw [coe_ofFinsupp, count_finsuppProd]

lemma count_injective {I J : (FractionalIdeal R⁰ K)ˣ}
    (h : ∀ v, count K v (I : FractionalIdeal R⁰ K) = count K v (J : FractionalIdeal R⁰ K)) :
    I = J := by
  apply Units.ext
  rw [← prod_count (Units.ne_zero I), ← prod_count (Units.ne_zero J)]
  exact finprod_congr fun v ↦ by rw [h v]

noncomputable def factorization :
    (FractionalIdeal R⁰ K)ˣ ≃* Multiplicative (HeightOneSpectrum R →₀ ℤ) where
  toFun I := Multiplicative.ofAdd (toFinsupp I)
  invFun g := ofFinsupp (Multiplicative.toAdd g)
  left_inv I := count_injective fun v ↦ by rw [count_ofFinsupp]; rfl
  right_inv g := by
    apply Multiplicative.toAdd.injective
    ext
    simp only [toAdd_ofAdd, toFinsupp_apply, count_ofFinsupp]
  map_mul' I J := by
    apply Multiplicative.toAdd.injective
    ext v
    simp only [toAdd_ofAdd, Finsupp.coe_add, Pi.add_apply, toFinsupp_apply, Units.val_mul,
      toAdd_mul]
    exact count_mul K v (Units.ne_zero I) (Units.ne_zero J)

@[simp] lemma factorization_apply (I : (FractionalIdeal R⁰ K)ˣ) (v : HeightOneSpectrum R) :
    Multiplicative.toAdd (factorization I) v = count K v (I : FractionalIdeal R⁰ K) := rfl

lemma ofFinsupp_single (v : HeightOneSpectrum R) (m : ℤ) :
    (ofFinsupp (Finsupp.single v m) : (FractionalIdeal R⁰ K)ˣ) = unitOfPrime v ^ m := by
  rw [ofFinsupp, Finsupp.prod_single_index (zpow_zero _)]

@[simp]
lemma factorization_unitOfPrime (v : HeightOneSpectrum R) :
    factorization (unitOfPrime v : (FractionalIdeal R⁰ K)ˣ) =
      Multiplicative.ofAdd (Finsupp.single v 1) := by
  apply Multiplicative.toAdd.injective
  ext w
  rw [toAdd_ofAdd, factorization_apply, coe_unitOfPrime, Finsupp.single_apply,
    count_maximal K w v]

lemma pow_left_injective {n : ℕ} (hn : n ≠ 0) :
    Function.Injective fun I : (FractionalIdeal R⁰ K)ˣ ↦ I ^ n := by
  intro I J h
  have h2 := congrArg (Multiplicative.toAdd <| factorization ·) h
  simp only [map_pow, toAdd_pow] at h2
  refine factorization.injective (Multiplicative.toAdd.injective (Finsupp.ext fun v ↦ ?_))
  have := congrArg (· v) h2
  simp only [Finsupp.smul_apply, nsmul_eq_mul] at this
  exact mul_left_cancel₀ (Int.natCast_ne_zero.mpr hn) this

noncomputable def _root_.IsDedekindDomain.HeightOneSpectrum.classGroupMk
    (v : HeightOneSpectrum R) : ClassGroup R :=
  ClassGroup.mk0 ⟨v.asIdeal, mem_nonZeroDivisors_of_ne_zero v.ne_bot⟩

lemma _root_.IsDedekindDomain.HeightOneSpectrum.classGroupMk_eq_one_iff
    (v : HeightOneSpectrum R) : v.classGroupMk = 1 ↔ v.asIdeal.IsPrincipal :=
  ClassGroup.mk0_eq_one_iff _

lemma _root_.IsDedekindDomain.HeightOneSpectrum.classGroupMk_eq_mk_unitOfPrime (K : Type*)
    [Field K] [Algebra R K] [IsFractionRing R K] (v : HeightOneSpectrum R) :
    v.classGroupMk = ClassGroup.mk K (unitOfPrime v) := by
  rw [HeightOneSpectrum.classGroupMk, ← ClassGroup.mk_mk0 K]
  exact congrArg _ (Units.ext rfl)

lemma _root_.IsDedekindDomain.HeightOneSpectrum.exists_pow_eq_span [Finite (ClassGroup R)]
    (v : HeightOneSpectrum R) :
    ∃ (n : ℕ) (π : R), 0 < n ∧ π ≠ 0 ∧ v.asIdeal ^ n = Ideal.span {π} := by
  set m := orderOf v.classGroupMk with hm
  refine ⟨m, ?_⟩
  have h1 : v.classGroupMk ^ m = 1 := pow_orderOf_eq_one _
  have hpow : (⟨v.asIdeal, mem_nonZeroDivisors_of_ne_zero v.ne_bot⟩ : (Ideal R)⁰) ^ m =
      ⟨v.asIdeal ^ m, pow_mem (mem_nonZeroDivisors_of_ne_zero v.ne_bot) m⟩ :=
    Subtype.ext (SubmonoidClass.coe_pow _ m)
  rw [HeightOneSpectrum.classGroupMk, ← map_pow, hpow] at h1
  obtain ⟨π, hπ⟩ := (ClassGroup.mk0_eq_one_iff _).mp h1
  rw [Ideal.submodule_span_eq] at hπ
  refine ⟨π, by rw [hm]; exact orderOf_pos _, ?_, hπ⟩
  rintro rfl
  exact pow_ne_zero _ v.ne_bot (hπ.trans (by simp))

lemma mk_mem_closure_of_count_eq_zero {T : Set (HeightOneSpectrum R)}
    {I : (FractionalIdeal R⁰ K)ˣ}
    (h : ∀ v ∉ T, count K v (I : FractionalIdeal R⁰ K) = 0) :
    ClassGroup.mk K I ∈ Subgroup.closure (HeightOneSpectrum.classGroupMk '' T) := by
  have hI : I = ofFinsupp (toFinsupp I) := (factorization.left_inv I).symm
  rw [hI, ofFinsupp, map_finsuppProd]
  refine Subgroup.prod_mem _ fun v hv ↦ ?_
  have hvT : v ∈ T := by
    by_contra hvn
    exact Finsupp.mem_support_iff.mp hv (by rw [toFinsupp_apply, h v hvn])
  show ClassGroup.mk K (unitOfPrime v ^ toFinsupp I v) ∈
    Subgroup.closure (HeightOneSpectrum.classGroupMk '' T)
  rw [map_zpow, ← v.classGroupMk_eq_mk_unitOfPrime K]
  exact Subgroup.zpow_mem _ (Subgroup.subset_closure (Set.mem_image_of_mem _ hvT)) _

lemma mk0_mem_closure_of_count_eq {T : Set (HeightOneSpectrum R)} {J : (Ideal R)⁰} {x : Kˣ}
    (h : ∀ v ∉ T, count K v ((J : Ideal R) : FractionalIdeal R⁰ K) =
      count K v (spanSingleton R⁰ (x : K))) :
    ClassGroup.mk0 J ∈ Subgroup.closure (HeightOneSpectrum.classGroupMk '' T) := by
  have hmk : ClassGroup.mk0 J =
      ClassGroup.mk K (FractionalIdeal.mk0 K J * (toPrincipalIdeal R K x)⁻¹) := by
    rw [map_mul, map_inv, ClassGroup.mk_toPrincipalIdeal, inv_one, mul_one, ClassGroup.mk_mk0]
  rw [hmk]
  refine mk_mem_closure_of_count_eq_zero fun v hv ↦ ?_
  rw [Units.val_mul, count_mul K v (Units.ne_zero _) (Units.ne_zero _),
    Units.val_inv_eq_inv_val, count_inv, FractionalIdeal.coe_mk0, coe_toPrincipalIdeal, h v hv]
  exact add_neg_cancel _

theorem valuation_eq_exp_neg_count (v : HeightOneSpectrum R) {x : K} (hx : x ≠ 0) :
    v.valuation K x = WithZero.exp (- count K v (spanSingleton R⁰ x)) := by
  have key (r : R) (hr : r ≠ 0) : v.valuation K (algebraMap R K r) =
      WithZero.exp (- count K v (spanSingleton R⁰ (algebraMap R K r))) := by
    rw [valuation_of_algebraMap, intValuation_apply, v.intValuationDef_if_neg hr,
      ← coeIdeal_span_singleton, count_coe K v (by simpa using hr)]
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := R) x
  have hb0 : (b : R) ≠ 0 := nonZeroDivisors.ne_zero hb
  have ha0 : a ≠ 0 := by rintro rfl; simp at hx
  have hsa : spanSingleton R⁰ (algebraMap R K a) ≠ 0 := by
    rwa [spanSingleton_ne_zero_iff, ne_eq, _root_.map_eq_zero_iff _ (IsFractionRing.injective R K)]
  have hsb : spanSingleton R⁰ (algebraMap R K (b:R)) ≠ 0 := by
    rwa [spanSingleton_ne_zero_iff, ne_eq, _root_.map_eq_zero_iff _ (IsFractionRing.injective R K)]
  have hcount : count K v (spanSingleton R⁰ (algebraMap R K a / algebraMap R K (b:R))) =
      count K v (spanSingleton R⁰ (algebraMap R K a)) -
        count K v (spanSingleton R⁰ (algebraMap R K (b:R))) := by
    rw [← spanSingleton_div_spanSingleton, div_eq_mul_inv, count_mul K v hsa (inv_ne_zero hsb),
      count_inv, sub_eq_add_neg]
  rw [map_div₀, key a ha0, key (b:R) hb0, hcount, div_eq_mul_inv, ← WithZero.exp_neg,
    ← WithZero.exp_add]
  congr 1
  ring

theorem toAdd_valuationOfNeZero (v : HeightOneSpectrum R) (x : Kˣ) :
    Multiplicative.toAdd (v.valuationOfNeZero x) =
      - count K v (spanSingleton R⁰ (x : K)) := by
  have h : (v.valuationOfNeZero x : WithZero (Multiplicative ℤ)) =
      WithZero.exp (- count K v (spanSingleton R⁰ (x : K))) := by
    rw [HeightOneSpectrum.valuationOfNeZero_eq, valuation_eq_exp_neg_count v x.ne_zero]
  rw [WithZero.exp_eq_coe_ofAdd, WithZero.coe_inj] at h
  rw [h, toAdd_ofAdd]

section NthRoot

variable (R K)

def nDivisible (n : ℕ) : Subgroup (FractionalIdeal R⁰ K)ˣ where
  carrier := {I | ∀ v, (n : ℤ) ∣ count K v (I : FractionalIdeal R⁰ K)}
  one_mem' v := by rw [Units.val_one, count_one]; exact dvd_zero _
  mul_mem' {I J} hI hJ v := by
    rw [Units.val_mul, count_mul K v (Units.ne_zero I) (Units.ne_zero J)]
    exact dvd_add (hI v) (hJ v)
  inv_mem' {I} hI v := by
    rw [Units.val_inv_eq_inv_val, count_inv]; exact (hI v).neg_right

variable {R K} in
lemma mem_nDivisible {n : ℕ} {I : (FractionalIdeal R⁰ K)ˣ} :
    I ∈ nDivisible R K n ↔ ∀ v, (n : ℤ) ∣ count K v (I : FractionalIdeal R⁰ K) :=
  Iff.rfl

noncomputable def nthRootFun (n : ℕ) (I : (FractionalIdeal R⁰ K)ˣ) : (FractionalIdeal R⁰ K)ˣ :=
  ofFinsupp (Finsupp.mapRange (· / (n:ℤ)) (by simp) (toFinsupp I))

lemma count_nthRootFun (n : ℕ) (I : (FractionalIdeal R⁰ K)ˣ) (v : HeightOneSpectrum R) :
    count K v (nthRootFun R K n I : FractionalIdeal R⁰ K) =
      count K v (I : FractionalIdeal R⁰ K) / n := by
  rw [nthRootFun, count_ofFinsupp, Finsupp.mapRange_apply, toFinsupp_apply]

noncomputable def nthRootHom (n : ℕ) : nDivisible R K n →* (FractionalIdeal R⁰ K)ˣ where
  toFun I := nthRootFun R K n (I : (FractionalIdeal R⁰ K)ˣ)
  map_one' := count_injective fun v ↦ by
    simp only [count_nthRootFun, Subgroup.coe_one, Units.val_one, count_one, Int.zero_ediv]
  map_mul' I J := count_injective fun v ↦ by
    rw [count_nthRootFun, Units.val_mul, count_mul K v (Units.ne_zero _) (Units.ne_zero _),
      count_nthRootFun, count_nthRootFun, Subgroup.coe_mul, Units.val_mul,
      count_mul K v (Units.ne_zero _) (Units.ne_zero _), Int.add_ediv_of_dvd_left (I.2 v)]

variable {R K} in
@[simp] lemma nthRootHom_apply (n : ℕ) (I : nDivisible R K n) :
    nthRootHom R K n I = nthRootFun R K n (I : (FractionalIdeal R⁰ K)ˣ) := rfl

lemma nthRootHom_pow (n : ℕ) (I : nDivisible R K n) :
    (nthRootHom R K n I) ^ n = (I : (FractionalIdeal R⁰ K)ˣ) := by
  apply count_injective
  intro v
  rw [Units.val_pow_eq_pow_val, count_pow, nthRootHom_apply,
    count_nthRootFun, Int.mul_ediv_cancel' (I.2 v)]

lemma exists_pow_eq (n : ℕ) {I : (FractionalIdeal R⁰ K)ˣ}
    (h : ∀ v, (n : ℤ) ∣ count K v (I : FractionalIdeal R⁰ K)) :
    ∃ J : (FractionalIdeal R⁰ K)ˣ, J ^ n = I :=
  ⟨nthRootHom R K n ⟨I, h⟩, nthRootHom_pow R K n ⟨I, h⟩⟩

end NthRoot

section NthRootClass

variable (R K)

def unitsNDivisible (n : ℕ) : Subgroup Kˣ :=
  Subgroup.comap (toPrincipalIdeal R K) (nDivisible R K n)

variable {R K} in
lemma mem_unitsNDivisible {n : ℕ} {u : Kˣ} :
    u ∈ unitsNDivisible R K n ↔ ∀ v, (n : ℤ) ∣ count K v (spanSingleton R⁰ (u : K)) := by
  rw [unitsNDivisible, Subgroup.mem_comap, mem_nDivisible]
  simp only [coe_toPrincipalIdeal]

def unitsNDivisibleToNDivisible (n : ℕ) :
    unitsNDivisible R K n →* nDivisible R K n :=
  (toPrincipalIdeal R K).restrict fun _ hx ↦ hx

@[simp] lemma coe_unitsNDivisibleToNDivisible (n : ℕ) (u : unitsNDivisible R K n) :
    (unitsNDivisibleToNDivisible R K n u : (FractionalIdeal R⁰ K)ˣ) =
      toPrincipalIdeal R K (u : Kˣ) := rfl

noncomputable def nthRootClass (n : ℕ) : unitsNDivisible R K n →* ClassGroup R :=
  (ClassGroup.mk K).comp ((nthRootHom R K n).comp (unitsNDivisibleToNDivisible R K n))

@[simp]
lemma nthRootClass_apply (n : ℕ) (u : unitsNDivisible R K n) :
    nthRootClass R K n u =
      ClassGroup.mk K (nthRootHom R K n (unitsNDivisibleToNDivisible R K n u)) :=
  rfl

lemma nthRootClass_eq_one_iff {n : ℕ} (hn : n ≠ 0) (u : unitsNDivisible R K n) :
    nthRootClass R K n u = 1 ↔
      ∃ (a : Rˣ) (w : Kˣ), Units.map (algebraMap R K : R →* K) a * w ^ n = (u : Kˣ) := by
  rw [nthRootClass_apply, ClassGroup.mk_eq_one_iff_exists]
  constructor
  · intro ⟨w, hw⟩

    have hpow : toPrincipalIdeal R K (w ^ n) = toPrincipalIdeal R K (u : Kˣ) := by
      rw [map_pow, hw, nthRootHom_pow, coe_unitsNDivisibleToNDivisible]
    have h1 : toPrincipalIdeal R K ((u : Kˣ) * (w ^ n)⁻¹) = 1 := by
      rw [map_mul, map_inv, hpow, mul_inv_cancel]
    obtain ⟨a, ha⟩ := (toPrincipalIdeal_eq_one_iff _).mp h1
    exact ⟨a, w, by rw [ha]; group⟩
  · intro ⟨a, w, hw⟩

    refine ⟨w, count_injective fun v ↦ ?_⟩
    have hcu : count K v ((toPrincipalIdeal R K (u : Kˣ) : (FractionalIdeal R⁰ K)ˣ) :
        FractionalIdeal R⁰ K) = n * count K v
          ((toPrincipalIdeal R K w : (FractionalIdeal R⁰ K)ˣ) : FractionalIdeal R⁰ K) := by
      rw [← hw, map_mul, map_pow, Units.val_mul, Units.val_pow_eq_pow_val,
        count_mul K v (Units.ne_zero _) (pow_ne_zero _ (Units.ne_zero _)), count_pow,
        (toPrincipalIdeal_eq_one_iff _).mpr ⟨a, rfl⟩, Units.val_one, count_one, zero_add]
    rw [nthRootHom_apply, count_nthRootFun, coe_unitsNDivisibleToNDivisible, hcu,
      Int.mul_ediv_cancel_left _ (Int.natCast_ne_zero.mpr hn)]

end NthRootClass

end FractionalIdeal

end

-- GlueStollSIntegers

section
open IsDedekindDomain FractionalIdeal

open scoped nonZeroDivisors Classical

section DenomIdeal

variable {R : Type*} [CommRing R] (K : Type*) [CommRing K] [Algebra R K]

abbrev IsDedekindDomain.SInteger.denomIdeal (x : K) : Ideal R := (1 : Submodule R K).colon {x}

lemma IsDedekindDomain.SInteger.mem_denomIdeal_iff {x : K} {r : R} :
    r ∈ denomIdeal K x ↔ ∃ s : R, algebraMap R K r * x = algebraMap R K s := by
  rw [Submodule.mem_colon_singleton, Algebra.smul_def, Submodule.mem_one]
  exact exists_congr fun s ↦ eq_comm

end DenomIdeal

namespace IsDedekindDomain.SInteger

variable {R : Type*} [CommRing R] [IsDedekindDomain R] (K : Type*) [Field K] [Algebra R K]
  [IsFractionRing R K] (S : Set (HeightOneSpectrum R))

lemma mem_integer_iff {x : K} : x ∈ S.integer K ↔ ∀ v ∉ S, v.valuation K x ≤ 1 := Iff.rfl

lemma toSubring_le_valuationSubring {v : HeightOneSpectrum R} (hv : v ∉ S) :
    (S.integer K).toSubring ≤ (v.valuation K).valuationSubring.toSubring :=
  fun _ hx ↦ hx v hv

example : IsFractionRing (S.integer K) K := inferInstance

instance isIntegrallyClosed : IsIntegrallyClosed (S.integer K) := by
  rw [isIntegrallyClosed_iff K]
  intro x hx
  refine ⟨⟨x, fun v hv ↦ ?_⟩, rfl⟩

  set V := (v.valuation K).valuationSubring with hV
  let _ : Algebra (S.integer K) V :=
    (Subring.inclusion (toSubring_le_valuationSubring K S hv)).toAlgebra
  have _ : IsScalarTower (S.integer K) V K := .of_algebraMap_eq fun _ ↦ rfl
  obtain ⟨y, hy⟩ := (isIntegrallyClosed_iff K).mp inferInstance (hx.tower_top (A := V))
  rw [← hy]
  exact y.property

lemma exists_mem_notMem {v w : HeightOneSpectrum R} (h : w ≠ v) :
    ∃ a ∈ v.asIdeal, a ∉ w.asIdeal := by
  by_contra! hc
  exact h (HeightOneSpectrum.ext (v.isMaximal.eq_of_le w.isPrime.ne_top hc).symm)

lemma mem_integer_of_mem_inv {v : HeightOneSpectrum R} (hv : v ∈ S) {y : K}
    (hy : y ∈ (v.asIdeal : FractionalIdeal R⁰ K)⁻¹) : y ∈ S.integer K := by
  intro w hw
  obtain ⟨a, ha, haw⟩ := exists_mem_notMem (show w ≠ v by rintro rfl; exact hw hv)
  have h1 : y * algebraMap R K a ∈ (1 : FractionalIdeal R⁰ K) :=
    (FractionalIdeal.mem_inv_iff (FractionalIdeal.coeIdeal_ne_zero.mpr v.ne_bot)).mp hy _
      (FractionalIdeal.mem_coeIdeal_of_mem R⁰ ha)
  obtain ⟨r, hr⟩ := (FractionalIdeal.mem_one_iff _).mp h1
  have h2 : w.valuation K (y * algebraMap R K a) ≤ 1 := hr ▸ w.valuation_le_one r
  rwa [map_mul, w.valuation_eq_one_iff_notMem.mpr haw, mul_one] at h2

lemma map_asIdeal_eq_top {v : HeightOneSpectrum R} (hv : v ∈ S) :
    Ideal.map (algebraMap R (S.integer K)) v.asIdeal = ⊤ := by
  set A := S.integer K with hA
  set M := Ideal.map (algebraMap R A) v.asIdeal with hM

  have h1 : (1 : K) ∈
      (v.asIdeal : FractionalIdeal R⁰ K) * (v.asIdeal : FractionalIdeal R⁰ K)⁻¹ := by
    rw [FractionalIdeal.coe_ideal_mul_inv _ v.ne_bot]
    exact (FractionalIdeal.mem_one_iff _).mpr ⟨1, map_one _⟩
  rw [← FractionalIdeal.mem_coe, FractionalIdeal.coe_mul] at h1

  refine Ideal.eq_top_iff_one M |>.mpr ?_
  suffices H : ∀ x ∈ (v.asIdeal : FractionalIdeal R⁰ K) * (v.asIdeal : FractionalIdeal R⁰ K)⁻¹,
      ∃ hx : x ∈ A, (⟨x, hx⟩ : A) ∈ M by
    obtain ⟨hx, hx'⟩ := H 1 (by rwa [← FractionalIdeal.coe_mul, FractionalIdeal.mem_coe] at h1)
    exact (show (⟨1, hx⟩ : A) = 1 from rfl) ▸ hx'
  intro x hx
  rw [← FractionalIdeal.mem_coe, FractionalIdeal.coe_mul] at hx
  refine Submodule.mul_induction_on hx (fun a ha y hy ↦ ?_) (fun x y hx hy ↦ ?_)
  · obtain ⟨a, ha', rfl⟩ := (FractionalIdeal.mem_coeIdeal R⁰).mp
      ((FractionalIdeal.mem_coe (I := (v.asIdeal : FractionalIdeal R⁰ K))).mpr ha)
    have hyA : y ∈ A := mem_integer_of_mem_inv K S hv
      ((FractionalIdeal.mem_coe (I := (v.asIdeal : FractionalIdeal R⁰ K)⁻¹)).mpr hy)
    have haA : algebraMap R K a ∈ A := A.algebraMap_mem a
    refine ⟨mul_mem haA hyA, ?_⟩
    have he : (⟨algebraMap R K a * y, mul_mem haA hyA⟩ : A) = algebraMap R A a * ⟨y, hyA⟩ := rfl
    rw [he]
    exact Ideal.mul_mem_right _ M (Ideal.mem_map_of_mem _ ha')
  · obtain ⟨hx, hx'⟩ := hx
    obtain ⟨hy, hy'⟩ := hy
    exact ⟨add_mem hx hy, add_mem hx' hy'⟩

lemma denomIdeal_not_le {x : K} (hx : x ∈ S.integer K) {w : HeightOneSpectrum R} (hw : w ∉ S) :
    ¬ denomIdeal K x ≤ w.asIdeal := by
  obtain ⟨n, d, hnd⟩ := HeightOneSpectrum.exists_primeCompl_mul_eq_of_integer w x (hx w hw)
  refine fun hle ↦ d.property (hle ?_)
  rw [mem_denomIdeal_iff]
  exact ⟨n, by rw [mul_comm]; exact hnd⟩

lemma denomIdeal_ne_bot (x : K) : denomIdeal K x ≠ (⊥ : Ideal R) := by
  obtain ⟨⟨a, b, hb⟩, hab⟩ := IsLocalization.surj R⁰ x
  refine fun h0 ↦ nonZeroDivisors.ne_zero hb ?_
  have : b ∈ denomIdeal K x := by rw [mem_denomIdeal_iff]; exact ⟨a, by rw [mul_comm]; exact hab⟩
  simpa [h0] using this

lemma map_denomIdeal_eq_top {x : K} (hx : x ∈ S.integer K) :
    Ideal.map (algebraMap R (S.integer K)) (denomIdeal K x) = ⊤ := by
  by_contra h
  obtain ⟨M, hM, hle⟩ := Ideal.exists_le_maximal _ h
  have h𝔭le : denomIdeal K x ≤ M.comap (algebraMap R (S.integer K)) :=
    (Ideal.le_comap_map).trans (Ideal.comap_mono hle)
  have h𝔭ne : M.comap (algebraMap R (S.integer K)) ≠ ⊥ :=
    fun h0 ↦ denomIdeal_ne_bot K x (le_bot_iff.mp (h0 ▸ h𝔭le))
  have hprime : (M.comap (algebraMap R (S.integer K))).IsPrime := hM.isPrime.comap _
  have hwS : (⟨_, hprime, h𝔭ne⟩ : HeightOneSpectrum R) ∈ S :=
    by_contra fun hwn ↦ denomIdeal_not_le K S hx hwn h𝔭le
  have htop := map_asIdeal_eq_top K S hwS
  exact hM.ne_top (top_le_iff.mp (htop.ge.trans Ideal.map_comap_le))

theorem map_comap_eq (I : Ideal (S.integer K)) :
    Ideal.map (algebraMap R (S.integer K)) (I.comap (algebraMap R (S.integer K))) = I := by
  refine le_antisymm Ideal.map_comap_le fun x hx ↦ ?_
  set f := algebraMap R (S.integer K) with hf
  set J' := Ideal.map f (I.comap f) with hJ'
  have coeval (r : R) : ((f r : S.integer K) : K) = algebraMap R K r := by
    rw [IsScalarTower.algebraMap_apply R (S.integer K) K]; rfl

  have key (d : R) (hd : d ∈ denomIdeal K (x : K)) : f d * x ∈ J' := by
    rw [mem_denomIdeal_iff] at hd
    obtain ⟨s, hs⟩ := hd
    have hfx : f d * x = f s := by
      apply Subtype.val_injective
      rw [Subalgebra.coe_mul, coeval d, coeval s, hs]
    rw [hfx]
    exact Ideal.mem_map_of_mem f (show f s ∈ I from hfx ▸ I.mul_mem_left _ hx)

  let K' : Ideal (S.integer K) :=
    { carrier := {r | r * x ∈ J'}
      zero_mem' := by simp
      add_mem' := fun {a b} ha hb ↦ by simpa [add_mul] using J'.add_mem ha hb
      smul_mem' := fun c {a} ha ↦ by
        simpa only [smul_eq_mul, Set.mem_ofPred_eq, mul_assoc] using J'.mul_mem_left c ha }
  have hsub : Ideal.map f (denomIdeal K (x : K)) ≤ K' := Ideal.map_le_iff_le_comap.mpr key
  have hmtop : Ideal.map f (denomIdeal K (x : K)) = ⊤ := map_denomIdeal_eq_top K S x.property
  have h1 : (1 : S.integer K) * x ∈ J' := hsub (hmtop.ge Submodule.mem_top)
  simpa using h1

instance isNoetherianRing : IsNoetherianRing (S.integer K) := by
  refine (isNoetherianRing_iff_ideal_fg _).mpr fun I ↦ ?_
  rw [← map_comap_eq K S I]
  exact Ideal.FG.map (IsNoetherian.noetherian (R := R) (I.comap (algebraMap R (S.integer K))))
    (algebraMap R (S.integer K))

lemma comap_ne_bot {P : Ideal (S.integer K)} (hP : P ≠ ⊥) :
    P.comap (algebraMap R (S.integer K)) ≠ ⊥ := by
  intro h0
  exact hP (by rw [← map_comap_eq K S P, h0, Ideal.map_bot])

instance dimensionLEOne : Ring.DimensionLEOne (S.integer K) := by
  refine ⟨fun {P} hP hPp ↦ ?_⟩
  set f := algebraMap R (S.integer K) with hf

  obtain ⟨M, hM, hPM⟩ := P.exists_le_maximal hPp.ne_top
  have hcP : P.comap f ≠ ⊥ := comap_ne_bot K S hP
  have hMne : M ≠ ⊥ := fun h ↦ hP (le_bot_iff.mp (h ▸ hPM))
  have hcM : M.comap f ≠ ⊥ := comap_ne_bot K S hMne

  have hcPmax : (P.comap f).IsMaximal :=
    Ring.DimensionLEOne.maximalOfPrime hcP (hPp.comap f)
  have hcMprime : (M.comap f).IsPrime := hM.isPrime.comap f
  have heq : P.comap f = M.comap f :=
    hcPmax.eq_of_le hcMprime.ne_top (Ideal.comap_mono hPM)

  rwa [← map_comap_eq K S P, heq, map_comap_eq K S M]

instance isDedekindDomain : IsDedekindDomain (S.integer K) where

lemma map_asIdeal_ne_top {v : HeightOneSpectrum R} (hv : v ∉ S) :
    Ideal.map (algebraMap R (S.integer K)) v.asIdeal ≠ ⊤ := by
  set f := algebraMap R (S.integer K) with hf
  have coeval (r : R) : ((f r : S.integer K) : K) = algebraMap R K r := by
    rw [IsScalarTower.algebraMap_apply R (S.integer K) K]; rfl
  let 𝔪 : Ideal (S.integer K) :=
    { carrier := {x | v.valuation K (x : K) < 1}
      zero_mem' := by simp
      add_mem' := fun {a b} ha hb ↦ by
        rw [Set.mem_ofPred_eq, Subalgebra.coe_add]
        exact lt_of_le_of_lt ((v.valuation K).map_add _ _) (max_lt ha hb)
      smul_mem' := fun c {a} ha ↦ by
        have hc : v.valuation K (c : K) ≤ 1 := c.property v hv
        rw [Set.mem_ofPred_eq, smul_eq_mul, Subalgebra.coe_mul, map_mul]
        calc v.valuation K (c : K) * v.valuation K (a : K)
            ≤ 1 * v.valuation K (a : K) := by gcongr
          _ = v.valuation K (a : K) := one_mul _
          _ < 1 := ha }
  have hle : Ideal.map f v.asIdeal ≤ 𝔪 :=
    Ideal.map_le_iff_le_comap.mpr fun a ha ↦ by
      show v.valuation K ((f a : S.integer K) : K) < 1
      rw [coeval]; exact (v.valuation_lt_one_iff_mem a).mpr ha
  intro htop
  have h1 : v.valuation K ((1 : S.integer K) : K) < 1 := le_trans htop.ge hle Submodule.mem_top
  simp at h1

lemma comap_map_asIdeal {v : HeightOneSpectrum R} (hv : v ∉ S) :
    (Ideal.map (algebraMap R (S.integer K)) v.asIdeal).comap (algebraMap R (S.integer K)) =
      v.asIdeal := by
  set f := algebraMap R (S.integer K) with hf
  refine (v.isMaximal.eq_of_le ?_ Ideal.le_comap_map).symm
  rw [Ne, Ideal.comap_eq_top_iff]
  exact map_asIdeal_ne_top K S hv

lemma isMaximal_map_asIdeal {v : HeightOneSpectrum R} (hv : v ∉ S) :
    (Ideal.map (algebraMap R (S.integer K)) v.asIdeal).IsMaximal := by
  set f := algebraMap R (S.integer K) with hf
  obtain ⟨M, hM, hle⟩ := Ideal.exists_le_maximal _ (map_asIdeal_ne_top K S hv)
  have hcle : v.asIdeal ≤ M.comap f := (comap_map_asIdeal K S hv).ge.trans (Ideal.comap_mono hle)
  have hceq : M.comap f = v.asIdeal :=
    (v.isMaximal.eq_of_le (hM.isPrime.comap f).ne_top hcle).symm
  rwa [← map_comap_eq K S M, hceq] at hM

lemma map_asIdeal_ne_bot {v : HeightOneSpectrum R} (hv : v ∉ S) :
    Ideal.map (algebraMap R (S.integer K)) v.asIdeal ≠ ⊥ := by
  intro h
  refine v.ne_bot ?_
  rw [← comap_map_asIdeal K S hv, h,
    Ideal.comap_bot_of_injective _ (FaithfulSMul.algebraMap_injective R (S.integer K))]

noncomputable def primeOfNotMem {v : HeightOneSpectrum R} (hv : v ∉ S) :
    HeightOneSpectrum (S.integer K) where
  asIdeal := Ideal.map (algebraMap R (S.integer K)) v.asIdeal
  isPrime := (isMaximal_map_asIdeal K S hv).isPrime
  ne_bot := map_asIdeal_ne_bot K S hv

@[simp] lemma primeOfNotMem_asIdeal {v : HeightOneSpectrum R} (hv : v ∉ S) :
    (primeOfNotMem K S hv).asIdeal = Ideal.map (algebraMap R (S.integer K)) v.asIdeal :=
  rfl

noncomputable def primeBelow (P : HeightOneSpectrum (S.integer K)) : HeightOneSpectrum R where
  asIdeal := P.asIdeal.comap (algebraMap R (S.integer K))
  isPrime := P.isPrime.comap _
  ne_bot := comap_ne_bot K S P.ne_bot

@[simp] lemma primeBelow_asIdeal (P : HeightOneSpectrum (S.integer K)) :
    (primeBelow K S P).asIdeal = P.asIdeal.comap (algebraMap R (S.integer K)) :=
  rfl

lemma primeBelow_notMem (P : HeightOneSpectrum (S.integer K)) : primeBelow K S P ∉ S := by
  intro hv
  have h1 := map_asIdeal_eq_top K S hv
  rw [primeBelow_asIdeal, map_comap_eq] at h1
  exact P.isPrime.ne_top h1

noncomputable def heightOneSpectrumEquiv :
    {v : HeightOneSpectrum R // v ∉ S} ≃ HeightOneSpectrum (S.integer K) where
  toFun v := primeOfNotMem K S v.property
  invFun P := ⟨primeBelow K S P, primeBelow_notMem K S P⟩
  left_inv v := Subtype.ext <| HeightOneSpectrum.ext <| comap_map_asIdeal K S v.property
  right_inv P := HeightOneSpectrum.ext <| map_comap_eq K S P.asIdeal

@[simp] lemma heightOneSpectrumEquiv_apply (v : {v : HeightOneSpectrum R // v ∉ S}) :
    heightOneSpectrumEquiv K S v = primeOfNotMem K S v.property :=
  rfl

@[simp] lemma heightOneSpectrumEquiv_symm_apply (P : HeightOneSpectrum (S.integer K)) :
    ((heightOneSpectrumEquiv K S).symm P : HeightOneSpectrum R) = primeBelow K S P :=
  rfl

lemma comap_map_pow {v : HeightOneSpectrum R} (hv : v ∉ S) (n : ℕ) :
    (Ideal.map (algebraMap R (S.integer K)) (v.asIdeal ^ n)).comap
        (algebraMap R (S.integer K)) = v.asIdeal ^ n := by
  set f := algebraMap R (S.integer K) with hf
  have hP0 : Ideal.map f v.asIdeal ≠ 0 := map_asIdeal_ne_bot K S hv
  have hPnu : ¬ IsUnit (Ideal.map f v.asIdeal) :=
    fun h ↦ map_asIdeal_ne_top K S hv (Ideal.isUnit_iff.mp h)
  refine le_antisymm ?_ Ideal.le_comap_map
  have hdvd : (Ideal.map f (v.asIdeal ^ n)).comap f ∣ v.asIdeal ^ n :=
    Ideal.dvd_iff_le.mpr Ideal.le_comap_map
  obtain ⟨j, -, hassoc⟩ := (dvd_prime_pow v.prime n).mp hdvd
  rw [associated_iff_eq] at hassoc
  have hmapQ : Ideal.map f ((Ideal.map f (v.asIdeal ^ n)).comap f) =
      Ideal.map f (v.asIdeal ^ n) := map_comap_eq K S _
  rw [hassoc, Ideal.map_pow, Ideal.map_pow] at hmapQ
  rw [hassoc, (pow_inj_of_not_isUnit hPnu hP0).mp hmapQ]

lemma intValuationDef_map {v : HeightOneSpectrum R} (hv : v ∉ S) (a : R) :
    (primeOfNotMem K S hv).intValuationDef (algebraMap R (S.integer K) a) =
      v.intValuationDef a := by
  rcases eq_or_ne a 0 with rfl | ha
  · simp
  have hfa : algebraMap R (S.integer K) a ≠ 0 := fun h ↦ ha
    (FaithfulSMul.algebraMap_injective R (S.integer K)
      (h.trans (map_zero (algebraMap R (S.integer K))).symm))
  have hmem (k : ℕ) : a ∈ v.asIdeal ^ k ↔
      algebraMap R (S.integer K) a ∈ (primeOfNotMem K S hv).asIdeal ^ k := by
    rw [primeOfNotMem_asIdeal, ← Ideal.map_pow, ← Ideal.mem_comap, comap_map_pow K S hv]
  suffices h : Associates.count (Associates.mk (primeOfNotMem K S hv).asIdeal)
        (Associates.mk (Ideal.span {algebraMap R (S.integer K) a})).factors =
      Associates.count (Associates.mk v.asIdeal) (Associates.mk (Ideal.span {a})).factors by
    rw [v.intValuationDef_if_neg ha, (primeOfNotMem K S hv).intValuationDef_if_neg hfa, h]
  refine Nat.le_antisymm ?_ ?_
  · exact (v.le_count_iff ha _).mpr
      ((hmem _).mpr (((primeOfNotMem K S hv).le_count_iff hfa _).mp le_rfl))
  · exact ((primeOfNotMem K S hv).le_count_iff hfa _).mpr
      ((hmem _).mp ((v.le_count_iff ha _).mp le_rfl))

lemma valuation_heightOneSpectrumEquiv (v : {v : HeightOneSpectrum R // v ∉ S}) (x : K) :
    (heightOneSpectrumEquiv K S v).valuation K x = (v : HeightOneSpectrum R).valuation K x := by
  have hR (a : R) : (heightOneSpectrumEquiv K S v).valuation K (algebraMap R K a) =
      (v : HeightOneSpectrum R).valuation K (algebraMap R K a) := by
    have e1 : (heightOneSpectrumEquiv K S v).valuation K (algebraMap R K a) =
        (primeOfNotMem K S v.property).intValuationDef (algebraMap R (S.integer K) a) := by
      rw [IsScalarTower.algebraMap_apply R (S.integer K) K a,
        HeightOneSpectrum.valuation_of_algebraMap]; rfl
    rw [e1, intValuationDef_map K S v.property a, HeightOneSpectrum.valuation_of_algebraMap]; rfl
  obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective (A := R) x
  rw [map_div₀, map_div₀, hR a, hR b]

instance : Module.IsTorsionFree R (S.integer K) := by
  rw [Module.isTorsionFree_iff_algebraMap_injective]
  exact FaithfulSMul.algebraMap_injective R (S.integer K)

lemma extendedHom_surjective :
    Function.Surjective (ClassGroup.extendedHom R (S.integer K)) := by
  intro c
  obtain ⟨I, rfl⟩ := ClassGroup.mk0_surjective c
  have hI : (I : Ideal (S.integer K)) ≠ ⊥ := by
    have := I.2; rwa [mem_nonZeroDivisors_iff_ne_zero] at this
  refine ⟨ClassGroup.mk0 ⟨(I : Ideal (S.integer K)).comap (algebraMap R (S.integer K)),
    mem_nonZeroDivisors_iff_ne_zero.mpr (comap_ne_bot K S hI)⟩, ?_⟩
  rw [ClassGroup.extendedHom_mk0]
  exact congrArg _ (Subtype.ext (map_comap_eq K S _))

instance finite_classGroup [Finite (ClassGroup R)] : Finite (ClassGroup (S.integer K)) :=
  .of_surjective _ (extendedHom_surjective K S)

instance subsingleton_classGroup [Subsingleton (ClassGroup R)] :
    Subsingleton (ClassGroup (S.integer K)) :=
  (extendedHom_surjective K S).subsingleton

lemma map_le_map_pow_iff {v : HeightOneSpectrum R} (hv : v ∉ S) (J : Ideal R) (k : ℕ) :
    Ideal.map (algebraMap R (S.integer K)) J ≤ (primeOfNotMem K S hv).asIdeal ^ k ↔
      J ≤ v.asIdeal ^ k := by
  rw [primeOfNotMem_asIdeal, ← Ideal.map_pow]
  exact ⟨fun h ↦ Ideal.le_comap_map.trans ((Ideal.comap_mono h).trans (comap_map_pow K S hv k).le),
    Ideal.map_mono⟩

lemma count_map_coeIdeal {v : HeightOneSpectrum R} (hv : v ∉ S) {J : Ideal R} (hJ : J ≠ ⊥) :
    count K (primeOfNotMem K S hv)
        ((Ideal.map (algebraMap R (S.integer K)) J : Ideal (S.integer K)) :
          FractionalIdeal (S.integer K)⁰ K) =
      count K v (J : FractionalIdeal R⁰ K) := by
  have hmJ := Ideal.map_ne_bot_of_ne_bot (S := S.integer K) hJ
  rw [count_coe K _ hmJ, count_coe K v hJ, Nat.cast_inj]
  refine Nat.le_antisymm
    ((v.le_count_iff_le hJ _).mpr ((map_le_map_pow_iff K S hv J _).mp
      (((primeOfNotMem K S hv).le_count_iff_le hmJ _).mp le_rfl)))
    (((primeOfNotMem K S hv).le_count_iff_le hmJ _).mpr ((map_le_map_pow_iff K S hv J _).mpr
      ((v.le_count_iff_le hJ _).mp le_rfl)))

lemma count_spanSingleton_primeOfNotMem {v : HeightOneSpectrum R} (hv : v ∉ S) (x : Kˣ) :
    count K (primeOfNotMem K S hv) (spanSingleton (S.integer K)⁰ (x : K)) =
      count K v (spanSingleton R⁰ (x : K)) := by
  refine neg_injective (WithZero.exp_injective ?_)
  rw [← valuation_eq_exp_neg_count _ x.ne_zero, ← valuation_eq_exp_neg_count v x.ne_zero]
  exact valuation_heightOneSpectrumEquiv K S ⟨v, hv⟩ (x : K)

lemma closure_le_ker_extendedHom :
    Subgroup.closure (HeightOneSpectrum.classGroupMk '' S) ≤
      (ClassGroup.extendedHom R (S.integer K)).ker := by
  rw [Subgroup.closure_le]
  rintro _ ⟨v, hv, rfl⟩
  rw [SetLike.mem_coe, MonoidHom.mem_ker, HeightOneSpectrum.classGroupMk,
    ClassGroup.extendedHom_mk0]
  refine (ClassGroup.mk0_eq_one_iff _).mpr ?_
  show (Ideal.map (algebraMap R (S.integer K)) v.asIdeal).IsPrincipal
  rw [map_asIdeal_eq_top K S hv]
  exact ⟨1, by simp⟩

lemma ker_extendedHom_le :
    (ClassGroup.extendedHom R (S.integer K)).ker ≤
      Subgroup.closure (HeightOneSpectrum.classGroupMk '' S) := by
  intro c hc
  obtain ⟨J, rfl⟩ := ClassGroup.mk0_surjective c
  rw [MonoidHom.mem_ker, ClassGroup.extendedHom_mk0, ← ClassGroup.mk_mk0 K,
    ClassGroup.mk_eq_one_iff_exists] at hc
  obtain ⟨x, hx⟩ := hc

  have hxval : spanSingleton (S.integer K)⁰ (x : K) =
      ((Ideal.map (algebraMap R (S.integer K)) (J : Ideal R) : Ideal (S.integer K)) :
        FractionalIdeal (S.integer K)⁰ K) := by
    have h := congrArg Units.val hx
    rwa [coe_toPrincipalIdeal, FractionalIdeal.coe_mk0] at h
  refine FractionalIdeal.mk0_mem_closure_of_count_eq (x := x) fun v hv ↦ ?_
  rw [← count_map_coeIdeal K S hv (mem_nonZeroDivisors_iff_ne_zero.mp J.2), ← hxval,
    count_spanSingleton_primeOfNotMem K S hv x]

lemma ker_extendedHom :
    (ClassGroup.extendedHom R (S.integer K)).ker =
      Subgroup.closure (HeightOneSpectrum.classGroupMk '' S) :=
  le_antisymm (ker_extendedHom_le K S) (closure_le_ker_extendedHom K S)

noncomputable def classGroupEquiv :
    ClassGroup (S.integer K) ≃*
      ClassGroup R ⧸ Subgroup.closure (HeightOneSpectrum.classGroupMk '' S) :=
  (QuotientGroup.quotientKerEquivOfSurjective _ (extendedHom_surjective K S)).symm.trans
    (QuotientGroup.quotientMulEquivOfEq (ker_extendedHom K S))

end IsDedekindDomain.SInteger

end

-- GlueStollSelmerGroup

section
open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum FractionalIdeal

open scoped nonZeroDivisors

theorem Module.finite_int_additive (G : Type*) [CommGroup G] [Group.FG G] :
    Module.Finite ℤ (Additive G) :=
  Module.Finite.iff_addGroup_fg.mpr (AddGroup.fg_iff_mul_fg.mpr ‹_›)

theorem Group.fg_of_module_finite_int {G : Type*} [CommGroup G]
    (h : Module.Finite ℤ (Additive G)) : Group.FG G :=
  AddGroup.fg_iff_mul_fg.mp (Module.Finite.iff_addGroup_fg.mp h)

theorem Subgroup.fg_of_commGroup_fg {G : Type*} [CommGroup G] [Group.FG G] (H : Subgroup G) :
    Group.FG H :=
  have : Module.Finite ℤ (Additive G) := Module.finite_int_additive G
  Group.fg_of_module_finite_int <| Module.Finite.iff_fg.mpr <|
    IsNoetherian.noetherian (R := ℤ) (AddSubgroup.toIntSubmodule H.toAddSubgroup)

theorem Group.fg_of_fg_ker_of_fg_range {G H : Type*} [Group G] [Group H] (φ : G →* H)
    (hker : Group.FG φ.ker) (hrange : Group.FG φ.range) : Group.FG G := by
  obtain ⟨T, hT, hTfin⟩ := Group.fg_iff.mp hrange
  obtain ⟨S, hS, hSfin⟩ := Group.fg_iff.mp hker
  set σ : φ.range → G := Function.surjInv φ.rangeRestrict_surjective with hσ
  set U : Set G := σ '' T ∪ (φ.ker.subtype '' S) with hU
  refine Group.fg_iff.mpr ⟨U, ?_, (hTfin.image σ).union (hSfin.image _)⟩

  have hkerle : φ.ker ≤ Subgroup.closure U := by
    calc φ.ker = (⊤ : Subgroup φ.ker).map φ.ker.subtype := by
          rw [← MonoidHom.range_eq_map, Subgroup.range_subtype]
      _ = (Subgroup.closure S).map φ.ker.subtype := by rw [hS]
      _ = Subgroup.closure (φ.ker.subtype '' S) := MonoidHom.map_closure ..
      _ ≤ Subgroup.closure U := Subgroup.closure_mono Set.subset_union_right

  have hmap : (Subgroup.closure U).map φ.rangeRestrict = ⊤ := by
    rw [eq_top_iff, ← hT]
    refine (Subgroup.closure_mono ?_).trans_eq (MonoidHom.map_closure ..).symm
    intro t ht
    exact ⟨σ t, Set.mem_union_left _ ⟨t, ht, rfl⟩, Function.surjInv_eq _ t⟩

  have h := Subgroup.comap_map_eq φ.rangeRestrict (Subgroup.closure U)
  rw [hmap, Subgroup.comap_top, MonoidHom.ker_rangeRestrict,
    sup_eq_left.mpr hkerle] at h
  exact h.symm

theorem CommGroup.finite_of_fg_of_pow_eq_one {G : Type*} [CommGroup G] [Group.FG G] (n : ℕ)
    [NeZero n] (hn : ∀ x : G, x ^ n = 1) : Finite G := by
  let _ : Module (ZMod n) (Additive G) := AddCommGroup.zmodModule (n := n) hn
  have h₁ : Module.Finite ℤ (Additive G) :=
    Module.Finite.iff_addGroup_fg.mpr (by rwa [AddGroup.fg_iff_mul_fg])
  have h₂ : Module.Finite (ZMod n) (Additive G) :=
    Module.Finite.of_restrictScalars_finite ℤ (ZMod n) (Additive G)
  have := Module.finite_of_finite (ZMod n) (M := Additive G)
  exact Finite.of_equiv _ (Additive.toMul (α := G))

theorem CommGroup.finite_modPow {G : Type*} [CommGroup G] [Group.FG G] (n : ℕ) [NeZero n] :
    Finite (G ⧸ (powMonoidHom n : G →* G).range) := by
  have : Group.FG (G ⧸ (powMonoidHom n : G →* G).range) :=
    Group.fg_of_surjective (QuotientGroup.mk'_surjective _)
  refine finite_of_fg_of_pow_eq_one n fun x ↦ ?_
  induction x using QuotientGroup.induction_on with
  | H g => exact (QuotientGroup.eq_one_iff _).mpr ⟨g, rfl⟩

theorem MonoidHom.card_ker_mul_card_range {G H : Type*} [Group G] [Group H] (φ : G →* H) :
    Nat.card φ.ker * Nat.card φ.range = Nat.card G := by
  rw [Nat.card_congr (QuotientGroup.quotientKerEquivRange φ).toEquiv.symm, mul_comm]
  exact (Subgroup.card_eq_card_quotient_mul_card_subgroup φ.ker).symm

theorem MonoidHom.index_range_eq_card_ker {G : Type*} [Group G] [Finite G] (φ : G →* G) :
    φ.range.index = Nat.card φ.ker := by
  have h1 : φ.range.index * Nat.card φ.range = Nat.card G := φ.range.index_mul_card
  exact Nat.eq_of_mul_eq_mul_right Nat.card_pos (h1.trans φ.card_ker_mul_card_range.symm)

theorem AddMonoidHom.card_ker_mul_card_range {G H : Type*} [AddGroup G] [AddGroup H] (φ : G →+ H) :
    Nat.card φ.ker * Nat.card φ.range = Nat.card G := by
  rw [Nat.card_congr (QuotientAddGroup.quotientKerEquivRange φ).toEquiv.symm, mul_comm]
  exact (AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup φ.ker).symm

theorem AddMonoidHom.index_range_eq_card_ker {G : Type*} [AddGroup G] [Finite G] (φ : G →+ G) :
    φ.range.index = Nat.card φ.ker := by
  have h1 : φ.range.index * Nat.card φ.range = Nat.card G := φ.range.index_mul_card
  exact Nat.eq_of_mul_eq_mul_right Nat.card_pos (h1.trans φ.card_ker_mul_card_range.symm)

theorem Subgroup.two_mul_card_inf_ker_le {G H : Type*} [Group G] [Group H] {X : Subgroup G}
    [Finite X] (φ : G →* H) {x : G} (hx : x ∈ X) (hφx : φ x ≠ 1) :
    2 * Nat.card (X ⊓ φ.ker : Subgroup G) ≤ Nat.card X := by
  set ψ := φ.comp X.subtype with hψ
  have : Finite ψ.range := Finite.of_surjective _ ψ.rangeRestrict_surjective
  have hker : Nat.card ψ.ker = Nat.card (X ⊓ φ.ker : Subgroup G) :=
    Nat.card_congr ⟨fun a ↦ ⟨a.1, a.1.2, a.2⟩, fun a ↦ ⟨⟨a.1, a.2.1⟩, a.2.2⟩,
      fun a ↦ rfl, fun a ↦ rfl⟩
  have hrange : 2 ≤ Nat.card ψ.range := by
    have : Nontrivial ψ.range :=
      ⟨1, ⟨ψ ⟨x, hx⟩, MonoidHom.mem_range.mpr ⟨⟨x, hx⟩, rfl⟩⟩,
        fun hc ↦ hφx (Subtype.ext_iff.mp hc).symm⟩
    exact Finite.one_lt_card
  calc 2 * Nat.card (X ⊓ φ.ker : Subgroup G) = 2 * Nat.card ψ.ker := by rw [hker]
    _ ≤ Nat.card ψ.range * Nat.card ψ.ker := Nat.mul_le_mul_right _ hrange
    _ = Nat.card X := by rw [mul_comm]; exact ψ.card_ker_mul_card_range

lemma AddMonoidHom.ker_nsmulAddMonoidHom {G : Type*} [AddCommGroup G] [IsAddTorsionFree G]
    {n : ℕ} (hn : n ≠ 0) : (nsmulAddMonoidHom (α := G) n).ker = ⊥ :=
  AddMonoidHom.ker_eq_bot _ fun a b hab ↦
    nsmul_right_injective hn (by simpa only [nsmulAddMonoidHom_apply] using hab)

lemma AddMonoidHom.range_nsmulAddMonoidHom (R : Type*) [CommRing R] (n : ℕ) :
    (nsmulAddMonoidHom (α := R) n).range = (Ideal.span {(n : R)}).toAddSubgroup := by
  ext x
  simp only [AddMonoidHom.mem_range, nsmulAddMonoidHom_apply, Submodule.mem_toAddSubgroup,
    Ideal.mem_span_singleton']
  constructor <;> exact fun ⟨c, hc⟩ ↦ ⟨c, by rw [← hc, nsmul_eq_mul, mul_comm]⟩

open AddSubgroup in

private lemma relIndex_range_comp_subtype {G : Type*} [AddCommGroup G]
    (U : AddSubgroup G) (n : ℕ) :
    (((nsmulAddMonoidHom (α := G) n).comp U.subtype).range).relIndex
        (nsmulAddMonoidHom (α := G) n).range =
      ((nsmulAddMonoidHom (α := G) n).ker ⊔ U).index := by
  set φG := nsmulAddMonoidHom (α := G) n
  set B : AddSubgroup G := (φG.comp U.subtype).range
  set C : AddSubgroup G := φG.ker ⊔ U
  set ρ := (QuotientAddGroup.mk' (B.addSubgroupOf φG.range)).comp φG.rangeRestrict with hρdef
  have hρ : Function.Surjective ρ :=
    (QuotientAddGroup.mk'_surjective _).comp φG.rangeRestrict_surjective
  have hker : ρ.ker = C := by
    ext g
    rw [AddMonoidHom.mem_ker, hρdef, AddMonoidHom.comp_apply, QuotientAddGroup.mk'_apply,
      QuotientAddGroup.eq_zero_iff]
    constructor
    · intro ⟨u, hu⟩
      refine AddSubgroup.mem_sup.mpr ⟨g - u, ?_, u, u.2, by abel⟩
      rw [AddMonoidHom.mem_ker, map_sub]
      have : φG (u : G) = φG g := hu
      rw [this, sub_self]
    · intro hg
      obtain ⟨k, hk, u, hu, rfl⟩ := AddSubgroup.mem_sup.mp hg
      refine ⟨⟨u, hu⟩, ?_⟩
      have hk0 : φG k = 0 := hk
      show φG (u : G) = φG (k + u)
      rw [map_add, hk0, zero_add]
  calc B.relIndex φG.range
      = Nat.card (φG.range ⧸ B.addSubgroupOf φG.range) := rfl
    _ = Nat.card (G ⧸ C) := Nat.card_congr <| ((QuotientAddGroup.quotientKerEquivOfSurjective
          ρ hρ).symm.trans (QuotientAddGroup.quotientAddEquivOfEq hker)).toEquiv
    _ = C.index := rfl

open AddSubgroup in

private lemma relIndex_sup_ker_mul_card_ker {G : Type*} [AddCommGroup G]
    (U : AddSubgroup G) (n : ℕ) :
    U.relIndex ((nsmulAddMonoidHom (α := G) n).ker ⊔ U) *
        Nat.card (nsmulAddMonoidHom (α := U) n).ker =
      Nat.card (nsmulAddMonoidHom (α := G) n).ker := by
  set φG := nsmulAddMonoidHom (α := G) n
  set φU := nsmulAddMonoidHom (α := U) n
  have h2 : Nat.card (φG.ker ⧸ U.addSubgroupOf φG.ker) = U.relIndex (φG.ker ⊔ U) :=
    Nat.card_congr (QuotientAddGroup.quotientInfEquivSumNormalQuotient φG.ker U).toEquiv
  have h3 : Nat.card (U.addSubgroupOf φG.ker) = Nat.card φU.ker :=
    Nat.card_congr
      ⟨fun x ↦ ⟨⟨(x : G), x.2⟩, Subtype.ext (x : φG.ker).2⟩,
        fun y ↦ ⟨⟨(y : U), congrArg Subtype.val y.2⟩, (y : U).2⟩,
        fun x ↦ rfl, fun y ↦ rfl⟩
  rw [← h2, ← h3]
  exact (AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup _).symm

open AddSubgroup in

theorem AddSubgroup.index_range_nsmul_mul_card_ker {G : Type*} [AddCommGroup G]
    (U : AddSubgroup G) [U.FiniteIndex] (n : ℕ) :
    (nsmulAddMonoidHom (α := G) n).range.index *
        Nat.card ((nsmulAddMonoidHom (α := U) n)).ker =
      Nat.card ((nsmulAddMonoidHom (α := G) n)).ker *
        (nsmulAddMonoidHom (α := U) n).range.index := by
  set φG := nsmulAddMonoidHom (α := G) n
  set φU := nsmulAddMonoidHom (α := U) n
  set B : AddSubgroup G := (φG.comp U.subtype).range
  set C : AddSubgroup G := φG.ker ⊔ U

  have hBA : B ≤ φG.range := by
    rintro _ ⟨u, rfl⟩
    exact ⟨u, rfl⟩
  have hBU : B ≤ U := by
    rintro _ ⟨u, rfl⟩
    exact U.nsmul_mem u.2 n
  have hUC : U ≤ C := le_sup_right

  have hrBU : B.relIndex U = φU.range.index := by
    have h : B.addSubgroupOf U = φU.range := by
      ext u
      exact ⟨fun ⟨w, hw⟩ ↦ ⟨w, Subtype.ext hw⟩, fun ⟨w, hw⟩ ↦ ⟨w, congrArg Subtype.val hw⟩⟩
    rw [relIndex, h]
  have hrBA : B.relIndex φG.range = C.index := relIndex_range_comp_subtype U n
  have hUK : U.relIndex C * Nat.card φU.ker = Nat.card φG.ker :=
    relIndex_sup_ker_mul_card_ker U n

  have h24 : C.index * φG.range.index = φU.range.index * U.index := by
    rw [← hrBA, ← hrBU, relIndex_mul_index hBA, relIndex_mul_index hBU]
  have hCne : C.index ≠ 0 := by
    intro h
    exact FiniteIndex.index_ne_zero (H := U)
      (Nat.eq_zero_of_zero_dvd (h ▸ AddSubgroup.index_dvd_of_le hUC))
  have hA : φG.range.index = φU.range.index * U.relIndex C := by
    refine Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hCne) ?_
    rw [h24, ← relIndex_mul_index hUC]
    ring
  calc φG.range.index * Nat.card φU.ker
      = φU.range.index * (U.relIndex C * Nat.card φU.ker) := by rw [hA]; ring
    _ = φU.range.index * Nat.card φG.ker := by rw [hUK]
    _ = Nat.card φG.ker * φU.range.index := mul_comm _ _

lemma AddEquiv.map_ker_nsmulAddMonoidHom {M N : Type*} [AddCommGroup M] [AddCommGroup N]
    (e : M ≃+ N) (n : ℕ) :
    ((nsmulAddMonoidHom (α := M) n).ker).map e.toAddMonoidHom =
      (nsmulAddMonoidHom (α := N) n).ker := by
  ext x
  rw [AddSubgroup.mem_map_equiv]
  simp only [AddMonoidHom.mem_ker, nsmulAddMonoidHom_apply]
  rw [← map_nsmul, EmbeddingLike.map_eq_zero_iff]

lemma AddEquiv.index_range_nsmulAddMonoidHom {M N : Type*} [AddCommGroup M] [AddCommGroup N]
    (e : M ≃+ N) (n : ℕ) :
    (nsmulAddMonoidHom (α := M) n).range.index = (nsmulAddMonoidHom (α := N) n).range.index := by
  simpa [AddEquiv.map_range_nsmulAddMonoidHom]
    using (AddSubgroup.index_map_equiv (nsmulAddMonoidHom (α := M) n).range e).symm

lemma nsmulAddMonoidHom_range_prod (A B : Type*) [AddCommGroup A] [AddCommGroup B] (n : ℕ) :
    (nsmulAddMonoidHom (α := A × B) n).range =
      ((nsmulAddMonoidHom (α := A) n).range).prod (nsmulAddMonoidHom (α := B) n).range := by
  ext x
  simp only [AddMonoidHom.mem_range, nsmulAddMonoidHom_apply, AddSubgroup.mem_prod]
  exact ⟨fun ⟨y, hy⟩ ↦ ⟨⟨y.1, congrArg Prod.fst hy⟩, ⟨y.2, congrArg Prod.snd hy⟩⟩,
    fun ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ ↦ ⟨(a, b), Prod.ext ha hb⟩⟩

lemma nsmulAddMonoidHom_ker_prod (A B : Type*) [AddCommGroup A] [AddCommGroup B] (n : ℕ) :
    (nsmulAddMonoidHom (α := A × B) n).ker =
      ((nsmulAddMonoidHom (α := A) n).ker).prod (nsmulAddMonoidHom (α := B) n).ker := by
  ext x
  simp [AddMonoidHom.mem_ker, AddSubgroup.mem_prod, Prod.ext_iff]

lemma Module.rank_eq_zero_of_finite (R M : Type*) [Ring R] [CharZero R] [AddCommGroup M]
    [Module R M] [Finite M] :
    Module.rank R M = 0 :=
  rank_eq_zero_iff.mpr fun x ↦ ⟨addOrderOf x, Nat.cast_ne_zero.mpr (addOrderOf_pos x).ne',
    by rw [Nat.cast_smul_eq_nsmul]; exact addOrderOf_nsmul_eq_zero x⟩

open scoped DirectSum in
open Module in

theorem AddSubgroup.index_range_nsmul_of_fg (G : Type*) [AddCommGroup G] [AddGroup.FG G]
    {n : ℕ} (hn : n ≠ 0) :
    (nsmulAddMonoidHom (α := G) n).range.index =
      n ^ finrank ℤ G * Nat.card (nsmulAddMonoidHom (α := G) n).ker := by
  obtain ⟨r, ι, fι, p, hp, e, ⟨eqv⟩⟩ := AddCommGroup.equiv_free_prod_directSum_zmod G
  have hne (i : ι) : NeZero (p i ^ e i) := ⟨pow_ne_zero _ (hp i).pos.ne'⟩
  have hTfin : Finite (⨁ i, ZMod (p i ^ e i)) := Finite.of_equiv _ DFinsupp.equivFunOnFintype.symm
  have hidx : (nsmulAddMonoidHom (α := G) n).range.index
      = (nsmulAddMonoidHom (α := (Fin r →₀ ℤ) × ⨁ i, ZMod (p i ^ e i)) n).range.index := by
    simpa [AddEquiv.map_range_nsmulAddMonoidHom]
      using (AddSubgroup.index_map_equiv (nsmulAddMonoidHom (α := G) n).range eqv).symm
  have hker : Nat.card (nsmulAddMonoidHom (α := G) n).ker
      = Nat.card (nsmulAddMonoidHom (α := (Fin r →₀ ℤ) × ⨁ i, ZMod (p i ^ e i)) n).ker := by
    rw [← eqv.map_ker_nsmulAddMonoidHom n]
    exact Nat.card_congr
      (AddSubgroup.equivMapOfInjective _ eqv.toAddMonoidHom eqv.injective).toEquiv
  have hrk : finrank ℤ G = r := by
    have h1 : Module.rank ℤ ((Fin r →₀ ℤ) × ⨁ i, ZMod (p i ^ e i)) = r := by
      set π := LinearMap.fst ℤ (Fin r →₀ ℤ) (⨁ i, ZMod (p i ^ e i)) with hπ
      have h0 : Module.rank ℤ (LinearMap.ker π) = 0 := by
        have e2 : LinearMap.ker π ≃ₗ[ℤ] ⨁ i, ZMod (p i ^ e i) :=
          { toFun x := x.1.2
            map_add' _ _ := rfl
            map_smul' _ _ := rfl
            invFun t := ⟨(0, t), rfl⟩
            left_inv x := Subtype.ext (Prod.ext (x.2 : x.1.1 = 0).symm rfl)
            right_inv t := rfl }
        rw [e2.rank_eq]
        exact Module.rank_eq_zero_of_finite ℤ _
      rw [← π.rank_range_add_rank_ker, LinearMap.range_eq_top.mpr Prod.fst_surjective, rank_top,
        rank_finsupp_self', Cardinal.mk_fin, h0, add_zero]
    have h2 : finrank ℤ ((Fin r →₀ ℤ) × ⨁ i, ZMod (p i ^ e i)) = r := by
      simp [Module.finrank, h1]
    rw [eqv.toIntLinearEquiv.finrank_eq]
    convert h2 using 2
  have hkerF : (nsmulAddMonoidHom (α := Fin r →₀ ℤ) n).ker = ⊥ :=
    (AddMonoidHom.ker_eq_bot_iff _).mpr
      (AddSubgroup.nsmulAddMonoidHom_injective_of_isTorsionFree hn)
  rw [hidx, hker, hrk, nsmulAddMonoidHom_range_prod, AddSubgroup.index_prod,
    AddSubgroup.index_range_nsmul, AddMonoidHom.index_range_eq_card_ker,
    nsmulAddMonoidHom_ker_prod, Nat.card_congr (AddSubgroup.prodEquiv _ _).toEquiv,
    Nat.card_prod, hkerF]
  simp

open Module in

theorem CommGroup.card_modPow (G : Type*) [CommGroup G] [Group.FG G] {n : ℕ} (hn : n ≠ 0) :
    Nat.card (G ⧸ (powMonoidHom n : G →* G).range) =
      n ^ finrank ℤ (Additive G) * Nat.card (powMonoidHom n : G →* G).ker := by
  have : AddGroup.FG (Additive G) := AddGroup.fg_iff_mul_fg.mpr ‹_›
  have hrange : (powMonoidHom n : G →* G).range =
      AddSubgroup.toSubgroup' (nsmulAddMonoidHom (α := Additive G) n).range := by
    ext x
    exact ⟨fun ⟨y, hy⟩ ↦ ⟨Additive.ofMul y, hy⟩, fun ⟨y, hy⟩ ↦ ⟨y.toMul, hy⟩⟩
  have hker : (powMonoidHom n : G →* G).ker =
      AddSubgroup.toSubgroup' (nsmulAddMonoidHom (α := Additive G) n).ker := by
    ext x
    exact Iff.rfl
  rw [hrange, hker, ← Subgroup.index_eq_card]
  exact AddSubgroup.index_range_nsmul_of_fg (Additive G) hn

theorem Units.card_ker_powMonoidHom_two (R : Type*) [CommRing R] [IsDomain R]
    (h2 : ringChar R ≠ 2) :
    Nat.card ((powMonoidHom 2 : Rˣ →* Rˣ).ker) = 2 := by
  have hker : (powMonoidHom 2 : Rˣ →* Rˣ).ker = Subgroup.zpowers (-1 : Rˣ) := by
    ext x
    rw [MonoidHom.mem_ker, powMonoidHom_apply]
    constructor
    · intro hx
      have : (x : R) * x = 1 := by
        rw [← Units.val_mul, ← sq, hx, Units.val_one]
      rcases mul_self_eq_one_iff.mp this with h | h
      · exact ⟨0, by ext; simp [h]⟩
      · exact ⟨1, by ext; simp [h]⟩
    · rintro ⟨k, rfl⟩
      calc ((-1 : Rˣ) ^ k) ^ 2 = ((-1 : Rˣ) ^ 2) ^ k := by group
        _ = 1 := by simp
  have h1 : orderOf (-1 : Rˣ) = 2 := by
    rw [← orderOf_units, Units.val_neg, Units.val_one, orderOf_neg_one, if_neg h2]
  rw [hker, Nat.card_zpowers, h1]

open Module in

theorem Units.card_modPow_two (R : Type*) [CommRing R] [IsDomain R] [Group.FG Rˣ]
    (h2 : ringChar R ≠ 2) :
    Nat.card (Units.modPow R 2) = 2 ^ (finrank ℤ (Additive Rˣ) + 1) := by
  rw [Units.modPow, CommGroup.card_modPow Rˣ two_ne_zero, Units.card_ker_powMonoidHom_two R h2,
    pow_succ]

open Module in

theorem AddCommGroup.nonempty_addEquiv_int_of_finrank_le_one {G : Type*} [AddCommGroup G]
    [AddGroup.FG G] [IsAddTorsionFree G] [Nontrivial G] (h : Module.finrank ℤ G ≤ 1) :
    Nonempty (G ≃+ ℤ) := by
  have hfin : Module.Finite ℤ G := Module.Finite.iff_addGroup_fg.mpr ‹_›
  have h1 : Module.finrank ℤ G = 1 := le_antisymm h Module.finrank_pos
  have hcard : Fintype.card (Module.Free.ChooseBasisIndex ℤ G) = 1 := by
    rw [← Module.finrank_eq_card_chooseBasisIndex, h1]
  obtain ⟨u⟩ := Fintype.card_eq_one_iff_nonempty_unique.mp hcard
  exact ⟨((Module.Free.chooseBasis ℤ G).equiv (Basis.singleton Unit ℤ)
    (Equiv.equivPUnit _)).toAddEquiv⟩

namespace IsDedekindDomain

variable {R : Type*} [CommRing R] [IsDedekindDomain R] (K : Type*) [Field K] [Algebra R K]
  [IsFractionRing R K]

variable (S : Set (HeightOneSpectrum R))

noncomputable def sUnitValuation : S.unit K →* (S → Multiplicative ℤ) where
  toFun x v := (v : HeightOneSpectrum R).valuationOfNeZero (x : Kˣ)
  map_one' := funext fun _ ↦ map_one _
  map_mul' x y := by simp only [Subgroup.coe_mul, map_mul]; rfl

@[simp]
lemma sUnitValuation_apply (x : S.unit K) (v : S) :
    sUnitValuation K S x v = (v : HeightOneSpectrum R).valuationOfNeZero (x : Kˣ) :=
  rfl

theorem ker_sUnitValuation :
    (sUnitValuation K S).ker =
      ((∅ : Set (HeightOneSpectrum R)).unit K).subgroupOf (S.unit K) := by
  ext x
  simp only [MonoidHom.mem_ker, funext_iff, Pi.one_apply, sUnitValuation_apply,
    Subgroup.mem_subgroupOf]
  refine ⟨fun hx v _ ↦ ?_, fun hx v ↦ ?_⟩
  · by_cases hv : v ∈ S
    · simpa using (v.valuationOfNeZero_eq_iff (x : Kˣ) 1).mp (hx ⟨v, hv⟩)
    · exact x.property v hv
  · exact (v.1.valuationOfNeZero_eq_iff (x : Kˣ) 1).mpr (by
      simpa using hx v.1 (Set.notMem_empty _))

variable (R) in

noncomputable def unitsEquivEmptyUnit : Rˣ ≃* (∅ : Set (HeightOneSpectrum R)).unit K :=
  let e₁ : R ≃ₐ[R] (⊥ : Subalgebra R K) :=
    (Algebra.botEquivOfInjective (IsFractionRing.injective R K)).symm
  let e₂ : (⊥ : Subalgebra R K) ≃ₐ[R] (∅ : Set (HeightOneSpectrum R)).integer K :=
    Subalgebra.equivOfEq _ _ (IsDedekindDomain.integer_empty R K).symm
  (Units.mapEquiv (e₁.trans e₂).toRingEquiv.toMulEquiv).trans (Set.unitEquivUnitsInteger _ K).symm

@[simp]
lemma coe_unitsEquivEmptyUnit (a : Rˣ) :
    ((unitsEquivEmptyUnit R K a : ↥((∅ : Set (HeightOneSpectrum R)).unit K)) : Kˣ) =
      Units.map (algebraMap R K : R →* K) a :=
  Units.ext rfl

theorem fg_sUnit [Group.FG Rˣ] (hS : S.Finite) : Group.FG (S.unit K) := by
  have : Finite S := hS.to_subtype
  refine Group.fg_of_fg_ker_of_fg_range (sUnitValuation K S) ?_ (Subgroup.fg_of_commGroup_fg _)
  rw [ker_sUnitValuation]
  have : Group.FG ((∅ : Set (HeightOneSpectrum R)).unit K) :=
    Group.fg_of_surjective (f := (unitsEquivEmptyUnit R K).toMonoidHom)
      (unitsEquivEmptyUnit R K).surjective
  have hle : (∅ : Set (HeightOneSpectrum R)).unit K ≤ S.unit K := Set.unit_mono S.empty_subset
  exact Group.fg_of_surjective
    (f := (Subgroup.subgroupOfEquivOfLe hle).symm.toMonoidHom)
    (Subgroup.subgroupOfEquivOfLe hle).symm.surjective

section Rank

open Module

noncomputable def sUnitLog : Additive (S.unit K) →ₗ[ℤ] (S → ℤ) :=
  AddMonoidHom.toIntLinearMap
    { toFun := fun x w ↦ Multiplicative.toAdd (sUnitValuation K S (Additive.toMul x) w)
      map_zero' := by ext w; simp
      map_add' := fun x y ↦ by ext w; simp }

@[simp]
lemma sUnitLog_apply (x : Additive (S.unit K)) (w : S) :
    sUnitLog K S x w = Multiplicative.toAdd (sUnitValuation K S (Additive.toMul x) w) :=
  rfl

lemma mem_ker_sUnitLog_iff (x : Additive (S.unit K)) :
    x ∈ LinearMap.ker (sUnitLog K S) ↔
      Additive.toMul x ∈ MonoidHom.ker (sUnitValuation K S) := by
  simp only [LinearMap.mem_ker, MonoidHom.mem_ker]
  refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
  · ext w
    have h2 : Multiplicative.toAdd (sUnitValuation K S (Additive.toMul x) w) = 0 :=
      congrFun hx w
    simpa using toAdd_eq_zero.mp h2
  · ext w
    show Multiplicative.toAdd (sUnitValuation K S (Additive.toMul x) w) = 0
    rw [hx]
    rfl

noncomputable def sUnitLogKerEquiv : ↥(LinearMap.ker (sUnitLog K S)) ≃ₗ[ℤ] Additive Rˣ :=
  have ekermul : ↥(MonoidHom.ker (sUnitValuation K S)) ≃* Rˣ :=
    ((unitsEquivEmptyUnit R K).trans <|
      ((Subgroup.subgroupOfEquivOfLe (Set.unit_mono S.empty_subset)).symm.trans
        (MulEquiv.subgroupCongr (ker_sUnitValuation K S)).symm)).symm
  AddEquiv.toIntLinearEquiv <|
    AddEquiv.trans
      { toFun := fun x ↦ Additive.ofMul (⟨Additive.toMul x.1, (mem_ker_sUnitLog_iff K S _).mp x.2⟩ :
          ↥(MonoidHom.ker (sUnitValuation K S)))
        invFun := fun y ↦ ⟨Additive.ofMul ((Additive.toMul y : _) : S.unit K),
          (mem_ker_sUnitLog_iff K S _).mpr (Additive.toMul y).2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        map_add' := fun _ _ ↦ rfl }
      (MulEquiv.toAdditive ekermul)

variable [Finite (ClassGroup R)]

lemma exists_sUnit_valuation_single (v : S) :
    ∃ (x : S.unit K) (n : ℤ), n ≠ 0 ∧ sUnitValuation K S x v = Multiplicative.ofAdd n ∧
      ∀ w : S, w ≠ v → sUnitValuation K S x w = 1 := by
  classical
  obtain ⟨h, π, hpos, hπ0, hπ⟩ := (v : HeightOneSpectrum R).exists_pow_eq_span
  have hπK : algebraMap R K π ≠ 0 :=
    fun h0 ↦ hπ0 (IsFractionRing.injective R K (h0.trans (map_zero _).symm))

  have hmem : Units.mk0 (algebraMap R K π) hπK ∈ S.unit K := fun w hw ↦
    HeightOneSpectrum.valuation_algebraMap_eq_one_of_pow_eq_span
      (fun hc ↦ hw (by rw [hc]; exact v.2)) hπ

  have hval (w : S) : Multiplicative.toAdd
      (sUnitValuation K S ⟨Units.mk0 (algebraMap R K π) hπK, hmem⟩ w) =
        -(if (w : HeightOneSpectrum R) = v then (h : ℤ) else 0) := by
    show Multiplicative.toAdd
      ((w : HeightOneSpectrum R).valuationOfNeZero (Units.mk0 (algebraMap R K π) hπK)) = _
    rw [toAdd_valuationOfNeZero, Units.val_mk0, ← coeIdeal_span_singleton, ← hπ, coeIdeal_pow,
      count_pow, count_maximal]
    simp only [mul_ite, mul_one, mul_zero]
    exact congrArg Neg.neg (if_congr eq_comm rfl rfl)
  refine ⟨⟨Units.mk0 (algebraMap R K π) hπK, hmem⟩, -(h : ℤ),
    neg_ne_zero.mpr (Int.natCast_ne_zero.mpr hpos.ne'), ?_, fun w hne ↦ ?_⟩
  · exact Multiplicative.toAdd.injective (by rw [toAdd_ofAdd, hval v, if_pos rfl])
  · exact Multiplicative.toAdd.injective (by
      rw [toAdd_one, hval w, if_neg (fun hc ↦ hne (Subtype.ext hc)), neg_zero])

open Module in

lemma finrank_range_sUnitLog (hS : S.Finite) :
    finrank ℤ ↥(LinearMap.range (sUnitLog K S)) = S.ncard := by
  classical
  have hSfin : Finite S := hS.to_subtype
  have hSfin' : Fintype S := Fintype.ofFinite S
  choose x n hn hxv hxw using fun v : S ↦ exists_sUnit_valuation_single K S v
  have hψx (v w : S) : sUnitLog K S (Additive.ofMul (x v)) w = if w = v then n v else 0 := by
    rw [sUnitLog_apply]
    rcases eq_or_ne w v with rfl | hne
    · rw [if_pos rfl, toMul_ofMul, hxv w, toAdd_ofAdd]
    · rw [if_neg hne, toMul_ofMul, hxw v w hne, toAdd_one]
  have hfam : LinearIndependent ℤ fun v : S ↦ sUnitLog K S (Additive.ofMul (x v)) := by
    refine linearIndependent_of_diagonal (fun v ↦ ?_) (fun v w hne ↦ ?_)
    · rw [hψx v v, if_pos rfl]
      exact hn v
    · rw [hψx v w, if_neg hne]
  rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
  refine le_antisymm ?_ ?_
  · have h := Submodule.finrank_le (LinearMap.range (sUnitLog K S))
    rwa [finrank_fintype_fun_eq_card] at h
  · have hfam' : LinearIndependent ℤ fun v : S ↦
        (⟨sUnitLog K S (Additive.ofMul (x v)), LinearMap.mem_range_self _ _⟩ :
          ↥(LinearMap.range (sUnitLog K S))) :=
      hfam.of_comp (LinearMap.range (sUnitLog K S)).subtype
    exact hfam'.fintype_card_le_finrank

open Module in

theorem finrank_sUnit [Group.FG Rˣ] (hS : S.Finite) :
    finrank ℤ (Additive (S.unit K)) = finrank ℤ (Additive Rˣ) + S.ncard := by
  have hFG : Group.FG (S.unit K) := fg_sUnit K S hS
  have hMfin : Module.Finite ℤ (Additive (S.unit K)) := Module.finite_int_additive _

  have hadd := Submodule.rank_quotient_add_rank (LinearMap.ker (sUnitLog K S))
  have hM := rank_lt_aleph0 ℤ (Additive (S.unit K))
  rw [← hadd] at hM
  have htn := congrArg Cardinal.toNat hadd
  rw [Cardinal.toNat_add (le_self_add.trans_lt hM) (le_add_self.trans_lt hM)] at htn

  have h₁ := congrArg Cardinal.toNat (LinearMap.quotKerEquivRange (sUnitLog K S)).lift_rank_eq
  have h₂ := congrArg Cardinal.toNat (sUnitLogKerEquiv K S).lift_rank_eq
  simp only [Cardinal.toNat_lift] at h₁ h₂
  rw [h₁, h₂] at htn
  rw [show Cardinal.toNat (Module.rank ℤ ↥(LinearMap.range (sUnitLog K S))) =
      finrank ℤ ↥(LinearMap.range (sUnitLog K S)) from rfl, finrank_range_sUnitLog K S hS] at htn
  have htn' : S.ncard + finrank ℤ (Additive Rˣ) = finrank ℤ (Additive (S.unit K)) := htn
  rw [← htn', Nat.add_comm]

end Rank

variable (S : Set (HeightOneSpectrum R)) (n : ℕ)

noncomputable def sUnitToSelmer : S.unit K →* selmerGroup (K := K) (S := S) (n := n) where
  toFun x := ⟨QuotientGroup.mk (x : Kˣ), fun v hv ↦ by
    rw [HeightOneSpectrum.valuationOfNeZeroMod_mk_eq_one_iff]
    have : v.valuationOfNeZero (x : Kˣ) = 1 :=
      (v.valuationOfNeZero_eq_iff (x : Kˣ) 1).mpr (by rw [x.property v hv, WithZero.coe_one])
    simp [this]⟩
  map_one' := rfl
  map_mul' _ _ := rfl

@[simp]
lemma coe_sUnitToSelmer (x : S.unit K) :
    (sUnitToSelmer K S n x : Units.modPow K n) = QuotientGroup.mk (x : Kˣ) :=
  rfl

noncomputable def sUnitModPowToSelmer :
    (S.unit K ⧸ (powMonoidHom n : S.unit K →* S.unit K).range) →*
      selmerGroup (K := K) (S := S) (n := n) :=
  QuotientGroup.lift _ (sUnitToSelmer K S n) <| by
    rintro _ ⟨x, rfl⟩
    refine Subtype.ext ?_
    exact (QuotientGroup.eq_one_iff _).mpr ⟨(x : Kˣ), rfl⟩

@[simp]
lemma range_sUnitModPowToSelmer :
    (sUnitModPowToSelmer K S n).range = (sUnitToSelmer K S n).range := by
  ext
  exact ⟨by rintro ⟨y, rfl⟩; induction y using QuotientGroup.induction_on with
    | H y => exact ⟨y, rfl⟩, fun ⟨y, hy⟩ ↦ ⟨QuotientGroup.mk y, hy⟩⟩

lemma SInteger.valuationOfNeZero_heightOneSpectrumEquiv (v : {v : HeightOneSpectrum R // v ∉ S})
    (u : Kˣ) : (SInteger.heightOneSpectrumEquiv K S v).valuationOfNeZero u
      = (v : HeightOneSpectrum R).valuationOfNeZero u := by
  rw [← WithZero.coe_inj,
    show ((_ : Multiplicative ℤ) : WithZero (Multiplicative ℤ)) = _ from
      HeightOneSpectrum.valuationOfNeZero_eq _ u, HeightOneSpectrum.valuationOfNeZero_eq,
    SInteger.valuation_heightOneSpectrumEquiv K S v (u : K)]

lemma mem_selmerGroup_iff_unitsNDivisible (u : Kˣ) :
    (QuotientGroup.mk u : Units.modPow K n) ∈ selmerGroup (R := R) (K := K) (S := S) (n := n) ↔
      u ∈ unitsNDivisible (S.integer K) K n := by
  have lhs : (QuotientGroup.mk u : Units.modPow K n) ∈
        selmerGroup (R := R) (K := K) (S := S) (n := n) ↔
      ∀ v ∉ S, (n : ℤ) ∣ Multiplicative.toAdd
        ((v : HeightOneSpectrum R).valuationOfNeZero u) :=
    forall₂_congr fun v _ ↦ HeightOneSpectrum.valuationOfNeZeroMod_mk_eq_one_iff v n u
  have rhs : u ∈ unitsNDivisible (S.integer K) K n ↔
      ∀ w : HeightOneSpectrum (S.integer K),
        (n : ℤ) ∣ Multiplicative.toAdd (w.valuationOfNeZero u) := by
    refine forall_congr' fun w ↦ ?_
    rw [toAdd_valuationOfNeZero, Int.dvd_neg]
    show (n : ℤ) ∣ count K w ((toPrincipalIdeal (S.integer K) K u :
      (FractionalIdeal (S.integer K)⁰ K)ˣ) : FractionalIdeal (S.integer K)⁰ K) ↔ _
    rw [coe_toPrincipalIdeal]
  rw [lhs, rhs]
  constructor
  · intro h w
    rw [show w = SInteger.heightOneSpectrumEquiv K S
        ((SInteger.heightOneSpectrumEquiv K S).symm w) from
        ((SInteger.heightOneSpectrumEquiv K S).apply_symm_apply w).symm,
      SInteger.valuationOfNeZero_heightOneSpectrumEquiv]
    exact h _ ((SInteger.heightOneSpectrumEquiv K S).symm w).property
  · intro h v hv
    have := h (SInteger.heightOneSpectrumEquiv K S ⟨v, hv⟩)
    rwa [SInteger.valuationOfNeZero_heightOneSpectrumEquiv] at this

noncomputable def selmerGroupFromUnits :
    unitsNDivisible (S.integer K) K n →* selmerGroup (R := R) (K := K) (S := S) (n := n) :=
  (QuotientGroup.mk' (powMonoidHom n : Kˣ →* Kˣ).range).restrict
    fun u hu ↦ (mem_selmerGroup_iff_unitsNDivisible K S n u).mpr hu

@[simp] lemma coe_selmerGroupFromUnits (u : unitsNDivisible (S.integer K) K n) :
    (selmerGroupFromUnits K S n u : Units.modPow K n) = QuotientGroup.mk (u : Kˣ) := rfl

lemma selmerGroupFromUnits_surjective :
    Function.Surjective (selmerGroupFromUnits K S n) := by
  intro ⟨c, hc⟩
  induction c using QuotientGroup.induction_on with
  | H u =>
    exact ⟨⟨u, (mem_selmerGroup_iff_unitsNDivisible K S n u).mp hc⟩, rfl⟩

lemma ker_selmerGroupFromUnits_le [NeZero n] :
    (selmerGroupFromUnits K S n).ker ≤ (nthRootClass (S.integer K) K n).ker := by
  intro u hu
  rw [MonoidHom.mem_ker] at hu ⊢
  have : (QuotientGroup.mk (u : Kˣ) : Units.modPow K n) = 1 := congrArg Subtype.val hu
  obtain ⟨w, hw⟩ := (QuotientGroup.eq_one_iff _).mp this
  exact (nthRootClass_eq_one_iff _ _ (NeZero.ne n) u).mpr ⟨1, w, by
    rw [map_one, one_mul]; exact hw⟩

noncomputable def toSClassGroup [NeZero n] :
    selmerGroup (R := R) (K := K) (S := S) (n := n) →* ClassGroup (S.integer K) :=
  (QuotientGroup.lift _ (nthRootClass (S.integer K) K n)
      (ker_selmerGroupFromUnits_le K S n)).comp
    (QuotientGroup.quotientKerEquivOfSurjective _
      (selmerGroupFromUnits_surjective K S n)).symm.toMonoidHom

lemma toSClassGroup_selmerGroupFromUnits [NeZero n] (u : unitsNDivisible (S.integer K) K n) :
    toSClassGroup K S n (selmerGroupFromUnits K S n u) =
      nthRootClass (S.integer K) K n u := by
  have h : (QuotientGroup.quotientKerEquivOfSurjective _
      (selmerGroupFromUnits_surjective K S n)).symm (selmerGroupFromUnits K S n u) =
        QuotientGroup.mk u := by
    rw [MulEquiv.symm_apply_eq]
    rfl
  rw [toSClassGroup, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, h, QuotientGroup.lift_mk']

lemma coe_unitEquivUnitsInteger_symm (a : (S.integer K)ˣ) :
    ((S.unitEquivUnitsInteger K).symm a : Kˣ) =
      Units.map (algebraMap (S.integer K) K : S.integer K →* K) a := by
  apply Units.ext
  rw [Set.unitEquivUnitsInteger_symm_apply_coe]
  rfl

theorem ker_toSClassGroup [NeZero n] :
    (toSClassGroup K S n).ker = (sUnitToSelmer K S n).range := by
  ext x
  obtain ⟨u, rfl⟩ := selmerGroupFromUnits_surjective K S n x
  rw [MonoidHom.mem_ker, toSClassGroup_selmerGroupFromUnits,
    nthRootClass_eq_one_iff _ _ (NeZero.ne n)]
  constructor
  · intro ⟨a, w, hw⟩
    refine ⟨(S.unitEquivUnitsInteger K).symm a, Subtype.ext ?_⟩
    show (QuotientGroup.mk _ : Units.modPow K n) = QuotientGroup.mk (u : Kˣ)
    have hwn : (QuotientGroup.mk (w ^ n) : Units.modPow K n) = 1 :=
      (QuotientGroup.eq_one_iff _).mpr ⟨w, rfl⟩
    rw [coe_unitEquivUnitsInteger_symm, ← hw, QuotientGroup.mk_mul, hwn]
    exact (mul_one _).symm
  · intro ⟨s, hs⟩
    have hcoe : (QuotientGroup.mk (s : Kˣ) : Units.modPow K n) = QuotientGroup.mk (u : Kˣ) :=
      congrArg Subtype.val hs
    obtain ⟨w, hw⟩ := QuotientGroup.eq.mp hcoe
    refine ⟨S.unitEquivUnitsInteger K s, w, ?_⟩
    have hmap : Units.map (algebraMap (S.integer K) K : S.integer K →* K)
        (S.unitEquivUnitsInteger K s) = (s : Kˣ) := by
      rw [← coe_unitEquivUnitsInteger_symm, MulEquiv.symm_apply_apply]
    rw [powMonoidHom_apply] at hw
    rw [hmap, hw]
    group

theorem range_toSClassGroup [NeZero n] :
    (toSClassGroup K S n).range =
      (powMonoidHom n : ClassGroup (S.integer K) →* ClassGroup (S.integer K)).ker := by
  ext c
  rw [MonoidHom.mem_ker, powMonoidHom_apply]
  constructor
  · rintro ⟨x, rfl⟩
    obtain ⟨u, rfl⟩ := selmerGroupFromUnits_surjective K S n x
    rw [toSClassGroup_selmerGroupFromUnits, nthRootClass_apply, ← map_pow, nthRootHom_pow]
    exact ClassGroup.mk_eq_one_iff_exists.mpr ⟨(u : Kˣ), rfl⟩
  · intro hc
    obtain ⟨I, rfl⟩ : ∃ I, ClassGroup.mk K I = c :=
      ClassGroup.induction (K := K) (fun I ↦ ⟨I, rfl⟩) c
    rw [← map_pow, ClassGroup.mk_eq_one_iff_exists] at hc
    obtain ⟨x, hx⟩ := hc
    have hcount (v : HeightOneSpectrum (S.integer K)) :
        count K v ((toPrincipalIdeal (S.integer K) K x : (FractionalIdeal (S.integer K)⁰ K)ˣ) :
            FractionalIdeal (S.integer K)⁰ K) =
          n * count K v ((I : (FractionalIdeal (S.integer K)⁰ K)ˣ) :
            FractionalIdeal (S.integer K)⁰ K) := by
      rw [hx, Units.val_pow_eq_pow_val, count_pow]
    have hmem : x ∈ unitsNDivisible (S.integer K) K n := fun v ↦ by
      rw [hcount v]; exact Dvd.intro _ rfl
    refine ⟨selmerGroupFromUnits K S n ⟨x, hmem⟩, ?_⟩
    rw [toSClassGroup_selmerGroupFromUnits, nthRootClass_apply]
    congr 1
    refine count_injective fun v ↦ ?_
    rw [nthRootHom_apply, count_nthRootFun, coe_unitsNDivisibleToNDivisible, hcount v,
      Int.mul_ediv_cancel_left _ (Int.natCast_ne_zero.mpr (NeZero.ne n))]

variable (R) in

theorem finite_selmerGroup [Finite (ClassGroup R)] [Group.FG Rˣ] (hS : S.Finite) [NeZero n] :
    Finite (selmerGroup (K := K) (S := S) (n := n)) := by
  have := fg_sUnit K S hS
  have hker : Finite (toSClassGroup K S n).ker := by
    rw [ker_toSClassGroup, ← range_sUnitModPowToSelmer]
    have := CommGroup.finite_modPow (G := S.unit K) n
    exact Finite.Set.finite_range _
  have hquot : Finite (selmerGroup (K := K) (S := S) (n := n) ⧸ (toSClassGroup K S n).ker) :=
    .of_injective _ (QuotientGroup.kerLift_injective (toSClassGroup K S n))
  exact Finite.of_subgroup_quotient (toSClassGroup K S n).ker

theorem sUnitToSelmer_surjective [NeZero n] [Subsingleton (ClassGroup (S.integer K))] :
    Function.Surjective (sUnitToSelmer K S n) := fun x ↦ by
  have hx : x ∈ (sUnitToSelmer K S n).range := by
    rw [← ker_toSClassGroup, MonoidHom.mem_ker]
    exact Subsingleton.elim _ _
  exact hx

theorem card_selmerGroup_le [NeZero n] [Group.FG Rˣ] (hS : S.Finite)
    [Subsingleton (ClassGroup (S.integer K))] :
    Nat.card (selmerGroup (K := K) (S := S) (n := n)) ≤
      Nat.card (S.unit K ⧸ (powMonoidHom n : S.unit K →* S.unit K).range) := by
  have := fg_sUnit K S hS
  have : Finite (S.unit K ⧸ (powMonoidHom n : S.unit K →* S.unit K).range) :=
    CommGroup.finite_modPow n
  refine Nat.card_le_card_of_surjective (sUnitModPowToSelmer K S n) fun x ↦ ?_
  obtain ⟨u, hu⟩ := sUnitToSelmer_surjective K S n x
  exact ⟨QuotientGroup.mk u, hu⟩

theorem card_selmerGroup_empty_le [NeZero n] [Group.FG Rˣ] [Subsingleton (ClassGroup R)] :
    Nat.card (selmerGroup (K := K) (S := (∅ : Set (HeightOneSpectrum R))) (n := n)) ≤
      Nat.card (Units.modPow R n) := by
  refine (card_selmerGroup_le K ∅ n Set.finite_empty).trans_eq ?_
  exact Nat.card_congr
    (QuotientGroup.congrRangePowMonoidHom (unitsEquivEmptyUnit K (R := R)).symm n).toEquiv

section Etale

variable {ι : Type*} (L : ι → Type*) [(i : ι) → Field (L i)]
  (B : (i : ι) → Type*) [(i : ι) → CommRing (B i)] [(i : ι) → IsDedekindDomain (B i)]
  [(i : ι) → Algebra (B i) (L i)] [(i : ι) → IsFractionRing (B i) (L i)]
  (S : (i : ι) → Set (HeightOneSpectrum (B i))) (n : ℕ)

noncomputable def selmerGroupPi : Subgroup ((i : ι) → Units.modPow (L i) n) :=
  Subgroup.pi Set.univ fun i ↦ selmerGroup (R := B i) (K := L i) (S := S i) (n := n)

lemma mem_selmerGroupPi_iff (x : (i : ι) → Units.modPow (L i) n) :
    x ∈ selmerGroupPi L B S n ↔
      ∀ i, x i ∈ selmerGroup (R := B i) (K := L i) (S := S i) (n := n) := by
  simp [selmerGroupPi, Subgroup.mem_pi]

theorem finite_selmerGroupPi [Finite ι] [(i : ι) → Finite (ClassGroup (B i))]
    [(i : ι) → Group.FG (B i)ˣ] (hS : ∀ i, (S i).Finite) [NeZero n] :
    Finite (selmerGroupPi L B S n) := by
  have (i : ι) : Finite (selmerGroup (R := B i) (K := L i) (S := S i) (n := n)) :=
    finite_selmerGroup (B i) (L i) (S i) n (hS i)
  exact .of_injective (fun x i ↦ (⟨x.1 i, (mem_selmerGroupPi_iff L B S n x.1).mp x.2 i⟩ :
    selmerGroup (R := B i) (K := L i) (S := S i) (n := n)))
    fun x y hxy ↦ Subtype.ext <| funext fun i ↦ congrArg Subtype.val (congrFun hxy i)

variable {A : Type*} [CommRing A]

noncomputable def selmerGroupOfEquiv
    (e : Units.modPow A n ≃* ((i : ι) → Units.modPow (L i) n)) :
    Subgroup (Units.modPow A n) :=
  (selmerGroupPi L B S n).comap e.toMonoidHom

lemma mem_selmerGroupOfEquiv_iff (e : Units.modPow A n ≃* ((i : ι) → Units.modPow (L i) n))
    (x : Units.modPow A n) :
    x ∈ selmerGroupOfEquiv L B S n e ↔
      ∀ i, e x i ∈ selmerGroup (R := B i) (K := L i) (S := S i) (n := n) := by
  simp [selmerGroupOfEquiv, selmerGroupPi, Subgroup.mem_pi]

theorem finite_selmerGroupOfEquiv [Finite ι] [(i : ι) → Finite (ClassGroup (B i))]
    [(i : ι) → Group.FG (B i)ˣ] (hS : ∀ i, (S i).Finite) [NeZero n]
    (e : Units.modPow A n ≃* ((i : ι) → Units.modPow (L i) n)) :
    Finite (selmerGroupOfEquiv L B S n e) := by
  have := finite_selmerGroupPi L B S n hS
  exact .of_injective (fun x ↦ (⟨e x.1, x.2⟩ : selmerGroupPi L B S n))
    fun x y hxy ↦ Subtype.ext <| e.injective <| congrArg Subtype.val hxy

end Etale

section NumberField

open NumberField

variable (F : Type*) [Field F] [NumberField F] (S : Set (HeightOneSpectrum (𝓞 F))) (n : ℕ)

instance instGroupFGUnitsRingOfIntegers : Group.FG (𝓞 F)ˣ :=
  Group.fg_iff_monoid_fg.mpr inferInstance

theorem finite_selmerGroup_of_numberField [NeZero n] (hS : S.Finite) :
    Finite (selmerGroup (K := F) (S := S) (n := n)) :=
  finite_selmerGroup (𝓞 F) F S n hS

open Module in

theorem finrank_sUnit_of_numberField (hS : S.Finite) :
    finrank ℤ (Additive (S.unit F)) = NumberField.Units.rank F + S.ncard := by
  rw [finrank_sUnit F S hS, NumberField.Units.finrank_eq]

end NumberField

end IsDedekindDomain

end

-- GlueStollWeakMordellWeil

section
section CommRing

variable {R : Type*} [CommRing R]

lemma sq_add_add_eq_mul_mul_of_mul_mul_eq_zero {a b c : R} (h : a * b * c = 0) :
    (a * b + a * c + b * c) ^ 2 = (b * c - a) * (a * c - b) * (a * b - c) := by
  linear_combination (a ^ 2 - a * b * c + 2 * a + b ^ 2 + 2 * b + c ^ 2 + 2 * c + 1) * h

lemma sq_add_mul_eq_mul_mul_of_mul_eq_zero {a b c d e : R} (had : a * d = 0)
    (h : b * c = d - e ^ 2 * a) : (d + e * a) ^ 2 = (d - a) * b * c := by
  grobner

end CommRing

namespace WeierstrassCurve.Affine

variable {K : Type*} [Field K] (W : Affine K)

lemma ringChar_ne_two [W.IsElliptic] [W.IsCharNeTwoNF] : ringChar K ≠ 2 := by
  have h := W.isUnit_Δ.ne_zero
  contrapose! h
  have h2 : (2 : K) = 0 := by
    have := ringChar.Nat.cast_ringChar (R := K)
    rw [h] at this
    exact_mod_cast this
  rw [Δ_of_isCharNeTwoNF W]
  linear_combination (-32 * W.a₂ ^ 3 * W.a₆ + 8 * W.a₂ ^ 2 * W.a₄ ^ 2 - 32 * W.a₄ ^ 3
    - 216 * W.a₆ ^ 2 + 144 * W.a₂ * W.a₄ * W.a₆) * h2

open Polynomial

noncomputable abbrev f : K[X] := X ^ 3 + C W.a₂ * X ^ 2 + C W.a₄ * X + C W.a₆

lemma natDegree_f : W.f.natDegree = 3 := by
  simp only [f]
  compute_degree!

lemma monic_f : W.f.Monic := by
  simp only [f]
  monicity!

lemma f_ne_zero : W.f ≠ 0 := W.monic_f.ne_zero

lemma degree_lt_degree_f {p : K[X]} (hp : p.natDegree ≤ 2) : p.degree < W.f.degree :=
  degree_lt_degree <| by rw [natDegree_f]; lia

lemma degree_f : W.f.degree = 3 := by
  rw [degree_eq_natDegree W.f_ne_zero, natDegree_f]; rfl

lemma discr_f : W.f.discr = W.a₂ ^ 2 * W.a₄ ^ 2 - 4 * W.a₄ ^ 3 - 4 * W.a₂ ^ 3 * W.a₆
    - 27 * W.a₆ ^ 2 + 18 * W.a₂ * W.a₄ * W.a₆ := by
  rw [Polynomial.discr_of_degree_eq_three W.degree_f]
  simp only [f, coeff_add, coeff_C_mul, coeff_X_pow, coeff_C, coeff_X]
  norm_num

lemma Δ_eq_discr_f [W.IsCharNeTwoNF] : W.Δ = 16 * W.f.discr := by
  rw [Δ_of_isCharNeTwoNF W, W.discr_f]; ring

lemma discr_f_ne_zero [W.IsElliptic] [W.IsCharNeTwoNF] : W.f.discr ≠ 0 := fun h ↦
  W.isUnit_Δ.ne_zero (by rw [W.Δ_eq_discr_f, h, mul_zero])

lemma derivative_f : derivative W.f = C 3 * X ^ 2 + C (2 * W.a₂) * X + C W.a₄ := by
  simp [f, C_ofNat]
  ring

lemma natDegree_derivative_f (h3 : (3 : K) ≠ 0) : (derivative W.f).natDegree = 2 :=
  W.derivative_f ▸ natDegree_quadratic h3

lemma separable_f [W.IsElliptic] [W.IsCharNeTwoNF] : W.f.Separable := by
  have hΔ : W.Δ ≠ 0 := W.isUnit_Δ.ne_zero
  rw [separable_def', derivative_f, f]
  refine ⟨C (W.Δ)⁻¹ * (C (288 * W.a₄ - 96 * W.a₂ ^ 2) * X
      + C (240 * W.a₂ * W.a₄ - 64 * W.a₂ ^ 3 - 432 * W.a₆)),
    C (W.Δ)⁻¹ * (C (32 * W.a₂ ^ 2 - 96 * W.a₄) * X ^ 2
      + C (32 * W.a₂ ^ 3 - 112 * W.a₂ * W.a₄ + 144 * W.a₆) * X
      + C (16 * W.a₂ ^ 2 * W.a₄ - 64 * W.a₄ ^ 2 + 48 * W.a₂ * W.a₆)), ?_⟩
  rw [mul_assoc, mul_assoc (C (W.Δ)⁻¹), ← mul_add]
  refine mul_left_cancel₀ (C_ne_zero.mpr hΔ) ?_
  rw [← mul_assoc, ← map_mul, mul_inv_cancel₀ hΔ, Δ_of_isCharNeTwoNF]
  simp only [C_eq_algebraMap]
  algebra

lemma squarefree_f [W.IsElliptic] [W.IsCharNeTwoNF] : Squarefree W.f :=
  (separable_f W).squarefree

lemma eval_f (x : K) : W.f.eval x = x ^ 3 + W.a₂ * x ^ 2 + W.a₄ * x + W.a₆ := by simp [f]

lemma map_eval_f {L : Type*} [CommRing L] [Algebra K L] (x : K) :
    algebraMap K L (W.f.eval x) = algebraMap K L x ^ 3 +
      algebraMap K L W.a₂ * algebraMap K L x ^ 2 +
      algebraMap K L W.a₄ * algebraMap K L x + algebraMap K L W.a₆ := by
  simp [f]

lemma equation_iff_eval_f_eq_sq [W.IsCharNeTwoNF] (x y : K) :
    W.Equation x y ↔ W.f.eval x = y ^ 2 := by
  rw [equation_iff x y, eq_comm]
  simp [f]

@[simp]
lemma negY_of_isCharNeTwoNF [W.IsCharNeTwoNF] (x y : K) : W.negY x y = -y := by
  rw [negY, a₁_of_isCharNeTwoNF, a₃_of_isCharNeTwoNF]
  ring

lemma ne_zero_of_eval_f_ne_zero [W.IsCharNeTwoNF] {x y : K} (h : W.Equation x y)
    (hx : W.f.eval x ≠ 0) : y ≠ 0 :=
  fun h0 ↦ hx <| by simp [(equation_iff_eval_f_eq_sq W x y).mp h, h0]

noncomputable abbrev fCofactor (x : K) : K[X] :=
  X ^ 2 + C (x + W.a₂) * X + C (x ^ 2 + W.a₂ * x + W.a₄)

lemma natDegree_fCofactor (x : K) : (W.fCofactor x).natDegree = 2 := by
  simp only [fCofactor]
  compute_degree!

lemma monic_fCofactor (x : K) : (W.fCofactor x).Monic := by
  simp only [fCofactor]
  monicity!

lemma degree_lt_degree_fCofactor (x : K) {p : K[X]} (hp : p.natDegree ≤ 1) :
    p.degree < (W.fCofactor x).degree :=
  degree_lt_degree <| by rw [natDegree_fCofactor]; lia

lemma eval_fCofactor_self (x : K) :
    (W.fCofactor x).eval x = 3 * x ^ 2 + 2 * W.a₂ * x + W.a₄ := by
  simp [fCofactor]
  ring

lemma fCofactor_mul_eq (x : K) : W.fCofactor x * (X - C x) = W.f - C (W.f.eval x) := by
  simp [fCofactor, f]
  algebra

lemma f_eq_mul_of_eval_eq_zero {x : K} (hx : W.f.eval x = 0) :
    W.f = W.fCofactor x * (X - C x) := by
  simp [fCofactor_mul_eq, hx]

lemma discr_fCofactor (x : K) :
    (W.fCofactor x).discr = (x + W.a₂) ^ 2 - 4 * (x ^ 2 + W.a₂ * x + W.a₄) := by
  have hdeg : (W.fCofactor x).degree = 2 := by
    rw [degree_eq_natDegree (W.monic_fCofactor x).ne_zero, W.natDegree_fCofactor x]; rfl
  rw [discr_of_degree_eq_two hdeg]
  simp only [fCofactor, coeff_add, coeff_C_mul, coeff_X_pow, coeff_C, coeff_X]
  norm_num

lemma discr_f_eq_discr_fCofactor_mul_sq {x : K} (hx : W.f.eval x = 0) :
    W.f.discr = (W.fCofactor x).discr * (3 * x ^ 2 + 2 * W.a₂ * x + W.a₄) ^ 2 := by
  conv_lhs => rw [W.f_eq_mul_of_eval_eq_zero hx, mul_comm]
  rw [discr_X_sub_C_mul (W.monic_fCofactor x) (by rw [W.natDegree_fCofactor]; norm_num) x,
    W.eval_fCofactor_self x]

private lemma f_dvd_of_fCofactor_dvd {x r s : K} (hx : W.f.eval x = 0) (hr : r ≠ 0)
    (hdvd : W.fCofactor x ∣ (C r * X + C s) ^ 2 - (C x - X)) :
    W.f ∣ (X - C (-s / r)) ^ 2 * (X - C x) - -(C (1 / r) * X + C (-x / r)) ^ 2 := by
  obtain ⟨q, hq⟩ := hdvd
  apply_fun (· * (X - C x)) at hq
  rw [mul_right_comm, ← f_eq_mul_of_eval_eq_zero _ hx] at hq
  replace hq : q * W.f = ((C r * X + C s) ^ 2 - (C x - X)) * (X - C x) := by
    rw [mul_comm]; exact hq.symm
  refine ⟨C (1 / r ^ 2) * q, ?_⟩
  rw [eq_comm, mul_comm W.f]
  apply_fun (C (r ^ 2) * ·) using mul_right_injective₀ <| by simp [hr]
  dsimp only
  rw [← mul_assoc, ← mul_assoc, ← map_mul]
  rw [mul_one_div_cancel <| pow_ne_zero 2 hr, map_one, one_mul, hq]
  conv_rhs =>
    rw [sub_neg_eq_add, mul_add, ← mul_assoc, map_pow, ← mul_pow, mul_sub (C r), ← map_mul,
      mul_div_cancel₀ _ hr]
    enter [2]
    rw [← mul_pow, mul_add, ← mul_assoc, ← map_mul, mul_one_div_cancel hr, map_one, one_mul,
      ← map_mul, mul_div_cancel₀ _ hr]
  simp only [C_eq_algebraMap]
  algebra

lemma fCofactor_eq_of_f_eq {xP xQ xR : K} (hf : W.f = (X - C xP) * (X - C xQ) * (X - C xR)) :
    W.fCofactor xP = (X - C xQ) * (X - C xR) ∧ W.fCofactor xQ = (X - C xP) * (X - C xR) ∧
      W.fCofactor xR = (X - C xP) * (X - C xQ) := by
  have key {u v w : K} (h : W.f = (X - C u) * ((X - C v) * (X - C w))) :
      W.fCofactor u = (X - C v) * (X - C w) := by
    have h₀ : W.f.eval u = 0 := by rw [h]; simp
    refine mul_left_cancel₀ (X_sub_C_ne_zero u) ?_
    rw [← h, W.f_eq_mul_of_eval_eq_zero h₀, mul_comm]
  exact ⟨key <| by rw [hf]; ring, key <| by rw [hf]; ring, key <| by rw [hf]; ring⟩

lemma deriv_f_ne_zero [W.IsElliptic] [W.IsCharNeTwoNF] {x : K} (hx : W.f.eval x = 0) :
    3 * x ^ 2 + 2 * W.a₂ * x + W.a₄ ≠ 0 := by
  rw [eval_f] at hx
  have := W.Δ_of_isCharNeTwoNF ▸ W.isUnit_Δ |>.ne_zero
  contrapose! this
  linear_combination ((288 * W.a₄ - 96 * W.a₂ ^ 2) * x
      + (240 * W.a₂ * W.a₄ - 64 * W.a₂ ^ 3 - 432 * W.a₆)) * hx
    + ((32 * W.a₂ ^ 2 - 96 * W.a₄) * x ^ 2 + (32 * W.a₂ ^ 3 - 112 * W.a₂ * W.a₄ + 144 * W.a₆) * x
      + (16 * W.a₂ ^ 2 * W.a₄ - 64 * W.a₄ ^ 2 + 48 * W.a₂ * W.a₆)) * this

abbrev A : Type _ := AdjoinRoot W.f

lemma finrank_A : Module.finrank K W.A = 3 := by
  rw [(AdjoinRoot.powerBasis W.f_ne_zero).finrank, AdjoinRoot.powerBasis_dim, natDegree_f]

lemma exists_mk_eq (a : W.A) :
    ∃ r s t, a = AdjoinRoot.mk W.f (C r * X ^ 2 + C s * X + C t) := by
  obtain ⟨p, hp, rfl⟩ := AdjoinRoot.exists_degree_lt_mk_eq W.monic_f a
  rw [degree_eq_natDegree W.monic_f.ne_zero, natDegree_f] at hp
  exact ⟨_, _, _, congrArg (AdjoinRoot.mk W.f) <|
    eq_quadratic_of_degree_le_two <| Order.lt_succ_iff.mp hp⟩

lemma exists_X_sub_C_mul_eq (r s t : K) (hr : r ≠ 0) :
    ∃ ξ l m, AdjoinRoot.mk W.f (X - C ξ) * AdjoinRoot.mk W.f (C r * X ^ 2 + C s * X + C t) =
       AdjoinRoot.mk W.f (C l * X + C m) := by
  conv => enter [1, ξ, 1, l, 1, m]; rw [← map_mul, ← sub_eq_zero, ← map_sub]
  have H (ξ l m : K) : (X - C ξ) * (C r * X ^ 2 + C s * X + C t) - (C l * X + C m) =
      C r * W.f + (C (-ξ * r + s - W.a₂ * r) * X ^ 2 + C (-ξ * s - l - W.a₄ * r + t) * X
        + C (-ξ * t - m - W.a₆ * r)) := by
    simp only [f, C_eq_algebraMap]
    algebra
  conv =>
    enter [1, ξ, 1, l, 1, m]
    rw [H, map_add, map_mul]
    enter [1, 1, 2]
    rw [AdjoinRoot.mk_self]
  simp only [mul_zero, zero_add]
  suffices ∃ ξ l m, -ξ * r + s - W.a₂ * r = 0 ∧ -ξ * s - l - W.a₄ * r + t = 0 ∧
      -ξ * t - m - W.a₆ * r = 0 by
    obtain ⟨ξ, l, m, h₂, h₁, h₀⟩ := this
    refine ⟨ξ, l, m, ?_⟩
    rw [h₂, h₁, h₀]
    simp
  refine ⟨s / r - W.a₂, t - W.a₄ * r - s ^ 2 / r + W.a₂ * s,
    -W.a₆ * r - t * s / r + W.a₂ * t, ?_, ?_, ?_⟩ <;> field

abbrev A' (x : K) : Type _ := AdjoinRoot (W.fCofactor x)

lemma exists_mk_eq' {x : K} (a : W.A' x) :
    ∃ r s, a = AdjoinRoot.mk (W.fCofactor x) (C r * X + C s) := by
  obtain ⟨p, hp, rfl⟩ := AdjoinRoot.exists_degree_lt_mk_eq (W.monic_fCofactor x) a
  rw [degree_eq_natDegree (W.monic_fCofactor x).ne_zero, natDegree_fCofactor] at hp
  exact ⟨_, _, congrArg (AdjoinRoot.mk (W.fCofactor x)) <|
    eq_X_add_C_of_natDegree_le_one <| natDegree_le_of_degree_le <| Order.lt_succ_iff.mp hp⟩

lemma norm_mk_C_sub_X (x : K) : Algebra.norm K (AdjoinRoot.mk W.f (C x - X)) = W.f.eval x := by
  have hd : (C x - X).natDegree = 1 := by compute_degree!
  rw [AdjoinRoot.norm_mk_eq_resultant W.monic_f, hd, resultant_C_sub_X _ _ _ le_rfl]

lemma norm_mk_C_sub_X_add_fCofactor {x : K} (hx : W.f.eval x = 0) :
    Algebra.norm K (AdjoinRoot.mk W.f (C x - X + W.fCofactor x))
      = (3 * x ^ 2 + 2 * W.a₂ * x + W.a₄) ^ 2 := by
  have hq : (W.fCofactor x).natDegree = 2 := W.natDegree_fCofactor x
  have hqx : (W.fCofactor x).eval x = 3 * x ^ 2 + 2 * W.a₂ * x + W.a₄ :=
    W.eval_fCofactor_self x
  have hp : (C x - X + W.fCofactor x).natDegree = 2 := by
    simp only [fCofactor]
    compute_degree!
  have hpx : (C x - X + W.fCofactor x).eval x = 3 * x ^ 2 + 2 * W.a₂ * x + W.a₄ := by
    rw [eval_add, ← hqx]
    simp
  rw [AdjoinRoot.norm_mk_eq_resultant W.monic_f, hp, W.natDegree_f]
  conv_lhs => rw [W.f_eq_mul_of_eval_eq_zero hx]
  rw [show (3 : ℕ) = (W.fCofactor x).natDegree + (X - C x).natDegree by
        rw [hq, natDegree_X_sub_C],
    resultant_mul_left _ _ _ 2 hp.le, hq, natDegree_X_sub_C]

  rw [show (X - C x) = (X - C x) ^ 1 by rw [pow_one],
    resultant_X_sub_C_pow_left _ _ _ _ hp.le, pow_one, hpx]

  have hres : (W.fCofactor x).resultant (C x - X) 2 2 = 3 * x ^ 2 + 2 * W.a₂ * x + W.a₄ := by
    have h := resultant_add_right_deg (W.fCofactor x) (C x - X) 2 1 1 (by compute_degree!)
    simp only [show (1 : ℕ) + 1 = 2 from rfl, pow_one] at h
    rw [h, show (W.fCofactor x).coeff 2 = 1 by
        rw [← hq]; exact (W.monic_fCofactor x).coeff_natDegree,
      one_mul, resultant_C_sub_X _ _ _ hq.le, hqx]
  rw [show C x - X + W.fCofactor x = (C x - X) + W.fCofactor x * 1 by ring,
    resultant_add_mul_right (W.fCofactor x) (C x - X) 1 2 2 (by simp) hq.le, hres]
  ring

lemma mk_derivative_f (g : K[X]) : AdjoinRoot.mk g (derivative W.f) =
    3 * AdjoinRoot.root g ^ 2 + 2 * algebraMap K (AdjoinRoot g) W.a₂ * AdjoinRoot.root g
      + algebraMap K (AdjoinRoot g) W.a₄ := by
  rw [derivative_f]
  simp [AdjoinRoot.mk_C, map_ofNat, ← AdjoinRoot.algebraMap_eq]

lemma norm_mk_derivative_f (h3 : (3 : K) ≠ 0) :
    Algebra.norm K (AdjoinRoot.mk W.f (derivative W.f)) = -W.f.discr := by
  have h := Polynomial.resultant_deriv (f := W.f)
    (by rw [← natDegree_pos_iff_degree_pos, natDegree_f]; norm_num)
  rw [natDegree_f, W.monic_f.leadingCoeff, mul_one] at h
  norm_num at h
  rw [AdjoinRoot.norm_mk_eq_resultant W.monic_f, W.natDegree_derivative_f h3, natDegree_f, h]

noncomputable def equivProdA' [W.IsElliptic] [W.IsCharNeTwoNF] {x : K} (hx : W.f.eval x = 0) :
    W.A ≃+* K × W.A' x :=
  let eA : W.A ≃+* K[X] ⧸ (Ideal.span {X - C x} * Ideal.span {W.fCofactor x}) :=
    Ideal.quotEquivOfEq <| by
      rw [Ideal.span_singleton_mul_span_singleton, mul_comm, ← W.f_eq_mul_of_eval_eq_zero hx]
  have H : IsCoprime (Ideal.span {X - C x}) (Ideal.span {W.fCofactor x}) :=
    (Ideal.isCoprime_span_singleton_iff _ _).mpr <|
      (W.f_eq_mul_of_eval_eq_zero hx ▸ separable_f W).isCoprime.symm
  eA.trans <|
    (Ideal.quotientMulEquivQuotientProd (Ideal.span {X - C x}) (Ideal.span {W.fCofactor x})
      H).trans <|
    RingEquiv.prodCongr (Polynomial.quotientSpanXSubCAlgEquiv x |>.toRingEquiv) (RingEquiv.refl _)

lemma equivProdA'_apply [W.IsElliptic] [W.IsCharNeTwoNF] {x : K} (hx : W.f.eval x = 0) (p : K[X]) :
    W.equivProdA' hx (AdjoinRoot.mk W.f p) = (p.eval x, AdjoinRoot.mk (W.fCofactor x) p) :=
  rfl

lemma mk_eq_mk_iff [W.IsElliptic] [W.IsCharNeTwoNF] {x : K} (hx : W.f.eval x = 0) {p q : K[X]} :
    AdjoinRoot.mk W.f p = AdjoinRoot.mk W.f q ↔
      p.eval x = q.eval x ∧ AdjoinRoot.mk (W.fCofactor x) p = AdjoinRoot.mk (W.fCofactor x) q := by
  rw [← EquivLike.apply_eq_iff_eq <| W.equivProdA' hx]
  simpa only [equivProdA'_apply] using Prod.mk_inj

lemma isUnit_mk_iff [W.IsElliptic] [W.IsCharNeTwoNF] {x : K} (hx : W.f.eval x = 0) {p : K[X]} :
    IsUnit (AdjoinRoot.mk W.f p) ↔
      IsUnit (p.eval x) ∧ IsUnit (AdjoinRoot.mk (W.fCofactor x) p) := by
  let e := W.equivProdA' hx
  refine ⟨fun H ↦ ?_, fun H ↦ ?_⟩
  · have : IsUnit (e _) := e.toRingHom.isUnit_map H
    rwa [W.equivProdA'_apply hx, Prod.isUnit_iff] at this
  · have : IsUnit (eval x p, AdjoinRoot.mk (W.fCofactor x) p) := by rwa [Prod.isUnit_iff]
    have : IsUnit (e.symm _) := e.symm.toRingHom.isUnit_map this
    convert this
    rw [RingEquiv.eq_symm_apply, W.equivProdA'_apply hx]

variable {W}

lemma isUnit_mk_sub_X_of_eval_f_ne_zero {x : K} (h : W.f.eval x ≠ 0) :
    IsUnit <| AdjoinRoot.mk W.f (C x - X) := by
  refine .of_mul_eq_one (AdjoinRoot.mk W.f (C (W.f.eval x)⁻¹ * W.fCofactor x)) ?_
  rw [← map_mul, mul_left_comm,
    show (1 : W.A) = AdjoinRoot.mk W.f (1 - C (eval x W.f)⁻¹ * W.f) by simp]
  congr 1
  have h1 : (C x - X) * W.fCofactor x = C (W.f.eval x) - W.f := by
    linear_combination -W.fCofactor_mul_eq x
  rw [h1, mul_sub, ← C_mul, inv_mul_cancel₀ h, map_one]

section

variable [W.IsCharNeTwoNF]

lemma y_eq_zero_of_eval_f_eq_zero {x y : K} (h : W.Equation x y) (hf : W.f.eval x = 0) :
    y = 0 := by
  rwa [equation_iff_eval_f_eq_sq, hf, eq_comm, sq_eq_zero_iff] at h

variable [W.IsElliptic]

lemma isUnit_mk_sub_X_add_fCofactor_of_eval_f_eq_zero {x : K} (h : W.f.eval x = 0) :
    IsUnit <| AdjoinRoot.mk W.f <| C x - X + W.fCofactor x := by
  rw [isUnit_mk_iff W h]
  have H₀ : 3 * x ^ 2 + 2 * W.a₂ * x + W.a₄ ≠ 0 := deriv_f_ne_zero W h
  have H₁ : eval x (C x - X + W.fCofactor x) = 3 * x ^ 2 + 2 * W.a₂ * x + W.a₄ := by
    rw [eval_add, W.eval_fCofactor_self]; simp
  have H₂ : (AdjoinRoot.mk (W.fCofactor x)) (C x - X + W.fCofactor x) =
      AdjoinRoot.mk (W.fCofactor x) (C x - X) := by
    simp
  rw [H₁, H₂, isUnit_iff_ne_zero]
  refine ⟨H₀, ?_⟩
  let u := AdjoinRoot.mk (W.fCofactor x) <|
    C (3 * x ^ 2 + 2 * W.a₂ * x + W.a₄)⁻¹ * (X + C (2 * x + W.a₂))
  rw [isUnit_iff_exists_inv]
  refine ⟨u, ?_⟩
  rw [← map_mul]
  have : (C x - X) * (C (3 * x ^ 2 + 2 * W.a₂ * x + W.a₄)⁻¹ * (X + C (2 * x + W.a₂))) =
      C (3 * x ^ 2 + 2 * W.a₂ * x + W.a₄)⁻¹ * (-W.fCofactor x) + 1 := by
    rw [mul_left_comm]
    apply_fun (C (3 * x ^ 2 + 2 * W.a₂ * x + W.a₄) * ·) using
      mul_right_injective₀ <| C_ne_zero.mpr H₀
    dsimp only
    rw [mul_add _ _ 1]
    simp_rw [← mul_assoc, ← map_mul, mul_inv_cancel₀ H₀, map_one, one_mul, mul_one]
    simp only [C_eq_algebraMap, fCofactor]
    algebra
  rw [this, map_add, map_one, map_mul, map_neg]
  simp

lemma nonsingular_of_eval_f_eq_zero {x : K} (hx : W.f.eval x = 0) :
    W.Nonsingular x 0 :=
  (equation_iff_nonsingular_of_Δ_ne_zero W.isUnit_Δ.ne_zero).mp
    (by rw [equation_iff_eval_f_eq_sq, hx]; ring)

end

abbrev M : Type _ := Units.modPow W.A 2

noncomputable instance : CommGroup W.M := inferInstance

lemma M.sq_eq_one (m : W.M) : m ^ 2 = 1 := Units.modPow.pow_eq_one m

lemma M.mul_self (m : W.M) : m * m = 1 := by rw [← sq, sq_eq_one]

@[simp] lemma M.inv_eq_self (m : W.M) : m⁻¹ = m := inv_eq_of_mul_eq_one_right (M.mul_self m)

variable [DecidableEq K] [W.IsCharNeTwoNF]

section μ₀

variable [W.IsElliptic]

noncomputable def μX (x : K) : W.M :=
  if hx : W.f.eval x = 0
    then (isUnit_mk_sub_X_add_fCofactor_of_eval_f_eq_zero hx).unit
    else (isUnit_mk_sub_X_of_eval_f_ne_zero hx).unit

@[simp] lemma μX_of_eval_f_eq_zero {x : K} (hx : W.f.eval x = 0) :
    W.μX x = (isUnit_mk_sub_X_add_fCofactor_of_eval_f_eq_zero hx).unit := by
  simp only [μX, dif_pos hx]

@[simp] lemma μX_of_eval_f_ne_zero {x : K} (hx : W.f.eval x ≠ 0) :
    W.μX x = (isUnit_mk_sub_X_of_eval_f_ne_zero hx).unit := by
  simp only [μX, dif_neg hx]

noncomputable def μ₀ : W.Point → W.M
  | 0 => 1
  | .some x _ _ => W.μX x

@[simp] lemma μ₀_zero : W.μ₀ 0 = 1 := rfl

@[simp] lemma μ₀_some {x y : K} (h : W.Nonsingular x y) : W.μ₀ (.some x y h) = W.μX x := rfl

end μ₀

lemma Point.some_add_some_add_some_eq_zero {xP yP xQ yQ xR yR : K}
    (hP : W.Nonsingular xP yP) (hQ : W.Nonsingular xQ yQ) (hR : W.Nonsingular xR yR)
    (hPQR : some xP yP hP + some xQ yQ hQ + some xR yR hR = 0) :
    ∃ pol, (X - C xP) * (X - C xQ) * (X - C xR) = W.f - pol ^ 2 ∧ pol.natDegree ≤ 1 := by
  refine ⟨linePolynomial xP yP <| W.slope xP xQ yP yQ, ?_, ?_⟩
  · have hgeneric : ¬(xP = xQ ∧ yP = W.negY xQ yQ) := by
      by_contra H
      simp [add_of_Y_eq H.1 H.2] at hPQR
    have := addPolynomial_slope hP.1 hQ.1 hgeneric |>.symm
    rw [neg_eq_iff_eq_neg] at this
    convert this using 1
    · congr
      rw [add_eq_zero_iff_eq_neg, neg_some, add_some hgeneric] at hPQR
      grind
    · simp [addPolynomial, polynomial]
  · simp only [linePolynomial, natDegree_add_C]
    compute_degree

open Point in
private lemma xQ_ne_xP_of_eval_f_eq_zero {xP yP xQ yQ xR yR : K} (hP : W.Nonsingular xP yP)
    (hQ : W.Nonsingular xQ yQ) (hR : W.Nonsingular xR yR)
    (hPQR : some xP yP hP + some xQ yQ hQ + some xR yR hR = 0) (h : W.f.eval xP = 0) :
    xQ ≠ xP := by
  contrapose! hPQR
  rw! [hPQR] at hQ ⊢
  rw! [y_eq_zero_of_eval_f_eq_zero hP.1 h, y_eq_zero_of_eval_f_eq_zero hQ.1 h]
  rw [add_self_of_Y_eq <| by simp, zero_add]
  exact some_ne_zero hR

open Point in

private lemma f_eq_prod_of_eval_f_eq_zero {xP yP xQ yQ xR yR : K} (hP : W.Nonsingular xP yP)
    (hQ : W.Nonsingular xQ yQ) (hR : W.Nonsingular xR yR)
    (hPQR : some xP yP hP + some xQ yQ hQ + some xR yR hR = 0) (h₁ : W.f.eval xP = 0)
    (h₂ : W.f.eval xQ = 0) :
    W.f = (X - C xP) * (X - C xQ) * (X - C xR) := by
  have hPQ : xQ ≠ xP := xQ_ne_xP_of_eval_f_eq_zero hP hQ hR hPQR h₁
  obtain ⟨pol, hpol, hpol₁⟩ := Point.some_add_some_add_some_eq_zero hP hQ hR hPQR
  have hpol₀ : pol = 0 := by
    refine pol.eq_zero_of_natDegree_lt_card_of_eval_eq_zero' {xP, xQ} (fun x hx ↦ ?_) ?_
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      apply_fun (·.eval x) at hpol
      rcases hx with rfl | rfl <;>
        rw [eval_sub, ‹eval x (f W) = 0›] at hpol <;>
        simpa using hpol
    · grind
  rwa [hpol₀, zero_pow two_ne_zero, sub_zero, eq_comm] at hpol

private lemma exists_pol_of_eq_two_smul {x y : K} (h : W.Nonsingular x y) {P : W.Point}
    (hP : Point.some x y h = 2 • P) :
    ∃ ξ l m, (X - C ξ) ^ 2 * (X - C x) = W.f - (C l * X + C m) ^ 2 := by
  match P with
  | 0 => simp at hP
  | .some ξ η h' =>
    rw [← sub_eq_zero, sub_eq_add_neg, two_smul, neg_add, ← add_assoc, add_rotate,
      Point.neg_some] at hP
    have H : W.Nonsingular ξ (W.negY ξ η) := (nonsingular_neg ξ η).mpr h'
    obtain ⟨pol, hpol, hpol₁⟩ := Point.some_add_some_add_some_eq_zero H H h hP
    rw [← sq] at hpol
    obtain ⟨l, m, rfl⟩ := exists_eq_X_add_C_of_natDegree_le_one hpol₁
    exact ⟨_, _, _, hpol⟩

variable [W.IsElliptic]

section μ₀_helper_lemmas

open Point

lemma μ₀_mul_eq_one (P : W.Point) : W.μ₀ P * W.μ₀ (-P) = 1 := by
  match P with
  | 0 => simp
  | .some x y h => rw [Point.neg_some h, μ₀_some, μ₀_some, M.mul_self]

variable {xP yP xQ yQ xR yR : K} (hP : W.Nonsingular xP yP) (hQ : W.Nonsingular xQ yQ)
  (hR : W.Nonsingular xR yR) (hPQR : some xP yP hP + some xQ yQ hQ + some xR yR hR = 0)

include hPQR

private lemma μX_mul_mul_eq_one_of_eval_f_eq_zero_of_eval_f_eq_zero (h₁ : W.f.eval xP = 0)
    (h₂ : W.f.eval xQ = 0) :
    W.μX xP * W.μX xQ * W.μX xR = 1 := by
  have hf := f_eq_prod_of_eval_f_eq_zero hP hQ hR hPQR h₁ h₂
  have h₃ : W.f.eval xR = 0 := by rw [hf]; simp
  obtain ⟨hfcP, hfcQ, hfcR⟩ := W.fCofactor_eq_of_f_eq hf
  rw [μX_of_eval_f_eq_zero h₁, μX_of_eval_f_eq_zero h₂, μX_of_eval_f_eq_zero h₃,
    Units.modPow.unit_mul_unit_mul_unit_eq_one_iff]
  simp only [hfcP, hfcQ, hfcR,
    show ∀ (a b c : K), C a - X + (X - C b) * (X - C c) =
      (X - C b) * (X - C c) - (X - C a) by intro a b c; ring]
  rw [map_sub, map_sub _ _ (X - C xQ), map_sub _ _ (X - C xR)]
  simp only [map_mul]
  rw [← sq_add_add_eq_mul_mul_of_mul_mul_eq_zero <| by rw [← map_mul, ← map_mul, ← hf]; simp]
  exact ⟨_, rfl⟩

private lemma μX_mul_mul_eq_one_of_eval_f_eq_zero_of_ne_of_ne (h : W.f.eval xP = 0)
    (hQ₀ : W.f.eval xQ ≠ 0) (hR₀ : W.f.eval xR ≠ 0) :
    W.μX xP * W.μX xQ * W.μX xR = 1 := by
  rw [μX_of_eval_f_eq_zero h, μX_of_eval_f_ne_zero hQ₀, μX_of_eval_f_ne_zero hR₀,
    Units.modPow.unit_mul_unit_mul_unit_eq_one_iff]
  obtain ⟨pol, hpol, hpol₁⟩ := Point.some_add_some_add_some_eq_zero hP hQ hR hPQR
  obtain ⟨γ, rfl⟩ : ∃ γ, pol = C γ * (X - C xP) := by
    apply_fun (·.eval xP) at hpol
    rw [eval_sub, h] at hpol
    exact exists_eq_C_mul_X_sub_C_of_natDegree_le_one hpol₁ (by simpa using hpol)
  rw [W.f_eq_mul_of_eval_eq_zero h, mul_assoc, mul_comm (W.fCofactor _),
    show (C γ * (X - C xP)) ^ 2 = (X - C xP) * (C γ ^ 2 * (X - C xP)) by ring, ← mul_sub] at hpol
  replace hpol := mul_left_cancel₀ (X_sub_C_ne_zero xP) hpol
  simp only [← map_mul]
  rw [show (C xP - X + fCofactor W xP) * (C xQ - X) * (C xR - X) =
    (fCofactor W xP - (X - C xP)) * (X - C xQ) * (X - C xR) by ring, map_mul, map_mul, map_sub]
  rw [← sq_add_mul_eq_mul_mul_of_mul_eq_zero (e := AdjoinRoot.mk W.f (C γ)) ?H₁ ?H₂]
  case H₁ =>
    rw [← map_mul, mul_comm, ← f_eq_mul_of_eval_eq_zero W h]
    simp
  case H₂ => simp only [← map_mul, ← map_pow, ← map_sub, hpol]
  exact ⟨_, rfl⟩

private lemma μX_mul_mul_eq_one_of_eval_f_eq_zero (h : W.f.eval xP = 0) :
    W.μX xP * W.μX xQ * W.μX xR = 1 := by
  by_cases hQ₀ : W.f.eval xQ = 0
  · exact μX_mul_mul_eq_one_of_eval_f_eq_zero_of_eval_f_eq_zero hP hQ hR hPQR h hQ₀
  by_cases hR₀ : W.f.eval xR = 0
  · rw [mul_right_comm]
    rw [add_right_comm] at hPQR
    exact μX_mul_mul_eq_one_of_eval_f_eq_zero_of_eval_f_eq_zero hP hR hQ hPQR h hR₀
  exact μX_mul_mul_eq_one_of_eval_f_eq_zero_of_ne_of_ne hP hQ hR hPQR h hQ₀ hR₀

lemma μX_mul_mul_eq_one : W.μX xP * W.μX xQ * W.μX xR = 1 := by
  rcases eq_or_ne (W.f.eval xP) 0 with HP | HP
  · exact μX_mul_mul_eq_one_of_eval_f_eq_zero hP hQ hR hPQR HP
  rcases eq_or_ne (W.f.eval xQ) 0 with HQ | HQ
  · rw [mul_comm (W.μX xP)]
    rw [add_comm (Point.some xP ..)] at hPQR
    exact μX_mul_mul_eq_one_of_eval_f_eq_zero hQ hP hR hPQR HQ
  rcases eq_or_ne (W.f.eval xR) 0 with HR | HR
  · rw [mul_comm, ← mul_assoc]
    rw [add_comm, ← add_assoc] at hPQR
    exact μX_mul_mul_eq_one_of_eval_f_eq_zero hR hP hQ hPQR HR
  rw [μX_of_eval_f_ne_zero HP, μX_of_eval_f_ne_zero HQ, μX_of_eval_f_ne_zero HR,
    Units.modPow.unit_mul_unit_mul_unit_eq_one_iff]
  obtain ⟨pol, hpol, hpol₁⟩ := Point.some_add_some_add_some_eq_zero hP hQ hR hPQR
  simp only [← map_mul, hpol, neg_sub,
    show (C xP - X) * (C xQ - X) * (C xR - X) = -((X - C xP) * (X - C xQ) * (X - C xR))
      by algebra]
  simp

end μ₀_helper_lemmas

lemma μ₀_mul_mul_eq_one_of_add_add_eq_zero {P Q R : W.Point} (hPQR : P + Q + R = 0) :
    μ₀ P * μ₀ Q * μ₀ R = 1 := by
  match P, Q, R with
  | 0, _, _ =>
    rw [zero_add, add_eq_zero_iff_eq_neg'] at hPQR
    rw [μ₀_zero, one_mul, hPQR, μ₀_mul_eq_one]
  | .some .., 0, _
  | .some .., .some .., 0 =>
    rw [add_zero, add_eq_zero_iff_eq_neg'] at hPQR
    rw [μ₀_zero, mul_one, hPQR, μ₀_mul_eq_one]
  | .some xP yP hP, .some xQ yQ hQ, .some xR yR hR =>
    simp only [μ₀_some]
    exact μX_mul_mul_eq_one hP hQ hR hPQR

noncomputable def μ : Multiplicative W.Point →* W.M :=
  .ofMapMulMulEqOne (f := μ₀ ∘ Multiplicative.toAdd) (by simp) fun P' Q' R' ↦ by
    simp_rw [← toAdd_eq_zero, toAdd_mul, Function.comp_apply]
    exact μ₀_mul_mul_eq_one_of_add_add_eq_zero

@[simp]
lemma μ_apply (P : W.Point) : μ (.ofAdd P) = μ₀ P := rfl

@[simp]
lemma μ₀_two_nsmul (P : W.Point) : W.μ₀ (2 • P) = 1 := by
  rw [← μ_apply, ofAdd_nsmul, map_pow, M.sq_eq_one]

private lemma exists_eq_two_smul_of_identities {x y ξ l m : K} (h : W.Nonsingular x y)
    (H₂ : x + 2 * ξ = l ^ 2 - W.a₂) (H₁ : 2 * x * ξ + ξ ^ 2 = W.a₄ - 2 * l * m)
    (H₀ : x * ξ ^ 2 = -W.a₆ + m ^ 2) :
    ∃ P, Point.some x y h = 2 • P := by
  have h20 : (2 : K) ≠ 0 := Ring.two_ne_zero <| ringChar_ne_two W
  have hy₀ : l * ξ + m ≠ 0 := by
    have hΔ := W.isUnit_Δ.ne_zero
    rw [Δ_of_isCharNeTwoNF W] at hΔ
    contrapose! hΔ

    linear_combination
      (((288 * W.a₄ - 96 * W.a₂ ^ 2) * ξ + (240 * W.a₂ * W.a₄ - 64 * W.a₂ ^ 3 - 432 * W.a₆)) *
          ((l * ξ + m) * hΔ + ξ ^ 2 * H₂ - ξ * H₁ + H₀))
        + (((32 * W.a₂ ^ 2 - 96 * W.a₄) * ξ ^ 2
            + (32 * W.a₂ ^ 3 - 112 * W.a₂ * W.a₄ + 144 * W.a₆) * ξ
            + (16 * W.a₂ ^ 2 * W.a₄ - 64 * W.a₄ ^ 2 + 48 * W.a₂ * W.a₆)) *
          (2 * l * hΔ + 2 * ξ * H₂ - H₁))
  have hy : l * ξ + m ≠ W.negY ξ (l * ξ + m) := by
    rw [negY_of_isCharNeTwoNF]
    grind
  have hsl : W.slope ξ ξ (l * ξ + m) (l * ξ + m) = l := by
    simp only [slope_of_Y_ne rfl hy, a₁_of_isCharNeTwoNF, zero_mul, sub_zero,
      negY_of_isCharNeTwoNF, sub_neg_eq_add, ← two_mul]
    rw [mul_comm] at hy₀
    field_simp
    grobner
  have heq : W.Equation ξ (l * ξ + m) := by
    rw [equation_iff_eval_f_eq_sq, eval_f]
    linear_combination ξ ^ 2 * H₂ - ξ * H₁ + H₀
  let P : W.Point := .some ξ (l * ξ + m) <| equation_iff_nonsingular.mp heq
  suffices .some x y h = 2 • P ∨ .some x y h = 2 • (-P) from this.casesOn (⟨_, ·⟩) (⟨_, ·⟩)
  simp only [smul_neg, P, two_smul, Point.add_self_of_Y_ne hy, ← Point.X_eq_iff, hsl, addX,
    a₁_of_isCharNeTwoNF, zero_mul, add_zero]
  linear_combination H₂

lemma exists_eq_two_smul_iff {x y : K} (h : W.Nonsingular x y) :
    (∃ P, Point.some x y h = 2 • P) ↔
      ∃ ξ l m, (X - C ξ) ^ 2 * (X - C x) = W.f - (C l * X + C m) ^ 2 := by
  refine ⟨fun ⟨P, hP⟩ ↦ exists_pol_of_eq_two_smul h hP, fun ⟨ξ, l, m, H⟩ ↦ ?_⟩
  have H' : X ^ 3 - C (x + 2 * ξ) * X ^ 2 + C (2 * x * ξ + ξ ^ 2) * X - C (x * ξ ^ 2) =
      X ^ 3 - C (l ^ 2 - W.a₂) * X ^ 2 + C (W.a₄ - 2 * l * m) * X - C (-W.a₆ + m ^ 2) := by
    simp only [f] at H
    convert H using 1 <;> { simp only [C_eq_algebraMap]; algebra }
  replace H' n := congrArg (fun p ↦ p.coeff n) H'
  simp only [coeff_sub, coeff_add, coeff_X_pow, coeff_C_mul_X_pow, coeff_C_mul_X, coeff_C] at H'
  exact exists_eq_two_smul_of_identities h (by simpa using congrArg (-·) (H' 2))
    (by simpa using H' 1) (by simpa using congrArg (-·) (H' 0))

lemma exists_eq_two_smul_iff' {x y : K} (h : W.Nonsingular x y) :
    (∃ P, Point.some x y h = 2 • P) ↔
      ∃ ξ l m, AdjoinRoot.mk W.f ((X - C ξ) ^ 2 * (X - C x)) =
        AdjoinRoot.mk W.f (-(C l * X + C m) ^ 2) := by
  rw [exists_eq_two_smul_iff]
  refine ⟨fun ⟨ξ, l, m, H⟩ ↦ ⟨ξ, l, m, ?_⟩, fun ⟨ξ, l, m, H⟩ ↦ ⟨ξ, l, m, ?_⟩⟩
  · rw [H, map_sub, sub_eq_add_neg, map_neg, add_eq_right]
    simp
  · rw [AdjoinRoot.mk_eq_mk, sub_neg_eq_add] at H
    have hmon : ((X - C ξ) ^ 2 * (X - C x) + (C l * X + C m) ^ 2).Monic := by monicity!
    have hf := eq_of_dvd_of_natDegree_le_of_leadingCoeff H
      (by rw [natDegree_f]; compute_degree!) (by rw [W.monic_f.leadingCoeff, hmon.leadingCoeff])
    linear_combination -hf

section kernel

variable {x y : K} (h : W.Nonsingular x y)

include h

private lemma eq_two_smul_of_μ_eq_one_of_ne (hμ : (μ <| .ofAdd <| .some x y h) = 1)
    (hx : W.f.eval x ≠ 0) : ∃ P : W.Point, .some x y h = 2 • P := by
  rw [exists_eq_two_smul_iff']
  rw [μ_apply, μ₀_some, μX_of_eval_f_ne_zero hx, Units.modPow.unit_eq_one_iff] at hμ
  obtain ⟨z, hz⟩ := hμ
  obtain ⟨r, s, t, hrst⟩ := W.exists_mk_eq z
  rw [hrst] at hz
  have hr : r ≠ 0 := by
    intro rfl
    simp only [map_zero, zero_mul, zero_add, ← map_pow] at hz
    rw [AdjoinRoot.mk_eq_mk_iff_of_degree_lt W.monic_f
      (W.degree_lt_degree_f (by compute_degree!))
      (W.degree_lt_degree_f (by compute_degree!))] at hz
    apply_fun natDegree at hz
    have hd : (C x - X).natDegree = 1 := by compute_degree!
    rw [natDegree_pow, hd] at hz
    lia
  obtain ⟨ξ, l, m, H⟩ := W.exists_X_sub_C_mul_eq r s t hr
  rw [← map_mul] at H
  refine ⟨ξ, l, m, ?_⟩
  apply_fun (fun p ↦ AdjoinRoot.mk W.f (X - C ξ) ^ 2 * p) at hz
  rw [← neg_inj, eq_comm, ← map_pow, ← map_mul, ← map_neg] at hz
  conv_rhs at hz => rw [← map_pow, ← map_mul, ← mul_pow, map_pow, H, ← map_pow, ← map_neg]
  convert hz
  ring

private lemma eq_two_smul_of_μ_eq_one_of_eq (hμ : (μ <| .ofAdd <| .some x y h) = 1)
    (hx : W.f.eval x = 0) : ∃ P : W.Point, .some x y h = 2 • P := by
  rw [exists_eq_two_smul_iff']
  rw [μ_apply, μ₀_some, μX_of_eval_f_eq_zero hx, Units.modPow.unit_eq_one_iff] at hμ
  obtain ⟨z, hz⟩ := hμ
  obtain ⟨p, hp⟩ := AdjoinRoot.mk_surjective z
  obtain ⟨r, s, hrs⟩ := W.exists_mk_eq' (AdjoinRoot.mk (W.fCofactor x) p)
  rw [← hp, ← map_pow, AdjoinRoot.mk_eq_mk] at hz
  have hdvd : W.fCofactor x ∣ W.f := ⟨X - C x, W.f_eq_mul_of_eval_eq_zero hx⟩
  have hz' : AdjoinRoot.mk (W.fCofactor x) (p ^ 2) =
      AdjoinRoot.mk (W.fCofactor x) (C x - X + W.fCofactor x) :=
    AdjoinRoot.mk_eq_mk.mpr <| hdvd.trans hz
  rw [map_pow, hrs, map_add _ _ (fCofactor ..), AdjoinRoot.mk_self, add_zero] at hz'
  have hr₀ : r ≠ 0 := by
    intro rfl
    rw [map_zero, zero_mul, zero_add, ← map_pow,
      AdjoinRoot.mk_eq_mk_iff_of_degree_lt (W.monic_fCofactor x)
        (W.degree_lt_degree_fCofactor x (by compute_degree!))
        (W.degree_lt_degree_fCofactor x (by compute_degree!))] at hz'
    apply_fun natDegree at hz'
    have hd : (C x - X).natDegree = 1 := by compute_degree!
    rw [natDegree_pow, hd] at hz'
    lia
  rw [← map_pow, AdjoinRoot.mk_eq_mk] at hz'
  exact ⟨-s / r, 1 / r, -x / r, AdjoinRoot.mk_eq_mk.mpr (W.f_dvd_of_fCofactor_dvd hx hr₀ hz')⟩

lemma eq_two_smul_of_μ_eq_one (hμ : (μ <| .ofAdd <| .some x y h) = 1) :
    ∃ P : W.Point, .some x y h = 2 • P := by
  rcases eq_or_ne (W.f.eval x) 0 with hx | hx
  · exact eq_two_smul_of_μ_eq_one_of_eq h hμ hx
  · exact eq_two_smul_of_μ_eq_one_of_ne h hμ hx

end kernel

lemma ker_μ_eq : (μ (W := W)).ker = (nsmulAddMonoidHom 2).range.toSubgroup := by
  ext P'
  obtain ⟨P, rfl⟩ := Multiplicative.ofAdd.surjective P'
  rw [MonoidHom.mem_ker, μ_apply, Multiplicative.mem_toSubgroup, toAdd_ofAdd,
    AddMonoidHom.mem_range]
  simp only [nsmulAddMonoidHom_apply]
  constructor
  · match P with
    | 0 => exact fun _ ↦ ⟨0, by simp⟩
    | .some x y h => exact fun hμ ↦ (eq_two_smul_of_μ_eq_one h hμ).imp fun Q hQ ↦ hQ.symm
  · rintro ⟨Q, rfl⟩
    exact μ₀_two_nsmul Q

lemma finite_index_range_nsmulAddMonoidHom_two_iff :
    (nsmulAddMonoidHom (α := W.Point) 2).range.FiniteIndex ↔ Finite (μ (W := W)).range := by
  rw [← AddSubgroup.finiteIndex_toSubgroup_iff, ← ker_μ_eq,
    Equiv.finite_iff (QuotientGroup.quotientKerEquivRange (μ (W := W))).symm.toEquiv]
  exact Subgroup.finiteIndex_iff_finite_quotient

lemma two_nsmul_some_eq_zero {x : K} (hx : W.f.eval x = 0) :
    (2 : ℕ) • (Point.some _ _ (W.nonsingular_of_eval_f_eq_zero hx) : W.Point) = 0 := by
  rw [two_nsmul, add_eq_zero_iff_eq_neg, Point.neg_some, Point.some.injEq]
  refine ⟨rfl, ?_⟩
  rw [negY_of_isCharNeTwoNF, neg_zero]

lemma y_eq_zero_of_two_nsmul_eq_zero {x y : K} (h : W.Nonsingular x y)
    (h2 : (2 : ℕ) • (Point.some _ _ h : W.Point) = 0) :
    y = 0 := by
  have h20 : (2 : K) ≠ 0 := Ring.two_ne_zero <| ringChar_ne_two W
  rw [two_nsmul, add_eq_zero_iff_eq_neg, Point.neg_some, Point.some.injEq] at h2
  have hy : 2 * y = 0 := by linear_combination h2.2.trans (negY_of_isCharNeTwoNF ..)
  rcases mul_eq_zero.mp hy with h' | h'
  · exact absurd h' h20
  · exact h'

theorem card_ker_nsmul_two :
    Nat.card (nsmulAddMonoidHom (α := W.Point) 2).ker =
      Nat.card {x : K // W.f.eval x = 0} + 1 := by
  have hfin : Finite {x : K | W.f.eval x = 0} :=
    Set.Finite.to_subtype (Polynomial.finite_setOfPred_isRoot W.f_ne_zero)
  set pt : {x : K | W.f.eval x = 0} → W.Point :=
    fun x ↦ Point.some _ _ (W.nonsingular_of_eval_f_eq_zero x.2)
  have hinj : Function.Injective pt := by
    intro a b hab
    exact Subtype.ext ((Point.some.injEq _ _ _ _ _ _).mp hab).1

  have hset : ((nsmulAddMonoidHom (α := W.Point) 2).ker : Set W.Point) =
      insert 0 (Set.range pt) := by
    ext P
    constructor
    · intro hP
      induction P with
      | zero => exact Set.mem_insert _ _
      | some x y h =>
        have hy := W.y_eq_zero_of_two_nsmul_eq_zero h hP
        subst hy
        have hx : W.f.eval x = 0 := by
          have := (W.equation_iff_eval_f_eq_sq x 0).mp h.1
          simpa using this
        exact Set.mem_insert_of_mem _ ⟨⟨x, hx⟩, rfl⟩
    · intro hP
      rcases Set.mem_insert_iff.mp hP with rfl | ⟨x, rfl⟩
      · exact zero_mem _
      · exact W.two_nsmul_some_eq_zero x.2
  calc Nat.card (nsmulAddMonoidHom (α := W.Point) 2).ker
      = ((nsmulAddMonoidHom (α := W.Point) 2).ker : Set W.Point).ncard :=
        Nat.card_coe_set_eq _
    _ = (insert 0 (Set.range pt)).ncard := by rw [hset]
    _ = (Set.range pt).ncard + 1 :=
        Set.ncard_insert_of_notMem (by intro ⟨x, hx⟩; exact Point.some_ne_zero _ hx)
    _ = Nat.card {x : K // W.f.eval x = 0} + 1 := by
        rw [← Nat.card_coe_set_eq, Nat.card_range_of_injective hinj]
        rfl

section Step5

noncomputable def normM : W.M →* Units.modPow K 2 :=
  Units.modPow.map (Algebra.norm K) 2

lemma normM_μX_eq_one {x y : K} (h : W.Equation x y) : W.normM (W.μX x) = 1 := by
  rcases eq_or_ne (W.f.eval x) 0 with hx | hx
  · rw [μX_of_eval_f_eq_zero hx, normM, Units.modPow.map_unit, Units.modPow.unit_eq_one_iff]
    exact ⟨3 * x ^ 2 + 2 * W.a₂ * x + W.a₄, (W.norm_mk_C_sub_X_add_fCofactor hx).symm⟩
  · rw [μX_of_eval_f_ne_zero hx, normM, Units.modPow.map_unit, Units.modPow.unit_eq_one_iff]
    exact ⟨y, by rw [W.norm_mk_C_sub_X, (equation_iff_eval_f_eq_sq W x y).mp h]⟩

@[simp]
lemma normM_μ₀_eq_one (P : W.Point) : W.normM (W.μ₀ P) = 1 := by
  match P with
  | 0 => simp
  | .some x y h => exact normM_μX_eq_one h.1

lemma range_μ_le_ker_normM : (μ (W := W)).range ≤ (normM (W := W)).ker := by
  rintro _ ⟨P, rfl⟩
  obtain ⟨P, rfl⟩ := Multiplicative.ofAdd.surjective P
  rw [MonoidHom.mem_ker, μ_apply]
  exact normM_μ₀_eq_one P

end Step5

end WeierstrassCurve.Affine

section Cubic

open Polynomial

variable {L Γ : Type*} [CommRing L] [Nontrivial L] [LinearOrderedCommGroupWithZero Γ]
  (ν : Valuation L Γ) {t a b c : L}

private lemma cubic_coeff_le_one (ha : ν a ≤ 1) (hb : ν b ≤ 1) (hc : ν c ≤ 1) :
    ∀ i < (X ^ 3 + C a * X ^ 2 + C b * X + C c).natDegree,
      ν ((X ^ 3 + C a * X ^ 2 + C b * X + C c).coeff i) ≤ 1 := by
  have hdeg : (X ^ 3 + C a * X ^ 2 + C b * X + C c).natDegree = 3 := by compute_degree!
  intro i hi
  rw [hdeg] at hi
  interval_cases i <;> simp [ha, hb, hc]

private lemma Valuation.map_cubic_of_one_lt (ha : ν a ≤ 1) (hb : ν b ≤ 1) (hc : ν c ≤ 1)
    (ht : 1 < ν t) :
    ν (t ^ 3 + a * t ^ 2 + b * t + c) = ν t ^ 3 := by
  have hp : (X ^ 3 + C a * X ^ 2 + C b * X + C c).Monic := by monicity!
  have hdeg : (X ^ 3 + C a * X ^ 2 + C b * X + C c).natDegree = 3 := by compute_degree!
  have h := ν.map_eval_eq_of_one_lt hp (cubic_coeff_le_one ν ha hb hc) ht
  rw [hdeg] at h
  simpa using h

private lemma Valuation.le_one_of_root_cubic (ha : ν a ≤ 1) (hb : ν b ≤ 1) (hc : ν c ≤ 1)
    (heq : t ^ 3 + a * t ^ 2 + b * t + c = 0) :
    ν t ≤ 1 := by
  have hp : (X ^ 3 + C a * X ^ 2 + C b * X + C c).Monic := by monicity!
  have hdeg : (X ^ 3 + C a * X ^ 2 + C b * X + C c).natDegree = 3 := by compute_degree!
  refine ν.le_one_of_root_monic hp (cubic_coeff_le_one ν ha hb hc) (by rw [hdeg]; norm_num) ?_
  simpa using heq

end Cubic

namespace WeierstrassCurve.Affine

open IsDedekindDomain Polynomial UniqueFactorizationMonoid

variable {K : Type*} [Field K] (W : Affine K)


def badPrimes (R : Type*) [CommRing R] [IsDedekindDomain R] [Algebra R K] [IsFractionRing R K] :
    Set (HeightOneSpectrum R) :=
  {v | v.valuation K 2 ≠ 1} ∪ {v | v.valuation K W.Δ ≠ 1} ∪ HeightOneSpectrum.Support R W.a₂ ∪
    HeightOneSpectrum.Support R W.a₄ ∪ HeightOneSpectrum.Support R W.a₆

lemma finite_badPrimes (R : Type*) [CommRing R] [IsDedekindDomain R] [Algebra R K]
    [IsFractionRing R K] [W.IsElliptic] [W.IsCharNeTwoNF] : (W.badPrimes R).Finite :=
  have h2 : (2 : K) ≠ 0 := Ring.two_ne_zero (ringChar_ne_two W)
  ((((HeightOneSpectrum.finite_setOf_valuation_ne_one h2).union
    (HeightOneSpectrum.finite_setOf_valuation_ne_one W.isUnit_Δ.ne_zero)).union
      (HeightOneSpectrum.Support.finite R W.a₂)).union
        (HeightOneSpectrum.Support.finite R W.a₄)).union
          (HeightOneSpectrum.Support.finite R W.a₆)

open WithZero in

def discBadPrimes (R : Type*) [CommRing R] [IsDedekindDomain R] [Algebra R K]
    [IsFractionRing R K] : Set (HeightOneSpectrum R) :=
  {v | ¬ exp (-1 : ℤ) ≤ v.valuation K W.f.discr} ∪ HeightOneSpectrum.Support R W.a₂ ∪
    HeightOneSpectrum.Support R W.a₄ ∪ HeightOneSpectrum.Support R W.a₆

def badPrimes₂ (R : Type*) [CommRing R] [IsDedekindDomain R] [Algebra R K]
    [IsFractionRing R K] : Set (HeightOneSpectrum R) :=
  W.discBadPrimes R ∪ {v | v.valuation K 2 ≠ 1}

open WithZero in

lemma finite_discBadPrimes (R : Type*) [CommRing R] [IsDedekindDomain R] [Algebra R K]
    [IsFractionRing R K] [W.IsElliptic] [W.IsCharNeTwoNF] : (W.discBadPrimes R).Finite :=
  have h : {v : HeightOneSpectrum R | ¬ exp (-1 : ℤ) ≤ v.valuation K W.f.discr} ⊆
      {v | v.valuation K W.f.discr ≠ 1} := fun v hv he ↦
    hv ((le_of_le_of_eq (exp_le_exp.mpr (by lia)) exp_zero).trans he.ge)
  ((((HeightOneSpectrum.finite_setOf_valuation_ne_one W.discr_f_ne_zero).subset h).union
    (HeightOneSpectrum.Support.finite R W.a₂)).union
      (HeightOneSpectrum.Support.finite R W.a₄)).union
        (HeightOneSpectrum.Support.finite R W.a₆)

lemma finite_badPrimes₂ (R : Type*) [CommRing R] [IsDedekindDomain R] [Algebra R K]
    [IsFractionRing R K] [W.IsElliptic] [W.IsCharNeTwoNF] : (W.badPrimes₂ R).Finite :=
  (W.finite_discBadPrimes R).union <|
    HeightOneSpectrum.finite_setOf_valuation_ne_one <| Ring.two_ne_zero (ringChar_ne_two W)

lemma normM_neg_one : W.normM (QuotientGroup.mk (-1 : W.Aˣ)) = QuotientGroup.mk (-1 : Kˣ) := by
  have hnorm : Algebra.norm K (-1 : W.A) = -1 := by
    rw [show (-1 : W.A) = algebraMap K W.A (-1) by simp, Algebra.norm_algebraMap, W.finrank_A]
    norm_num
  rw [normM, Units.modPow.map_mk]
  congr 1
  ext
  rw [Units.coe_map]
  simpa using hnorm

lemma normM_neg_one_ne_one (h : ¬ IsSquare (-1 : K)) :
    W.normM (QuotientGroup.mk (-1 : W.Aˣ)) ≠ 1 := by
  rw [W.normM_neg_one, Ne, Units.modPow.mk_eq_one_iff_isSquare]
  simpa using h

open WithZero in

lemma discBadPrimes_eq_empty (R : Type*) [CommRing R] [IsDedekindDomain R] [Algebra R K]
    [IsFractionRing R K] (ha₂ : ∀ v : HeightOneSpectrum R, v.valuation K W.a₂ ≤ 1)
    (ha₄ : ∀ v : HeightOneSpectrum R, v.valuation K W.a₄ ≤ 1)
    (ha₆ : ∀ v : HeightOneSpectrum R, v.valuation K W.a₆ ≤ 1)
    (hd : ∀ v : HeightOneSpectrum R, exp (-1 : ℤ) ≤ v.valuation K W.f.discr) :
    W.discBadPrimes R = ∅ := by
  rw [discBadPrimes, Set.eq_empty_iff_forall_notMem]
  rintro v (((hv | hv) | hv) | hv) <;>
    simp only [Set.mem_ofPred_eq, HeightOneSpectrum.Support, Set.mem_ofPred_eq] at hv
  exacts [hv (hd v), absurd hv (not_lt.mpr (ha₂ v)), absurd hv (not_lt.mpr (ha₄ v)),
    absurd hv (not_lt.mpr (ha₆ v))]

lemma discBadPrimes_eq_empty_of_squarefree (R : Type*) [CommRing R] [IsDedekindDomain R]
    [Algebra R K] [IsFractionRing R K] [IsPrincipalIdealRing R]
    (ha₂ : W.a₂ ∈ (algebraMap R K).range) (ha₄ : W.a₄ ∈ (algebraMap R K).range)
    (ha₆ : W.a₆ ∈ (algebraMap R K).range) {δ : R} (hδ : algebraMap R K δ = W.f.discr)
    (hsq : Squarefree δ) :
    W.discBadPrimes R = ∅ := by
  obtain ⟨a₂, ha₂⟩ := ha₂
  obtain ⟨a₄, ha₄⟩ := ha₄
  obtain ⟨a₆, ha₆⟩ := ha₆
  refine W.discBadPrimes_eq_empty R (fun v ↦ ?_) (fun v ↦ ?_) (fun v ↦ ?_) (fun v ↦ ?_)
  · rw [← ha₂]; exact v.valuation_le_one a₂
  · rw [← ha₄]; exact v.valuation_le_one a₄
  · rw [← ha₆]; exact v.valuation_le_one a₆
  · rw [← hδ]
    exact v.exp_neg_one_le_valuation_algebraMap (v.notMem_pow_two_of_squarefree hsq)

section BadPrimes

variable (R : Type*) [CommRing R] [IsDedekindDomain R] [Algebra R K] [IsFractionRing R K]
  {v : HeightOneSpectrum R}

lemma valuation_a₂_le_one_of_notMem_badPrimes (hv : v ∉ W.badPrimes R) :
    v.valuation K W.a₂ ≤ 1 :=
  not_lt.mp fun hlt ↦ hv (.inl (.inl (.inr hlt)))

lemma valuation_a₄_le_one_of_notMem_badPrimes (hv : v ∉ W.badPrimes R) :
    v.valuation K W.a₄ ≤ 1 :=
  not_lt.mp fun hlt ↦ hv (.inl (.inr hlt))

lemma valuation_a₆_le_one_of_notMem_badPrimes (hv : v ∉ W.badPrimes R) :
    v.valuation K W.a₆ ≤ 1 :=
  not_lt.mp fun hlt ↦ hv (.inr hlt)

lemma valuation_Δ_eq_one_of_notMem_badPrimes (hv : v ∉ W.badPrimes R) :
    v.valuation K W.Δ = 1 :=
  not_not.mp fun hne ↦ hv (.inl (.inl (.inl (.inr hne))))

lemma valuation_two_eq_one_of_notMem_badPrimes (hv : v ∉ W.badPrimes R) :
    v.valuation K 2 = 1 :=
  not_not.mp fun hne ↦ hv (.inl (.inl (.inl (.inl hne))))

lemma valuation_discr_eq_one_of_notMem_badPrimes [W.IsCharNeTwoNF] (hv : v ∉ W.badPrimes R) :
    v.valuation K W.f.discr = 1 := by
  have h16 : v.valuation K 16 = 1 := by
    rw [show (16 : K) = 2 ^ 4 by norm_num, map_pow,
      W.valuation_two_eq_one_of_notMem_badPrimes R hv, one_pow]
  have hΔ := W.valuation_Δ_eq_one_of_notMem_badPrimes R hv
  rwa [W.Δ_eq_discr_f, map_mul, h16, one_mul] at hΔ

open WithZero in
lemma exp_neg_one_le_valuation_discr_of_notMem_discBadPrimes (hv : v ∉ W.discBadPrimes R) :
    exp (-1 : ℤ) ≤ v.valuation K W.f.discr :=
  not_not.mp fun hne ↦ hv (.inl (.inl (.inl hne)))

lemma valuation_a₂_le_one_of_notMem_discBadPrimes (hv : v ∉ W.discBadPrimes R) :
    v.valuation K W.a₂ ≤ 1 :=
  not_lt.mp fun hlt ↦ hv (.inl (.inl (.inr hlt)))

lemma valuation_a₄_le_one_of_notMem_discBadPrimes (hv : v ∉ W.discBadPrimes R) :
    v.valuation K W.a₄ ≤ 1 :=
  not_lt.mp fun hlt ↦ hv (.inl (.inr hlt))

lemma valuation_a₆_le_one_of_notMem_discBadPrimes (hv : v ∉ W.discBadPrimes R) :
    v.valuation K W.a₆ ≤ 1 :=
  not_lt.mp fun hlt ↦ hv (.inr hlt)

lemma notMem_discBadPrimes_of_notMem_badPrimes₂ (hv : v ∉ W.badPrimes₂ R) :
    v ∉ W.discBadPrimes R :=
  fun h ↦ hv (.inl h)

lemma valuation_two_eq_one_of_notMem_badPrimes₂ (hv : v ∉ W.badPrimes₂ R) :
    v.valuation K 2 = 1 :=
  not_not.mp fun hne ↦ hv (.inr hne)

lemma two_notMem_asIdeal_of_notMem_badPrimes₂ (hv : v ∉ W.badPrimes₂ R) :
    (2 : R) ∉ v.asIdeal := by
  have h := W.valuation_two_eq_one_of_notMem_badPrimes₂ R hv
  rw [← map_ofNat (algebraMap R K) 2] at h
  exact v.valuation_eq_one_iff_notMem.mp h

lemma discBadPrimes_subset_badPrimes₂ : W.discBadPrimes R ⊆ W.badPrimes₂ R :=
  Set.subset_union_left

open WithZero in

lemma badPrimes₂_subset_badPrimes [W.IsCharNeTwoNF] : W.badPrimes₂ R ⊆ W.badPrimes R := by
  refine fun v hv ↦ by_contra fun hb ↦ ?_
  rcases hv with (((hd | h) | h) | h) | h2
  · exact hd <| (le_of_le_of_eq (exp_le_exp.mpr (by lia)) exp_zero).trans
      (W.valuation_discr_eq_one_of_notMem_badPrimes R hb).ge
  · exact hb (.inl (.inl (.inr h)))
  · exact hb (.inl (.inr h))
  · exact hb (.inr h)
  · exact hb (.inl (.inl (.inl (.inl h2))))

end BadPrimes

section DerivativeUnit

lemma valuation_discr_le_one {Γ : Type*} [LinearOrderedCommGroupWithZero Γ] (ν : Valuation K Γ)
    (ha₂ : ν W.a₂ ≤ 1) (ha₄ : ν W.a₄ ≤ 1) (ha₆ : ν W.a₆ ≤ 1) : ν W.f.discr ≤ 1 := by
  have h : W.a₂ ^ 2 * W.a₄ ^ 2 - 4 * W.a₄ ^ 3 - 4 * W.a₂ ^ 3 * W.a₆ - 27 * W.a₆ ^ 2
      + 18 * W.a₂ * W.a₄ * W.a₆ ∈ ν.integer :=
    add_mem (sub_mem (sub_mem (sub_mem (mul_mem (pow_mem ha₂ 2) (pow_mem ha₄ 2))
      (mul_mem (ofNat_mem _ 4) (pow_mem ha₄ 3))) (mul_mem (mul_mem (ofNat_mem _ 4)
        (pow_mem ha₂ 3)) ha₆)) (mul_mem (ofNat_mem _ 27) (pow_mem ha₆ 2)))
      (mul_mem (mul_mem (mul_mem (ofNat_mem _ 18) ha₂) ha₄) ha₆)
  rw [W.discr_f]
  exact h

open WithZero in
private lemma eq_one_of_le_one_of_exp_neg_one_le_sq {t : ℤᵐ⁰} (h1 : t ≤ 1)
    (h2 : exp (-1) ≤ t ^ 2) : t = 1 := by
  have ht0 : t ≠ 0 := by
    rintro rfl
    simp at h2
  rw [← exp_log ht0] at h1 h2 ⊢
  rw [← exp_nsmul, two_nsmul] at h2
  rw [← exp_zero] at h1
  rw [exp_eq_one]
  have h1' := exp_le_exp.mp h1
  have h2' := exp_le_exp.mp h2
  lia

open WithZero in

lemma valuation_deriv_eval_eq_one (ν : Valuation K ℤᵐ⁰) {x : K} (hx : W.f.eval x = 0)
    (ha₂ : ν W.a₂ ≤ 1) (ha₄ : ν W.a₄ ≤ 1) (ha₆ : ν W.a₆ ≤ 1)
    (hd : exp (-1) ≤ ν W.f.discr) :
    ν (3 * x ^ 2 + 2 * W.a₂ * x + W.a₄) = 1 := by
  have hx1 : ν x ≤ 1 := by
    rw [eval_f] at hx
    exact ν.le_one_of_root_cubic ha₂ ha₄ ha₆ hx
  have hfx : 3 * x ^ 2 + 2 * W.a₂ * x + W.a₄ ∈ ν.integer :=
    add_mem (add_mem (mul_mem (ofNat_mem _ 3) (pow_mem hx1 2))
      (mul_mem (mul_mem (ofNat_mem _ 2) ha₂) hx1)) ha₄
  have hcd' : (x + W.a₂) ^ 2 - 4 * (x ^ 2 + W.a₂ * x + W.a₄) ∈ ν.integer :=
    sub_mem (pow_mem (add_mem hx1 ha₂) 2) (mul_mem (ofNat_mem _ 4)
      (add_mem (add_mem (pow_mem hx1 2) (mul_mem ha₂ hx1)) ha₄))
  have hcd : ν (W.fCofactor x).discr ≤ 1 := by rw [W.discr_fCofactor x]; exact hcd'
  rw [W.discr_f_eq_discr_fCofactor_mul_sq hx, map_mul, map_pow] at hd
  exact eq_one_of_le_one_of_exp_neg_one_le_sq hfx (hd.trans (mul_le_of_le_one_left' hcd))

end DerivativeUnit

section RingOfIntegers

variable (R : Type*) [CommRing R] [IsDedekindDomain R] [Algebra R K]
  [IsFractionRing R K]

noncomputable abbrev ringOfIntegersFactor (p : W.f.Factors) : Type _ :=
  integralClosure R ((AdjoinRoot (p : K[X])))

instance isDedekindDomain_ringOfIntegersFactor [W.IsElliptic] [W.IsCharNeTwoNF] (p : W.f.Factors) :
    IsDedekindDomain (W.ringOfIntegersFactor R p) :=
  have := AdjoinRoot.isSeparable_of_separable (separable_f W) p
  IsIntegralClosure.isDedekindDomain R K ((AdjoinRoot (p : K[X]))) _

instance isFractionRing_ringOfIntegersFactor [W.IsElliptic] [W.IsCharNeTwoNF] (p : W.f.Factors) :
    IsFractionRing (W.ringOfIntegersFactor R p) ((AdjoinRoot (p : K[X]))) :=
  have := AdjoinRoot.isSeparable_of_separable (separable_f W) p
  IsIntegralClosure.isFractionRing_of_finite_extension R K ((AdjoinRoot (p : K[X]))) _

instance instIsTorsionFreeRingOfIntegersFactor (p : W.f.Factors) :
    Module.IsTorsionFree R (W.ringOfIntegersFactor R p) := by
  rw [Module.isTorsionFree_iff_algebraMap_injective]
  have hinj : Function.Injective (algebraMap R ((AdjoinRoot (p : K[X])))) := by
    rw [IsScalarTower.algebraMap_eq R K ((AdjoinRoot (p : K[X])))]
    exact ((algebraMap K (AdjoinRoot (p : K[X])))).injective.comp (IsFractionRing.injective R K)
  exact fun a b hab ↦ hinj (congrArg Subtype.val hab)

lemma valuation_algebraMap_eq [W.IsElliptic] [W.IsCharNeTwoNF] (p : W.f.Factors)
    (w : HeightOneSpectrum (W.ringOfIntegersFactor R p)) (z : K) :
    (w.below R).valuation K z ^ ((w.below R).asIdeal.ramificationIdx' w.asIdeal) =
      w.valuation ((AdjoinRoot (p : K[X]))) ((algebraMap K (AdjoinRoot (p : K[X]))) z) :=
  HeightOneSpectrum.valuation_liesOver _ _ _ z

lemma valuation_algebraMap_le_one [W.IsElliptic] [W.IsCharNeTwoNF] (p : W.f.Factors)
    (w : HeightOneSpectrum (W.ringOfIntegersFactor R p)) {z : K}
    (hz : (w.below R).valuation K z ≤ 1) :
    w.valuation ((AdjoinRoot (p : K[X]))) ((algebraMap K (AdjoinRoot (p : K[X]))) z) ≤ 1 := by
  rw [← W.valuation_algebraMap_eq R p w z]
  simpa using pow_le_pow_left' hz _

lemma below_notMem_of_notMem_primesAbove [W.IsElliptic] [W.IsCharNeTwoNF] (p : W.f.Factors)
    {S : Set (HeightOneSpectrum R)} {w : HeightOneSpectrum (W.ringOfIntegersFactor R p)}
    (hw : w ∉ HeightOneSpectrum.primesAbove R (W.ringOfIntegersFactor R p) S) : w.below R ∉ S :=
  fun hv ↦ hw ((HeightOneSpectrum.mem_primesAbove_iff R _ _ w).mpr hv)

lemma root_cubic_eq_zero (p : W.f.Factors) :
    (AdjoinRoot.root (p : K[X])) ^ 3 + (algebraMap K (AdjoinRoot (p : K[X]))) W.a₂ * (AdjoinRoot.root (p : K[X])) ^ 2 + (algebraMap K (AdjoinRoot (p : K[X]))) W.a₄ * (AdjoinRoot.root (p : K[X])) + (algebraMap K (AdjoinRoot (p : K[X]))) W.a₆ = 0 := by
  have hz : AdjoinRoot.mk (p : K[X]) W.f = 0 :=
    AdjoinRoot.mk_eq_zero.mpr p.dvd
  simpa [f, AdjoinRoot.algebraMap_eq] using hz

lemma deriv_root_mul_eq_discr_f (p : W.f.Factors) :
    (3 * (AdjoinRoot.root (p : K[X])) ^ 2 + 2 * (algebraMap K (AdjoinRoot (p : K[X]))) W.a₂ * (AdjoinRoot.root (p : K[X])) + (algebraMap K (AdjoinRoot (p : K[X]))) W.a₄)
        * ((2 * (algebraMap K (AdjoinRoot (p : K[X]))) W.a₂ ^ 2 - 6 * (algebraMap K (AdjoinRoot (p : K[X]))) W.a₄) * (AdjoinRoot.root (p : K[X])) ^ 2
          + (2 * (algebraMap K (AdjoinRoot (p : K[X]))) W.a₂ ^ 3 - 7 * (algebraMap K (AdjoinRoot (p : K[X]))) W.a₂ * (algebraMap K (AdjoinRoot (p : K[X]))) W.a₄ + 9 * (algebraMap K (AdjoinRoot (p : K[X]))) W.a₆) * (AdjoinRoot.root (p : K[X]))
          + ((algebraMap K (AdjoinRoot (p : K[X]))) W.a₂ ^ 2 * (algebraMap K (AdjoinRoot (p : K[X]))) W.a₄ - 4 * (algebraMap K (AdjoinRoot (p : K[X]))) W.a₄ ^ 2 + 3 * (algebraMap K (AdjoinRoot (p : K[X]))) W.a₂ * (algebraMap K (AdjoinRoot (p : K[X]))) W.a₆)) =
      (algebraMap K (AdjoinRoot (p : K[X]))) W.f.discr := by
  have hd : (algebraMap K (AdjoinRoot (p : K[X]))) W.f.discr = (algebraMap K (AdjoinRoot (p : K[X]))) W.a₂ ^ 2 * (algebraMap K (AdjoinRoot (p : K[X]))) W.a₄ ^ 2 - 4 * (algebraMap K (AdjoinRoot (p : K[X]))) W.a₄ ^ 3
      - 4 * (algebraMap K (AdjoinRoot (p : K[X]))) W.a₂ ^ 3 * (algebraMap K (AdjoinRoot (p : K[X]))) W.a₆ - 27 * (algebraMap K (AdjoinRoot (p : K[X]))) W.a₆ ^ 2
      + 18 * (algebraMap K (AdjoinRoot (p : K[X]))) W.a₂ * (algebraMap K (AdjoinRoot (p : K[X]))) W.a₄ * (algebraMap K (AdjoinRoot (p : K[X]))) W.a₆ := by
    rw [W.discr_f]
    simp only [map_sub, map_add, map_mul, map_pow, map_ofNat]
  rw [hd]
  linear_combination (-(18 * (algebraMap K (AdjoinRoot (p : K[X]))) W.a₄ - 6 * (algebraMap K (AdjoinRoot (p : K[X]))) W.a₂ ^ 2) * (AdjoinRoot.root (p : K[X]))
    - (15 * (algebraMap K (AdjoinRoot (p : K[X]))) W.a₂ * (algebraMap K (AdjoinRoot (p : K[X]))) W.a₄ - 4 * (algebraMap K (AdjoinRoot (p : K[X]))) W.a₂ ^ 3 - 27 * (algebraMap K (AdjoinRoot (p : K[X]))) W.a₆)) * W.root_cubic_eq_zero p

lemma mk_fCofactor_eq (p : W.f.Factors) (x : K) :
    AdjoinRoot.mk (p : K[X]) (W.fCofactor x) =
      (AdjoinRoot.root (p : K[X])) ^ 2 + ((algebraMap K (AdjoinRoot (p : K[X]))) x + (algebraMap K (AdjoinRoot (p : K[X]))) W.a₂) * (AdjoinRoot.root (p : K[X])) + ((algebraMap K (AdjoinRoot (p : K[X]))) x ^ 2 + (algebraMap K (AdjoinRoot (p : K[X]))) W.a₂ * (algebraMap K (AdjoinRoot (p : K[X]))) x + (algebraMap K (AdjoinRoot (p : K[X]))) W.a₄) := by
  simp only [fCofactor, map_add, map_mul, map_pow, AdjoinRoot.mk_X, AdjoinRoot.mk_C,
    ← AdjoinRoot.algebraMap_eq]

variable [W.IsElliptic] [W.IsCharNeTwoNF] (p : W.f.Factors)
  {w : HeightOneSpectrum (W.ringOfIntegersFactor R p)}
  (ha₂ : (w.below R).valuation K W.a₂ ≤ 1) (ha₄ : (w.below R).valuation K W.a₄ ≤ 1)
  (ha₆ : (w.below R).valuation K W.a₆ ≤ 1) (hd : (w.below R).valuation K W.f.discr = 1)

  (hderiv : w.valuation (AdjoinRoot (p : K[X]))
    (3 * AdjoinRoot.root (p : K[X]) ^ 2
      + 2 * algebraMap K (AdjoinRoot (p : K[X])) W.a₂ * AdjoinRoot.root (p : K[X])
      + algebraMap K (AdjoinRoot (p : K[X])) W.a₄) = 1)

include ha₂ ha₄ ha₆ in

lemma valuation_root_le_one : w.valuation ((AdjoinRoot (p : K[X]))) ((AdjoinRoot.root (p : K[X]))) ≤ 1 :=
  Valuation.le_one_of_root_cubic _
    (W.valuation_algebraMap_le_one R p w ha₂)
    (W.valuation_algebraMap_le_one R p w ha₄)
    (W.valuation_algebraMap_le_one R p w ha₆)
    (W.root_cubic_eq_zero p)

lemma valuation_algebraMap_eq_one {z : K} (hz : (w.below R).valuation K z = 1) :
    w.valuation ((AdjoinRoot (p : K[X]))) ((algebraMap K (AdjoinRoot (p : K[X]))) z) = 1 := by
  rw [← W.valuation_algebraMap_eq R p w z, hz, one_pow]

include ha₂ ha₄ ha₆ in

lemma valuation_deriv_root_le_one :
    w.valuation ((AdjoinRoot (p : K[X]))) (3 * (AdjoinRoot.root (p : K[X])) ^ 2 + 2 * (algebraMap K (AdjoinRoot (p : K[X]))) W.a₂ * (AdjoinRoot.root (p : K[X])) + (algebraMap K (AdjoinRoot (p : K[X]))) W.a₄) ≤ 1 := by
  have ht := W.valuation_root_le_one R p ha₂ ha₄ ha₆
  have h : 3 * (AdjoinRoot.root (p : K[X])) ^ 2 + 2 * (algebraMap K (AdjoinRoot (p : K[X]))) W.a₂ * (AdjoinRoot.root (p : K[X])) + (algebraMap K (AdjoinRoot (p : K[X]))) W.a₄ ∈ (w.valuation ((AdjoinRoot (p : K[X])))).integer :=
    add_mem (add_mem (mul_mem (ofNat_mem _ 3) (pow_mem ht 2))
      (mul_mem (mul_mem (ofNat_mem _ 2) (W.valuation_algebraMap_le_one R p w ha₂)) ht))
      (W.valuation_algebraMap_le_one R p w ha₄)
  exact h

include ha₂ ha₄ ha₆ hd in

lemma valuation_deriv_root_eq_one :
    w.valuation ((AdjoinRoot (p : K[X]))) (3 * (AdjoinRoot.root (p : K[X])) ^ 2 + 2 * (algebraMap K (AdjoinRoot (p : K[X]))) W.a₂ * (AdjoinRoot.root (p : K[X])) + (algebraMap K (AdjoinRoot (p : K[X]))) W.a₄) = 1 := by
  set L := (AdjoinRoot (p : K[X]))
  set ν := w.valuation L
  set t := (AdjoinRoot.root (p : K[X]))
  set A₂ := algebraMap K L W.a₂
  set A := algebraMap K L W.a₄
  set B := algebraMap K L W.a₆
  have hA₂ : ν A₂ ≤ 1 := W.valuation_algebraMap_le_one R p w ha₂
  have hA : ν A ≤ 1 := W.valuation_algebraMap_le_one R p w ha₄
  have hB : ν B ≤ 1 := W.valuation_algebraMap_le_one R p w ha₆
  have ht : ν t ≤ 1 := W.valuation_root_le_one R p ha₂ ha₄ ha₆

  have hD : ν (3 * t ^ 2 + 2 * A₂ * t + A) ≤ 1 :=
    W.valuation_deriv_root_le_one R p ha₂ ha₄ ha₆
  have hC : (2 * A₂ ^ 2 - 6 * A) * t ^ 2 + (2 * A₂ ^ 3 - 7 * A₂ * A + 9 * B) * t
      + (A₂ ^ 2 * A - 4 * A ^ 2 + 3 * A₂ * B) ∈ ν.integer := by
    refine add_mem (add_mem (mul_mem ?_ (pow_mem ht 2)) (mul_mem ?_ ht)) ?_
    · exact sub_mem (mul_mem (ofNat_mem _ 2) (pow_mem hA₂ 2)) (mul_mem (ofNat_mem _ 6) hA)
    · exact add_mem (sub_mem (mul_mem (ofNat_mem _ 2) (pow_mem hA₂ 3))
        (mul_mem (mul_mem (ofNat_mem _ 7) hA₂) hA)) (mul_mem (ofNat_mem _ 9) hB)
    · exact add_mem (sub_mem (mul_mem (pow_mem hA₂ 2) hA)
        (mul_mem (ofNat_mem _ 4) (pow_mem hA 2))) (mul_mem (mul_mem (ofNat_mem _ 3) hA₂) hB)
  refine ν.eq_one_of_mul_eq_one hD hC ?_
  rw [deriv_root_mul_eq_discr_f]
  exact W.valuation_algebraMap_eq_one R p hd

include ha₂ ha₄ ha₆ hderiv in

lemma valuation_cofactor_eq_one {x : K}
    (hx : w.valuation ((AdjoinRoot (p : K[X]))) ((algebraMap K (AdjoinRoot (p : K[X]))) x) ≤ 1)
    (hlt : w.valuation ((AdjoinRoot (p : K[X]))) ((algebraMap K (AdjoinRoot (p : K[X]))) x - (AdjoinRoot.root (p : K[X]))) < 1) :
    w.valuation ((AdjoinRoot (p : K[X]))) ((algebraMap K (AdjoinRoot (p : K[X]))) x ^ 2 + (AdjoinRoot.root (p : K[X])) * (algebraMap K (AdjoinRoot (p : K[X]))) x + (AdjoinRoot.root (p : K[X])) ^ 2
      + (algebraMap K (AdjoinRoot (p : K[X]))) W.a₂ * ((algebraMap K (AdjoinRoot (p : K[X]))) x + (AdjoinRoot.root (p : K[X]))) + (algebraMap K (AdjoinRoot (p : K[X]))) W.a₄) = 1 := by
  set L := (AdjoinRoot (p : K[X]))
  set ν := w.valuation L
  set t := (AdjoinRoot.root (p : K[X]))
  set s := algebraMap K L x
  set A₂ := algebraMap K L W.a₂
  set A := algebraMap K L W.a₄
  have hA₂ : ν A₂ ≤ 1 := W.valuation_algebraMap_le_one R p w ha₂
  have ht : ν t ≤ 1 := W.valuation_root_le_one R p ha₂ ha₄ ha₆
  have h2t : s + 2 * t + A₂ ∈ ν.integer :=
    add_mem (add_mem hx (mul_mem (ofNat_mem _ 2) ht)) hA₂
  have hlt' : ν ((s - t) * (s + 2 * t + A₂)) < ν (3 * t ^ 2 + 2 * A₂ * t + A) := by
    rw [hderiv, map_mul]
    exact (mul_le_of_le_one_right' h2t).trans_lt hlt
  rw [show s ^ 2 + t * s + t ^ 2 + A₂ * (s + t) + A
      = (s - t) * (s + 2 * t + A₂) + (3 * t ^ 2 + 2 * A₂ * t + A) by ring,
    ν.map_add_eq_of_lt_right hlt', hderiv]

include ha₂ ha₄ ha₆ in

lemma valuation_projFactor_torsion_eq_one {x : K} (hx : W.f.eval x = 0)
    (hdx : (w.below R).valuation K (3 * x ^ 2 + 2 * W.a₂ * x + W.a₄) = 1) :
    w.valuation ((AdjoinRoot (p : K[X]))) ((algebraMap K (AdjoinRoot (p : K[X]))) x - (AdjoinRoot.root (p : K[X])) + AdjoinRoot.mk (p : K[X]) (W.fCofactor x)) = 1 := by
  rw [W.mk_fCofactor_eq p x]
  set L := (AdjoinRoot (p : K[X]))
  set ν := w.valuation L
  set t := (AdjoinRoot.root (p : K[X]))
  set s := algebraMap K L x with hsdef
  set A₂ := algebraMap K L W.a₂ with hA₂def
  set A := algebraMap K L W.a₄ with hAdef
  set B := algebraMap K L W.a₆ with hBdef
  have hA₂ : ν A₂ ≤ 1 := W.valuation_algebraMap_le_one R p w ha₂
  have hA : ν A ≤ 1 := W.valuation_algebraMap_le_one R p w ha₄
  have hB : ν B ≤ 1 := W.valuation_algebraMap_le_one R p w ha₆
  have ht : ν t ≤ 1 := W.valuation_root_le_one R p ha₂ ha₄ ha₆

  have hderiv : ν (3 * s ^ 2 + 2 * A₂ * s + A) = 1 := by
    simpa only [map_add, map_mul, map_pow, map_ofNat]
      using W.valuation_algebraMap_eq_one R p (w := w) hdx

  have hs : s ^ 3 + A₂ * s ^ 2 + A * s + B = 0 := by
    rw [hsdef, hA₂def, hAdef, hBdef, ← W.map_eval_f, hx, map_zero]
  have hs1 : ν s ≤ 1 := ν.le_one_of_root_cubic hA₂ hA hB hs
  have hprod : (s - t) * (t ^ 2 + (s + A₂) * t + (s ^ 2 + A₂ * s + A)) = 0 := by
    linear_combination hs - W.root_cubic_eq_zero p
  rcases mul_eq_zero.mp hprod with h0 | h0
  ·
    rw [h0, zero_add, show t ^ 2 + (s + A₂) * t + (s ^ 2 + A₂ * s + A)
        = 3 * s ^ 2 + 2 * A₂ * s + A by linear_combination -(t + 2 * s + A₂) * h0, hderiv]
  ·
    rw [h0, add_zero]
    have hst : s - t ∈ ν.integer := sub_mem hs1 ht
    have h2t : 2 * s + t + A₂ ∈ ν.integer :=
      add_mem (add_mem (mul_mem (ofNat_mem _ 2) hs1) ht) hA₂
    refine ν.eq_one_of_mul_eq_one hst h2t ?_
    rw [show (s - t) * (2 * s + t + A₂) = 3 * s ^ 2 + 2 * A₂ * s + A by linear_combination -h0,
      hderiv]

end RingOfIntegers

section Core

variable [W.IsElliptic] [W.IsCharNeTwoNF]
  (R : Type*) [CommRing R] [IsDedekindDomain R] [Algebra R K] [IsFractionRing R K]
  (p : W.f.Factors)
  {x y : K} (h : W.Equation x y) (hx : W.f.eval x ≠ 0)
  (u : (AdjoinRoot (p : K[X]))ˣ)
  (hu : (u : AdjoinRoot (p : K[X])) =
    algebraMap K (AdjoinRoot (p : K[X])) x - AdjoinRoot.root (p : K[X]))
  (w : HeightOneSpectrum (W.ringOfIntegersFactor R p))
  (ha₂ : (w.below R).valuation K W.a₂ ≤ 1) (ha₄ : (w.below R).valuation K W.a₄ ≤ 1)
  (ha₆ : (w.below R).valuation K W.a₆ ≤ 1)

  (hderiv : w.valuation (AdjoinRoot (p : K[X]))
    (3 * AdjoinRoot.root (p : K[X]) ^ 2
      + 2 * algebraMap K (AdjoinRoot (p : K[X])) W.a₂ * AdjoinRoot.root (p : K[X])
      + algebraMap K (AdjoinRoot (p : K[X])) W.a₄) = 1)

include h hx hu ha₂ ha₄ ha₆

lemma even_valuationOfNeZero_sub_root_of_one_lt
    (hx' : 1 < w.valuation ((AdjoinRoot (p : K[X]))) ((algebraMap K (AdjoinRoot (p : K[X]))) x)) :
    (2 : ℤ) ∣ Multiplicative.toAdd (w.valuationOfNeZero u) := by
  set L := (AdjoinRoot (p : K[X]))
  set ν := w.valuation L
  have hx0 : algebraMap K L x ≠ 0 := by
    intro h0
    rw [h0, map_zero] at hx'
    exact absurd hx' (by simp)
  have hx0' : ν (algebraMap K L x) ≠ 0 := ν.ne_zero_iff.mpr hx0
  have hy0 : algebraMap K L y ≠ 0 := (_root_.map_ne_zero _).mpr (W.ne_zero_of_eval_f_ne_zero h hx)

  have heq : (algebraMap K L y) ^ 2 = algebraMap K L x ^ 3 +
      algebraMap K L W.a₂ * algebraMap K L x ^ 2 +
      algebraMap K L W.a₄ * algebraMap K L x + algebraMap K L W.a₆ := by
    rw [← W.map_eval_f, (equation_iff_eval_f_eq_sq W x y).mp h, map_pow]
  have hval : ν (algebraMap K L y) ^ 2 = ν (algebraMap K L x) ^ 3 := by
    rw [← map_pow, heq, ν.map_cubic_of_one_lt (W.valuation_algebraMap_le_one R p w ha₂)
      (W.valuation_algebraMap_le_one R p w ha₄) (W.valuation_algebraMap_le_one R p w ha₆) hx']

  have hu' : ν (u : L) = ν (algebraMap K L x) := by
    rw [hu]
    exact Valuation.map_sub_eq_of_lt_left _ ((W.valuation_root_le_one R p ha₂ ha₄ ha₆).trans_lt hx')
  have hkey : ν (u : L) = ν ((Units.mk0 _ (div_ne_zero hy0 hx0) : Lˣ) : L) ^ 2 := by
    rw [hu', Units.val_mk0, map_div₀, div_pow, hval, eq_div_iff (pow_ne_zero 2 hx0'), mul_comm]
    exact (pow_succ _ 2).symm
  simpa using w.dvd_toAdd_valuationOfNeZero hkey

include hderiv in

lemma even_valuationOfNeZero_sub_root_of_le_one
    (hx' : w.valuation ((AdjoinRoot (p : K[X]))) ((algebraMap K (AdjoinRoot (p : K[X]))) x) ≤ 1) :
    (2 : ℤ) ∣ Multiplicative.toAdd (w.valuationOfNeZero u) := by
  set L := (AdjoinRoot (p : K[X]))
  set ν := w.valuation L
  set t := (AdjoinRoot.root (p : K[X]))
  set A₂ := algebraMap K L W.a₂ with hA₂def
  set A := algebraMap K L W.a₄ with hAdef
  have ht : ν t ≤ 1 := W.valuation_root_le_one R p ha₂ ha₄ ha₆

  have heqL : (algebraMap K L y) ^ 2 = algebraMap K L x ^ 3 + A₂ * algebraMap K L x ^ 2 +
      A * algebraMap K L x + algebraMap K L W.a₆ := by
    rw [hA₂def, hAdef, ← W.map_eval_f, (equation_iff_eval_f_eq_sq W x y).mp h, map_pow]
  have hfac : (u : L) * (algebraMap K L x ^ 2 + t * algebraMap K L x + t ^ 2
        + A₂ * (algebraMap K L x + t) + A) =
      (algebraMap K L y) ^ 2 := by
    rw [hu]
    linear_combination -W.root_cubic_eq_zero p - heqL
  have hu1 : ν (u : L) ≤ 1 := by rw [hu]; exact ν.map_sub_le hx' ht
  by_cases hlt : ν (u : L) = 1
  ·
    have hkey : ν (u : L) = ν ((1 : Lˣ) : L) ^ 2 := by rw [Units.val_one, map_one, one_pow, hlt]
    simpa using w.dvd_toAdd_valuationOfNeZero hkey

  replace hlt : ν (u : L) < 1 := lt_of_le_of_ne hu1 hlt
  rw [hu] at hlt
  have hcof : ν (algebraMap K L x ^ 2 + t * algebraMap K L x + t ^ 2
      + A₂ * (algebraMap K L x + t) + A) = 1 :=
    W.valuation_cofactor_eq_one R p ha₂ ha₄ ha₆ hderiv hx' hlt
  have hy0 : algebraMap K L y ≠ 0 := (_root_.map_ne_zero _).mpr (W.ne_zero_of_eval_f_ne_zero h hx)
  have hkey : ν (u : L) = ν ((Units.mk0 _ hy0 : Lˣ) : L) ^ 2 := by
    rw [Units.val_mk0, ← map_pow, ← hfac, map_mul, hcof, mul_one]
  simpa using w.dvd_toAdd_valuationOfNeZero hkey

include hderiv in

lemma even_valuationOfNeZero_sub_root :
    (2 : ℤ) ∣ Multiplicative.toAdd (w.valuationOfNeZero u) := by
  by_cases hx' : 1 < w.valuation ((AdjoinRoot (p : K[X]))) ((algebraMap K (AdjoinRoot (p : K[X]))) x)
  · exact W.even_valuationOfNeZero_sub_root_of_one_lt R p h hx u hu w ha₂ ha₄ ha₆ hx'
  · exact W.even_valuationOfNeZero_sub_root_of_le_one R p h hx u hu w ha₂ ha₄ ha₆ hderiv
      (not_lt.mp hx')

end Core

section Selmer

lemma dvd_fCofactor_of_ne {x : K} (hx : W.f.eval x = 0) (p : W.f.Factors)
    (hp : (p : K[X]) ≠ X - C x) : (p : K[X]) ∣ W.fCofactor x := by
  have hdvd : (p : K[X]) ∣ W.fCofactor x * (X - C x) := by
    rw [← W.f_eq_mul_of_eval_eq_zero hx]
    exact p.dvd
  refine (p.prime.2.2 _ _ hdvd).resolve_right fun h ↦ hp ?_
  exact eq_of_monic_of_associated p.monic (monic_X_sub_C x)
    (p.irreducible.associated_of_dvd (irreducible_X_sub_C x) h)

lemma mk_fCofactor_eq_zero {x : K} (hx : W.f.eval x = 0) (p : W.f.Factors)
    (hp : (p : K[X]) ≠ X - C x) : AdjoinRoot.mk (p : K[X]) (W.fCofactor x) = 0 :=
  AdjoinRoot.mk_eq_zero.mpr (W.dvd_fCofactor_of_ne hx p hp)

variable [W.IsElliptic] [W.IsCharNeTwoNF]

lemma projFactor_mk_C_sub_X (x : K) (p : W.f.Factors) :
    AdjoinRoot.projFactor W.f_ne_zero W.squarefree_f p (AdjoinRoot.mk W.f (C x - X)) =
      (algebraMap K (AdjoinRoot (p : K[X]))) x - (AdjoinRoot.root (p : K[X])) := by
  rw [AdjoinRoot.projFactor_mk, map_sub, AdjoinRoot.mk_X, AdjoinRoot.mk_C,
    AdjoinRoot.algebraMap_eq]

lemma projFactor_mk_C_sub_X_add_fCofactor (x : K) (p : W.f.Factors) :
    AdjoinRoot.projFactor W.f_ne_zero W.squarefree_f p
        (AdjoinRoot.mk W.f (C x - X + W.fCofactor x)) =
      (algebraMap K (AdjoinRoot (p : K[X]))) x - (AdjoinRoot.root (p : K[X])) + AdjoinRoot.mk (p : K[X]) (W.fCofactor x) := by
  rw [AdjoinRoot.projFactor_mk, map_add, map_sub, AdjoinRoot.mk_X, AdjoinRoot.mk_C,
    AdjoinRoot.algebraMap_eq]

variable (R : Type*) [CommRing R] [IsDedekindDomain R] [Algebra R K] [IsFractionRing R K]
  (S : Set (HeightOneSpectrum R))

noncomputable def selmerGroupFactor (p : W.f.Factors) :
    Subgroup (Units.modPow ((AdjoinRoot (p : K[X]))) 2) :=
  IsDedekindDomain.selmerGroupAbove R (W.ringOfIntegersFactor R p) ((AdjoinRoot (p : K[X]))) S 2

noncomputable def selmerGroupPi :
    Subgroup ((p : W.f.Factors) → Units.modPow ((AdjoinRoot (p : K[X]))) 2) :=
  Subgroup.pi Set.univ (W.selmerGroupFactor R S)

noncomputable def selmerGroupA : Subgroup W.M :=
  (W.selmerGroupPi R S).comap
    (AdjoinRoot.modPowEquivPiFactors W.f_ne_zero W.squarefree_f 2).toMonoidHom

lemma mem_selmerGroupA_iff (m : W.M) :
    m ∈ W.selmerGroupA R S ↔ ∀ p : W.f.Factors,
      AdjoinRoot.modPowEquivPiFactors W.f_ne_zero W.squarefree_f 2 m p ∈
        W.selmerGroupFactor R S p := by
  simp [selmerGroupA, selmerGroupPi, Subgroup.mem_pi]

lemma mem_selmerGroupFactor_unit_iff (p : W.f.Factors) (u : ((AdjoinRoot (p : K[X])))ˣ) :
    (QuotientGroup.mk u : Units.modPow ((AdjoinRoot (p : K[X]))) 2) ∈ W.selmerGroupFactor R S p ↔
      ∀ w : HeightOneSpectrum (W.ringOfIntegersFactor R p),
        w ∉ HeightOneSpectrum.primesAbove R (W.ringOfIntegersFactor R p) S →
          (2 : ℤ) ∣ Multiplicative.toAdd (w.valuationOfNeZero u) :=
  forall₂_congr fun w _ ↦ HeightOneSpectrum.valuationOfNeZeroMod_mk_eq_one_iff w 2 u

lemma mem_selmerGroupA_unit_iff (a : W.Aˣ) :
    (QuotientGroup.mk a : W.M) ∈ W.selmerGroupA R S ↔
      ∀ (p : W.f.Factors) (w : HeightOneSpectrum (W.ringOfIntegersFactor R p)),
        w ∉ HeightOneSpectrum.primesAbove R (W.ringOfIntegersFactor R p) S →
          (2 : ℤ) ∣ Multiplicative.toAdd (w.valuationOfNeZero
            (Units.map (AdjoinRoot.projFactor W.f_ne_zero W.squarefree_f p).toMonoidHom a)) := by
  rw [mem_selmerGroupA_iff]
  refine forall_congr' fun p ↦ ?_
  rw [AdjoinRoot.modPowEquivPiFactors_mk, mem_selmerGroupFactor_unit_iff]

lemma neg_one_mem_selmerGroupA : (QuotientGroup.mk (-1 : W.Aˣ) : W.M) ∈ W.selmerGroupA R S := by
  rw [mem_selmerGroupA_unit_iff]
  intro p w hw
  set u := Units.map (AdjoinRoot.projFactor W.f_ne_zero W.squarefree_f p).toMonoidHom
    (-1 : W.Aˣ) with hu
  have hsq : u ^ 2 = 1 := by rw [hu, ← map_pow]; simp
  have h1 : w.valuationOfNeZero u = 1 := by
    have h := congrArg w.valuationOfNeZero hsq
    rw [map_pow, map_one] at h
    exact pow_eq_one_iff_left two_ne_zero |>.mp h
  rw [h1]
  simp

variable (hSa₂ : ∀ v ∉ S, v.valuation K W.a₂ ≤ 1) (hSa₄ : ∀ v ∉ S, v.valuation K W.a₄ ≤ 1)
  (hSa₆ : ∀ v ∉ S, v.valuation K W.a₆ ≤ 1) (hSd : ∀ v ∉ S, v.valuation K W.f.discr = 1)

include hSa₂ hSa₄ hSa₆ hSd in

lemma mem_selmerGroupFactor_of_eval_f_ne_zero {x y : K} (h : W.Equation x y)
    (hx : W.f.eval x ≠ 0) (p : W.f.Factors) :
    (((isUnit_mk_sub_X_of_eval_f_ne_zero hx).map
      (AdjoinRoot.projFactor W.f_ne_zero W.squarefree_f p)).unit :
        Units.modPow ((AdjoinRoot (p : K[X]))) 2) ∈ W.selmerGroupFactor R S p := by
  rw [W.mem_selmerGroupFactor_unit_iff R S p]
  intro w hw
  have hv := W.below_notMem_of_notMem_primesAbove R p hw
  refine W.even_valuationOfNeZero_sub_root R p h hx _ ?_ w (hSa₂ _ hv) (hSa₄ _ hv) (hSa₆ _ hv)
    (W.valuation_deriv_root_eq_one R p (hSa₂ _ hv) (hSa₄ _ hv) (hSa₆ _ hv) (hSd _ hv))
  exact W.projFactor_mk_C_sub_X x p

include hSa₂ hSa₄ hSa₆ hSd in

lemma mem_selmerGroupFactor_of_eval_f_eq_zero {x : K} (hx : W.f.eval x = 0)
    (p : W.f.Factors) :
    (((isUnit_mk_sub_X_add_fCofactor_of_eval_f_eq_zero hx).map
      (AdjoinRoot.projFactor W.f_ne_zero W.squarefree_f p)).unit :
        Units.modPow ((AdjoinRoot (p : K[X]))) 2) ∈ W.selmerGroupFactor R S p := by
  rw [W.mem_selmerGroupFactor_unit_iff R S p]
  intro w hw
  have hv := W.below_notMem_of_notMem_primesAbove R p hw
  set u := ((isUnit_mk_sub_X_add_fCofactor_of_eval_f_eq_zero hx).map
    (AdjoinRoot.projFactor W.f_ne_zero W.squarefree_f p)).unit with hudef
  have hd1 : WithZero.exp (-1 : ℤ) ≤ (w.below R).valuation K W.f.discr := by
    rw [hSd _ hv]
    exact (WithZero.exp_le_exp.mpr (by lia)).trans_eq WithZero.exp_zero
  have hval : w.valuation ((AdjoinRoot (p : K[X]))) (u : (AdjoinRoot (p : K[X]))) = 1 := by
    rw [hudef, IsUnit.unit_spec, W.projFactor_mk_C_sub_X_add_fCofactor x p]
    exact W.valuation_projFactor_torsion_eq_one R p (hSa₂ _ hv) (hSa₄ _ hv) (hSa₆ _ hv) hx
      (W.valuation_deriv_eval_eq_one _ hx (hSa₂ _ hv) (hSa₄ _ hv) (hSa₆ _ hv) hd1)
  simpa using w.dvd_toAdd_valuationOfNeZero (n := 2) (z := 1) (by simp [hval])

section

variable [DecidableEq K]

include hSa₂ hSa₄ hSa₆ hSd in

lemma μX_component_mem_selmerGroupFactor {x y : K} (h : W.Equation x y) (p : W.f.Factors) :
    AdjoinRoot.modPowEquivPiFactors W.f_ne_zero W.squarefree_f 2 (W.μX x) p ∈
      W.selmerGroupFactor R S p := by
  rcases eq_or_ne (W.f.eval x) 0 with hx | hx
  · rw [μX_of_eval_f_eq_zero hx, AdjoinRoot.modPowEquivPiFactors_unit]
    exact W.mem_selmerGroupFactor_of_eval_f_eq_zero R S hSa₂ hSa₄ hSa₆ hSd hx p
  · rw [μX_of_eval_f_ne_zero hx, AdjoinRoot.modPowEquivPiFactors_unit]
    exact W.mem_selmerGroupFactor_of_eval_f_ne_zero R S hSa₂ hSa₄ hSa₆ hSd h hx p

include hSa₂ hSa₄ hSa₆ hSd in

theorem range_μ_le_selmerGroupA : (μ (W := W)).range ≤ W.selmerGroupA R S := by
  rintro _ ⟨P, rfl⟩
  obtain ⟨P, rfl⟩ := Multiplicative.ofAdd.surjective P
  rw [μ_apply]
  match P with
  | 0 => rw [μ₀_zero]; exact one_mem _
  | .some x y h =>
    rw [μ₀_some, mem_selmerGroupA_iff]
    exact fun p ↦ W.μX_component_mem_selmerGroupFactor R S hSa₂ hSa₄ hSa₆ hSd h.1 p

end

section Step7

variable [(p : W.f.Factors) → Finite (ClassGroup (W.ringOfIntegersFactor R p))]
  [(p : W.f.Factors) → Group.FG (W.ringOfIntegersFactor R p)ˣ]

theorem finite_selmerGroupFactor (hS : S.Finite) (p : W.f.Factors) :
    Finite (W.selmerGroupFactor R S p) :=
  finite_selmerGroup (W.ringOfIntegersFactor R p) ((AdjoinRoot (p : K[X])))
    (HeightOneSpectrum.primesAbove R (W.ringOfIntegersFactor R p) S) 2
    (HeightOneSpectrum.primesAbove_finite R (W.ringOfIntegersFactor R p) hS)

theorem finite_selmerGroupA (hS : S.Finite) : Finite (W.selmerGroupA R S) := by
  have := Polynomial.Factors.finite W.f_ne_zero
  have (p : W.f.Factors) : Finite (W.selmerGroupFactor R S p) :=
    W.finite_selmerGroupFactor R S hS p
  have : Finite (W.selmerGroupPi R S) := Subgroup.instFinitePi
  exact Subgroup.finite_comap_of_injective
    (AdjoinRoot.modPowEquivPiFactors W.f_ne_zero W.squarefree_f 2).injective (W.selmerGroupPi R S)

theorem card_selmerGroupA_le_prod [Fintype W.f.Factors] (hS : S.Finite) :
    Nat.card (W.selmerGroupA R S) ≤ ∏ p : W.f.Factors, Nat.card (W.selmerGroupFactor R S p) := by
  have (p : W.f.Factors) : Finite (W.selmerGroupFactor R S p) :=
    W.finite_selmerGroupFactor R S hS p
  rw [← Nat.card_pi]
  refine Nat.card_le_card_of_injective
    (fun m p ↦ ⟨AdjoinRoot.modPowEquivPiFactors W.f_ne_zero W.squarefree_f 2 m.1 p,
      (W.mem_selmerGroupA_iff R S m.1).mp m.2 p⟩) fun m m' h ↦ ?_
  refine Subtype.ext
    ((AdjoinRoot.modPowEquivPiFactors W.f_ne_zero W.squarefree_f 2).injective (funext fun p ↦ ?_))
  exact Subtype.ext_iff.mp (congrFun h p)

variable [DecidableEq K]

include R in

theorem finite_index_range_nsmulAddMonoidHom_two :
    (nsmulAddMonoidHom (α := W.Point) 2).range.FiniteIndex := by
  rw [finite_index_range_nsmulAddMonoidHom_two_iff]
  have := W.finite_selmerGroupA R (W.badPrimes R) (W.finite_badPrimes R)
  exact ((W.selmerGroupA R (W.badPrimes R) : Set W.M).toFinite.subset
    (W.range_μ_le_selmerGroupA R (W.badPrimes R)
      (fun _ hv ↦ W.valuation_a₂_le_one_of_notMem_badPrimes R hv)
      (fun _ hv ↦ W.valuation_a₄_le_one_of_notMem_badPrimes R hv)
      (fun _ hv ↦ W.valuation_a₆_le_one_of_notMem_badPrimes R hv)
      (fun _ hv ↦ W.valuation_discr_eq_one_of_notMem_badPrimes R hv))).to_subtype

end Step7

end Selmer

end WeierstrassCurve.Affine

end

-- GlueStollMordellWeil

section
namespace WeierstrassCurve.Affine

variable {R : Type*} [CommRing R] {W' : Affine R}

open MvPolynomial Nat

lemma den_duplication_eq {x y : R} (h : W'.Equation x y) :
    4 * x ^ 3 + W'.b₂ * x ^ 2 + 2 * W'.b₄ * x + W'.b₆ = (2 * y + W'.a₁ * x + W'.a₃) ^ 2 := by
  have Heq := (W'.equation_iff x y).mp h
  simp only [b₂, b₄, b₆]
  linear_combination -4 * Heq

lemma den_duplication_eq_zero_iff [IsReduced R] {x y : R} (h : W'.Equation x y) :
    4 * x ^ 3 + W'.b₂ * x ^ 2 + 2 * W'.b₄ * x + W'.b₆ = 0 ↔ y = W'.negY x y := by
  rw [den_duplication_eq h, sq_eq_zero_iff, negY]
  grind only

variable {F : Type*} [Field F] {W : Affine F}

lemma den_duplication_ne_zero_or_num_duplication_ne_zero {x y : F} (h : W.Nonsingular x y) :
    4 * x ^ 3 + W.b₂ * x ^ 2 + 2 * W.b₄ * x + W.b₆ ≠ 0 ∨
      x ^ 4 - W.b₄ * x ^ 2 - 2 * W.b₆ * x - W.b₈ ≠ 0 := by
  have ⟨h₁, h₂⟩ := (W.nonsingular_iff x y).mp h
  rw [equation_iff x y] at h₁
  by_cases H : 2 * y + W.a₁ * x + W.a₃ = 0
  · right
    replace h₂ : W.a₁ * y ≠ 3 * x ^ 2 + 2 * W.a₂ * x + W.a₄ := by grind
    contrapose! h₂
    rw [b₄, b₆, b₈] at h₂
    grobner
  · left
    clear h₂
    contrapose! H
    rw [b₂, b₄, b₆] at H
    grobner

section Decidable

variable [DecidableEq F]

lemma addX_self_of_Y_ne {x y : F} (h : W.Equation x y) (hn : y ≠ W.negY x y) :
    W.addX x x (W.slope x x y y) =
      (x ^ 4 - W.b₄ * x ^ 2 - 2 * W.b₆ * x - W.b₈) /
        (4 * x ^ 3 + W.b₂ * x ^ 2 + 2 * W.b₄ * x + W.b₆) := by
  have aux {a b c : F} (h : a ≠ 0) : a ^ 2 * (b * (c / a)) = a * b * c := by field
  have hn' := (den_duplication_eq_zero_iff h).not.mpr hn
  refine mul_left_cancel₀ hn' ?_
  have hn'' : 2 * y + W.a₁ * x + W.a₃ ≠ 0 := by
    rw [den_duplication_eq h] at hn'
    grind
  rw [mul_div_cancel₀ _ hn', addX, sub_sub, sub_sub, mul_sub, mul_add]
  simp only [slope, ↓reduceIte, hn]
  rw [negY, show y - (-y - W.a₁ * x - W.a₃) = 2 * y + W.a₁ * x + W.a₃ by ring, div_pow]
  nth_rewrite 1 2 [den_duplication_eq h]
  rw [mul_div_cancel₀ _ <| pow_ne_zero 2 hn'', aux hn'', b₂, b₄, b₆, b₈]
  linear_combination -W.a₁ ^ 2 * (W.equation_iff x y).mp h

lemma addX_of_X_ne {xP yP xQ yQ : F} (hn : xP ≠ xQ) :
     W.addX xP xQ (W.slope xP xQ yP yQ) =
       ((yP - yQ) ^ 2 + W.a₁ * (yP - yQ) * (xP - xQ) - (W.a₂ + xP + xQ) * (xP - xQ) ^2) /
         (xP - xQ) ^ 2 := by
  have hxPQ' : xP - xQ ≠ 0 := by grind only
  simp [addX, slope, hn, div_pow]
  field

lemma Point.xRep_add_self_of_Y_ne {x y : F} (h : W.Nonsingular x y) (hn : y ≠ W.negY x y) :
    (some x y h + some x y h).xRep =
      ![(x ^ 4 - W.b₄ * x ^ 2 - 2 * W.b₆ * x - W.b₈) /
        (4 * x ^ 3 + W.b₂ * x ^ 2 + 2 * W.b₄ * x + W.b₆), 1] := by
  simp only [add_self_of_Y_ne hn, ← addX_self_of_Y_ne h.1 hn, xRep_some]

lemma Point.xRep_add_self_of_Y_eq {x y : F} (h : W.Nonsingular x y) (hn : y = W.negY x y) :
    (some x y h + some x y h).xRep = ![1, 0] := by
  simp only [add_self_of_Y_eq hn, xRep_zero]

lemma Point.xRep_add_of_X_ne {xP yP xQ yQ : F} (hP : W.Nonsingular xP yP)
    (hQ : W.Nonsingular xQ yQ) (hn : xP ≠ xQ) :
    (some xP yP hP + some xQ yQ hQ).xRep =
      ![((yP - yQ) ^ 2 + W.a₁ * (yP - yQ) * (xP - xQ) - (W.a₂ + xP + xQ) * (xP - xQ) ^2) /
         (xP - xQ) ^ 2, 1] := by
  simp only [add_of_X_ne (h₁ := hP) (h₂ := hQ) hn, xRep_some, addX_of_X_ne hn]

lemma Point.xRep_sub_of_X_ne {xP yP xQ yQ : F} (hP : W.Nonsingular xP yP)
    (hQ : W.Nonsingular xQ yQ) (hn : xP ≠ xQ) :
    (some xP yP hP - some xQ yQ hQ).xRep =
      ![((yP + yQ + W.a₁ * xQ + W.a₃) ^ 2 + W.a₁ * (yP + yQ + W.a₁ * xQ + W.a₃) * (xP - xQ)
           - (W.a₂ + xP + xQ) * (xP - xQ) ^2) / (xP - xQ) ^ 2, 1] := by
  simp only [sub_eq_add_neg (some ..), neg_some hQ,
    add_of_X_ne (h₁ := hP) (h₂ := (nonsingular_neg ..).mpr hQ) hn, xRep_some,
    addX_of_X_ne hn]
  grind only [negY]

end Decidable

lemma finite_preimage_xRep (x : F) : {P : W.Point | P.xRep = ![x, 1]}.Finite := by
  rcases Set.eq_empty_or_nonempty {P : W.Point | P.xRep = ![x, 1]} with h | h
  · exact h ▸ Set.finite_empty
  choose Q hQ using h
  simp only [Set.mem_ofPred_eq] at hQ
  rw [show {P | P.xRep = ![x, 1]} = {Q, -Q} by ext : 1; simp [← hQ, Point.xRep_eq_xRep_iff]]
  simp

lemma finite_preimage_xRep0 (x : F) : {P : W.Point | P.xRep 0 = x}.Finite := by
  have : {P : W.Point | P.xRep 0 = x} ⊆ {P | P.xRep = ![x, 1]} ∪ {0} := by
    intro P hP
    match P with
    | 0 => simp
    | .some x' y h => simp_all [Point.xRep_some]
  exact (finite_preimage_xRep x).union (Set.finite_singleton 0) |>.subset this

lemma Point.sym2x_eq (P Q : W.Point) :
    P.sym2x Q = ![P.xRep 0 * Q.xRep 0, P.xRep 0 * Q.xRep 1 + P.xRep 1 * Q.xRep 0,
      P.xRep 1 * Q.xRep 1] := by
  match P, Q with
  | 0, 0 => simp [Point.xRep_zero]
  | 0, .some x y h => simp [Point.xRep_zero, Point.xRep_some]
  | .some x y h, 0 => simp [Point.xRep_zero, Point.xRep_some]
  | .some x y h, .some x' y' h' => simp [Point.xRep_some]

private lemma Point.sym2x_P_P_eq_addSubMap (P : W.Point) :
    sym2x P P = fun i ↦ (addSubMap W i).eval <| P.sym2x 0 := by
  match P with
  | 0 =>
    simp only [sym2x_zero_zero, succ_eq_add_one, reduceAdd, addSubMap, Fin.isValue]
    ext i : 1
    fin_cases i <;> simp
  | some .. =>
    simp only [sym2x_some_some, succ_eq_add_one, reduceAdd, sym2x_some_zero, addSubMap, Fin.isValue]
    ext i : 1
    fin_cases i <;> simp [pow_two, two_mul]

section Decidable

variable [DecidableEq F]

private lemma Point.sym2x_P_add_P_zero (P : W.Point) :
    ∃ t : F, t ≠ 0 ∧ t • sym2x (P + P) 0 = fun i ↦ (addSubMap W i).eval <| P.sym2x P := by
  match P with
  | 0 =>
    refine ⟨1, one_ne_zero, ?_⟩
    rw [add_zero, sym2x_zero_zero, one_smul, addSubMap]
    ext i : 1
    fin_cases i <;> simp
  | some x y h =>
    have Heq := (W.equation_iff x y).mp h.1
    have Hrs : (fun i ↦ (addSubMap W i).eval <| (some x y h).sym2x (some x y h)) =
          ![x ^ 4 - W.b₄ * x ^ 2 - 2 * W.b₆ * x - W.b₈,
            4 * x ^ 3 + W.b₂ * x ^ 2 + 2 * W.b₄ * x + W.b₆, 0] := by
      ext i : 1
      fin_cases i <;> simp [addSubMap] <;> ring
    rw [Hrs]
    by_cases! H : y = W.negY x y
    · have H' := (den_duplication_eq_zero_iff h.1).mpr H
      rw [H', add_self_of_Y_eq H, sym2x_zero_zero]
      refine ⟨_, den_duplication_ne_zero_or_num_duplication_ne_zero h |>.neg_resolve_left H', ?_⟩
      simp
    · have H' := (den_duplication_eq_zero_iff h.1).not.mpr H
      refine ⟨_, H', ?_⟩
      simp [Point.sym2x_eq, Point.xRep_add_self_of_Y_ne h H, mul_div_cancel₀ _ H']

lemma Point.sym2x_add_sub_eq_addSubMap_sym2x (P Q : W.Point) :
    ∃ t : F, t ≠ 0 ∧ t • sym2x (P + Q) (P - Q) = fun i ↦ (addSubMap W i).eval <| sym2x P Q := by
  rcases eq_or_ne P Q with rfl | hPQ
  · simpa using P.sym2x_P_add_P_zero
  rcases eq_or_ne Q (-P) with rfl | hPQ'
  · simpa [sym2x_neg_right, Point.sym2x_comm 0] using P.sym2x_P_add_P_zero
  match P, Q with
  | P, 0 =>  exact ⟨1, one_ne_zero, by simpa using P.sym2x_P_P_eq_addSubMap⟩
  | 0, Q =>
    refine ⟨1, one_ne_zero, ?_⟩
    simpa [sym2x_neg_right, sym2x_comm _ Q] using Q.sym2x_P_P_eq_addSubMap
  | some xP yP hP, some xQ yQ hQ =>
    have hxPQ : xP ≠ xQ := fun Heq ↦ by grind only [X_eq_iff.mp Heq]
    have Hrs : (fun i ↦ (addSubMap W i).eval <| (some xP yP hP).sym2x (some xQ yQ hQ)) =
        ![(xP * xQ) ^ 2 - W.b₄ * (xP * xQ) - W.b₆ * (xP + xQ) - W.b₈,
          2 * (xP + xQ) * (xP * xQ) + W.b₂ * (xP * xQ) + W.b₄ * (xP + xQ) + W.b₆,
          (xP - xQ) ^ 2] := by
      ext i : 1
      fin_cases i <;> simp [addSubMap]
      ring
    have : xP - xQ ≠ 0 := sub_ne_zero_of_ne hxPQ
    refine ⟨(xP - xQ) ^ 2, pow_ne_zero 2 this, ?_⟩

    have HeqP := (W.equation_iff xP yP).mp hP.1
    have HeqQ := (W.equation_iff xQ yQ).mp hQ.1
    rw [Hrs, Point.sym2x_eq, Point.xRep_add_of_X_ne hP hQ hxPQ, Point.xRep_sub_of_X_ne hP hQ hxPQ,
      b₂, b₄, b₆, b₈]
    ext i : 1
    fin_cases i <;> simp [field] <;> grobner

end Decidable

section AAV

open Height

variable [AdmissibleAbsValues F]

noncomputable def Point.naiveHeight (P : W.Point) : ℝ :=
  logHeight P.xRep

lemma Point.naiveHeight_eq_logHeight (P : W.Point) : P.naiveHeight = logHeight P.xRep :=
  rfl

lemma Point.naiveHeight_eq_logHeight₁ {P : W.Point} :
    P.naiveHeight = logHeight₁ (P.xRep 0) := by
  match P with
  | 0 => simp [naiveHeight, xRep]
  | some .. => simpa [naiveHeight] using (logHeight₁_eq_logHeight _).symm

variable (W)

lemma abs_logHeight_sym2x_sub_le :
    ∃ C, ∀ P Q : W.Point, |logHeight (P.sym2x Q) - (P.naiveHeight + Q.naiveHeight)| ≤ C := by
  obtain ⟨C, hC⟩ := abs_logHeight_sym2_sub_le F
  refine ⟨C, fun P Q ↦ ?_⟩
  rw [P.naiveHeight_eq_logHeight, Q.naiveHeight_eq_logHeight, Point.sym2x_eq]
  have H₁ := logHeight_fun_mul_eq P.xRep_ne_zero Q.xRep_ne_zero
  have H (v : Fin 2 → F) : ![v 0, v 1] = v := by ext i : 1; fin_cases i <;> simp
  have h₀ (P : W.Point) : ![P.xRep 0, P.xRep 1] ≠ 0 := H P.xRep ▸ P.xRep_ne_zero
  specialize hC (h₀ P) (h₀ Q)
  rw [H P.xRep, H Q.xRep] at *
  grind only [= abs.eq_1, = max_def]

variable [W.toAffine.IsElliptic]

theorem approx_parallelogram_law [DecidableEq F] :
    ∃ C, ∀ (P Q : W.Point),
      |(P + Q).naiveHeight + (P - Q).naiveHeight - 2 * (P.naiveHeight + Q.naiveHeight)| ≤ C := by
  obtain ⟨C₁, hC₁⟩ := abs_logHeight_sym2x_sub_le W
  obtain ⟨C₂, hC₂⟩ := abs_logHeight_addSubMap_sub_two_mul_logHeight_le W
  refine ⟨3 * C₁ + C₂, fun P Q ↦ ?_⟩
  obtain ⟨t, ht₀, ht⟩ := Point.sym2x_add_sub_eq_addSubMap_sym2x P Q
  replace ht := congrArg logHeight ht
  rw [Height.logHeight_smul_eq_logHeight _ ht₀] at ht
  have hPQ := hC₁ P Q
  have haddsub := hC₁ (P + Q) (P - Q)
  have hC := ht ▸ hC₂ (P.sym2x Q)

  generalize (P + Q).naiveHeight + (P - Q).naiveHeight = A at haddsub ⊢
  generalize logHeight ((P + Q).sym2x (P - Q)) = B at hC haddsub
  generalize logHeight (P.sym2x Q) = B' at hPQ hC
  generalize P.naiveHeight + Q.naiveHeight = A' at hPQ ⊢
  grind only [= abs.eq_1, = max_def]

end AAV

section Northcott

open Height

variable [AdmissibleAbsValues F]

instance [Northcott (logHeight₁ (K := F))] : Northcott (Point.naiveHeight (F := F) (W := W)) := by
  eta_expand
  simp only [Point.naiveHeight_eq_logHeight₁]
  rw [← Function.comp_def]
  have : Filter.TendstoCofinite fun P : W.Point ↦ P.xRep 0 :=
    (Filter.tendstoCofinite_iff_finite_preimage_singleton _).mpr finite_preimage_xRep0
  exact Northcott.comp_of_finite_fibers ..

variable [Northcott (logHeight₁ (K := F))]

variable (W) in

lemma finite_naiveHeight_le (B : ℝ) : {P : W.Point | P.naiveHeight ≤ B}.Finite :=
  Northcott.finite_le B

variable [DecidableEq F] [W.toAffine.IsElliptic]

theorem finite_torsion : Finite (AddCommGroup.torsion W.Point) := by
  obtain ⟨C, hC⟩ := approx_parallelogram_law W
  exact AddCommGroup.finite_torsion_of_descent' hC

theorem fg_point (R : Type*) [CommRing R] [IsDedekindDomain R] [Algebra R F]
    [IsFractionRing R F] [W.IsCharNeTwoNF]
    [(p : W.f.Factors) → Finite (ClassGroup (W.ringOfIntegersFactor R p))]
    [(p : W.f.Factors) → Group.FG (W.ringOfIntegersFactor R p)ˣ] :
    AddGroup.FG W.Point := by
  have H₂ (P : W.Point) : 0 ≤ P.naiveHeight := by
    rw [Point.naiveHeight_eq_logHeight P]
    positivity
  obtain ⟨C, hC⟩ := approx_parallelogram_law W
  exact AddCommGroup.fg_of_descent' (W.finite_index_range_nsmulAddMonoidHom_two R) H₂ hC

theorem fg_point_of_variableChange (R : Type*) [CommRing R] [IsDedekindDomain R] [Algebra R F]
    [IsFractionRing R F] (C : VariableChange F) [(C • W).IsCharNeTwoNF]
    [(p : (C • W).toAffine.f.Factors) →
      Finite (ClassGroup ((C • W).toAffine.ringOfIntegersFactor R p))]
    [(p : (C • W).toAffine.f.Factors) →
      Group.FG ((C • W).toAffine.ringOfIntegersFactor R p)ˣ] :
    AddGroup.FG W.Point := by
  have := fg_point (W := (C • W).toAffine) R
  exact AddGroup.fg_of_surjective (f := (Point.equivVariableChange W C).toAddMonoidHom)
    (Point.equivVariableChange W C).surjective

end Northcott

section NumberField

open NumberField

variable {F : Type*} [Field F] [NumberField F] [DecidableEq F] {W : Affine F}
  [W.toAffine.IsElliptic]

theorem fg_point_of_numberField : AddGroup.FG W.Point := by
  have := invertibleOfNonzero (two_ne_zero (α := F))
  obtain ⟨C, hC⟩ := exists_variableChange_isCharNeTwoNF (W := W)
  have (p : (C • W).toAffine.f.Factors) :
      Finite (ClassGroup ((C • W).toAffine.ringOfIntegersFactor (𝓞 F) p)) :=
    NumberField.finite_classGroup_integralClosure F (AdjoinRoot (p : Polynomial F))
  have (p : (C • W).toAffine.f.Factors) :
      Group.FG ((C • W).toAffine.ringOfIntegersFactor (𝓞 F) p)ˣ :=
    NumberField.fg_units_integralClosure F (AdjoinRoot (p : Polynomial F))
  exact fg_point_of_variableChange (𝓞 F) C

end NumberField

end WeierstrassCurve.Affine

end

-- GlueMordellWeil

section
namespace ManinKP

theorem mordellWeilNumberField : MordellWeilNumberField := by
  intro K _ _ _ W _
  exact Module.Finite.iff_addGroup_fg.mpr
    (WeierstrassCurve.Affine.fg_point_of_numberField (W := W.toAffine))

end ManinKP
end


section
namespace ManinKP

open WeierstrassCurve.Affine
open scoped WeierstrassCurve.Affine

section QuadraticTwist

variable {K L : Type*} [Field K] [Field L] [Algebra K L] [DecidableEq K] [DecidableEq L]
variable (W : WeierstrassCurve.Affine K)

def shortQuadraticTwist (d : K) : WeierstrassCurve.Affine K :=
  ⟨0, d * W.a₂, 0, d ^ 2 * W.a₄, d ^ 3 * W.a₆⟩

def pointCoordinates {F : Type*} [Field F] {V : WeierstrassCurve.Affine F}
    (P : V.Point) : Option (F × F) :=
  match P with
  | .zero => none
  | .some x y _ => some (x, y)

theorem pointCoordinates_injective {F : Type*} [Field F]
    {V : WeierstrassCurve.Affine F} :
    Function.Injective (pointCoordinates (V := V)) := by
  intro P Q h
  cases P <;> cases Q <;> simp_all [pointCoordinates]

omit [DecidableEq L] in
theorem scalePointCoordinates_injective (t : L) (ht : t ≠ 0) :
    Function.Injective
      (Option.map (fun p : L × L => (t ^ 2 * p.1, t ^ 3 * p.2))) := by
  rintro (_ | ⟨x, y⟩) (_ | ⟨a, b⟩) h
  any_goals rfl
  all_goals simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
  · contradiction
  · contradiction
  · rw [mul_right_inj' (pow_ne_zero 2 ht), mul_right_inj' (pow_ne_zero 3 ht)] at h
    simp [h.1, h.2]

omit [DecidableEq K] in

theorem ellipticAnti_injects_twist [FiniteDimensional K L] [IsGalois K L]
    (h1 : W.a₁ = 0) (h3 : W.a₃ = 0)
    (d : K) (t : L) (ht : t ≠ 0) (ht2 : t ^ 2 = algebraMap K L d)
    (hd : Module.finrank K L = 2) (s : L ≃ₐ[K] L) (hs : s ≠ 1) (hst : s t = -t)
    [((shortQuadraticTwist W d)⁄K).IsElliptic] :
    Nonempty (involutionAnti (ellipticGaloisAction W s) ↪
      ((shortQuadraticTwist W d)⁄K).Point) := by
  classical
  let D := shortQuadraticTwist W d
  let f := algebraMap K L
  let sc (p : L × L) := (t ^ 2 * p.1, t ^ 3 * p.2)
  let ec (p : K × K) := (f p.1, f p.2)
  have fixed := mem_range_of_quadraticAut_fixed hd s hs
  have hQ (P : involutionAnti (ellipticGaloisAction W s)) :
      ∃ Q : (D⁄K).Point, Option.map ec (pointCoordinates Q) =
        Option.map sc (pointCoordinates P.val) := by
    obtain ⟨P, hP⟩ := P
    have ha : ellipticGaloisAction W s P = -P :=
      eq_neg_of_add_eq_zero_left (show ellipticGaloisAction W s P + P = 0 from hP)
    cases P with
    | zero => exact ⟨0, rfl⟩
    | some x y hxy =>
      have he : (W⁄L).negY x y = -y := by
        change -y - f W.a₁ * x - f W.a₃ = -y
        simp [h1, h3]
      have hxy' : s.toAlgHom x = x ∧ s.toAlgHom y = (W⁄L).negY x y := by
        change Point.map s.toAlgHom (Point.some x y hxy) = -Point.some x y hxy at ha
        simpa only [Point.map_some, Point.neg_some, Point.some.injEq] using ha
      have hx : s x = x := hxy'.1
      have hy : s y = -y := hxy'.2.trans he
      have hsx : s (t ^ 2 * x) = t ^ 2 * x := by
        rw [map_mul, map_pow, hst, hx]
        ring
      have hsy : s (t ^ 3 * y) = t ^ 3 * y := by
        rw [map_mul, map_pow, hst, hy]
        ring
      obtain ⟨a, ha⟩ := fixed _ hsx
      obtain ⟨b, hb⟩ := fixed _ hsy
      have old : y ^ 2 = x ^ 3 + f W.a₂ * x ^ 2 + f W.a₄ * x + f W.a₆ := by
        have h := ((W⁄L).equation_iff x y).mp hxy.1
        change y ^ 2 + f W.a₁ * x * y + f W.a₃ * y =
          x ^ 3 + f W.a₂ * x ^ 2 + f W.a₄ * x + f W.a₆ at h
        simpa [h1, h3] using h
      have new : (D⁄L).Equation (f a) (f b) := by
        rw [(D⁄L).equation_iff, ha, hb]
        change (t ^ 3 * y) ^ 2 + f 0 * (t ^ 2 * x) * (t ^ 3 * y) +
          f 0 * (t ^ 3 * y) =
          (t ^ 2 * x) ^ 3 + f (d * W.a₂) * (t ^ 2 * x) ^ 2 +
            f (d ^ 2 * W.a₄) * (t ^ 2 * x) + f (d ^ 3 * W.a₆)
        simp only [map_zero, zero_mul, add_zero, map_mul, map_pow]
        have htd : f d = t ^ 2 := ht2.symm
        rw [htd]
        calc
          (t ^ 3 * y) ^ 2 = t ^ 6 * y ^ 2 := by ring
          _ = _ := by rw [old]; ring
      have hab := (D.baseChange_equation (Algebra.ofId K L).injective a b).mp new
      exact ⟨Point.some a b ((D⁄K).equation_iff_nonsingular.mp hab), by
        exact congrArg some (Prod.ext ha hb)⟩
  choose g hg using hQ
  refine ⟨⟨g, fun P Q h => Subtype.ext (pointCoordinates_injective ?_)⟩⟩
  exact scalePointCoordinates_injective t ht ((hg P).symm.trans ((congrArg
    (fun X => Option.map ec (pointCoordinates X)) h).trans (hg Q)))

theorem elliptic_rank_stable_of_twist_rank_zero [FiniteDimensional K L] [IsGalois K L]
    [Module.Finite ℤ (W⁄L).Point]
    (h1 : W.a₁ = 0) (h3 : W.a₃ = 0)
    (d : K) (t : L) (ht : t ≠ 0) (ht2 : t ^ 2 = algebraMap K L d)
    (hd : Module.finrank K L = 2) (s : L ≃ₐ[K] L) (hs : s ≠ 1) (hst : s t = -t)
    [((shortQuadraticTwist W d)⁄K).IsElliptic]
    [Module.Finite ℤ ((shortQuadraticTwist W d)⁄K).Point]
    (hrank : Module.finrank ℤ ((shortQuadraticTwist W d)⁄K).Point = 0) :
    Module.finrank ℤ (W⁄K).Point = Module.finrank ℤ (W⁄L).Point := by
  classical
  let A := involutionAnti (ellipticGaloisAction W s)
  have htors := Module.finrank_eq_zero_iff_isTorsion.mp hrank
  let : Finite ((shortQuadraticTwist W d)⁄K).Point := by
    apply Module.finite_of_fg_torsion
    exact htors
  obtain ⟨g⟩ := ellipticAnti_injects_twist W h1 h3 d t ht ht2 hd s hs hst
  let : Finite A := Finite.of_injective g g.injective
  let : Fintype A := Fintype.ofFinite A
  apply (elliptic_finrank_quadratic_eq_iff W hd s hs).mpr
  intro P
  refine ⟨⟨(Fintype.card A : ℤ), mem_nonZeroDivisors_of_ne_zero ?_⟩, ?_⟩
  · exact_mod_cast Fintype.card_ne_zero
  · change (Fintype.card A : ℤ) • P = 0
    exact_mod_cast (card_nsmul_eq_zero : Fintype.card A • P = 0)

theorem elliptic_rank_stable_of_nonsquare_twist_rank_zero [FiniteDimensional K L] [IsGalois K L]
    [Module.Finite ℤ (W⁄L).Point]
    (h1 : W.a₁ = 0) (h3 : W.a₃ = 0)
    (d : K) (hdns : ¬ IsSquare d) (t : L) (ht2 : t ^ 2 = algebraMap K L d)
    (hd : Module.finrank K L = 2)
    [((shortQuadraticTwist W d)⁄K).IsElliptic]
    [Module.Finite ℤ ((shortQuadraticTwist W d)⁄K).Point]
    (hrank : Module.finrank ℤ ((shortQuadraticTwist W d)⁄K).Point = 0) :
    Module.finrank ℤ (W⁄K).Point = Module.finrank ℤ (W⁄L).Point := by
  have hc := (IsGalois.card_aut_eq_finrank K L).trans hd
  obtain ⟨s, hs, _⟩ := (Nat.card_eq_two_iff' (1 : L ≃ₐ[K] L)).mp hc
  have ht : t ≠ 0 := by
    intro h
    apply hdns
    have hz : algebraMap K L d = algebraMap K L 0 := by simpa [h] using ht2.symm
    exact ⟨0, by simpa using (algebraMap K L).injective hz⟩
  have hs2 : (s t) ^ 2 = t ^ 2 := by
    rw [← map_pow, ht2, AlgEquiv.commutes]
  have hst : s t = -t := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hs2 with hx | hx
    · exfalso
      obtain ⟨a, ha⟩ := mem_range_of_quadraticAut_fixed hd s hs t hx
      apply hdns
      rw [← ha, ← map_pow] at ht2
      exact (isSquare_iff_exists_sq d).2 ⟨a, ((algebraMap K L).injective ht2).symm⟩
    · exact hx
  exact elliptic_rank_stable_of_twist_rank_zero W h1 h3 d t ht ht2 hd s hs hst hrank

end QuadraticTwist

end ManinKP
end

section
namespace ManinKP

open WeierstrassCurve WeierstrassCurve.Affine NumberField
open scoped WeierstrassCurve.Affine

def zywinaCurve {K : Type*} [CommRing K] (a b d : K) : WeierstrassCurve K :=
  ⟨0, 4 * a * (a + b) * d, 0, 2 * a * (a + b) ^ 2 * (a - b) * d ^ 2, 0⟩

theorem zywinaCurve_Δ {K : Type*} [CommRing K] (a b d : K) :
    (zywinaCurve a b d).Δ = 2 ^ 9 * a ^ 3 * (a + b) ^ 7 * (a - b) ^ 2 * d ^ 6 := by
  simp only [zywinaCurve, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  ring

theorem zywinaCurve_isElliptic {K : Type*} [Field K] [CharZero K] {a b d : K}
    (hab : a * b * (a + b) * (a - b) ≠ 0) (hd : d ≠ 0) : (zywinaCurve a b d).IsElliptic := by
  refine ⟨isUnit_iff_ne_zero.mpr ?_⟩
  rw [zywinaCurve_Δ]
  have ha : a ≠ 0 := fun h => hab (by rw [h]; ring)
  have hp : a + b ≠ 0 := fun h => hab (by rw [h]; ring)
  have hm : a - b ≠ 0 := fun h => hab (by rw [h]; ring)
  have h2 : (2 : K) ≠ 0 := two_ne_zero
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero _ h2)
    (pow_ne_zero _ ha)) (pow_ne_zero _ hp)) (pow_ne_zero _ hm)) (pow_ne_zero _ hd)

theorem shortQuadraticTwist_zywinaCurve {K : Type*} [Field K] (a b D : K) :
    shortQuadraticTwist (zywinaCurve a b 1).toAffine D = (zywinaCurve a b D).toAffine := by
  simp only [shortQuadraticTwist, zywinaCurve, WeierstrassCurve.toAffine]
  congr 1 <;> ring

def ZywinaCore : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K] (D : K), ¬ IsSquare D →
    ∃ a b : K, a * b * (a + b) * (a - b) ≠ 0 ∧
      0 < Module.finrank ℤ (zywinaCurve a b 1).toAffine.Point ∧
      Module.finrank ℤ (zywinaCurve a b D).toAffine.Point = 0

theorem exists_sqrt_generator {K L : Type*} [Field K] [Field L] [Algebra K L] [CharZero K]
    [IsGalois K L] (hd : Module.finrank K L = 2) :
    ∃ (t : L) (D : K), t ^ 2 = algebraMap K L D ∧ ¬ IsSquare D := by
  haveI : FiniteDimensional K L := Module.finite_of_finrank_pos (by omega)
  have hc := (IsGalois.card_aut_eq_finrank K L).trans hd
  obtain ⟨s, hs, _⟩ := (Nat.card_eq_two_iff' (1 : L ≃ₐ[K] L)).mp hc
  have hfix (y : L) (hy : s y = y) : ∃ c : K, algebraMap K L c = y :=
    mem_range_of_quadraticAut_fixed hd s hs y hy
  have hne : ∃ y : L, s y ≠ y := by
    by_contra h
    push_neg at h
    exact hs (AlgEquiv.ext h)
  obtain ⟨y, hy⟩ := hne
  have hs2 : ∀ z : L, s (s z) = z := by
    intro z
    have : s * s = 1 := by
      have h1 : orderOf s = 2 := by
        have hdvd : orderOf s ∣ 2 := hc ▸ orderOf_dvd_natCard s
        rcases (Nat.dvd_prime Nat.prime_two).mp hdvd with h | h
        · exact absurd (orderOf_eq_one_iff.mp h) hs
        · exact h
      rw [← sq, ← h1, pow_orderOf_eq_one]
    exact congrArg (fun f : L ≃ₐ[K] L => f z) this
  let t : L := y - s y
  have hst : s t = -t := by simp only [t, map_sub, hs2]; ring
  have ht0 : t ≠ 0 := fun h => hy (by
    have h' : y - s y = 0 := h
    exact (sub_eq_zero.mp h').symm)
  haveI : CharZero L := charZero_of_injective_algebraMap (algebraMap K L).injective
  have hneg (h : -t = t) : False := by
    have h2 : (2 : L) * t = 0 := by linear_combination -h
    exact ht0 ((mul_eq_zero.mp h2).resolve_left two_ne_zero)
  obtain ⟨D, hD⟩ := hfix (t ^ 2) (by rw [map_pow, hst]; ring)
  refine ⟨t, D, hD.symm, ?_⟩
  rintro ⟨c, rfl⟩
  have hsq : t ^ 2 = (algebraMap K L c) ^ 2 := by rw [← hD, map_mul, sq]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h | h
  · have : s t = t := by rw [h, AlgEquiv.commutes]
    rw [hst] at this
    exact hneg this
  · have : s t = t := by rw [h, map_neg, AlgEquiv.commutes]
    rw [hst] at this
    exact hneg this

theorem koymansPaganoRankStability_of_zywinaCore (hZ : ZywinaCore) :
    KoymansPaganoRankStability := by
  intro K L _ _ _ _ _ _ _ hd
  haveI : Algebra.IsQuadraticExtension K L := { finrank_eq_two' := hd }
  haveI : FiniteDimensional K L := Module.finite_of_finrank_pos (by omega)
  obtain ⟨t, D, ht2, hDns⟩ := exists_sqrt_generator (K := K) (L := L) hd
  obtain ⟨a, b, hab, hpos, hzero⟩ := hZ K D hDns
  have hD0 : D ≠ 0 := by rintro rfl; exact hDns ⟨0, by ring⟩
  haveI hE := zywinaCurve_isElliptic hab (one_ne_zero (α := K))
  haveI hED := zywinaCurve_isElliptic hab hD0
  let W := (zywinaCurve a b 1).toAffine
  haveI : (W⁄L).IsElliptic := inferInstanceAs ((zywinaCurve a b 1).map (algebraMap K L)).IsElliptic
  haveI : Module.Finite ℤ ((zywinaCurve a b 1).baseChange L).toAffine.Point :=
    mordellWeilNumberField L _
  haveI : Module.Finite ℤ (zywinaCurve a b D).toAffine.Point := mordellWeilNumberField K _
  have e := shortQuadraticTwist_zywinaCurve a b D
  haveI : ((shortQuadraticTwist W D)⁄K).IsElliptic := by
    change (zywinaCurve a b D).IsElliptic.{0} at hED
    rw [show (shortQuadraticTwist W D)⁄K = (zywinaCurve a b D).toAffine from e]
    exact hED
  haveI : Module.Finite ℤ ((shortQuadraticTwist W D)⁄K).Point := by
    rw [show (shortQuadraticTwist W D)⁄K = (zywinaCurve a b D).toAffine from e]
    infer_instance
  have hr : Module.finrank ℤ ((shortQuadraticTwist W D)⁄K).Point = 0 := by
    rw [show (shortQuadraticTwist W D)⁄K = (zywinaCurve a b D).toAffine from e]
    exact hzero
  have key := elliptic_rank_stable_of_nonsquare_twist_rank_zero W rfl rfl D hDns t ht2 hd hr
  exact ⟨zywinaCurve a b 1, hE, key.symm, hpos⟩


end ManinKP
end


-- ZywinaAssembly
section
section

namespace ManinKP

open IsDedekindDomain NumberField WeierstrassCurve

def InAdicBall {K : Type*} [Field K] [NumberField K] (p : HeightOneSpectrum (𝓞 K))
    (x₀ x : K) (N : ℕ) : Prop :=
  p.valuation K (x - x₀) ≤ WithZero.exp (-(N : ℤ))

def PrimeAP3Triple {K : Type*} [Field K] [NumberField K] (S : Set (HeightOneSpectrum (𝓞 K)))
    (a b : S.integer K) : Prop :=
  Prime a ∧ Prime (a + b) ∧ Prime (a - b) ∧
    ¬ Associated a (a + b) ∧ ¬ Associated a (a - b) ∧ ¬ Associated (a + b) (a - b)

def PrimeAP3NumberField : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (S : Finset (HeightOneSpectrum (𝓞 K)))
    (a₀ b₀ : HeightOneSpectrum (𝓞 K) → K) (N : ℕ) (ε : ℝ), 0 < ε →
    ∃ a b : (S : Set (HeightOneSpectrum (𝓞 K))).integer K, a ≠ 0 ∧ b ≠ 0 ∧
      (∀ p ∈ S, InAdicBall p (a₀ p) (a : K) N ∧ InAdicBall p (b₀ p) (b : K) N) ∧
      (∀ (w : InfinitePlace K) (hw : w.IsReal),
        |InfinitePlace.embedding_of_isReal hw (a : K) / InfinitePlace.embedding_of_isReal hw (b : K)
            - 1 / 2| < ε ∧
          0 < InfinitePlace.embedding_of_isReal hw (b : K)) ∧
      PrimeAP3Triple (S : Set (HeightOneSpectrum (𝓞 K))) a b

def ZywinaTheorem15 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K] (D : K), ¬ IsSquare D →
    ∃ (S : Finset (HeightOneSpectrum (𝓞 K))) (a₀ b₀ : HeightOneSpectrum (𝓞 K) → K) (N : ℕ),
      ∀ a b : (S : Set (HeightOneSpectrum (𝓞 K))).integer K,
        PrimeAP3Triple (S : Set (HeightOneSpectrum (𝓞 K))) a b →
        (∀ p ∈ S, InAdicBall p (a₀ p) (a : K) N ∧ InAdicBall p (b₀ p) (b : K) N) →
        (∀ (w : InfinitePlace K) (hw : w.IsReal),
          0 < InfinitePlace.embedding_of_isReal hw (a : K) ∧
            InfinitePlace.embedding_of_isReal hw (a : K) <
              InfinitePlace.embedding_of_isReal hw (b : K)) →
        Module.finrank ℤ (zywinaCurve (a : K) (b : K) 1).toAffine.Point = 1 ∧
          Module.finrank ℤ (zywinaCurve (a : K) (b : K) D).toAffine.Point = 0

theorem real_order_of_ratio_near_half {x y : ℝ} (h : |x / y - 1 / 2| < 1 / 2) (hy : 0 < y) :
    0 < x ∧ x < y := by
  rw [abs_sub_lt_iff] at h
  have h1 : 0 < x / y := by linarith
  have h2 : x / y < 1 := by linarith
  refine ⟨(div_pos_iff_of_pos_right hy).mp h1, ?_⟩
  rwa [div_lt_one hy] at h2

theorem zywinaCore_of_theorem15 (hAP : PrimeAP3NumberField) (h15 : ZywinaTheorem15) :
    ZywinaCore := by
  intro K _ _ _ D hD
  obtain ⟨S, a₀, b₀, N, h⟩ := h15 K D hD
  obtain ⟨a, b, -, hb0, hball, hreal, hP⟩ := hAP K S a₀ b₀ N (1 / 2) (by norm_num)
  have hr := h a b hP hball (fun w hw =>
    real_order_of_ratio_near_half (hreal w hw).1 (hreal w hw).2)
  have hne : ∀ x : (S : Set (HeightOneSpectrum (𝓞 K))).integer K, Prime x → (x : K) ≠ 0 :=
    fun x hx h0 => hx.ne_zero (Subtype.ext h0)
  have ha := hne a hP.1
  have hp := hne _ hP.2.1
  have hm := hne _ hP.2.2.1
  have hb : (b : K) ≠ 0 := fun h0 => hb0 (Subtype.ext h0)
  push_cast at hp hm
  refine ⟨a, b, mul_ne_zero (mul_ne_zero (mul_ne_zero ha hb) hp) hm, ?_, hr.2⟩
  rw [hr.1]
  exact Nat.one_pos

theorem koymansPaganoRankStability_of_theorem15 (hAP : PrimeAP3NumberField)
    (h15 : ZywinaTheorem15) : KoymansPaganoRankStability :=
  koymansPaganoRankStability_of_zywinaCore (zywinaCore_of_theorem15 hAP h15)

end ManinKP

namespace ManinKP

open IsDedekindDomain NumberField WeierstrassCurve

section SquareClasses

variable {K : Type*} [Field K] [NumberField K] {S : Set (HeightOneSpectrum (𝓞 K))}

theorem mem_integer_of_sq_mem {c : K} (h : c ^ 2 ∈ S.integer K) : c ∈ S.integer K := by
  intro v hv
  have h' := h v hv
  rw [map_pow] at h'
  exact (pow_le_one_iff two_ne_zero).mp h'

theorem not_isSquare_coe_mul_of_prime {π u : S.integer K} (hπ : Prime π) (hu : ¬ π ∣ u) :
    ¬ IsSquare ((π * u : S.integer K) : K) := by
  rintro ⟨c, hc⟩
  have hc2 : c ^ 2 ∈ S.integer K := by rw [sq, ← hc]; exact (π * u).2
  set c' : S.integer K := ⟨c, mem_integer_of_sq_mem hc2⟩
  have hcc : π * u = c' * c' := Subtype.ext (by rw [hc]; rfl)
  have hdvd : π ∣ c' := by
    rcases hπ.dvd_or_dvd (show π ∣ c' * c' from hcc ▸ dvd_mul_right π u) with h | h <;> exact h
  obtain ⟨e, he⟩ := hdvd
  apply hu
  refine ⟨e * e, ?_⟩
  have : π * u = π * (π * (e * e)) := by rw [hcc, he]; ring
  exact mul_left_cancel₀ hπ.ne_zero this

theorem prime_not_dvd_of_unit_mul {π u v : S.integer K} (hπ : Prime π) (hu : IsUnit u)
    (hv : Prime v) (hπv : ¬ Associated π v) : ¬ π ∣ u * v := by
  intro h
  rcases hπ.dvd_or_dvd h with h | h
  · exact hπ.not_unit (isUnit_of_dvd_unit h hu)
  · exact hπv (hπ.associated_of_dvd hv h)

structure ZywinaPrimeData (S : Set (HeightOneSpectrum (𝓞 K))) (a b : S.integer K) : Prop where
  two_unit : IsUnit (2 : S.integer K)
  pa : Prime a
  pp : Prime (a + b)
  pm : Prime (a - b)
  ap : ¬ Associated a (a + b)
  am : ¬ Associated a (a - b)
  pmm : ¬ Associated (a + b) (a - b)

variable {a b : S.integer K}

@[simp] theorem coe_two_integer : ((2 : S.integer K) : K) = 2 := rfl
@[simp] theorem coe_four_integer : ((4 : S.integer K) : K) = 4 := rfl

theorem ZywinaPrimeData.not_isSquare_two_a_plus (h : ZywinaPrimeData S a b) :
    ¬ IsSquare (2 * (a : K) * ((a : K) + b)) := by
  have := not_isSquare_coe_mul_of_prime h.pa
    (prime_not_dvd_of_unit_mul h.pa h.two_unit h.pp h.ap)
  convert this using 2
  push_cast; simp only [coe_two_integer, coe_four_integer]; ring

theorem ZywinaPrimeData.not_isSquare_two_a_minus (h : ZywinaPrimeData S a b) :
    ¬ IsSquare (2 * (a : K) * ((a : K) - b)) := by
  have := not_isSquare_coe_mul_of_prime h.pa
    (prime_not_dvd_of_unit_mul h.pa h.two_unit h.pm h.am)
  convert this using 2
  push_cast; simp only [coe_two_integer, coe_four_integer]; ring

theorem ZywinaPrimeData.not_isSquare_neg_two_a_plus (h : ZywinaPrimeData S a b) :
    ¬ IsSquare (-2 * (a : K) * ((a : K) + b)) := by
  have := not_isSquare_coe_mul_of_prime h.pa
    (prime_not_dvd_of_unit_mul h.pa h.two_unit.neg h.pp h.ap)
  convert this using 2
  push_cast; simp only [coe_two_integer, coe_four_integer]; ring

theorem ZywinaPrimeData.not_isSquare_prod (h : ZywinaPrimeData S a b) :
    ¬ IsSquare (2 * (a : K) * ((a : K) - b) * (-2 * (a : K) * ((a : K) + b))) := by
  have hpa : ¬ (a + b) ∣ a := fun hd => h.ap (h.pp.associated_of_dvd h.pa hd).symm
  have hpm : ¬ (a + b) ∣ (a - b) := fun hd => h.pmm (h.pp.associated_of_dvd h.pm hd)
  have h4 : IsUnit (-4 : S.integer K) := by
    have : (-4 : S.integer K) = -(2 * 2) := by norm_num
    rw [this]; exact (h.two_unit.mul h.two_unit).neg
  have hu : ¬ (a + b) ∣ (-4) * (a * a) * (a - b) := by
    intro hd
    rcases h.pp.dvd_or_dvd hd with hd | hd
    · rcases h.pp.dvd_or_dvd hd with hd | hd
      · exact h.pp.not_unit (isUnit_of_dvd_unit hd h4)
      · rcases h.pp.dvd_or_dvd hd with hd | hd <;> exact hpa hd
    · exact hpm hd
  have := not_isSquare_coe_mul_of_prime h.pp hu
  convert this using 2
  push_cast; simp only [coe_two_integer, coe_four_integer]; ring

theorem not_isSquare_coe_mul_unit_of_prime {π u D : S.integer K} (hπ : Prime π)
    (hu : ¬ π ∣ u) (hD : IsUnit D) : ¬ IsSquare ((π * (u * D) : S.integer K) : K) := by
  refine not_isSquare_coe_mul_of_prime hπ fun hd => hu ?_
  obtain ⟨D', hD'⟩ := hD.exists_right_inv
  have := dvd_mul_of_dvd_left hd D'
  rwa [mul_assoc, hD', mul_one] at this

end SquareClasses

section TwoTorsion

variable {K : Type*} [Field K]

theorem isSquare_of_isSquare_mul_sq {x y : K} (hy : y ≠ 0) (h : IsSquare (x * y ^ 2)) :
    IsSquare x := by
  obtain ⟨c, hc⟩ := h
  exact ⟨c / y, by field_simp; linear_combination hc⟩

theorem card_ker_two_eq_two [DecidableEq K] (W : Affine K) [W.IsCharNeTwoNF] [W.IsElliptic]
    (h6 : W.a₆ = 0) (hns : ¬ IsSquare (W.a₂ ^ 2 - 4 * W.a₄)) :
    Nat.card (nsmulAddMonoidHom (α := W.Point) 2).ker = 2 := by
  rw [WeierstrassCurve.Affine.card_ker_nsmul_two (W := W)]
  have : Nat.card {x : K // W.f.eval x = 0} = 1 := by
    rw [Nat.card_eq_one_iff_exists]
    refine ⟨⟨0, by simp [WeierstrassCurve.Affine.f, h6]⟩, fun ⟨y, hy⟩ => Subtype.ext ?_⟩
    simp only [WeierstrassCurve.Affine.f, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X, h6, add_zero] at hy
    by_contra hy0
    have hq : y ^ 2 + W.a₂ * y + W.a₄ = 0 := by
      have : y * (y ^ 2 + W.a₂ * y + W.a₄) = 0 := by linear_combination hy
      exact (mul_eq_zero.mp this).resolve_left hy0
    exact hns ⟨2 * y + W.a₂, by linear_combination (-4) * hq⟩
  rw [this]

variable [CharZero K] [DecidableEq K]

theorem zywinaCurve_card_ker_two {a b d : K} (hab : a * b * (a + b) * (a - b) ≠ 0) (hd : d ≠ 0)
    (hns : ¬ IsSquare (2 * a * (a + b))) :
    haveI := zywinaCurve_isElliptic hab hd
    haveI : (zywinaCurve a b d).toAffine.IsCharNeTwoNF := ⟨rfl, rfl⟩
    Nat.card (nsmulAddMonoidHom (α := (zywinaCurve a b d).toAffine.Point) 2).ker = 2 := by
  haveI := zywinaCurve_isElliptic hab hd
  haveI : (zywinaCurve a b d).toAffine.IsCharNeTwoNF := ⟨rfl, rfl⟩
  have hp : a + b ≠ 0 := fun h => hab (by rw [h]; ring)
  refine card_ker_two_eq_two _ rfl fun hsq => hns (isSquare_of_isSquare_mul_sq
    (y := 2 * (a + b) * d) (by simp [hp, hd]) ?_)
  convert hsq using 1
  simp only [zywinaCurve, WeierstrassCurve.toAffine]
  ring

theorem zywinaIsogenous_card_ker_two {a b d : K} (W : Affine K) [W.IsCharNeTwoNF] [W.IsElliptic]
    (h2 : W.a₂ = -8 * a * (a + b) * d) (h4 : W.a₄ = 8 * a * (a + b) ^ 3 * d ^ 2) (h6 : W.a₆ = 0)
    (hp : a + b ≠ 0) (hd : d ≠ 0) (hns : ¬ IsSquare (2 * a * (a - b))) :
    Nat.card (nsmulAddMonoidHom (α := W.Point) 2).ker = 2 := by
  refine card_ker_two_eq_two W h6 fun hsq => hns (isSquare_of_isSquare_mul_sq
    (y := 4 * (a + b) * d) (by simp [hp, hd]) ?_)
  convert hsq using 1
  rw [h2, h4]
  ring

end TwoTorsion

end ManinKP
namespace ManinKP

open IsDedekindDomain NumberField WeierstrassCurve

theorem prime_iff_span_isPrime_ne_bot {R : Type*} [CommRing R] [IsDomain R] (x : R) :
    Prime x ↔ (Ideal.span {x}).IsPrime ∧ Ideal.span {x} ≠ ⊥ := by
  constructor
  · intro hx
    exact ⟨(Ideal.span_singleton_prime hx.ne_zero).mpr hx,
      by rw [Ne, Ideal.span_singleton_eq_bot]; exact hx.ne_zero⟩
  · rintro ⟨h1, h2⟩
    have hx : x ≠ 0 := by rintro rfl; exact h2 (by simp)
    exact (Ideal.span_singleton_prime hx).mp h1

theorem associated_iff_span_eq {R : Type*} [CommRing R] [IsDomain R] (x y : R) :
    Associated x y ↔ Ideal.span {x} = Ideal.span {y} :=
  Ideal.span_singleton_eq_span_singleton.symm

section Counts

variable {K : Type*} [Field K] [NumberField K] {S : Set (HeightOneSpectrum (𝓞 K))}

theorem PrimeAP3Triple.coe_ne_zero {a b : S.integer K} (h : PrimeAP3Triple S a b) :
    (a : K) * b * (a + b) * (a - b) ≠ 0 := by
  have hne : ∀ x : S.integer K, Prime x → (x : K) ≠ 0 :=
    fun x hx h0 => hx.ne_zero (Subtype.ext h0)
  have ha := hne a h.1
  have hp := hne _ h.2.1
  have hm := hne _ h.2.2.1
  have hb : (b : K) ≠ 0 := by
    intro hb0
    have : b = 0 := Subtype.ext hb0
    exact h.2.2.2.1 (by rw [this, add_zero])
  push_cast at hp hm
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero ha hb) hp) hm

theorem PrimeAP3Triple.zywinaPrimeData {a b : S.integer K} (h : PrimeAP3Triple S a b)
    (h2 : IsUnit (2 : S.integer K)) : ZywinaPrimeData S a b :=
  ⟨h2, h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2⟩

end Counts

theorem index_two_eq_of_card_ker_two {K : Type*} [Field K] [NumberField K] [DecidableEq K]
    (W : Affine K) [W.IsElliptic]
    (hker : Nat.card (nsmulAddMonoidHom (α := W.Point) 2).ker = 2) :
    (nsmulAddMonoidHom (α := W.Point) 2).range.index = 2 ^ (Module.finrank ℤ W.Point + 1) := by
  haveI : AddGroup.FG W.Point := WeierstrassCurve.Affine.fg_point_of_numberField (W := W)
  rw [AddSubgroup.index_range_nsmul_of_fg W.Point two_ne_zero, hker, pow_succ]

def ZywinaTwoDescentCounts : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K] (D : K), ¬ IsSquare D →
    ∃ (S : Finset (HeightOneSpectrum (𝓞 K))) (a₀ b₀ : HeightOneSpectrum (𝓞 K) → K) (N : ℕ),
      IsUnit (2 : (S : Set (HeightOneSpectrum (𝓞 K))).integer K) ∧
      ∀ a b : (S : Set (HeightOneSpectrum (𝓞 K))).integer K,
        PrimeAP3Triple (S : Set (HeightOneSpectrum (𝓞 K))) a b →
        (∀ p ∈ S, InAdicBall p (a₀ p) (a : K) N ∧ InAdicBall p (b₀ p) (b : K) N) →
        (∀ (w : InfinitePlace K) (hw : w.IsReal),
          0 < InfinitePlace.embedding_of_isReal hw (a : K) ∧
            InfinitePlace.embedding_of_isReal hw (a : K) <
              InfinitePlace.embedding_of_isReal hw (b : K)) →
        (nsmulAddMonoidHom (α := (zywinaCurve (a : K) (b : K) 1).toAffine.Point) 2).range.index
            = 4 ∧
          (nsmulAddMonoidHom (α := (zywinaCurve (a : K) (b : K) D).toAffine.Point) 2).range.index
            = 2

theorem zywinaCurve_finrank_of_index {K : Type*} [Field K] [NumberField K] [DecidableEq K]
    {S : Set (HeightOneSpectrum (𝓞 K))} {a b : S.integer K} (h : ZywinaPrimeData S a b)
    (hab : (a : K) * b * (a + b) * (a - b) ≠ 0) {d : K} (hd : d ≠ 0) {r : ℕ}
    (hidx : (nsmulAddMonoidHom (α := (zywinaCurve (a : K) (b : K) d).toAffine.Point) 2).range.index
      = 2 ^ (r + 1)) :
    Module.finrank ℤ (zywinaCurve (a : K) (b : K) d).toAffine.Point = r := by
  haveI := zywinaCurve_isElliptic hab hd
  have hk := zywinaCurve_card_ker_two hab hd h.not_isSquare_two_a_plus
  rw [index_two_eq_of_card_ker_two _ hk] at hidx
  exact Nat.succ_injective (Nat.pow_right_injective (le_refl 2) hidx)

theorem zywinaTheorem15_of_twoDescentCounts (h : ZywinaTwoDescentCounts) : ZywinaTheorem15 := by
  intro K _ _ _ D hD
  obtain ⟨S, a₀, b₀, N, h2, hS⟩ := h K D hD
  refine ⟨S, a₀, b₀, N, fun a b hP hball hreal => ?_⟩
  obtain ⟨i1, iD⟩ := hS a b hP hball hreal
  have hZ := hP.zywinaPrimeData h2
  have hab := hP.coe_ne_zero
  have hD0 : D ≠ 0 := by rintro rfl; exact hD ⟨0, by ring⟩
  exact ⟨zywinaCurve_finrank_of_index hZ hab one_ne_zero (r := 1) (by rw [i1]; norm_num),
    zywinaCurve_finrank_of_index hZ hab hD0 (r := 0) (by rw [iD]; norm_num)⟩

theorem zywinaCore_of_twoDescentCounts (hAP : PrimeAP3NumberField)
    (h : ZywinaTwoDescentCounts) : ZywinaCore :=
  zywinaCore_of_theorem15 hAP (zywinaTheorem15_of_twoDescentCounts h)

end ManinKP

end

end

-- KPSelmerDescent
section
namespace ManinKP.KPSelmer

open WeierstrassCurve WeierstrassCurve.Affine Polynomial IsDedekindDomain NumberField
open scoped WeierstrassCurve.Affine

section Descent

variable {K : Type*} [Field K] [DecidableEq K] (W : Affine K) [W.IsElliptic] [W.IsCharNeTwoNF]

noncomputable def quotientTwoEquivRange :
    Multiplicative W.Point ⧸ (nsmulAddMonoidHom (α := W.Point) 2).range.toSubgroup ≃*
      (μ (W := W)).range :=
  (QuotientGroup.quotientMulEquivOfEq (ker_μ_eq (W := W)).symm).trans
    (QuotientGroup.quotientKerEquivRange _)

noncomputable def descentInto (H : Subgroup W.M) (hH : (μ (W := W)).range ≤ H) :
    Multiplicative W.Point ⧸ (nsmulAddMonoidHom (α := W.Point) 2).range.toSubgroup →* H :=
  (Subgroup.inclusion hH).comp (quotientTwoEquivRange W).toMonoidHom

theorem descentInto_injective (H : Subgroup W.M) (hH : (μ (W := W)).range ≤ H) :
    Function.Injective (descentInto W H hH) :=
  (Subgroup.inclusion_injective hH).comp (quotientTwoEquivRange W).injective

theorem index_two_le_card (H : Subgroup W.M) (hH : (μ (W := W)).range ≤ H) [Finite H] :
    (nsmulAddMonoidHom (α := W.Point) 2).range.index ≤ Nat.card H := by
  rw [← AddSubgroup.index_toSubgroup, Subgroup.index]
  exact Nat.card_le_card_of_injective _ (descentInto_injective W H hH)

theorem two_pow_finrank_mul_card_le [AddGroup.FG W.Point] (H : Subgroup W.M)
    (hH : (μ (W := W)).range ≤ H) [Finite H] :
    2 ^ Module.finrank ℤ W.Point * Nat.card (nsmulAddMonoidHom (α := W.Point) 2).ker ≤
      Nat.card H := by
  rw [← AddSubgroup.index_range_nsmul_of_fg W.Point two_ne_zero]
  exact index_two_le_card W H hH

theorem card_ker_two_pos : 0 < Nat.card (nsmulAddMonoidHom (α := W.Point) 2).ker := by
  rw [card_ker_nsmul_two]; omega

theorem finrank_eq_zero_of_card_le [AddGroup.FG W.Point] (H : Subgroup W.M)
    (hH : (μ (W := W)).range ≤ H) [Finite H]
    (hmin : Nat.card H ≤ Nat.card (nsmulAddMonoidHom (α := W.Point) 2).ker) :
    Module.finrank ℤ W.Point = 0 := by
  have h := (two_pow_finrank_mul_card_le W H hH).trans hmin
  have hc := card_ker_two_pos W
  have h1 : 2 ^ Module.finrank ℤ W.Point ≤ 1 := by
    by_contra hlt
    push Not at hlt
    have := Nat.mul_lt_mul_of_pos_right hlt hc
    omega
  by_contra hne
  have : 2 ≤ 2 ^ Module.finrank ℤ W.Point :=
    Nat.le_self_pow hne 2
  omega

end Descent

end ManinKP.KPSelmer

namespace ManinKP.KPSelmer

open WeierstrassCurve WeierstrassCurve.Affine Polynomial IsDedekindDomain NumberField
open scoped WeierstrassCurve.Affine

section Local

variable {K : Type*} [Field K] (W : Affine K) (F : Type*) [Field F] [Algebra K F]

theorem f_baseChange : (W⁄F).f = W.f.map (algebraMap K F) := by
  simp [f, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow]

noncomputable def baseA : W.A →+* (W⁄F).A :=
  AdjoinRoot.lift ((AdjoinRoot.of (W⁄F).f).comp (algebraMap K F)) (AdjoinRoot.root (W⁄F).f) (by
    rw [← eval₂_map, ← f_baseChange]; exact AdjoinRoot.eval₂_root _)

theorem baseA_mk (p : K[X]) :
    baseA W F (AdjoinRoot.mk W.f p) = AdjoinRoot.mk (W⁄F).f (p.map (algebraMap K F)) := by
  rw [baseA, AdjoinRoot.lift_mk, ← eval₂_map, ← AdjoinRoot.aeval_eq]
  rfl

noncomputable def locMap : W.M →* (W⁄F).M :=
  Units.modPow.map (baseA W F).toMonoidHom 2

theorem eval_f_baseChange (x : K) :
    (W⁄F).f.eval (algebraMap K F x) = algebraMap K F (W.f.eval x) := by
  rw [f_baseChange, eval_map, eval₂_at_apply]

instance isElliptic_baseChange [W.IsElliptic] : (W⁄F).IsElliptic :=
  inferInstanceAs (WeierstrassCurve.map W (algebraMap K F)).IsElliptic

instance isCharNeTwoNF_baseChange [W.IsCharNeTwoNF] : (W⁄F).IsCharNeTwoNF :=
  ⟨by simp [IsCharNeTwoNF.a₁ (W := W)], by simp [IsCharNeTwoNF.a₃ (W := W)]⟩

variable [DecidableEq K] [DecidableEq F] [W.IsElliptic] [W.IsCharNeTwoNF]

theorem locMap_μX (x : K) : locMap W F (W.μX x) = (W⁄F).μX (algebraMap K F x) := by
  by_cases hx : W.f.eval x = 0
  · have hx' : (W⁄F).f.eval (algebraMap K F x) = 0 := by
      rw [eval_f_baseChange, hx, map_zero]
    rw [μX_of_eval_f_eq_zero hx, μX_of_eval_f_eq_zero hx', locMap, Units.modPow.map_unit]
    congr 1
    ext
    simp only [IsUnit.unit_spec, RingHom.toMonoidHom_eq_coe, MonoidHom.coe_coe]
    rw [baseA_mk]
    congr 1
    simp [fCofactor, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow]
  · have hx' : (W⁄F).f.eval (algebraMap K F x) ≠ 0 := by
      rw [eval_f_baseChange]; exact (_root_.map_ne_zero _).mpr hx
    rw [μX_of_eval_f_ne_zero hx, μX_of_eval_f_ne_zero hx', locMap, Units.modPow.map_unit]
    congr 1
    ext
    simp only [IsUnit.unit_spec, RingHom.toMonoidHom_eq_coe, MonoidHom.coe_coe]
    rw [baseA_mk]
    congr 1
    simp

theorem locMap_μ_mem_range (P : W.Point) :
    locMap W F (μ (W := W) (.ofAdd P)) ∈ (μ (W := W⁄F)).range := by
  rw [μ_apply]
  match P with
  | 0 => exact ⟨1, by simp⟩
  | .some x y h =>
    refine ⟨.ofAdd (Point.some (algebraMap K F x) (algebraMap K F y)
      ((W.map_nonsingular (algebraMap K F).injective x y).mpr h)), ?_⟩
    rw [μ_apply, μ₀_some, locMap_μX]
    exact μ₀_some (W := W⁄F) _

end Local

end ManinKP.KPSelmer

namespace ManinKP.KPSelmer

open WeierstrassCurve WeierstrassCurve.Affine Polynomial IsDedekindDomain NumberField
open scoped WeierstrassCurve.Affine

section SelmerOf

variable {K : Type*} [Field K] [DecidableEq K] (W : Affine K) [W.IsElliptic] [W.IsCharNeTwoNF]

open Classical in

noncomputable def selmerOf {ι : Type*} (F : ι → Type*) [∀ i, Field (F i)]
    [∀ i, Algebra K (F i)] : Subgroup W.M :=
  ⨅ i, (μ (W := W⁄(F i))).range.comap (locMap W (F i))

theorem range_μ_le_selmerOf {ι : Type*} (F : ι → Type*) [∀ i, Field (F i)]
    [∀ i, Algebra K (F i)] : (μ (W := W)).range ≤ selmerOf W F := by
  classical
  rintro _ ⟨P, rfl⟩
  obtain ⟨P, rfl⟩ := Multiplicative.ofAdd.surjective P
  simp only [selmerOf, Subgroup.mem_iInf]
  intro i
  rw [Subgroup.mem_comap]
  convert locMap_μ_mem_range W (F i) P

end SelmerOf

section NumberField

variable {K : Type*} [Field K] [NumberField K] [DecidableEq K] (W : Affine K) [W.IsElliptic]
  [W.IsCharNeTwoNF]

noncomputable def twoSelmer : Subgroup W.M :=
  W.selmerGroupA (𝓞 K) (W.badPrimes (𝓞 K)) ⊓
    selmerOf W (fun v : HeightOneSpectrum (𝓞 K) => v.adicCompletion K) ⊓
    selmerOf W (fun v : InfinitePlace K => v.Completion)

theorem range_μ_le_twoSelmer : (μ (W := W)).range ≤ twoSelmer W :=
  le_inf (le_inf (W.range_μ_le_selmerGroupA (𝓞 K) (W.badPrimes (𝓞 K))
      (fun _ hv ↦ W.valuation_a₂_le_one_of_notMem_badPrimes (𝓞 K) hv)
      (fun _ hv ↦ W.valuation_a₄_le_one_of_notMem_badPrimes (𝓞 K) hv)
      (fun _ hv ↦ W.valuation_a₆_le_one_of_notMem_badPrimes (𝓞 K) hv)
      (fun _ hv ↦ W.valuation_discr_eq_one_of_notMem_badPrimes (𝓞 K) hv))
    (range_μ_le_selmerOf W _)) (range_μ_le_selmerOf W _)

instance finite_twoSelmer : Finite (twoSelmer W) := by
  have (p : W.f.Factors) : Finite (ClassGroup (W.ringOfIntegersFactor (𝓞 K) p)) :=
    NumberField.finite_classGroup_integralClosure K (AdjoinRoot (p : Polynomial K))
  have (p : W.f.Factors) : Group.FG (W.ringOfIntegersFactor (𝓞 K) p)ˣ :=
    NumberField.fg_units_integralClosure K (AdjoinRoot (p : Polynomial K))
  have := W.finite_selmerGroupA (𝓞 K) (W.badPrimes (𝓞 K)) (W.finite_badPrimes _)
  exact Finite.of_injective _ (Subgroup.inclusion_injective
    (inf_le_left.trans inf_le_left : twoSelmer W ≤ W.selmerGroupA (𝓞 K) (W.badPrimes (𝓞 K))))

instance fg_point_nf : AddGroup.FG W.Point := fg_point_of_numberField (W := W)

noncomputable def descentTwoSelmer :
    Multiplicative W.Point ⧸ (nsmulAddMonoidHom (α := W.Point) 2).range.toSubgroup →*
      twoSelmer W :=
  descentInto W (twoSelmer W) (range_μ_le_twoSelmer W)

theorem descentTwoSelmer_injective : Function.Injective (descentTwoSelmer W) :=
  descentInto_injective W _ _

theorem two_pow_finrank_mul_card_le_twoSelmer :
    2 ^ Module.finrank ℤ W.Point * Nat.card (nsmulAddMonoidHom (α := W.Point) 2).ker ≤
      Nat.card (twoSelmer W) :=
  two_pow_finrank_mul_card_le W _ (range_μ_le_twoSelmer W)

theorem finrank_add_log_le_twoSelmer :
    Module.finrank ℤ W.Point + Nat.log 2 (Nat.card (nsmulAddMonoidHom (α := W.Point) 2).ker) ≤
      Nat.log 2 (Nat.card (twoSelmer W)) := by
  have hc := card_ker_two_pos W
  have key : ∀ r c : ℕ, c ≠ 0 → Nat.log 2 (2 ^ r * c) = r + Nat.log 2 c := by
    intro r c hc0
    induction r with
    | zero => simp
    | succ r ih =>
      rw [pow_succ, mul_assoc, mul_comm 2 c, ← mul_assoc,
        Nat.log_mul_base one_lt_two (by positivity), ih]
      ring
  rw [← key _ _ hc.ne']
  exact Nat.log_mono_right (two_pow_finrank_mul_card_le_twoSelmer W)

def TwoSelmerMinimal : Prop :=
  Nat.card (twoSelmer W) ≤ Nat.card (nsmulAddMonoidHom (α := W.Point) 2).ker

theorem finrank_eq_zero_of_twoSelmerMinimal (h : TwoSelmerMinimal W) :
    Module.finrank ℤ W.Point = 0 :=
  finrank_eq_zero_of_card_le W _ (range_μ_le_twoSelmer W) h

omit [NumberField K] in

theorem card_ker_two_of_three_roots (h : Nat.card {x : K // W.f.eval x = 0} = 3) :
    Nat.card (nsmulAddMonoidHom (α := W.Point) 2).ker = 4 := by
  rw [card_ker_nsmul_two, h]

theorem twoSelmerMinimal_iff_of_three_roots (h : Nat.card {x : K // W.f.eval x = 0} = 3) :
    TwoSelmerMinimal W ↔ Nat.card (twoSelmer W) ≤ 4 := by
  rw [TwoSelmerMinimal, card_ker_two_of_three_roots W h]

end NumberField

end ManinKP.KPSelmer

end

-- ZywinaPhiHat
section
namespace ManinKP.ZywinaPhiHat

open IsDedekindDomain NumberField

abbrev SqCl (F : Type*) [Field F] := Units.modPow F 2

section Field

variable {F : Type*} [Field F]

open Classical in

noncomputable def sqClass (x : F) : SqCl F :=
  if h : x = 0 then 1 else QuotientGroup.mk (Units.mk0 x h)

def kummerSet (α β : F) : Set (SqCl F) :=
  {c | c = sqClass β ∨ ∃ x y : F, x ≠ 0 ∧ y ^ 2 = x ^ 3 + α * x ^ 2 + β * x ∧ c = sqClass x}

def kummerImage (α β : F) : Subgroup (SqCl F) :=
  Subgroup.closure (kummerSet α β)

noncomputable def resSq (E : Type*) [Field E] [Algebra F E] : SqCl F →* SqCl E :=
  Units.modPow.map (algebraMap F E).toMonoidHom 2

theorem resSq_sqClass (E : Type*) [Field E] [Algebra F E] (x : F) :
    resSq E (sqClass x) = sqClass (algebraMap F E x) := by
  unfold sqClass
  by_cases h : x = 0
  · simp [h]
  · have h' : algebraMap F E x ≠ 0 := (map_ne_zero _).mpr h
    rw [dif_neg h, dif_neg h', resSq, Units.modPow.map_mk]
    exact congrArg _ (Units.ext rfl)

theorem kummer_mem_of_point (E : Type*) [Field E] [Algebra F E] (α β x y : F) (hx : x ≠ 0)
    (hxy : y ^ 2 = x ^ 3 + α * x ^ 2 + β * x) :
    resSq E (sqClass x) ∈ kummerImage (algebraMap F E α) (algebraMap F E β) := by
  rw [resSq_sqClass]
  refine Subgroup.subset_closure (Or.inr ⟨algebraMap F E x, algebraMap F E y,
    (map_ne_zero _).mpr hx, ?_, rfl⟩)
  have := congrArg (algebraMap F E) hxy
  simpa only [map_add, map_mul, map_pow] using this

theorem kummer_mem_const (E : Type*) [Field E] [Algebra F E] (α β : F) :
    resSq E (sqClass β) ∈ kummerImage (algebraMap F E α) (algebraMap F E β) := by
  rw [resSq_sqClass]
  exact Subgroup.subset_closure (Or.inl rfl)

end Field

section NumberField

variable {K : Type*} [Field K] [NumberField K]

noncomputable def selmer (α β : K) : Subgroup (SqCl K) :=
  (⨅ v : HeightOneSpectrum (𝓞 K),
      (kummerImage (algebraMap K (v.adicCompletion K) α)
        (algebraMap K (v.adicCompletion K) β)).comap (resSq (v.adicCompletion K))) ⊓
    ⨅ w : InfinitePlace K,
      (kummerImage (algebraMap K w.Completion α) (algebraMap K w.Completion β)).comap
        (resSq w.Completion)

noncomputable def selPhi (α β : K) : Subgroup (SqCl K) := selmer (-2 * α) (α ^ 2 - 4 * β)

noncomputable def selPhiHat (α β : K) : Subgroup (SqCl K) := selmer α β

noncomputable def finCard (α β : K) (v : HeightOneSpectrum (𝓞 K)) : ℕ :=
  Nat.card (kummerImage (algebraMap K (v.adicCompletion K) α)
    (algebraMap K (v.adicCompletion K) β))

noncomputable def infCard (α β : K) (w : InfinitePlace K) : ℕ :=
  Nat.card (kummerImage (algebraMap K w.Completion α) (algebraMap K w.Completion β))

theorem sqClass_mem_selPhiHat (α β x y : K) (hx : x ≠ 0)
    (hxy : y ^ 2 = x ^ 3 + α * x ^ 2 + β * x) : sqClass x ∈ selPhiHat α β := by
  refine Subgroup.mem_inf.mpr ⟨Subgroup.mem_iInf.mpr fun v => ?_,
    Subgroup.mem_iInf.mpr fun w => ?_⟩
  · exact Subgroup.mem_comap.mpr (kummer_mem_of_point _ α β x y hx hxy)
  · exact Subgroup.mem_comap.mpr (kummer_mem_of_point _ α β x y hx hxy)

theorem sqClass_const_mem_selPhiHat (α β : K) : sqClass β ∈ selPhiHat α β := by
  refine Subgroup.mem_inf.mpr ⟨Subgroup.mem_iInf.mpr fun v => ?_,
    Subgroup.mem_iInf.mpr fun w => ?_⟩
  · exact Subgroup.mem_comap.mpr (kummer_mem_const _ α β)
  · exact Subgroup.mem_comap.mpr (kummer_mem_const _ α β)

end NumberField

def CasselsSelmerRatio : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (α β : K), β * (α ^ 2 - 4 * β) ≠ 0 →
    Finite (selPhi α β) ∧ Finite (selPhiHat α β) ∧
    (∃ T : Finset (HeightOneSpectrum (𝓞 K)), ∀ v ∉ T, finCard (-2 * α) (α ^ 2 - 4 * β) v = 2) ∧
    ∀ T : Finset (HeightOneSpectrum (𝓞 K)),
      (∀ v ∉ T, finCard (-2 * α) (α ^ 2 - 4 * β) v = 2) →
      Nat.card (selPhi α β) * 2 ^ (T.card + Fintype.card (InfinitePlace K)) =
        Nat.card (selPhiHat α β) *
          ((∏ v ∈ T, finCard (-2 * α) (α ^ 2 - 4 * β) v) *
            ∏ w, infCard (-2 * α) (α ^ 2 - 4 * β) w)

theorem card_selPhiHat_of_cassels (hC : CasselsSelmerRatio) {K : Type} [Field K] [NumberField K]
    (α β : K) (hne : β * (α ^ 2 - 4 * β) ≠ 0) (T : Finset (HeightOneSpectrum (𝓞 K)))
    (hout : ∀ v ∉ T, finCard (-2 * α) (α ^ 2 - 4 * β) v = 2) (k : ℕ)
    (hprod : (∏ v ∈ T, finCard (-2 * α) (α ^ 2 - 4 * β) v) *
        (∏ w, infCard (-2 * α) (α ^ 2 - 4 * β) w) * 2 ^ k =
      2 ^ (T.card + Fintype.card (InfinitePlace K))) :
    Nat.card (selPhiHat α β) = Nat.card (selPhi α β) * 2 ^ k := by
  obtain ⟨-, -, -, hT⟩ := hC K α β hne
  have h := hT T hout
  generalize (∏ v ∈ T, finCard (-2 * α) (α ^ 2 - 4 * β) v) *
      ∏ w, infCard (-2 * α) (α ^ 2 - 4 * β) w = P at h hprod
  rw [← hprod] at h
  have hP0 : P ≠ 0 := by
    rintro rfl
    rw [zero_mul] at hprod
    exact pow_ne_zero _ two_ne_zero hprod.symm
  apply Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero hP0)
  rw [← h]
  ring

section Zywina

variable {K : Type*} [Field K]

def zA (a b d : K) : K := 4 * a * (a + b) * d

def zB (a b d : K) : K := 2 * a * (a + b) ^ 2 * (a - b) * d ^ 2

theorem zywina_isogenous_coeffs (a b d : K) :
    -2 * zA a b d = -8 * a * (a + b) * d ∧
      zA a b d ^ 2 - 4 * zB a b d = 8 * a * (a + b) ^ 3 * d ^ 2 := by
  constructor <;> (simp only [zA, zB]; ring)

theorem zywina_nondeg [CharZero K] {a b d : K} (hab : a * b * (a + b) * (a - b) ≠ 0)
    (hd : d ≠ 0) : zB a b d * (zA a b d ^ 2 - 4 * zB a b d) ≠ 0 := by
  rw [(zywina_isogenous_coeffs a b d).2]
  have ha : a ≠ 0 := fun h => hab (by rw [h]; ring)
  have hp : a + b ≠ 0 := fun h => hab (by rw [h]; ring)
  have hm : a - b ≠ 0 := fun h => hab (by rw [h]; ring)
  simp only [zB]
  have h2 : (2 : K) ≠ 0 := two_ne_zero
  have h8 : (8 : K) ≠ 0 := by norm_num
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero h2 ha) (pow_ne_zero _ hp))
    hm) (pow_ne_zero _ hd)) (mul_ne_zero (mul_ne_zero (mul_ne_zero h8 ha) (pow_ne_zero _ hp))
    (pow_ne_zero _ hd))

theorem zywina_P1_on_curve (a b : K) :
    (2 * a * (a + b) ^ 2) ^ 2 = (-2 * a * (a + b)) ^ 3 + zA a b 1 * (-2 * a * (a + b)) ^ 2 +
      zB a b 1 * (-2 * a * (a + b)) := by
  simp only [zA, zB]; ring

end Zywina

section ZywinaNF

variable {K : Type} [Field K] [NumberField K]

open scoped Classical

theorem zywina_P0_mem (a b : K) : sqClass (zB a b 1) ∈ selPhiHat (zA a b 1) (zB a b 1) :=
  sqClass_const_mem_selPhiHat _ _

theorem zywina_P1_mem {a b : K} (ha : a ≠ 0) (hp : a + b ≠ 0) :
    sqClass (-2 * a * (a + b)) ∈ selPhiHat (zA a b 1) (zB a b 1) :=
  sqClass_mem_selPhiHat _ _ _ _ (by
    have h2 : (-2 : K) ≠ 0 := by norm_num
    exact mul_ne_zero (mul_ne_zero h2 ha) hp) (zywina_P1_on_curve a b)

theorem prod_local_count (c : HeightOneSpectrum (𝓞 K) → ℕ) (ci : InfinitePlace K → ℕ)
    (A S2 S3 : Finset (HeightOneSpectrum (𝓞 K))) (q1 q2 q3 : HeightOneSpectrum (𝓞 K)) (n : ℕ)
    (h1 : Disjoint A S2) (h2 : Disjoint (A ∪ S2) S3) (h3 : Disjoint (A ∪ S2 ∪ S3) {q1, q2, q3})
    (h12 : q1 ≠ q2) (h13 : q1 ≠ q3) (h23 : q2 ≠ q3)
    (h33 : (∏ v ∈ A, c v) * (∏ w, ci w) * 2 ^ S2.card =
      2 ^ (A.card + Fintype.card (InfinitePlace K)) * 2 ^ (n + 1))
    (hS2 : ∀ v ∈ S2, c v = 4) (hS3 : ∀ v ∈ S3, c v = 1) (hS3c : S3.card = n + 1)
    (hq1 : c q1 = 2) (hq3 : c q3 = 1) :
    (∏ v ∈ A ∪ S2 ∪ S3 ∪ {q1, q2, q3}, c v) * (∏ w, ci w) * 4 =
      2 ^ ((A ∪ S2 ∪ S3 ∪ {q1, q2, q3}).card + Fintype.card (InfinitePlace K)) * c q2 := by
  have hq : ({q1, q2, q3} : Finset (HeightOneSpectrum (𝓞 K))).card = 3 :=
    Finset.card_eq_three.mpr ⟨q1, q2, q3, h12, h13, h23, rfl⟩
  rw [Finset.prod_union h3, Finset.prod_union h2, Finset.prod_union h1,
    Finset.card_union_of_disjoint h3, Finset.card_union_of_disjoint h2,
    Finset.card_union_of_disjoint h1, hq, hS3c, Finset.prod_congr rfl hS2,
    Finset.prod_congr rfl hS3, Finset.prod_const, Finset.prod_const_one,
    Finset.prod_insert (by simp [h12, h13]), Finset.prod_pair h23, hq1, hq3]
  have h4 : (4 : ℕ) ^ S2.card = 2 ^ S2.card * 2 ^ S2.card := by
    rw [← mul_pow]; norm_num
  calc (∏ v ∈ A, c v) * 4 ^ S2.card * 1 * (2 * (c q2 * 1)) * (∏ w, ci w) * 4
      = ((∏ v ∈ A, c v) * (∏ w, ci w) * 2 ^ S2.card) * 2 ^ S2.card * 8 * c q2 := by
        rw [h4]; ring
    _ = _ := by rw [h33]; ring

theorem zywina_lemma39 (hC : CasselsSelmerRatio) {a b D : K}
    (hab : a * b * (a + b) * (a - b) ≠ 0) (hD : D ≠ 0)
    (A S2 S3 : Finset (HeightOneSpectrum (𝓞 K))) (q1 q2 q3 : HeightOneSpectrum (𝓞 K)) (n : ℕ)
    (h1 : Disjoint A S2) (h2 : Disjoint (A ∪ S2) S3) (h3 : Disjoint (A ∪ S2 ∪ S3) {q1, q2, q3})
    (h12 : q1 ≠ q2) (h13 : q1 ≠ q3) (h23 : q2 ≠ q3) (hS3c : S3.card = n + 1)
    (hout : ∀ d ∈ ({1, D} : Set K), ∀ v ∉ A ∪ S2 ∪ S3 ∪ {q1, q2, q3},
      finCard (-2 * zA a b d) (zA a b d ^ 2 - 4 * zB a b d) v = 2)
    (h33 : ∀ d ∈ ({1, D} : Set K),
      (∏ v ∈ A, finCard (-2 * zA a b d) (zA a b d ^ 2 - 4 * zB a b d) v) *
        (∏ w, infCard (-2 * zA a b d) (zA a b d ^ 2 - 4 * zB a b d) w) * 2 ^ S2.card =
      2 ^ (A.card + Fintype.card (InfinitePlace K)) * 2 ^ (n + 1))
    (hS2 : ∀ d ∈ ({1, D} : Set K), ∀ v ∈ S2,
      finCard (-2 * zA a b d) (zA a b d ^ 2 - 4 * zB a b d) v = 4)
    (hS3 : ∀ d ∈ ({1, D} : Set K), ∀ v ∈ S3,
      finCard (-2 * zA a b d) (zA a b d ^ 2 - 4 * zB a b d) v = 1)
    (hq1 : ∀ d ∈ ({1, D} : Set K), finCard (-2 * zA a b d) (zA a b d ^ 2 - 4 * zB a b d) q1 = 2)
    (hq3 : ∀ d ∈ ({1, D} : Set K), finCard (-2 * zA a b d) (zA a b d ^ 2 - 4 * zB a b d) q3 = 1)
    (hq2₁ : finCard (-2 * zA a b 1) (zA a b 1 ^ 2 - 4 * zB a b 1) q2 = 2)
    (hq2D : finCard (-2 * zA a b D) (zA a b D ^ 2 - 4 * zB a b D) q2 = 4) :
    Nat.card (selPhiHat (zA a b 1) (zB a b 1)) = Nat.card (selPhi (zA a b 1) (zB a b 1)) * 2 ∧
      Nat.card (selPhiHat (zA a b D) (zB a b D)) = Nat.card (selPhi (zA a b D) (zB a b D)) := by
  have key : ∀ d ∈ ({1, D} : Set K),
      (∏ v ∈ A ∪ S2 ∪ S3 ∪ {q1, q2, q3},
          finCard (-2 * zA a b d) (zA a b d ^ 2 - 4 * zB a b d) v) *
        (∏ w, infCard (-2 * zA a b d) (zA a b d ^ 2 - 4 * zB a b d) w) * 4 =
      2 ^ ((A ∪ S2 ∪ S3 ∪ {q1, q2, q3}).card + Fintype.card (InfinitePlace K)) *
        finCard (-2 * zA a b d) (zA a b d ^ 2 - 4 * zB a b d) q2 := fun d hd =>
    prod_local_count _ _ A S2 S3 q1 q2 q3 n h1 h2 h3 h12 h13 h23 (h33 d hd) (hS2 d hd)
      (hS3 d hd) hS3c (hq1 d hd) (hq3 d hd)
  have h1m : (1 : K) ∈ ({1, D} : Set K) := Or.inl rfl
  have hDm : D ∈ ({1, D} : Set K) := Or.inr rfl
  constructor
  · have k1 := key 1 h1m
    rw [hq2₁] at k1
    have := card_selPhiHat_of_cassels hC (zA a b 1) (zB a b 1) (zywina_nondeg hab one_ne_zero)
      _ (hout 1 h1m) 1 (by
        apply Nat.eq_of_mul_eq_mul_right (show 0 < 2 by norm_num)
        rw [← k1]; ring)
    simpa using this
  · have kD := key D hDm
    rw [hq2D] at kD
    have := card_selPhiHat_of_cassels hC (zA a b D) (zB a b D) (zywina_nondeg hab hD)
      _ (hout D hDm) 0 (by
        apply Nat.eq_of_mul_eq_mul_right (show 0 < 4 by norm_num)
        rw [← kD]; ring)
    simpa using this

theorem phiHatSelmer_card (hC : CasselsSelmerRatio) {a b D : K}
    (hab : a * b * (a + b) * (a - b) ≠ 0) (hD : D ≠ 0)
    (A S2 S3 : Finset (HeightOneSpectrum (𝓞 K))) (q1 q2 q3 : HeightOneSpectrum (𝓞 K)) (n : ℕ)
    (h1 : Disjoint A S2) (h2 : Disjoint (A ∪ S2) S3) (h3 : Disjoint (A ∪ S2 ∪ S3) {q1, q2, q3})
    (h12 : q1 ≠ q2) (h13 : q1 ≠ q3) (h23 : q2 ≠ q3) (hS3c : S3.card = n + 1)
    (hout : ∀ d ∈ ({1, D} : Set K), ∀ v ∉ A ∪ S2 ∪ S3 ∪ {q1, q2, q3},
      finCard (-2 * zA a b d) (zA a b d ^ 2 - 4 * zB a b d) v = 2)
    (h33 : ∀ d ∈ ({1, D} : Set K),
      (∏ v ∈ A, finCard (-2 * zA a b d) (zA a b d ^ 2 - 4 * zB a b d) v) *
        (∏ w, infCard (-2 * zA a b d) (zA a b d ^ 2 - 4 * zB a b d) w) * 2 ^ S2.card =
      2 ^ (A.card + Fintype.card (InfinitePlace K)) * 2 ^ (n + 1))
    (hS2 : ∀ d ∈ ({1, D} : Set K), ∀ v ∈ S2,
      finCard (-2 * zA a b d) (zA a b d ^ 2 - 4 * zB a b d) v = 4)
    (hS3 : ∀ d ∈ ({1, D} : Set K), ∀ v ∈ S3,
      finCard (-2 * zA a b d) (zA a b d ^ 2 - 4 * zB a b d) v = 1)
    (hq1 : ∀ d ∈ ({1, D} : Set K), finCard (-2 * zA a b d) (zA a b d ^ 2 - 4 * zB a b d) q1 = 2)
    (hq3 : ∀ d ∈ ({1, D} : Set K), finCard (-2 * zA a b d) (zA a b d ^ 2 - 4 * zB a b d) q3 = 1)
    (hq2₁ : finCard (-2 * zA a b 1) (zA a b 1 ^ 2 - 4 * zB a b 1) q2 = 2)
    (hq2D : finCard (-2 * zA a b D) (zA a b D ^ 2 - 4 * zB a b D) q2 = 4)
    (h310₁ : Nat.card (selPhi (zA a b 1) (zB a b 1)) = 2)
    (h310D : Nat.card (selPhi (zA a b D) (zB a b D)) = 2) :
    Nat.card (selPhiHat (zA a b 1) (zB a b 1)) = 4 ∧
      Nat.card (selPhiHat (zA a b D) (zB a b D)) = 2 := by
  obtain ⟨e1, eD⟩ := zywina_lemma39 hC hab hD A S2 S3 q1 q2 q3 n h1 h2 h3 h12 h13 h23 hS3c
    hout h33 hS2 hS3 hq1 hq3 hq2₁ hq2D
  exact ⟨by rw [e1, h310₁], by rw [eD, h310D]⟩

end ZywinaNF

end ManinKP.ZywinaPhiHat

end

-- ZywinaSelmer
section
open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField

namespace ManinKP.ZywinaSelmer

section Local

variable {K : Type*} [Field K] [NumberField K]

def IsLocSq (p : HeightOneSpectrum (𝓞 K)) (x : K) : Prop :=
  IsSquare (algebraMap K (p.adicCompletion K) x)

def IsInfSq (w : InfinitePlace K) (x : K) : Prop :=
  IsSquare (algebraMap K w.Completion x)

def HilbertSolvable (F : Type*) [Field F] (a b : F) : Prop :=
  ∃ x y z : F, (x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) ∧ a * x ^ 2 + b * y ^ 2 = z ^ 2

end Local

def MultiquadraticFrobenius : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (m : ℕ) (u : Fin m → K) (ε : Fin m → ZMod 2),
    (∀ i, u i ≠ 0) →
    (∀ s : Finset (Fin m), IsSquare (∏ i ∈ s, u i) → ∑ i ∈ s, ε i = 0) →
    ∀ T : Finset (HeightOneSpectrum (𝓞 K)),
      ∃ p : HeightOneSpectrum (𝓞 K), p ∉ T ∧ ∀ i, (IsLocSq p (u i) ↔ ε i = 0)

def RayClassSplitPrime : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (T : Finset (HeightOneSpectrum (𝓞 K)))
    (m : ℕ) (u : Fin m → K),
    ∃ (π : 𝓞 K) (p : HeightOneSpectrum (𝓞 K)), p ∉ T ∧ p.asIdeal = Ideal.span {π} ∧
      (∀ q ∈ T, IsLocSq q (π : K)) ∧ (∀ w : InfinitePlace K, IsInfSq w (π : K)) ∧
      ∀ i, IsLocSq p (u i)

def FrobeniusAvailability : Prop :=
  MultiquadraticFrobenius ∧ RayClassSplitPrime

def WeakApproxSquareClasses : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (T : Finset (HeightOneSpectrum (𝓞 K)))
    (t : ∀ p : HeightOneSpectrum (𝓞 K), (p.adicCompletion K)ˣ)
    (s : ∀ w : InfinitePlace K, (w.Completion)ˣ),
    ∃ x : K, x ≠ 0 ∧
      (∀ p ∈ T, IsSquare (algebraMap K (p.adicCompletion K) x * ((t p : p.adicCompletion K))⁻¹)) ∧
      ∀ w : InfinitePlace K, IsSquare (algebraMap K w.Completion x * ((s w : w.Completion))⁻¹)

def QuadraticReciprocityK : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (a b : K), a ≠ 0 → b ≠ 0 →
    ∃ (Sf : Finset (HeightOneSpectrum (𝓞 K))) (Si : Finset (InfinitePlace K)),
      (∀ p, p ∈ Sf ↔
        ¬ HilbertSolvable (p.adicCompletion K) (algebraMap K _ a) (algebraMap K _ b)) ∧
      (∀ w, w ∈ Si ↔ ¬ HilbertSolvable w.Completion (algebraMap K _ a) (algebraMap K _ b)) ∧
      Even (Sf.card + Si.card)

section Res

variable {K : Type*} [Field K] [NumberField K]

noncomputable def locRes (p : HeightOneSpectrum (𝓞 K)) :
    Units.modPow K 2 →* Units.modPow (p.adicCompletion K) 2 :=
  Units.modPow.map (algebraMap K (p.adicCompletion K)).toMonoidHom 2

theorem locRes_mk_eq_one_iff (p : HeightOneSpectrum (𝓞 K)) (u : Kˣ) :
    locRes p (QuotientGroup.mk u) = 1 ↔ IsLocSq p (u : K) := by
  rw [locRes, Units.modPow.map_mk, Units.modPow.mk_eq_one_iff_isSquare]
  rfl

theorem zmod2_cases (x : Multiplicative (ZMod 2)) : x = 1 ∨ x = Multiplicative.ofAdd 1 := by
  have h : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
  rcases h (Multiplicative.toAdd x) with h | h
  · left; rw [← ofAdd_toAdd x, h]; rfl
  · right; rw [← ofAdd_toAdd x, h]

theorem modPow_two_mul_self (x : Units.modPow K 2) : x * x = 1 := by
  rw [← sq]; exact Units.modPow.pow_eq_one x

end Res

section Core

variable {K : Type*} [Field K] [NumberField K]

theorem selmer_eq_of_data (T : Set (HeightOneSpectrum (𝓞 K)))
    (q₁ q₂ p₀ : HeightOneSpectrum (𝓞 K)) (hq₁ : q₁ ∉ T) (hq₂ : q₂ ∉ T)
    (Sel : Subgroup (Units.modPow K 2)) (A g P : Units.modPow K 2)
    (hSel : Sel ≤ selmerGroup (R := 𝓞 K) (K := K) (S := T ∪ {q₁, q₂}) (n := 2))
    (hA : A ∈ selmerGroup (R := 𝓞 K) (K := K) (S := T ∪ {q₁, q₂}) (n := 2))
    (hA₁ : q₁.valuationOfNeZeroMod 2 A = Multiplicative.ofAdd 1)
    (hA₂ : q₂.valuationOfNeZeroMod 2 A = 1)
    (hg : g ∈ Sel) (hg₂ : q₂.valuationOfNeZeroMod 2 g = Multiplicative.ofAdd 1)
    (hT₀ : ∀ τ ∈ selmerGroup (R := 𝓞 K) (K := K) (S := T) (n := 2), locRes p₀ τ = 1)
    (hA₀ : locRes p₀ A ≠ 1) (hSel₀ : ∀ σ ∈ Sel, locRes p₀ σ = 1)
    (hkill : ∀ τ ∈ selmerGroup (R := 𝓞 K) (K := K) (S := T) (n := 2), τ ∈ Sel → τ = 1 ∨ τ = P)
    (hP : P ∈ Sel → P = 1) :
    (Sel : Set (Units.modPow K 2)) = {1, g} := by
  classical
  have hnot : ∀ v, v ∉ T → v ≠ q₁ → v ≠ q₂ → v ∉ T ∪ {q₁, q₂} := by
    intro v hv h1 h2
    simp [hv, h1, h2]

  have key : ∀ σ ∈ Sel, q₂.valuationOfNeZeroMod 2 σ = 1 → σ = 1 := by
    intro σ hσ hσ₂
    have hσS := hSel hσ
    have hy : q₁.valuationOfNeZeroMod 2 σ = 1 := by
      by_contra hne
      have hy' := (zmod2_cases _).resolve_left hne
      have hτ : σ * A ∈ selmerGroup (R := 𝓞 K) (K := K) (S := T) (n := 2) := by
        refine fun v hv => ?_
        by_cases h1 : v = q₁
        · subst h1; rw [map_mul, hy', hA₁]; decide
        by_cases h2 : v = q₂
        · subst h2; rw [map_mul, hσ₂, hA₂, one_mul]
        · rw [map_mul, hσS v (hnot v hv h1 h2), hA v (hnot v hv h1 h2), one_mul]
      have h1 := hT₀ _ hτ
      rw [map_mul, hSel₀ σ hσ, one_mul] at h1
      exact hA₀ h1
    have hσT : σ ∈ selmerGroup (R := 𝓞 K) (K := K) (S := T) (n := 2) := by
      refine fun v hv => ?_
      by_cases h1 : v = q₁
      · subst h1; exact hy
      by_cases h2 : v = q₂
      · subst h2; exact hσ₂
      · exact hσS v (hnot v hv h1 h2)
    rcases hkill σ hσT hσ with h | h
    · exact h
    · subst h; exact hP hσ
  ext σ
  simp only [SetLike.mem_coe, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · intro hσ
    by_cases h : q₂.valuationOfNeZeroMod 2 σ = 1
    · exact Or.inl (key σ hσ h)
    · right
      have h' := (zmod2_cases _).resolve_left h
      have h1 := key _ (Sel.mul_mem hσ hg) (by rw [map_mul, h', hg₂]; decide)
      calc σ = σ * g * g := by rw [mul_assoc, modPow_two_mul_self, mul_one]
        _ = g := by rw [h1, one_mul]
  · rintro (rfl | rfl)
    · exact Sel.one_mem
    · exact hg

theorem hP_of_q₃ (Sel : Subgroup (Units.modPow K 2)) (P : Units.modPow K 2)
    (q₃ : HeightOneSpectrum (𝓞 K)) (hSel₃ : ∀ σ ∈ Sel, locRes q₃ σ = 1)
    (hP₃ : locRes q₃ P ≠ 1) : P ∈ Sel → P = 1 :=
  fun h => absurd (hSel₃ P h) hP₃

end Core

section Primes

variable {K : Type} [Field K] [NumberField K]

theorem exists_prime_locRes_trivial (hF : MultiquadraticFrobenius)
    (H : Subgroup (Units.modPow K 2)) [Finite H] (F : Finset (HeightOneSpectrum (𝓞 K))) :
    ∃ p : HeightOneSpectrum (𝓞 K), p ∉ F ∧ ∀ τ ∈ H, locRes p τ = 1 := by
  classical
  haveI : Fintype H := Fintype.ofFinite H
  have hrep : ∀ h : H, ∃ u : Kˣ, (QuotientGroup.mk u : Units.modPow K 2) = h :=
    fun h => QuotientGroup.mk_surjective _
  choose rep hrep using hrep
  let e := Fintype.equivFin H
  obtain ⟨p, hpF, hpat⟩ := hF K (Fintype.card H) (fun i => ((rep (e.symm i) : Kˣ) : K))
    (fun _ => 0) (fun i => (rep (e.symm i)).ne_zero) (fun s _ => by simp) F
  refine ⟨p, hpF, fun τ hτ => ?_⟩
  have h1 := (hpat (e ⟨τ, hτ⟩)).2 rfl
  simp only [Equiv.symm_apply_apply] at h1
  rw [show τ = QuotientGroup.mk (rep ⟨τ, hτ⟩) from (hrep ⟨τ, hτ⟩).symm, locRes_mk_eq_one_iff]
  exact h1

theorem exists_killing_primes (hF : MultiquadraticFrobenius)
    (H : Subgroup (Units.modPow K 2)) [Finite H] (π : Kˣ)
    (F : Finset (HeightOneSpectrum (𝓞 K))) :
    ∃ S₃ : Finset (HeightOneSpectrum (𝓞 K)), (∀ p ∈ S₃, p ∉ F) ∧
      (∀ p ∈ S₃, locRes p (QuotientGroup.mk π) = 1) ∧
      ∀ τ ∈ H, (∀ p ∈ S₃, locRes p τ = 1) → τ = 1 ∨ τ = QuotientGroup.mk π := by
  classical
  haveI : Fintype H := Fintype.ofFinite H
  let bad : H → Prop := fun h =>
    (h : Units.modPow K 2) ≠ 1 ∧ (h : Units.modPow K 2) ≠ QuotientGroup.mk π
  have hp : ∀ h : H, bad h → ∃ p : HeightOneSpectrum (𝓞 K), p ∉ F ∧
      locRes p (QuotientGroup.mk π) = 1 ∧ locRes p (h : Units.modPow K 2) ≠ 1 := by
    rintro ⟨h, hH⟩ hbad
    obtain ⟨u, rfl⟩ := QuotientGroup.mk_surjective h
    have hs4 : ∀ s : Finset (Fin 2), s = ∅ ∨ s = {0} ∨ s = {1} ∨ s = {0, 1} := by decide
    obtain ⟨p, hpF, hpat⟩ := hF K 2 ![(u : K), (π : K)] ![1, 0]
      (fun i => by fin_cases i <;> simp) (fun s hsq => by
        rcases hs4 s with rfl | rfl | rfl | rfl
        · simp
        · exfalso
          simp only [Finset.prod_singleton, Matrix.cons_val_zero] at hsq
          exact hbad.1 (Units.modPow.mk_eq_one_iff_isSquare.2 hsq)
        · simp
        · exfalso
          rw [Finset.prod_pair (by decide)] at hsq
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hsq
          have h1 : (QuotientGroup.mk (u * π) : Units.modPow K 2) = 1 :=
            Units.modPow.mk_eq_one_iff_isSquare.2 (by simpa using hsq)
          rw [QuotientGroup.mk_mul] at h1
          apply hbad.2
          calc (QuotientGroup.mk u : Units.modPow K 2)
              = QuotientGroup.mk u * (QuotientGroup.mk π * QuotientGroup.mk π) := by
                rw [modPow_two_mul_self, mul_one]
            _ = QuotientGroup.mk π := by rw [← mul_assoc, h1, one_mul]) F
    refine ⟨p, hpF, ?_, ?_⟩
    · rw [locRes_mk_eq_one_iff]
      simpa using (hpat 1).2 (by simp)
    · rw [Ne, locRes_mk_eq_one_iff]
      intro hsq
      have := (hpat 0).1 (by simpa using hsq)
      simp at this
  choose f hf using hp
  refine ⟨(Finset.univ : Finset {h : H // bad h}).image (fun x => f x.1 x.2), ?_, ?_, ?_⟩
  · intro p hp
    obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 hp
    exact (hf x.1 x.2).1
  · intro p hp
    obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 hp
    exact (hf x.1 x.2).2.1
  · intro τ hτ hloc
    by_contra hne
    push_neg at hne
    have hb : bad ⟨τ, hτ⟩ := hne
    exact (hf ⟨τ, hτ⟩ hb).2.2 (hloc _ (Finset.mem_image.2 ⟨⟨⟨τ, hτ⟩, hb⟩, Finset.mem_univ _, rfl⟩))

end Primes

section Main

variable {K : Type} [Field K] [NumberField K]

theorem phiSelmer_eq (hF : MultiquadraticFrobenius)
    (T F : Finset (HeightOneSpectrum (𝓞 K))) :
    ∃ (p₀ : HeightOneSpectrum (𝓞 K)) (S₃ : Finset (HeightOneSpectrum (𝓞 K))),
      p₀ ∉ F ∧ (∀ p ∈ S₃, p ∉ F) ∧
      ∀ (Sel : Subgroup (Units.modPow K 2)) (A g : Units.modPow K 2)
        (q₁ q₂ : HeightOneSpectrum (𝓞 K)), q₁ ∉ T → q₂ ∉ T →
        Sel ≤ selmerGroup (R := 𝓞 K) (K := K) (S := (↑T ∪ {q₁, q₂} : Set _)) (n := 2) →
        A ∈ selmerGroup (R := 𝓞 K) (K := K) (S := (↑T ∪ {q₁, q₂} : Set _)) (n := 2) →
        q₁.valuationOfNeZeroMod 2 A = Multiplicative.ofAdd 1 →
        q₂.valuationOfNeZeroMod 2 A = 1 →
        g ∈ Sel → q₂.valuationOfNeZeroMod 2 g = Multiplicative.ofAdd 1 →
        locRes p₀ A ≠ 1 → (∀ σ ∈ Sel, locRes p₀ σ = 1) →
        (∀ σ ∈ Sel, ∀ p ∈ S₃, locRes p σ = 1) →
        (Sel : Set (Units.modPow K 2)) = {1, g} := by
  classical
  haveI : Finite (selmerGroup (R := 𝓞 K) (K := K) (S := (↑T : Set _)) (n := 2)) :=
    finite_selmerGroup_of_numberField K _ 2 T.finite_toSet
  obtain ⟨p₀, hp₀F, hp₀⟩ := exists_prime_locRes_trivial hF
    (selmerGroup (R := 𝓞 K) (K := K) (S := (↑T : Set _)) (n := 2)) F
  obtain ⟨S₃, hS₃F, -, hS₃⟩ := exists_killing_primes hF
    (selmerGroup (R := 𝓞 K) (K := K) (S := (↑T : Set _)) (n := 2)) 1 F
  refine ⟨p₀, S₃, hp₀F, hS₃F, ?_⟩
  intro Sel A g q₁ q₂ hq₁ hq₂ hSel hA hA₁ hA₂ hg hg₂ hA₀ hSel₀ hSel₃
  refine selmer_eq_of_data (↑T) q₁ q₂ p₀ hq₁ hq₂ Sel A g 1 hSel hA hA₁ hA₂ hg hg₂ hp₀ hA₀ hSel₀
    (fun τ hτ hτS => ?_) (fun _ => rfl)
  rcases hS₃ τ hτ (hSel₃ τ hτS) with h | h
  · exact Or.inl h
  · exact Or.inl (h.trans (by simp))

end Main

end ManinKP.ZywinaSelmer

end

-- TauHilbertLocal
section
namespace ManinKP.TauHilbert

open Filter Topology

section Newton

variable {L : Type*} [Field L] {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀]
  [hv : Valued L Γ₀]

noncomputable def newtonSqrt (t : L) : ℕ → L
  | 0 => 1
  | n + 1 => (newtonSqrt t n + t / newtonSqrt t n) / 2

lemma newtonSqrt_invariant (h2 : Valued.v (2 : L) = 1) {t : L} (ht : Valued.v (t - 1) < 1)
    (n : ℕ) : Valued.v (newtonSqrt t n) = 1 ∧
      Valued.v (newtonSqrt t n ^ 2 - t) ≤ Valued.v (t - 1) ^ (n + 1) := by
  induction n with
  | zero =>
    refine ⟨by simp [newtonSqrt], ?_⟩
    simp only [newtonSqrt, one_pow, zero_add, pow_one]
    rw [← Valuation.map_neg, neg_sub]
  | succ n ih =>
    obtain ⟨hy, he⟩ := ih
    set y := newtonSqrt t n with hy_def
    have hy0 : y ≠ 0 := by intro h; rw [h, map_zero] at hy; exact zero_ne_one hy
    have h20 : (2 : L) ≠ 0 := by intro h; rw [h, map_zero] at h2; exact zero_ne_one h2
    have hc1 : Valued.v (t - 1) ^ (n + 1) ≤ Valued.v (t - 1) := by
      calc Valued.v (t - 1) ^ (n + 1) ≤ Valued.v (t - 1) ^ 1 :=
            pow_le_pow_right_of_le_one' ht.le (by omega)
        _ = _ := pow_one _
    have hes : Valued.v (y ^ 2 - t) < 1 := lt_of_le_of_lt (he.trans hc1) ht
    have hstep : newtonSqrt t (n + 1) - y = -(y ^ 2 - t) / (2 * y) := by
      simp only [newtonSqrt, ← hy_def]; field_simp; ring
    have hstepv : Valued.v (newtonSqrt t (n + 1) - y) = Valued.v (y ^ 2 - t) := by
      rw [hstep, map_div₀, Valuation.map_neg, map_mul, h2, hy, mul_one, div_one]
    refine ⟨?_, ?_⟩
    · have : newtonSqrt t (n + 1) = y + (newtonSqrt t (n + 1) - y) := by ring
      rw [this, Valuation.map_add_eq_of_lt_left, hy]
      rw [hstepv, hy]; exact hes
    · have hid : newtonSqrt t (n + 1) ^ 2 - t = (y ^ 2 - t) ^ 2 / (2 * y) ^ 2 := by
        simp only [newtonSqrt, ← hy_def]; field_simp; ring
      rw [hid, map_div₀, map_pow, map_pow, map_mul, h2, hy, one_mul, one_pow, div_one,
        pow_succ _ (n + 1), sq]
      exact mul_le_mul' he (he.trans hc1)

lemma newtonSqrt_step (h2 : Valued.v (2 : L) = 1) {t : L} (ht : Valued.v (t - 1) < 1) (n : ℕ) :
    Valued.v (newtonSqrt t (n + 1) - newtonSqrt t n) ≤ Valued.v (t - 1) ^ (n + 1) := by
  obtain ⟨hy, he⟩ := newtonSqrt_invariant h2 ht n
  have hy0 : newtonSqrt t n ≠ 0 := by intro h; rw [h, map_zero] at hy; exact zero_ne_one hy
  have h20 : (2 : L) ≠ 0 := by intro h; rw [h, map_zero] at h2; exact zero_ne_one h2
  have hstep : newtonSqrt t (n + 1) - newtonSqrt t n =
      -(newtonSqrt t n ^ 2 - t) / (2 * newtonSqrt t n) := by
    simp only [newtonSqrt]; field_simp; ring
  rw [hstep, map_div₀, Valuation.map_neg, map_mul, h2, hy, mul_one, div_one]
  exact he

lemma newtonSqrt_telescope (h2 : Valued.v (2 : L) = 1) {t : L} (ht : Valued.v (t - 1) < 1)
    (N k : ℕ) : Valued.v (newtonSqrt t (N + k) - newtonSqrt t N) ≤ Valued.v (t - 1) ^ (N + 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hmono : Valued.v (t - 1) ^ (N + k + 1) ≤ Valued.v (t - 1) ^ (N + 1) :=
      pow_le_pow_right_of_le_one' ht.le (by omega)
    have : newtonSqrt t (N + (k + 1)) - newtonSqrt t N =
        (newtonSqrt t (N + k + 1) - newtonSqrt t (N + k)) +
          (newtonSqrt t (N + k) - newtonSqrt t N) := by
      rw [← add_assoc]; ring
    rw [this]
    exact (Valuation.map_add _ _ _).trans
      (max_le ((newtonSqrt_step h2 ht (N + k)).trans hmono) ih)

lemma newtonSqrt_close (h2 : Valued.v (2 : L) = 1) {t : L} (ht : Valued.v (t - 1) < 1)
    {N m n : ℕ} (hm : N ≤ m) (hn : N ≤ n) :
    Valued.v (newtonSqrt t n - newtonSqrt t m) ≤ Valued.v (t - 1) ^ (N + 1) := by
  obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le hm
  obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le hn
  have : newtonSqrt t (N + b) - newtonSqrt t (N + a) =
      (newtonSqrt t (N + b) - newtonSqrt t N) - (newtonSqrt t (N + a) - newtonSqrt t N) := by ring
  rw [this]
  exact (Valuation.map_sub _ _ _).trans
    (max_le (newtonSqrt_telescope h2 ht N b) (newtonSqrt_telescope h2 ht N a))

lemma restrict_lt_of_le {a b : L} (hab : Valued.v a ≤ Valued.v b)
    {γ : hv.v.ValueGroup₀ˣ} (hb : hv.v.restrict b < γ.1) :
    hv.v.restrict a < γ.1 := by
  exact lt_of_le_of_lt (hv.v.restrict_le_iff.mpr hab) hb

variable [MulArchimedean Γ₀]

lemma eventually_pow_small {c : L} (hc : Valued.v c < 1)
    (γ : hv.v.ValueGroup₀ˣ) :
    ∀ᶠ n : ℕ in atTop, hv.v.restrict (c ^ n) < γ.1 :=
  (Valued.tendsto_zero_pow_of_v_lt_one hc).eventually
    ((Valued.hasBasis_nhds_zero L Γ₀).mem_of_mem (i := γ) trivial)

lemma newtonSqrt_cauchy (h2 : Valued.v (2 : L) = 1) {t : L} (ht : Valued.v (t - 1) < 1) :
    CauchySeq (newtonSqrt t) := by
  rw [(Valued.hasBasis_uniformity L Γ₀).cauchySeq_iff]
  intro γ _
  obtain ⟨N, hN⟩ := (eventually_pow_small ht γ).exists_forall_of_atTop
  refine ⟨N, fun m hm n hn => ?_⟩
  refine restrict_lt_of_le ?_ (hN (N + 1) (by omega))
  rw [map_pow]
  exact newtonSqrt_close h2 ht hm hn

lemma newtonSqrt_sq_tendsto (h2 : Valued.v (2 : L) = 1) {t : L} (ht : Valued.v (t - 1) < 1) :
    Tendsto (fun n => newtonSqrt t n ^ 2) atTop (𝓝 t) := by
  have h0 : Tendsto (fun n => newtonSqrt t n ^ 2 - t) atTop (𝓝 0) := by
    rw [(Valued.hasBasis_nhds_zero L Γ₀).tendsto_right_iff]
    intro γ _
    filter_upwards [eventually_pow_small ht γ] with n hn
    refine restrict_lt_of_le ?_ hn
    refine (newtonSqrt_invariant h2 ht n).2.trans ?_
    rw [map_pow]
    exact pow_le_pow_right_of_le_one' ht.le (Nat.le_succ n)
  simpa using h0.add_const t

theorem isSquare_of_val_sub_one_lt [CompleteSpace L] [T2Space L] (h2 : Valued.v (2 : L) = 1)
    {t : L} (ht : Valued.v (t - 1) < 1) : IsSquare t := by
  obtain ⟨s, hs⟩ := cauchySeq_tendsto_of_complete (newtonSqrt_cauchy h2 ht)
  have h1 : Tendsto (fun n => newtonSqrt t n ^ 2) atTop (𝓝 (s ^ 2)) := hs.pow 2
  have := tendsto_nhds_unique h1 (newtonSqrt_sq_tendsto h2 ht)
  exact ⟨s, by rw [← this, sq]⟩

end Newton

section NumberField

open IsDedekindDomain NumberField

variable {K : Type*} [Field K] [NumberField K] (v : HeightOneSpectrum (𝓞 K))

lemma adicCompletion_val_two (hv2 : (2 : 𝓞 K) ∉ v.asIdeal) :
    Valued.v (2 : v.adicCompletion K) = 1 := by
  have h : Valued.v (2 : v.adicCompletion K) = v.valuation K (algebraMap (𝓞 K) K 2) := by
    rw [← map_ofNat (algebraMap (𝓞 K) (v.adicCompletion K)) 2]
    exact HeightOneSpectrum.valuedAdicCompletion_eq_valuation' v (algebraMap (𝓞 K) K 2)
  rw [h,HeightOneSpectrum.valuation_of_algebraMap, HeightOneSpectrum.intValuation_eq_one_iff]
  exact hv2

theorem adicCompletion_isSquare_of_val_sub_one_lt (hv2 : (2 : 𝓞 K) ∉ v.asIdeal)
    (t : v.adicCompletion K) (ht : Valued.v (t - 1) < 1) : IsSquare t :=
  isSquare_of_val_sub_one_lt (adicCompletion_val_two v hv2) ht

end NumberField

end ManinKP.TauHilbert

end

-- ZywinaRegionsLocal
section
open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField

namespace ManinKP.ZywinaRegions

section Odd

variable {K : Type*} [Field K] [NumberField K] (p : HeightOneSpectrum (𝓞 K))

theorem val_algebraMap (k : K) :
    Valued.v (algebraMap K (p.adicCompletion K) k) = p.valuation K k :=
  valuedAdicCompletion_eq_valuation' p k

theorem val_algebraMap_int (r : 𝓞 K) :
    Valued.v (algebraMap (𝓞 K) (p.adicCompletion K) r) = p.intValuation r := by
  rw [IsScalarTower.algebraMap_apply (𝓞 K) K, val_algebraMap, valuation_of_algebraMap]

theorem isOpen_ball_one (w : p.adicCompletion K) :
    IsOpen {z : p.adicCompletion K | Valued.v (w - z) < 1} := by
  have h := Valued.isOpen_ball (p.adicCompletion K) 1
  have h' : {z : p.adicCompletion K | Valued.v z < 1} =
      {x | (Valued.v : Valuation (p.adicCompletion K) _).restrict x < 1} := by
    ext z
    simp only [Set.mem_setOf_eq]
    rw [← Valuation.restrict_lt_one_iff]
  rw [← h'] at h
  exact h.preimage (continuous_const.sub continuous_id)

theorem exists_int_close (w : p.adicCompletion K) (hw : Valued.v w ≤ 1) :
    ∃ a : 𝓞 K, Valued.v (w - algebraMap (𝓞 K) (p.adicCompletion K) a) < 1 := by
  obtain ⟨k, hk⟩ := (denseRange_algebraMap K p).exists_mem_open
    (isOpen_ball_one p w) ⟨w, by simp⟩
  simp only [Set.mem_setOf_eq] at hk
  have hk1 : p.valuation K k ≤ 1 := by
    rw [← val_algebraMap]
    have : algebraMap K (p.adicCompletion K) k = w - (w - algebraMap K _ k) := by ring
    rw [this]
    exact (Valuation.map_sub _ _ _).trans (max_le hw hk.le)
  obtain ⟨a, ha⟩ := exists_valuation_sub_lt_of_integer (R := 𝓞 K) p hk1 1
  refine ⟨a, ?_⟩
  have e : w - algebraMap (𝓞 K) (p.adicCompletion K) a =
      (w - algebraMap K _ k) - algebraMap K (p.adicCompletion K) (algebraMap (𝓞 K) K a - k) := by
    rw [map_sub, ← IsScalarTower.algebraMap_apply]; ring
  rw [e]
  refine lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt hk ?_)
  rw [val_algebraMap]
  simpa using ha

end Odd

end ManinKP.ZywinaRegions
open ManinKP.ZywinaPhiHat

namespace ManinKP.ZywinaRegions

section SqClassAlg

variable {F : Type*} [Field F]

theorem sqClass_of_ne {x : F} (hx : x ≠ 0) :
    sqClass x = (QuotientGroup.mk (Units.mk0 x hx) : SqCl F) := by
  unfold sqClass; rw [dif_neg hx]

theorem sqClass_mul {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) :
    sqClass (x * y) = sqClass x * sqClass y := by
  rw [sqClass_of_ne hx, sqClass_of_ne hy, sqClass_of_ne (mul_ne_zero hx hy), ← QuotientGroup.mk_mul]
  congr 1; ext; simp

theorem sqClass_eq_one_iff {x : F} (hx : x ≠ 0) : sqClass x = 1 ↔ IsSquare x := by
  rw [sqClass_of_ne hx, Units.modPow.mk_eq_one_iff_isSquare]; rfl

theorem sqClass_one : sqClass (1 : F) = 1 :=
  (sqClass_eq_one_iff one_ne_zero).2 ⟨1, by ring⟩

theorem sqClass_mul_sq {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) : sqClass (x * y ^ 2) = sqClass x := by
  rw [sqClass_mul hx (pow_ne_zero 2 hy), (sqClass_eq_one_iff (pow_ne_zero 2 hy)).2 ⟨y, sq y⟩,
    mul_one]

theorem sqClass_surjective (c : SqCl F) : ∃ x : F, x ≠ 0 ∧ c = sqClass x := by
  obtain ⟨u, rfl⟩ := QuotientGroup.mk_surjective c
  refine ⟨u, u.ne_zero, ?_⟩
  rw [sqClass_of_ne u.ne_zero]; congr 1; ext; rfl

theorem sqClass_mul_self (c : SqCl F) : c * c = 1 := by
  rw [← sq]; exact Units.modPow.pow_eq_one c

theorem sqClass_eq_iff {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) :
    sqClass x = sqClass y ↔ IsSquare (x * y) := by
  rw [← sqClass_eq_one_iff (mul_ne_zero hx hy), sqClass_mul hx hy]
  constructor
  · intro h; rw [h, sqClass_mul_self]
  · intro h
    calc sqClass x = sqClass x * (sqClass y * sqClass y) := by rw [sqClass_mul_self, mul_one]
      _ = sqClass y := by rw [← mul_assoc, h, one_mul]

end SqClassAlg

section Odd

variable {K : Type*} [Field K] [NumberField K] (p : HeightOneSpectrum (𝓞 K))

theorem isSquare_of_close (hp2 : (2 : 𝓞 K) ∉ p.asIdeal) {c s : p.adicCompletion K} (hs : s ≠ 0)
    (h : Valued.v (c - s ^ 2) < Valued.v (s ^ 2)) : IsSquare c := by
  have hs2 : s ^ 2 ≠ 0 := pow_ne_zero 2 hs
  have hv : Valued.v (s ^ 2) ≠ 0 := (Valuation.ne_zero_iff _).2 hs2
  have ht : Valued.v (c / s ^ 2 - 1) < 1 := by
    rw [show c / s ^ 2 - 1 = (c - s ^ 2) / s ^ 2 by field_simp, map_div₀]
    exact (div_lt_one₀ (zero_lt_iff.2 hv)).2 h
  obtain ⟨r, hr⟩ := ManinKP.TauHilbert.adicCompletion_isSquare_of_val_sub_one_lt p hp2 _ ht
  exact ⟨r * s, by rw [show r * s * (r * s) = (r * r) * s ^ 2 by ring, ← hr]; field_simp⟩

theorem val_lt_one_iff_mem (a : 𝓞 K) :
    Valued.v (algebraMap (𝓞 K) (p.adicCompletion K) a) < 1 ↔ a ∈ p.asIdeal := by
  rw [val_algebraMap_int, intValuation_lt_one_iff_mem]

theorem val_eq_one_iff_not_mem (a : 𝓞 K) :
    Valued.v (algebraMap (𝓞 K) (p.adicCompletion K) a) = 1 ↔ a ∉ p.asIdeal := by
  rw [val_algebraMap_int, intValuation_eq_one_iff]

abbrev Res := 𝓞 K ⧸ p.asIdeal

noncomputable instance : Field (Res p) :=
  haveI := p.isMaximal; Ideal.Quotient.field p.asIdeal

instance : Finite (Res p) := p.asIdeal.finiteQuotientOfFreeOfNeBot p.ne_bot

noncomputable instance : Fintype (Res p) := Fintype.ofFinite _

theorem ringChar_res_ne_two (hp2 : (2 : 𝓞 K) ∉ p.asIdeal) : ringChar (Res p) ≠ 2 := by
  intro h
  apply hp2
  rw [← Ideal.Quotient.eq_zero_iff_mem]
  have := ringChar.Nat.cast_ringChar (R := Res p)
  rw [h] at this
  rw [map_ofNat]; exact_mod_cast this

theorem exists_nonsquare_unit (hp2 : (2 : 𝓞 K) ∉ p.asIdeal) :
    ∃ u : 𝓞 K, u ∉ p.asIdeal ∧ ¬ IsSquare (Ideal.Quotient.mk p.asIdeal u) := by
  obtain ⟨g, hg⟩ := FiniteField.exists_nonsquare (ringChar_res_ne_two p hp2)
  obtain ⟨u, rfl⟩ := Ideal.Quotient.mk_surjective g
  refine ⟨u, fun hu => hg ?_, hg⟩
  rw [Ideal.Quotient.eq_zero_iff_mem.2 hu]; exact ⟨0, by ring⟩

theorem val_sub_lt_one_of_mk_eq {a b : 𝓞 K}
    (h : Ideal.Quotient.mk p.asIdeal a = Ideal.Quotient.mk p.asIdeal b) :
    Valued.v (algebraMap (𝓞 K) (p.adicCompletion K) a -
      algebraMap (𝓞 K) (p.adicCompletion K) b) < 1 := by
  rw [← map_sub, val_lt_one_iff_mem]
  exact Ideal.Quotient.eq.1 h

theorem unit_isSquare_or (hp2 : (2 : 𝓞 K) ∉ p.asIdeal) {u : 𝓞 K} (hu : u ∉ p.asIdeal)
    (hnsq : ¬ IsSquare (Ideal.Quotient.mk p.asIdeal u)) {w : p.adicCompletion K}
    (hw : Valued.v w = 1) :
    IsSquare w ∨ IsSquare (algebraMap (𝓞 K) (p.adicCompletion K) u * w) := by
  classical
  obtain ⟨a, ha⟩ := exists_int_close p w hw.le
  set ι := algebraMap (𝓞 K) (p.adicCompletion K)
  have hva : Valued.v (ι a) = 1 := by
    have e : ι a = w - (w - ι a) := by ring
    rw [e, Valuation.map_sub_eq_of_lt_left _ (by rw [hw]; exact ha), hw]
  have haP : a ∉ p.asIdeal := (val_eq_one_iff_not_mem p a).1 hva
  have hvu : Valued.v (ι u) = 1 := (val_eq_one_iff_not_mem p u).2 hu
  have hmka : Ideal.Quotient.mk p.asIdeal a ≠ 0 := fun h => haP (Ideal.Quotient.eq_zero_iff_mem.1 h)
  have hmku : Ideal.Quotient.mk p.asIdeal u ≠ 0 := fun h => hu (Ideal.Quotient.eq_zero_iff_mem.1 h)

  have key : ∀ (c : 𝓞 K) (z : p.adicCompletion K), Valued.v (z - ι c) < 1 →
      IsSquare (Ideal.Quotient.mk p.asIdeal c) → Ideal.Quotient.mk p.asIdeal c ≠ 0 →
      IsSquare z := by
    intro c z hz ⟨t, ht⟩ hc0
    obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective t
    have hcs : Ideal.Quotient.mk p.asIdeal c = Ideal.Quotient.mk p.asIdeal (s * s) := by
      rw [ht, map_mul]
    have hsP : s ∉ p.asIdeal := by
      intro hs; apply hc0; rw [ht, Ideal.Quotient.eq_zero_iff_mem.2 hs, zero_mul]
    have hvs : Valued.v (ι s) = 1 := (val_eq_one_iff_not_mem p s).2 hsP
    have hs0 : ι s ≠ 0 := fun h => by rw [h, map_zero] at hvs; exact zero_ne_one hvs
    refine isSquare_of_close p hp2 hs0 ?_
    rw [map_pow, hvs, one_pow]
    have e : z - ι s ^ 2 = (z - ι c) + (ι c - ι (s * s)) := by rw [map_mul]; ring
    rw [e]
    exact lt_of_le_of_lt (Valuation.map_add _ _ _)
      (max_lt hz (val_sub_lt_one_of_mk_eq p hcs))
  by_cases hsq : IsSquare (Ideal.Quotient.mk p.asIdeal a)
  · exact Or.inl (key a w ha hsq hmka)
  · right
    have hF := ringChar_res_ne_two p hp2
    have hsq' : IsSquare (Ideal.Quotient.mk p.asIdeal (u * a)) := by
      rw [map_mul, ← quadraticChar_one_iff_isSquare (mul_ne_zero hmku hmka),
        map_mul, quadraticChar_neg_one_iff_not_isSquare.2 hnsq,
        quadraticChar_neg_one_iff_not_isSquare.2 hsq]
      norm_num
    refine key (u * a) _ ?_ hsq' (by rw [map_mul]; exact mul_ne_zero hmku hmka)
    rw [map_mul, ← mul_sub, map_mul, hvu, one_mul]
    exact ha

theorem not_isSquare_of_nonsquare (u : 𝓞 K) (hu : u ∉ p.asIdeal)
    (hnsq : ¬ IsSquare (Ideal.Quotient.mk p.asIdeal u)) :
    ¬ IsSquare (algebraMap (𝓞 K) (p.adicCompletion K) u) := by
  rintro ⟨z, hz⟩
  set ι := algebraMap (𝓞 K) (p.adicCompletion K)
  have hvu : Valued.v (ι u) = 1 := (val_eq_one_iff_not_mem p u).2 hu
  have hvz : Valued.v z = 1 := by
    have h1 : Valued.v z * Valued.v z = 1 := by rw [← map_mul, ← hz, hvu]
    rcases lt_trichotomy (Valued.v z) 1 with h | h | h
    · exfalso
      have : Valued.v z * Valued.v z ≤ 1 * Valued.v z := mul_le_mul_left h.le _
      rw [h1, one_mul] at this; exact lt_irrefl _ (lt_of_le_of_lt this h)
    · exact h
    · exfalso
      have : 1 * Valued.v z ≤ Valued.v z * Valued.v z := mul_le_mul_left h.le _
      rw [h1, one_mul] at this; exact lt_irrefl _ (lt_of_lt_of_le h this)
  obtain ⟨a, ha⟩ := exists_int_close p z hvz.le
  apply hnsq
  refine ⟨Ideal.Quotient.mk p.asIdeal a, ?_⟩
  rw [← map_mul, Ideal.Quotient.eq, ← val_lt_one_iff_mem, map_sub, hz, map_mul]
  have e : z * z - ι a * ι a = (z - ι a) * (z + ι a) := by ring
  rw [e, map_mul]
  have h2 : Valued.v (z + ι a) ≤ 1 := by
    refine (Valuation.map_add _ _ _).trans (max_le hvz.le ?_)
    rw [val_algebraMap_int]; exact intValuation_le_one p a
  exact lt_of_le_of_lt (mul_le_of_le_one_right' h2) ha

end Odd

end ManinKP.ZywinaRegions

namespace ManinKP.ZywinaRegions

section Card

variable {K : Type*} [Field K] [NumberField K] (p : HeightOneSpectrum (𝓞 K))

theorem not_isSquare_of_val_exp {F : Type*} [Field F] [Valued F (WithZero (Multiplicative ℤ))] {z : F} {m : ℤ}
    (hm : Odd m) (hz : Valued.v z = WithZero.exp m) : ¬ IsSquare z := by
  rintro ⟨r, rfl⟩
  rw [map_mul] at hz
  rcases eq_or_ne (Valued.v r) 0 with h | h
  · rw [h, zero_mul] at hz; exact WithZero.coe_ne_zero hz.symm
  · rw [← WithZero.exp_log h, ← WithZero.exp_add, WithZero.exp_inj] at hz
    obtain ⟨k, hk⟩ := hm
    omega

theorem val_zpow_unif {π : p.adicCompletion K} (hπ : Valued.v π = WithZero.exp (-1)) (k : ℤ) :
    Valued.v (π ^ k) = WithZero.exp (-k) := by
  rw [map_zpow₀, hπ, ← WithZero.exp_zsmul]; congr 1; simp

theorem card_sqCl_odd (hp2 : (2 : 𝓞 K) ∉ p.asIdeal) :
    Nat.card (SqCl (p.adicCompletion K)) = 4 := by
  classical
  obtain ⟨u, hu, hnsq⟩ := exists_nonsquare_unit p hp2
  obtain ⟨π₀, hπ₀⟩ := p.valuation_exists_uniformizer K
  set ι := algebraMap (𝓞 K) (p.adicCompletion K)
  set π := algebraMap K (p.adicCompletion K) π₀
  have hπ : Valued.v π = WithZero.exp (-1) := by rw [val_algebraMap, hπ₀]
  have hπ0 : π ≠ 0 := fun h => by rw [h, map_zero] at hπ; exact WithZero.zero_ne_coe hπ
  have hvu : Valued.v (ι u) = 1 := (val_eq_one_iff_not_mem p u).2 hu
  have hu0 : ι u ≠ 0 := fun h => by rw [h, map_zero] at hvu; exact zero_ne_one hvu
  have hunsq := not_isSquare_of_nonsquare p u hu hnsq
  set e1 : SqCl (p.adicCompletion K) := sqClass 1
  set e2 : SqCl (p.adicCompletion K) := sqClass (ι u)
  set e3 : SqCl (p.adicCompletion K) := sqClass π
  set e4 : SqCl (p.adicCompletion K) := sqClass (ι u * π)
  have he1 : e1 = 1 := sqClass_one

  have hunit : ∀ w : p.adicCompletion K, Valued.v w = 1 → sqClass w = e1 ∨ sqClass w = e2 := by
    intro w hw
    have hw0 : w ≠ 0 := fun h => by rw [h, map_zero] at hw; exact zero_ne_one hw
    rcases unit_isSquare_or p hp2 hu hnsq hw with h | h
    · left; rw [he1]; exact (sqClass_eq_one_iff hw0).2 h
    · right
      have h1 := (sqClass_eq_one_iff (mul_ne_zero hu0 hw0)).2 h
      rw [sqClass_mul hu0 hw0] at h1
      calc sqClass w = sqClass (ι u) * (sqClass (ι u) * sqClass w) := by
            rw [← mul_assoc, sqClass_mul_self, one_mul]
        _ = e2 := by rw [h1, mul_one]
  have hcover : ∀ c : SqCl (p.adicCompletion K), c ∈ ({e1, e2, e3, e4} : Finset _) := by
    intro c
    obtain ⟨z, hz0, rfl⟩ := sqClass_surjective c
    have hvz : Valued.v z ≠ 0 := (Valuation.ne_zero_iff _).2 hz0
    set m := WithZero.log (Valued.v z)
    have hm : Valued.v z = WithZero.exp m := (WithZero.exp_log hvz).symm
    obtain ⟨k, hk | hk⟩ := Int.even_or_odd' m
    ·
      set t := π ^ (-k)
      have ht0 : t ≠ 0 := zpow_ne_zero _ hπ0
      have hvt : Valued.v t = WithZero.exp k := by rw [val_zpow_unif p hπ, neg_neg]
      have hw : Valued.v (z / t ^ 2) = 1 := by
        rw [map_div₀, map_pow, hvt, hm, hk, ← WithZero.exp_nsmul, ← WithZero.exp_sub]
        rw [show 2 * k - 2 • k = 0 by rw [nsmul_eq_mul]; push_cast; ring]; simp
      have e : sqClass z = sqClass (z / t ^ 2) := by
        rw [← sqClass_mul_sq (div_ne_zero hz0 (pow_ne_zero 2 ht0)) ht0]
        congr 1; field_simp
      rw [e]
      rcases hunit _ hw with h | h <;> simp [h]
    ·
      set t := π ^ (-k)
      have ht0 : t ≠ 0 := zpow_ne_zero _ hπ0
      have hvt : Valued.v t = WithZero.exp k := by rw [val_zpow_unif p hπ, neg_neg]
      set w := z / t ^ 2 * π
      have hw0 : z / t ^ 2 ≠ 0 := div_ne_zero hz0 (pow_ne_zero 2 ht0)
      have hw : Valued.v w = 1 := by
        rw [map_mul, map_div₀, map_pow, hvt, hm, hk, hπ, ← WithZero.exp_nsmul, ← WithZero.exp_sub,
          ← WithZero.exp_add]
        rw [show 2 * k + 1 - 2 • k + -1 = 0 by rw [nsmul_eq_mul]; push_cast; ring]; simp
      have e : sqClass z = sqClass w * e3 := by
        rw [sqClass_mul hw0 hπ0, mul_assoc, sqClass_mul_self, mul_one,
          ← sqClass_mul_sq hw0 ht0]
        congr 1; field_simp
      rw [e]
      rcases hunit _ hw with h | h
      · rw [h, he1, one_mul]; simp
      · have he4 : e4 = e2 * e3 := sqClass_mul hu0 hπ0
        rw [h, ← he4]; simp

  have hπns : ¬ IsSquare π := not_isSquare_of_val_exp ⟨-1, by ring⟩ hπ
  have huπ : Valued.v (ι u * π) = WithZero.exp (-1) := by rw [map_mul, hvu, hπ, one_mul]
  have huπ0 : ι u * π ≠ 0 := mul_ne_zero hu0 hπ0
  have huπns : ¬ IsSquare (ι u * π) := not_isSquare_of_val_exp ⟨-1, by ring⟩ huπ
  have h12 : e1 ≠ e2 := by
    rw [Ne, sqClass_eq_iff one_ne_zero hu0, one_mul]; exact hunsq
  have h13 : e1 ≠ e3 := by
    rw [Ne, sqClass_eq_iff one_ne_zero hπ0, one_mul]; exact hπns
  have h14 : e1 ≠ e4 := by
    rw [Ne, sqClass_eq_iff one_ne_zero huπ0, one_mul]; exact huπns
  have h23 : e2 ≠ e3 := by
    rw [Ne, sqClass_eq_iff hu0 hπ0]; exact huπns
  have h24 : e2 ≠ e4 := by
    rw [Ne, sqClass_eq_iff hu0 huπ0]
    refine not_isSquare_of_val_exp (m := -1) ⟨-1, by ring⟩ ?_
    simp [map_mul, hvu, hπ]
  have h34 : e3 ≠ e4 := by
    rw [Ne, sqClass_eq_iff hπ0 huπ0]
    rintro ⟨r, hr⟩
    apply hunsq
    refine ⟨r / π, ?_⟩
    field_simp
    linear_combination hr
  rw [Nat.card_congr (Equiv.subtypeUnivEquiv hcover).symm, Nat.card_eq_fintype_card,
    Fintype.card_coe, Finset.card_insert_of_notMem (by simp [h12, h13, h14]),
    Finset.card_insert_of_notMem (by simp [h23, h24]), Finset.card_pair h34]

end Card

end ManinKP.ZywinaRegions

namespace ManinKP.ZywinaRegions

section S2

variable {K : Type*} [Field K] [NumberField K] (p : HeightOneSpectrum (𝓞 K))

theorem val_zpow_of {π : p.adicCompletion K} (hπ : Valued.v π = WithZero.exp (-1)) (k : ℤ) :
    Valued.v (π ^ k) = WithZero.exp (-k) := val_zpow_unif p hπ k

theorem finCard_eq_four_of_caseS2 (hp2 : (2 : 𝓞 K) ∉ p.asIdeal) {a b d : K}
    (ha : p.valuation K a = WithZero.exp 1) (hab : p.valuation K (a + b) = WithZero.exp (-1))
    (hd : p.valuation K d = 1)
    (hsq : IsSquare (algebraMap K (p.adicCompletion K) (-2 * a * (a + b) * d))) :
    finCard (-2 * zA a b d) (zA a b d ^ 2 - 4 * zB a b d) p = 4 := by
  set ι := algebraMap K (p.adicCompletion K)
  have h2 : Valued.v (2 : p.adicCompletion K) = 1 := ManinKP.TauHilbert.adicCompletion_val_two p hp2
  set A := ι (-2 * zA a b d)
  set B := ι (zA a b d ^ 2 - 4 * zB a b d)
  obtain ⟨γ, hγ⟩ := hsq
  have hA : A = 4 * (γ * γ) := by
    rw [← hγ]; simp only [A, zA, map_mul, map_neg, map_ofNat, map_add]; ring
  have hB : B = 8 * ι a * ι (a + b) ^ 3 * ι d ^ 2 := by
    simp only [B, zA, zB, map_mul, map_sub, map_pow, map_ofNat, map_add]; ring
  have va : Valued.v (ι a) = WithZero.exp 1 := by rw [val_algebraMap, ha]
  have vab : Valued.v (ι (a + b)) = WithZero.exp (-1) := by rw [val_algebraMap, hab]
  have vd : Valued.v (ι d) = 1 := by rw [val_algebraMap, hd]
  have v8 : Valued.v (8 : p.adicCompletion K) = 1 := by
    rw [show (8 : p.adicCompletion K) = 2 ^ 3 by norm_num, map_pow, h2, one_pow]
  have vA : Valued.v A = 1 := by
    have : A = -(8 * ι a * ι (a + b) * ι d) := by
      simp only [A, zA, map_mul, map_neg, map_ofNat, map_add]; ring
    rw [this, Valuation.map_neg, map_mul, map_mul, map_mul, v8, va, vab, vd, one_mul, mul_one,
      ← WithZero.exp_add]; simp
  have vB : Valued.v B = WithZero.exp (-2) := by
    rw [hB, map_mul, map_mul, map_mul, map_pow, map_pow, v8, va, vab, vd, one_mul, one_pow,
      mul_one, ← WithZero.exp_nsmul, ← WithZero.exp_add]; congr 1
  have hγ0 : γ ≠ 0 := by
    rintro rfl; rw [hA, mul_zero, mul_zero, map_zero] at vA; exact zero_ne_one vA
  have h20 : (2 : p.adicCompletion K) ≠ 0 := fun h => by rw [h, map_zero] at h2; exact zero_ne_one h2

  have hmem : ∀ x : p.adicCompletion K, Valued.v x = WithZero.exp (-1) →
      sqClass x ∈ kummerImage A B := by
    intro x hx
    have hx0 : x ≠ 0 := fun h => by rw [h, map_zero] at hx; exact WithZero.zero_ne_coe hx
    set s := 2 * γ * x
    have hs0 : s ≠ 0 := mul_ne_zero (mul_ne_zero h20 hγ0) hx0
    have vγ : Valued.v γ * Valued.v γ = 1 := by
      have := vA; rw [hA, map_mul, map_mul, show (4 : p.adicCompletion K) = 2 ^ 2 by norm_num,
        map_pow, h2, one_pow, one_mul] at this; exact this
    have vs2 : Valued.v (s ^ 2) = Valued.v x * Valued.v x := by
      rw [map_pow, map_mul, map_mul, h2, one_mul, sq]
      calc Valued.v γ * Valued.v x * (Valued.v γ * Valued.v x)
          = (Valued.v γ * Valued.v γ) * (Valued.v x * Valued.v x) := mul_mul_mul_comm _ _ _ _
        _ = _ := by rw [vγ, one_mul]
    have hsqr : IsSquare (x ^ 3 + A * x ^ 2 + B * x) := by
      refine isSquare_of_close p hp2 hs0 ?_
      have e : x ^ 3 + A * x ^ 2 + B * x - s ^ 2 = x ^ 3 + B * x := by
        simp only [s]; rw [hA]; ring
      rw [e, vs2]
      have h3 : Valued.v (x ^ 3) < Valued.v x * Valued.v x := by
        rw [map_pow, hx, ← WithZero.exp_nsmul, ← WithZero.exp_add, WithZero.exp_lt_exp]; norm_num
      have h4 : Valued.v (B * x) < Valued.v x * Valued.v x := by
        rw [map_mul, vB, hx, ← WithZero.exp_add, ← WithZero.exp_add, WithZero.exp_lt_exp]; norm_num
      exact Valuation.map_add_lt _ h3 h4
    obtain ⟨y, hy⟩ := hsqr
    exact Subgroup.subset_closure (Or.inr ⟨x, y, hx0, by rw [hy]; ring, rfl⟩)

  set ϖ := ι (a + b)
  have hϖ0 : ϖ ≠ 0 := fun h => by rw [h, map_zero] at vab; exact WithZero.zero_ne_coe vab
  have htop : kummerImage A B = ⊤ := by
    refine eq_top_iff.2 fun c _ => ?_
    obtain ⟨z, hz0, rfl⟩ := sqClass_surjective c
    have hvz : Valued.v z ≠ 0 := (Valuation.ne_zero_iff _).2 hz0
    set m := WithZero.log (Valued.v z)
    have hm : Valued.v z = WithZero.exp m := (WithZero.exp_log hvz).symm
    obtain ⟨k, hk | hk⟩ := Int.even_or_odd' m
    · set t := ϖ ^ (-k)
      have ht0 : t ≠ 0 := zpow_ne_zero _ hϖ0
      have hvt : Valued.v t = WithZero.exp k := by rw [val_zpow_of p vab, neg_neg]
      have hw0 : z / t ^ 2 ≠ 0 := div_ne_zero hz0 (pow_ne_zero 2 ht0)
      have hw : Valued.v (z / t ^ 2 * ϖ) = WithZero.exp (-1) := by
        rw [map_mul, map_div₀, map_pow, hvt, hm, hk, vab, ← WithZero.exp_nsmul, ← WithZero.exp_sub,
          ← WithZero.exp_add]
        congr 1; rw [nsmul_eq_mul]; push_cast; ring
      have e : sqClass z = sqClass (z / t ^ 2 * ϖ) * sqClass ϖ := by
        rw [sqClass_mul hw0 hϖ0, mul_assoc, sqClass_mul_self, mul_one,
          ← sqClass_mul_sq hw0 ht0]
        congr 1; field_simp
      rw [e]
      exact (kummerImage A B).mul_mem (hmem _ hw) (hmem _ vab)
    · set t := ϖ ^ (-(k + 1))
      have ht0 : t ≠ 0 := zpow_ne_zero _ hϖ0
      have hvt : Valued.v t = WithZero.exp (k + 1) := by rw [val_zpow_of p vab, neg_neg]
      have hw : Valued.v (z / t ^ 2) = WithZero.exp (-1) := by
        rw [map_div₀, map_pow, hvt, hm, hk, ← WithZero.exp_nsmul, ← WithZero.exp_sub]
        congr 1; rw [nsmul_eq_mul]; push_cast; ring
      have e : sqClass z = sqClass (z / t ^ 2) := by
        rw [← sqClass_mul_sq (div_ne_zero hz0 (pow_ne_zero 2 ht0)) ht0]
        congr 1; field_simp
      rw [e]; exact hmem _ hw
  unfold finCard
  change Nat.card (kummerImage A B) = 4
  rw [htop, Subgroup.card_top, card_sqCl_odd p hp2]

end S2

section Infinite

variable {K : Type*} [Field K] [NumberField K]

open NumberField.InfinitePlace NumberField.InfinitePlace.Completion

theorem card_subgroup_eq_one_of_bot {G : Type*} [Group G] {H : Subgroup G} (h : H = ⊥) :
    Nat.card H = 1 := by
  rw [h]; exact Subgroup.card_bot

theorem kummerImage_eq_bot_of_isComplex (w : InfinitePlace K) (hw : w.IsComplex)
    (α β : w.Completion) : kummerImage α β = ⊥ := by
  refine eq_bot_iff.2 fun c _ => ?_
  obtain ⟨z, hz0, rfl⟩ := sqClass_surjective c
  rw [Subgroup.mem_bot, sqClass_eq_one_iff hz0]
  set e := ringEquivComplexOfIsComplex hw
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq (e z) (by norm_num : 0 < 2)
  refine ⟨e.symm r, ?_⟩
  apply e.injective
  rw [map_mul, RingEquiv.apply_symm_apply, ← sq, hr]

theorem kummerImage_eq_bot_of_isReal (w : InfinitePlace K) (hw : w.IsReal) {α β : K}
    (hneg : embedding_of_isReal hw β < 0) :
    kummerImage (algebraMap K w.Completion (-2 * α))
      (algebraMap K w.Completion (α ^ 2 - 4 * β)) = ⊥ := by
  set e := ringEquivRealOfIsReal hw
  have he : ∀ k : K, e (algebraMap K w.Completion k) = embedding_of_isReal hw k := by
    intro k; exact extensionEmbeddingOfIsReal_coe hw _
  have hsq : ∀ z : w.Completion, 0 < e z → IsSquare z := by
    intro z hz
    refine ⟨e.symm (Real.sqrt (e z)), ?_⟩
    apply e.injective
    rw [map_mul, RingEquiv.apply_symm_apply, Real.mul_self_sqrt hz.le]
  set σ := embedding_of_isReal hw
  refine eq_bot_iff.2 ((Subgroup.closure_le (⊥ : Subgroup (SqCl w.Completion))).2 fun c hc => ?_)
  rcases hc with rfl | ⟨x, y, hx0, hxy, rfl⟩
  · by_cases h0 : algebraMap K w.Completion (α ^ 2 - 4 * β) = 0
    · simp [sqClass, h0]
    · rw [SetLike.mem_coe, Subgroup.mem_bot, sqClass_eq_one_iff h0]
      refine hsq _ ?_
      rw [he, map_sub, map_pow, map_mul, map_ofNat]
      nlinarith [sq_nonneg (σ α)]
  · rw [SetLike.mem_coe, Subgroup.mem_bot, sqClass_eq_one_iff hx0]
    refine hsq _ ?_
    have hE : e y ^ 2 = e x * (e x ^ 2 + σ (-2 * α) * e x + σ (α ^ 2 - 4 * β)) := by
      rw [← he, ← he, ← map_pow, hxy]; simp only [map_add, map_mul, map_pow]; ring
    have hx0' : e x ≠ 0 := by simpa using hx0
    simp only [map_mul, map_neg, map_sub, map_pow, map_ofNat] at hE
    have hQ : 0 < e x ^ 2 + -2 * σ α * e x + (σ α ^ 2 - 4 * σ β) := by
      nlinarith [sq_nonneg (e x - σ α)]
    rcases lt_or_gt_of_ne hx0' with hn | hp
    · exfalso
      have := mul_neg_of_neg_of_pos hn hQ
      nlinarith [sq_nonneg (e y)]
    · exact hp

theorem infCard_eq_one {a b d : K}
    (hneg : ∀ (w : InfinitePlace K) (hw : w.IsReal), embedding_of_isReal hw (zB a b d) < 0)
    (w : InfinitePlace K) : infCard (-2 * zA a b d) (zA a b d ^ 2 - 4 * zB a b d) w = 1 := by
  unfold infCard
  rcases w.isReal_or_isComplex with hw | hw
  · exact card_subgroup_eq_one_of_bot (kummerImage_eq_bot_of_isReal w hw (hneg w hw))
  · exact card_subgroup_eq_one_of_bot (kummerImage_eq_bot_of_isComplex w hw _ _)

theorem prod_infCard_eq_one {a b d : K}
    (hneg : ∀ (w : InfinitePlace K) (hw : w.IsReal), embedding_of_isReal hw (zB a b d) < 0) :
    ∏ w, infCard (-2 * zA a b d) (zA a b d ^ 2 - 4 * zB a b d) w = 1 :=
  Finset.prod_eq_one fun w _ => infCard_eq_one hneg w

end Infinite

end ManinKP.ZywinaRegions

end

-- KPTwistSelmerDescent
section
namespace ManinKP.TwistSelmer

open WeierstrassCurve WeierstrassCurve.Affine Polynomial

section Field

variable {F : Type*} [Field F]

structure Split (W : Affine F) (e₁ e₂ e₃ : F) : Prop where
  a₂ : W.a₂ = -(e₁ + e₂ + e₃)
  a₄ : W.a₄ = e₁ * e₂ + e₁ * e₃ + e₂ * e₃
  a₆ : W.a₆ = -(e₁ * e₂ * e₃)

variable {W : Affine F} {e₁ e₂ e₃ : F}

namespace Split

lemma swap12 (h : Split W e₁ e₂ e₃) : Split W e₂ e₁ e₃ :=
  ⟨by rw [h.a₂]; ring, by rw [h.a₄]; ring, by rw [h.a₆]; ring⟩

lemma rot (h : Split W e₁ e₂ e₃) : Split W e₃ e₁ e₂ :=
  ⟨by rw [h.a₂]; ring, by rw [h.a₄]; ring, by rw [h.a₆]; ring⟩

lemma eval_f (h : Split W e₁ e₂ e₃) (x : F) :
    W.f.eval x = (x - e₁) * (x - e₂) * (x - e₃) := by
  rw [W.eval_f, h.a₂, h.a₄, h.a₆]; ring

lemma eval_f_e₁ (h : Split W e₁ e₂ e₃) : W.f.eval e₁ = 0 := by
  rw [h.eval_f]; ring

lemma discr_f (h : Split W e₁ e₂ e₃) :
    W.f.discr = ((e₁ - e₂) * (e₁ - e₃) * (e₂ - e₃)) ^ 2 := by
  rw [W.discr_f, h.a₂, h.a₄, h.a₆]; ring

variable [W.IsElliptic] [W.IsCharNeTwoNF]

lemma prod_ne_zero (h : Split W e₁ e₂ e₃) : (e₁ - e₂) * (e₁ - e₃) * (e₂ - e₃) ≠ 0 := by
  have := W.discr_f_ne_zero
  rw [h.discr_f] at this
  exact fun h0 ↦ this (by rw [h0]; ring)

lemma ne12 (h : Split W e₁ e₂ e₃) : e₁ ≠ e₂ := fun h0 ↦ h.prod_ne_zero (by rw [h0]; ring)
lemma ne13 (h : Split W e₁ e₂ e₃) : e₁ ≠ e₃ := fun h0 ↦ h.prod_ne_zero (by rw [h0]; ring)
lemma ne23 (h : Split W e₁ e₂ e₃) : e₂ ≠ e₃ := fun h0 ↦ h.prod_ne_zero (by rw [h0]; ring)

end Split

noncomputable def coord [DecidableEq F] (x e e' e'' : F) : F :=
  if x = e then (e - e') * (e - e'') else x - e

lemma coord_of_eq [DecidableEq F] {x e : F} (e' e'' : F) (hx : x = e) : coord x e e' e'' = (e - e') * (e - e'') :=
  if_pos hx

lemma coord_of_ne [DecidableEq F] {x e : F} (e' e'' : F) (hx : x ≠ e) : coord x e e' e'' = x - e :=
  if_neg hx

lemma coord_ne_zero [DecidableEq F] (x : F) {e e' e'' : F} (h' : e ≠ e') (h'' : e ≠ e'') :
    coord x e e' e'' ≠ 0 := by
  unfold coord
  split_ifs with hx
  · exact mul_ne_zero (sub_ne_zero.mpr h') (sub_ne_zero.mpr h'')
  · exact sub_ne_zero.mpr hx

lemma isSquare_coord_mul [DecidableEq F] (h : Split W e₁ e₂ e₃) {x y : F} (hxy : W.f.eval x = y ^ 2) :
    IsSquare (coord x e₁ e₂ e₃ * coord x e₂ e₁ e₃ * coord x e₃ e₁ e₂) := by
  rw [h.eval_f] at hxy
  unfold coord
  by_cases h1 : x = e₁
  · subst h1
    by_cases h2 : x = e₂
    · subst h2; exact ⟨(x - x) * (x - e₃), by simp⟩
    by_cases h3 : x = e₃
    · subst h3; exact ⟨(x - e₂) * (x - x), by simp⟩
    rw [if_pos rfl, if_neg h2, if_neg h3]
    exact ⟨(x - e₂) * (x - e₃), by ring⟩
  by_cases h2 : x = e₂
  · subst h2
    by_cases h3 : x = e₃
    · subst h3; exact ⟨(x - e₁) * (x - x), by simp⟩
    rw [if_neg h1, if_pos rfl, if_neg h3]
    exact ⟨(x - e₁) * (x - e₃), by ring⟩
  by_cases h3 : x = e₃
  · subst h3
    rw [if_neg h1, if_neg h2, if_pos rfl]
    exact ⟨(x - e₁) * (x - e₂), by ring⟩
  rw [if_neg h1, if_neg h2, if_neg h3]
  exact ⟨y, by linear_combination hxy⟩

noncomputable def evRoot (h : Split W e₁ e₂ e₃) : W.A →+* F :=
  AdjoinRoot.lift (RingHom.id F) e₁ (by rw [eval₂_id]; exact h.eval_f_e₁)

@[simp]
lemma evRoot_mk (h : Split W e₁ e₂ e₃) (p : F[X]) : evRoot h (AdjoinRoot.mk W.f p) = p.eval e₁ := by
  rw [evRoot, AdjoinRoot.lift_mk, eval₂_id]

noncomputable def evM (h : Split W e₁ e₂ e₃) : W.M →* Units.modPow F 2 :=
  Units.modPow.map (evRoot h).toMonoidHom 2

lemma eq_zero_of_ev (h : Split W e₁ e₂ e₃) [W.IsElliptic] [W.IsCharNeTwoNF] (b : W.A)
    (h1 : evRoot h b = 0) (h2 : evRoot h.swap12 b = 0) (h3 : evRoot h.rot b = 0) : b = 0 := by
  obtain ⟨r, s, t, rfl⟩ := W.exists_mk_eq b
  simp only [evRoot_mk, eval_add, eval_mul, eval_C, eval_pow, eval_X] at h1 h2 h3
  have d12 := sub_ne_zero.mpr h.ne12
  have d13 := sub_ne_zero.mpr h.ne13
  have d23 := sub_ne_zero.mpr h.ne23
  have hA : r * (e₁ + e₂) + s = 0 := by
    have : (e₁ - e₂) * (r * (e₁ + e₂) + s) = 0 := by linear_combination h1 - h2
    exact (mul_eq_zero.mp this).resolve_left d12
  have hB : r * (e₁ + e₃) + s = 0 := by
    have : (e₁ - e₃) * (r * (e₁ + e₃) + s) = 0 := by linear_combination h1 - h3
    exact (mul_eq_zero.mp this).resolve_left d13
  have hr : r = 0 := by
    have : (e₂ - e₃) * r = 0 := by linear_combination hA - hB
    exact (mul_eq_zero.mp this).resolve_left d23
  subst hr
  have hs : s = 0 := by linear_combination hA
  subst hs
  have ht : t = 0 := by linear_combination h1
  subst ht
  simp

lemma isSquare_of_ev_isSquare (h : Split W e₁ e₂ e₃) [W.IsElliptic] [W.IsCharNeTwoNF] (a : W.A)
    (h1 : IsSquare (evRoot h a)) (h2 : IsSquare (evRoot h.swap12 a))
    (h3 : IsSquare (evRoot h.rot a)) : IsSquare a := by
  obtain ⟨s₁, hs₁⟩ := h1
  obtain ⟨s₂, hs₂⟩ := h2
  obtain ⟨s₃, hs₃⟩ := h3
  have d12 := sub_ne_zero.mpr h.ne12
  have d13 := sub_ne_zero.mpr h.ne13
  have d23 := sub_ne_zero.mpr h.ne23
  let p : F[X] := C (s₁ / ((e₁ - e₂) * (e₁ - e₃))) * ((X - C e₂) * (X - C e₃)) +
    C (s₂ / ((e₂ - e₁) * (e₂ - e₃))) * ((X - C e₁) * (X - C e₃)) +
    C (s₃ / ((e₃ - e₁) * (e₃ - e₂))) * ((X - C e₁) * (X - C e₂))
  have d21 : e₂ - e₁ ≠ 0 := sub_ne_zero.mpr h.ne12.symm
  have d31 : e₃ - e₁ ≠ 0 := sub_ne_zero.mpr h.ne13.symm
  have d32 : e₃ - e₂ ≠ 0 := sub_ne_zero.mpr h.ne23.symm
  have p1 : p.eval e₁ = s₁ := by
    simp only [p, eval_add, eval_mul, eval_C, eval_sub, eval_X, sub_self, mul_zero, zero_mul,
      add_zero]
    field_simp
  have p2 : p.eval e₂ = s₂ := by
    simp only [p, eval_add, eval_mul, eval_C, eval_sub, eval_X, sub_self, mul_zero, zero_mul,
      add_zero, zero_add]
    field_simp
  have p3 : p.eval e₃ = s₃ := by
    simp only [p, eval_add, eval_mul, eval_C, eval_sub, eval_X, sub_self, mul_zero, zero_mul,
      add_zero, zero_add]
    field_simp
  refine ⟨AdjoinRoot.mk W.f p, ?_⟩
  have := eq_zero_of_ev h (AdjoinRoot.mk W.f p * AdjoinRoot.mk W.f p - a)
    (by rw [map_sub, map_mul, evRoot_mk, p1, hs₁, sub_self])
    (by rw [map_sub, map_mul, evRoot_mk, p2, hs₂, sub_self])
    (by rw [map_sub, map_mul, evRoot_mk, p3, hs₃, sub_self])
  exact (sub_eq_zero.mp this).symm

variable [DecidableEq F] [W.IsElliptic] [W.IsCharNeTwoNF]

lemma evRoot_μX_val (h : Split W e₁ e₂ e₃) (x : F) (hx : W.f.eval x = 0) :
    evRoot h (AdjoinRoot.mk W.f (C x - X + W.fCofactor x)) = coord x e₁ e₂ e₃ := by
  rw [evRoot_mk]
  simp only [eval_add, eval_sub, eval_C, eval_X, fCofactor, eval_pow, eval_mul]
  rw [h.eval_f] at hx
  by_cases h1 : x = e₁
  · subst h1; rw [coord_of_eq _ _ rfl, h.a₂, h.a₄]; ring
  · rw [coord_of_ne _ _ h1, h.a₂, h.a₄]
    have : (x - e₂) * (x - e₃) = 0 := by
      rcases mul_eq_zero.mp hx with h' | h'
      · rcases mul_eq_zero.mp h' with h'' | h''
        · exact absurd (sub_eq_zero.mp h'') h1
        · rw [h'', zero_mul]
      · rw [h', mul_zero]
    rcases mul_eq_zero.mp this with h' | h'
    · rw [sub_eq_zero.mp h']; ring
    · rw [sub_eq_zero.mp h']; ring

lemma evM_μ_some (h : Split W e₁ e₂ e₃) {x y : F} (hP : W.Nonsingular x y) :
    evM h (μ (.ofAdd (.some x y hP))) =
      QuotientGroup.mk (Units.mk0 (coord x e₁ e₂ e₃) (coord_ne_zero x h.ne12 h.ne13)) := by
  rw [μ_apply, μ₀_some, evM]
  by_cases hx : W.f.eval x = 0
  · rw [μX_of_eval_f_eq_zero hx, Units.modPow.map_unit]
    exact congrArg _ (Units.ext (by simpa using evRoot_μX_val h x hx))
  · rw [μX_of_eval_f_ne_zero hx, Units.modPow.map_unit]
    refine congrArg _ (Units.ext ?_)
    have h1 : x ≠ e₁ := fun h1 ↦ hx (by rw [h1]; exact h.eval_f_e₁)
    simp only [IsUnit.unit_spec, Units.val_mk0, coord_of_ne _ _ h1]
    change evRoot h (AdjoinRoot.mk W.f (C x - X)) = x - e₁
    rw [evRoot_mk]; simp

noncomputable def δ (h : Split W e₁ e₂ e₃) :
    Multiplicative W.Point →* Units.modPow F 2 × Units.modPow F 2 :=
  ((evM h).prod (evM h.swap12)).comp μ

noncomputable def δ₃ (h : Split W e₁ e₂ e₃) : Multiplicative W.Point →* Units.modPow F 2 :=
  (evM h.rot).comp μ

@[simp]
lemma δ_zero (h : Split W e₁ e₂ e₃) : δ h (.ofAdd 0) = 1 := by
  rw [ofAdd_zero, map_one]

lemma δ_some (h : Split W e₁ e₂ e₃) {x y : F} (hP : W.Nonsingular x y) :
    δ h (.ofAdd (.some x y hP)) =
      (QuotientGroup.mk (Units.mk0 (coord x e₁ e₂ e₃) (coord_ne_zero x h.ne12 h.ne13)),
        QuotientGroup.mk (Units.mk0 (coord x e₂ e₁ e₃) (coord_ne_zero x h.ne12.symm h.ne23))) := by
  simp only [δ, MonoidHom.comp_apply, MonoidHom.prod_apply, evM_μ_some]

lemma δ₃_some (h : Split W e₁ e₂ e₃) {x y : F} (hP : W.Nonsingular x y) :
    δ₃ h (.ofAdd (.some x y hP)) =
      QuotientGroup.mk (Units.mk0 (coord x e₃ e₁ e₂) (coord_ne_zero x h.ne13.symm h.ne23.symm)) := by
  simp only [δ₃, MonoidHom.comp_apply, evM_μ_some]

lemma δ_mul_δ₃ (h : Split W e₁ e₂ e₃) (P : Multiplicative W.Point) :
    (δ h P).1 * (δ h P).2 * δ₃ h P = 1 := by
  obtain ⟨P, rfl⟩ := Multiplicative.ofAdd.surjective P
  match P with
  | 0 => simp
  | .some x y hP =>
    rw [δ_some, δ₃_some, ← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul,
      Units.modPow.mk_eq_one_iff_isSquare]
    simpa using isSquare_coord_mul h ((W.equation_iff_eval_f_eq_sq x y).mp hP.1)

lemma mk_eq_one_iff_isSquare' {u : Fˣ} :
    (QuotientGroup.mk u : Units.modPow F 2) = 1 ↔ IsSquare (u : F) :=
  Units.modPow.mk_eq_one_iff_isSquare

theorem ker_δ (h : Split W e₁ e₂ e₃) :
    (δ h).ker = (nsmulAddMonoidHom 2 : W.Point →+ W.Point).range.toSubgroup := by
  rw [← ker_μ_eq]
  refine le_antisymm (fun P hP ↦ ?_) (fun P hP ↦ ?_)
  · rw [MonoidHom.mem_ker] at hP ⊢
    have h12 : (δ h P).1 = 1 ∧ (δ h P).2 = 1 := by rw [hP]; simp
    have h3 : δ₃ h P = 1 := by
      have := δ_mul_δ₃ h P
      rwa [h12.1, h12.2, one_mul, one_mul] at this
    obtain ⟨a, ha⟩ := QuotientGroup.mk_surjective (μ P)
    have e1 : evM h (μ P) = 1 := h12.1
    have e2 : evM h.swap12 (μ P) = 1 := h12.2
    have e3 : evM h.rot (μ P) = 1 := h3
    rw [← ha] at e1 e2 e3 ⊢
    simp only [evM, Units.modPow.map_mk, mk_eq_one_iff_isSquare', Units.coe_map,
      MonoidHom.coe_coe] at e1 e2 e3
    exact Units.modPow.mk_eq_one_iff_isSquare.mpr (isSquare_of_ev_isSquare h _ e1 e2 e3)
  · rw [MonoidHom.mem_ker] at hP ⊢
    simp [δ, hP]

lemma mk_mk0_eq_mk_iff {c : F} (hc : c ≠ 0) (u : Fˣ) :
    (QuotientGroup.mk (Units.mk0 c hc) : Units.modPow F 2) = QuotientGroup.mk u ↔
      ∃ w : F, w ≠ 0 ∧ c = u * w ^ 2 := by
  rw [eq_comm, Units.modPow.mk_eq_mk_iff]
  constructor
  · rintro ⟨w, hw⟩
    exact ⟨w, w.ne_zero, by simpa using congrArg Units.val hw⟩
  · rintro ⟨w, hw0, hw⟩
    exact ⟨Units.mk0 w hw0, Units.ext (by simpa using hw)⟩

theorem mem_range_δ_iff (h : Split W e₁ e₂ e₃) (u v : Fˣ) :
    ((QuotientGroup.mk u, QuotientGroup.mk v) : Units.modPow F 2 × Units.modPow F 2) ∈
        (δ h).range ↔
      ((QuotientGroup.mk u, QuotientGroup.mk v) : Units.modPow F 2 × Units.modPow F 2) = 1 ∨
        ∃ z₁ z₂ z₃ : F, (u : F) * z₁ ^ 2 - v * z₂ ^ 2 = e₂ - e₁ ∧
          (u : F) * z₁ ^ 2 - u * v * z₃ ^ 2 = e₃ - e₁ := by
  have d12 := sub_ne_zero.mpr h.ne12
  have d13 := sub_ne_zero.mpr h.ne13
  have d23 := sub_ne_zero.mpr h.ne23
  have hu := u.ne_zero
  have hv := v.ne_zero
  constructor
  · rintro ⟨P, hP⟩
    obtain ⟨P, rfl⟩ := Multiplicative.ofAdd.surjective P
    rcases P with _ | ⟨x, y, hxy⟩
    · left; rw [← hP]; exact δ_zero h
    · right
      have h3 := δ_mul_δ₃ h (.ofAdd (.some x y hxy))
      rw [δ_some] at hP
      rw [δ_some, δ₃_some] at h3
      obtain ⟨hP1, hP2⟩ := Prod.mk.inj hP
      obtain ⟨w₁, hw₁, c₁⟩ := (mk_mk0_eq_mk_iff _ u).mp hP1
      obtain ⟨w₂, hw₂, c₂⟩ := (mk_mk0_eq_mk_iff _ v).mp hP2
      simp only at h3
      rw [← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul, mk_eq_one_iff_isSquare'] at h3
      obtain ⟨s, hs⟩ := h3
      simp only [Units.val_mul, Units.val_mk0] at hs
      set k₁ := coord x e₁ e₂ e₃
      set k₂ := coord x e₂ e₁ e₃
      set k₃ := coord x e₃ e₁ e₂
      have hk₁ : k₁ ≠ 0 := coord_ne_zero x h.ne12 h.ne13
      have hk₂ : k₂ ≠ 0 := coord_ne_zero x h.ne12.symm h.ne23
      let w₃ := s / (u * v * w₁ * w₂)
      have c₃ : k₃ = u * v * w₃ ^ 2 := by
        have hD : (u : F) * v * w₁ * w₂ ≠ 0 :=
          mul_ne_zero (mul_ne_zero (mul_ne_zero hu hv) hw₁) hw₂
        rw [c₁, c₂] at hs
        simp only [w₃]
        rw [div_pow, mul_div_assoc', eq_div_iff (pow_ne_zero 2 hD)]
        linear_combination (↑u * ↑v) * hs
      refine ⟨if x = e₁ then 0 else w₁, if x = e₂ then 0 else w₂, if x = e₃ then 0 else w₃,
        ?_, ?_⟩
      · by_cases h1 : x = e₁
        · have h2 : x ≠ e₂ := fun h2 ↦ h.ne12 (h1 ▸ h2)
          rw [if_pos h1, if_neg h2]
          have : k₂ = x - e₂ := coord_of_ne _ _ h2
          linear_combination c₂ - this - h1
        · rw [if_neg h1]
          by_cases h2 : x = e₂
          · rw [if_pos h2]
            have : k₁ = x - e₁ := coord_of_ne _ _ h1
            linear_combination (-1 : F) * c₁ + this + h2
          · rw [if_neg h2]
            have t1 : k₁ = x - e₁ := coord_of_ne _ _ h1
            have t2 : k₂ = x - e₂ := coord_of_ne _ _ h2
            linear_combination (-1 : F) * c₁ + c₂ + t1 - t2
      · by_cases h1 : x = e₁
        · have h3 : x ≠ e₃ := fun h3 ↦ h.ne13 (h1 ▸ h3)
          rw [if_pos h1, if_neg h3]
          have : k₃ = x - e₃ := coord_of_ne _ _ h3
          linear_combination c₃ - this - h1
        · rw [if_neg h1]
          by_cases h3 : x = e₃
          · rw [if_pos h3]
            have : k₁ = x - e₁ := coord_of_ne _ _ h1
            linear_combination (-1 : F) * c₁ + this + h3
          · rw [if_neg h3]
            have t1 : k₁ = x - e₁ := coord_of_ne _ _ h1
            have t3 : k₃ = x - e₃ := coord_of_ne _ _ h3
            linear_combination (-1 : F) * c₁ + c₃ + t1 - t3
  · rintro (h1 | ⟨z₁, z₂, z₃, E₂, E₃⟩)
    · exact ⟨1, by rw [map_one, h1]⟩
    set x := e₁ + u * z₁ ^ 2 with hxdef
    have X1 : x - e₁ = u * z₁ ^ 2 := by rw [hxdef]; ring
    have X2 : x - e₂ = v * z₂ ^ 2 := by linear_combination E₂
    have X3 : x - e₃ = u * v * z₃ ^ 2 := by linear_combination E₃
    have heq : W.Equation x (u * v * z₁ * z₂ * z₃) := by
      rw [W.equation_iff_eval_f_eq_sq, h.eval_f, X1, X2, X3]; ring
    have hns : W.Nonsingular x (u * v * z₁ * z₂ * z₃) :=
      (equation_iff_nonsingular_of_Δ_ne_zero W.isUnit_Δ.ne_zero).mp heq
    refine ⟨.ofAdd (.some _ _ hns), ?_⟩
    rw [δ_some]
    refine Prod.ext ((mk_mk0_eq_mk_iff _ u).mpr ?_) ((mk_mk0_eq_mk_iff _ v).mpr ?_)
    · by_cases hx1 : x = e₁
      · have hz₁ : z₁ = 0 := by
          have : (u : F) * z₁ ^ 2 = 0 := by rw [← X1, hx1, sub_self]
          exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp
            ((mul_eq_zero.mp this).resolve_left hu)
        have hz₂ : z₂ ≠ 0 := by
          rintro rfl
          apply d12; linear_combination X2 - hx1
        have hz₃ : z₃ ≠ 0 := by
          rintro rfl
          apply d13; linear_combination X3 - hx1
        refine ⟨v * z₂ * z₃, mul_ne_zero (mul_ne_zero hv hz₂) hz₃, ?_⟩
        rw [coord_of_eq _ _ hx1]
        rw [← hx1]
        linear_combination (x - e₃) * X2 + (v * z₂ ^ 2) * X3
      · refine ⟨z₁, fun hz ↦ hx1 ?_, ?_⟩
        · rw [← sub_eq_zero, X1, hz]; ring
        · rw [coord_of_ne _ _ hx1, X1]
    · by_cases hx2 : x = e₂
      · have hz₂ : z₂ = 0 := by
          have : (v : F) * z₂ ^ 2 = 0 := by rw [← X2, hx2, sub_self]
          exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp
            ((mul_eq_zero.mp this).resolve_left hv)
        have hz₁ : z₁ ≠ 0 := by
          rintro rfl
          apply d12; linear_combination hx2 - X1
        have hz₃ : z₃ ≠ 0 := by
          rintro rfl
          apply d23; linear_combination X3 - hx2
        refine ⟨u * z₁ * z₃, mul_ne_zero (mul_ne_zero hu hz₁) hz₃, ?_⟩
        rw [coord_of_eq _ _ hx2, ← hx2]
        linear_combination (x - e₃) * X1 + (u * z₁ ^ 2) * X3
      · refine ⟨z₂, fun hz ↦ hx2 ?_, ?_⟩
        · rw [← sub_eq_zero, X2, hz]; ring
        · rw [coord_of_ne _ _ hx2, X2]

omit [DecidableEq F] [W.IsElliptic] [W.IsCharNeTwoNF] in
lemma Split.baseChange (h : Split W e₁ e₂ e₃) (L : Type*) [Field L] [Algebra F L] :
    Split (W.baseChange L) (algebraMap F L e₁) (algebraMap F L e₂) (algebraMap F L e₃) :=
  ⟨by simp [h.a₂], by simp [h.a₄], by simp [h.a₆]⟩

omit [DecidableEq F] [W.IsElliptic] in
instance isCharNeTwoNF_baseChange (L : Type*) [Field L] [Algebra F L] :
    (W.baseChange L).IsCharNeTwoNF :=
  ⟨by simp [a₁_of_isCharNeTwoNF], by simp [a₃_of_isCharNeTwoNF]⟩

omit [DecidableEq F] [W.IsCharNeTwoNF] in
instance isElliptic_baseChange (L : Type*) [Field L] [Algebra F L] :
    (W.baseChange L).IsElliptic :=
  ⟨by simpa [WeierstrassCurve.baseChange] using W.isUnit_Δ.map (algebraMap F L)⟩

noncomputable def resM (L : Type*) [Field L] [Algebra F L] :
    Units.modPow F 2 →* Units.modPow L 2 :=
  Units.modPow.map (algebraMap F L).toMonoidHom 2

omit [W.IsElliptic] [W.IsCharNeTwoNF] in
lemma coord_algebraMap (L : Type*) [Field L] [Algebra F L] [DecidableEq L] (x e e' e'' : F) :
    coord (algebraMap F L x) (algebraMap F L e) (algebraMap F L e') (algebraMap F L e'') =
      algebraMap F L (coord x e e' e'') := by
  unfold coord
  by_cases hx : x = e
  · simp [hx]
  · rw [if_neg hx, if_neg (fun h ↦ hx ((algebraMap F L).injective h))]; simp

theorem δ_baseChange (h : Split W e₁ e₂ e₃) (L : Type*) [Field L] [Algebra F L]
    [DecidableEq L] (P : W.Point) :
    δ (h.baseChange L) (.ofAdd (Point.baseChange (W' := W) F L P)) =
      Prod.map (resM L) (resM L) (δ h (.ofAdd P)) := by
  match P with
  | 0 =>
    show δ _ (.ofAdd (Point.baseChange (W' := W) F L 0)) = Prod.map (resM L) (resM L) (δ h (.ofAdd 0))
    rw [AddMonoidHom.map_zero, δ_zero, δ_zero]
    ext <;> simp
  | .some x y hP =>
    rw [δ_some]
    show δ (h.baseChange L) (.ofAdd (Point.some (algebraMap F L x) (algebraMap F L y) _)) = _
    refine (δ_some (h.baseChange L) _).trans ?_
    simp only [Prod.map, resM, Units.modPow.map_mk]
    refine Prod.ext ?_ ?_ <;> refine congrArg QuotientGroup.mk (Units.ext ?_)
    · simpa using (coord_algebraMap L x e₁ e₂ e₃)
    · simpa using (coord_algebraMap L x e₂ e₁ e₃)

end Field

end ManinKP.TwistSelmer

end

-- KPTwistSelmerGroup
section
namespace ManinKP.TwistSelmer

open WeierstrassCurve WeierstrassCurve.Affine Polynomial IsDedekindDomain NumberField
open scoped NumberField

section General

variable {K : Type*} [Field K] [DecidableEq K] {W : Affine K} [W.IsElliptic] [W.IsCharNeTwoNF]
  {e₁ e₂ e₃ : K}

noncomputable def localCondition (h : Split W e₁ e₂ e₃) (L : Type*) [Field L] [Algebra K L]
    [DecidableEq L] : Subgroup (Units.modPow K 2 × Units.modPow K 2) :=
  (δ (h.baseChange L)).range.comap ((resM L).prodMap (resM L))

theorem range_δ_le_localCondition (h : Split W e₁ e₂ e₃) (L : Type*) [Field L] [Algebra K L]
    [DecidableEq L] : (δ h).range ≤ localCondition h L := by
  rintro _ ⟨P, rfl⟩
  obtain ⟨P, rfl⟩ := Multiplicative.ofAdd.surjective P
  rw [localCondition, Subgroup.mem_comap]
  exact ⟨.ofAdd (Point.baseChange (W' := W) K L P), by
    rw [δ_baseChange]; rfl⟩

theorem mem_localCondition_iff (h : Split W e₁ e₂ e₃) (L : Type*) [Field L] [Algebra K L]
    [DecidableEq L] (u v : Kˣ) :
    ((QuotientGroup.mk u, QuotientGroup.mk v) : Units.modPow K 2 × Units.modPow K 2) ∈
        localCondition h L ↔
      (resM L (QuotientGroup.mk u), resM L (QuotientGroup.mk v)) = 1 ∨
        ∃ z₁ z₂ z₃ : L, algebraMap K L u * z₁ ^ 2 - algebraMap K L v * z₂ ^ 2 =
            algebraMap K L (e₂ - e₁) ∧
          algebraMap K L u * z₁ ^ 2 - algebraMap K L u * algebraMap K L v * z₃ ^ 2 =
            algebraMap K L (e₃ - e₁) := by
  rw [localCondition, Subgroup.mem_comap]
  have := mem_range_δ_iff (h.baseChange L) (Units.map (algebraMap K L).toMonoidHom u)
    (Units.map (algebraMap K L).toMonoidHom v)
  simp only [Units.coe_map, MonoidHom.coe_coe, RingHom.toMonoidHom_eq_coe] at this
  simp only [MonoidHom.prodMap, MonoidHom.prod_apply, MonoidHom.coe_comp, Function.comp_apply,
    MonoidHom.coe_fst, MonoidHom.coe_snd, resM, Units.modPow.map_mk, map_sub]
  exact this

section NumberField

variable [NumberField K]

open Classical in

noncomputable def selmer (h : Split W e₁ e₂ e₃) : Subgroup (Units.modPow K 2 × Units.modPow K 2) :=
  (⨅ v : HeightOneSpectrum (𝓞 K), localCondition h (v.adicCompletion K)) ⊓
    ⨅ w : InfinitePlace K, localCondition h w.Completion

theorem range_δ_le_selmer (h : Split W e₁ e₂ e₃) : (δ h).range ≤ selmer h := by
  classical
  exact le_inf (le_iInf fun v ↦ range_δ_le_localCondition h _)
    (le_iInf fun w ↦ range_δ_le_localCondition h _)

open Classical in

theorem mem_selmer_iff (h : Split W e₁ e₂ e₃) (u v : Kˣ) :
    ((QuotientGroup.mk u, QuotientGroup.mk v) : Units.modPow K 2 × Units.modPow K 2) ∈
        selmer h ↔
      (∀ v' : HeightOneSpectrum (𝓞 K),
        (resM (v'.adicCompletion K) (QuotientGroup.mk u),
            resM (v'.adicCompletion K) (QuotientGroup.mk v)) = 1 ∨
          ∃ z₁ z₂ z₃ : v'.adicCompletion K,
            algebraMap K _ u * z₁ ^ 2 - algebraMap K _ v * z₂ ^ 2 = algebraMap K _ (e₂ - e₁) ∧
            algebraMap K _ u * z₁ ^ 2 - algebraMap K _ u * algebraMap K _ v * z₃ ^ 2 =
              algebraMap K _ (e₃ - e₁)) ∧
      (∀ w : InfinitePlace K,
        (resM w.Completion (QuotientGroup.mk u), resM w.Completion (QuotientGroup.mk v)) = 1 ∨
          ∃ z₁ z₂ z₃ : w.Completion,
            algebraMap K _ u * z₁ ^ 2 - algebraMap K _ v * z₂ ^ 2 = algebraMap K _ (e₂ - e₁) ∧
            algebraMap K _ u * z₁ ^ 2 - algebraMap K _ u * algebraMap K _ v * z₃ ^ 2 =
              algebraMap K _ (e₃ - e₁)) := by
  simp only [selmer, Subgroup.mem_inf, Subgroup.mem_iInf, mem_localCondition_iff]

theorem two_dvd_of_δ_eq_one (h : Split W e₁ e₂ e₃) (P : W.Point)
    (hP : δ h (.ofAdd P) = 1) : ∃ Q : W.Point, P = 2 • Q := by
  have : Multiplicative.ofAdd P ∈ (δ h).ker := hP
  rw [ker_δ] at this
  obtain ⟨Q, hQ⟩ := this
  exact ⟨Q, hQ.symm⟩

end NumberField

end General

section Twist

variable {K : Type*} [Field K]

def twist (a b d : K) : Affine K := ⟨0, -(d * a + d * b), 0, d * a * (d * b), 0⟩

instance (a b d : K) : (twist a b d).IsCharNeTwoNF := ⟨rfl, rfl⟩

theorem twist_split (a b d : K) : Split (twist a b d) 0 (d * a) (d * b) :=
  ⟨by simp [twist], by simp [twist], by simp [twist]⟩

theorem twist_isElliptic {a b d : K} (h2 : (2 : K) ≠ 0) (hd : d ≠ 0) (ha : a ≠ 0) (hb : b ≠ 0)
    (hab : a ≠ b) : (twist a b d).IsElliptic := by
  refine ⟨isUnit_iff_ne_zero.mpr ?_⟩
  rw [Δ_eq_discr_f, (twist_split a b d).discr_f]
  have hab' : d * a - d * b ≠ 0 := by
    rw [← mul_sub]; exact mul_ne_zero hd (sub_ne_zero.mpr hab)
  refine mul_ne_zero ?_ (pow_ne_zero _ ?_)
  · have : (16 : K) = 2 ^ 4 := by norm_num
    rw [this]; exact pow_ne_zero _ h2
  · refine mul_ne_zero (mul_ne_zero ?_ ?_) hab'
    · simpa using mul_ne_zero hd ha
    · simpa using mul_ne_zero hd hb

theorem twist_equation_iff {a b d : K} (hd : d ≠ 0) (x y : K) :
    (twist a b d).Equation (d * x) (d ^ 2 * y) ↔ d * y ^ 2 = x * (x - a) * (x - b) := by
  rw [Affine.equation_iff_eval_f_eq_sq, (twist_split a b d).eval_f]
  constructor
  · intro H
    have : d ^ 3 * (d * y ^ 2 - x * (x - a) * (x - b)) = 0 := by linear_combination -H
    exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left (pow_ne_zero _ hd))
  · intro H
    linear_combination (-d ^ 3) * H

variable [DecidableEq K] [NumberField K]

open Classical in

theorem mem_selmer_twist_iff {a b d : K} [(twist a b d).IsElliptic] (u v : Kˣ) :
    ((QuotientGroup.mk u, QuotientGroup.mk v) : Units.modPow K 2 × Units.modPow K 2) ∈
        selmer (twist_split a b d) ↔
      (∀ v' : HeightOneSpectrum (𝓞 K),
        (resM (v'.adicCompletion K) (QuotientGroup.mk u),
            resM (v'.adicCompletion K) (QuotientGroup.mk v)) = 1 ∨
          ∃ z₁ z₂ z₃ : v'.adicCompletion K,
            algebraMap K _ u * z₁ ^ 2 - algebraMap K _ v * z₂ ^ 2 = algebraMap K _ (d * a) ∧
            algebraMap K _ u * z₁ ^ 2 - algebraMap K _ u * algebraMap K _ v * z₃ ^ 2 =
              algebraMap K _ (d * b)) ∧
      (∀ w : InfinitePlace K,
        (resM w.Completion (QuotientGroup.mk u), resM w.Completion (QuotientGroup.mk v)) = 1 ∨
          ∃ z₁ z₂ z₃ : w.Completion,
            algebraMap K _ u * z₁ ^ 2 - algebraMap K _ v * z₂ ^ 2 = algebraMap K _ (d * a) ∧
            algebraMap K _ u * z₁ ^ 2 - algebraMap K _ u * algebraMap K _ v * z₃ ^ 2 =
              algebraMap K _ (d * b)) := by
  have := mem_selmer_iff (twist_split a b d) u v
  simp only [sub_zero] at this
  exact this

end Twist

end ManinKP.TwistSelmer

end

-- KPTwistSelmerLocal
section
namespace ManinKP.TwistSelmer

open WeierstrassCurve WeierstrassCurve.Affine Polynomial

section SqClass

variable {L : Type*} [Field L]

noncomputable def sqc (c : L) : Units.modPow L 2 := by
  classical
  exact if hc : c = 0 then 1 else QuotientGroup.mk (Units.mk0 c hc)

lemma sqc_of_ne {c : L} (hc : c ≠ 0) : sqc c = QuotientGroup.mk (Units.mk0 c hc) := by
  unfold sqc; exact dif_neg hc

lemma sqc_zero : sqc (0 : L) = 1 := by
  unfold sqc; exact dif_pos rfl

lemma sqc_mul {c c' : L} (hc : c ≠ 0) (hc' : c' ≠ 0) : sqc (c * c') = sqc c * sqc c' := by
  rw [sqc_of_ne hc, sqc_of_ne hc', sqc_of_ne (mul_ne_zero hc hc'), ← QuotientGroup.mk_mul]
  congr 1
  ext
  simp

lemma sqc_eq_one_iff {c : L} (hc : c ≠ 0) : sqc c = 1 ↔ IsSquare c := by
  rw [sqc_of_ne hc, Units.modPow.mk_eq_one_iff_isSquare]
  rfl

lemma sqc_sq {w : L} (hw : w ≠ 0) : sqc (w ^ 2) = 1 :=
  (sqc_eq_one_iff (pow_ne_zero 2 hw)).mpr ⟨w, by ring⟩

lemma sqc_mul_sq {c w : L} (hc : c ≠ 0) (hw : w ≠ 0) : sqc (c * w ^ 2) = sqc c := by
  rw [sqc_mul hc (pow_ne_zero 2 hw), sqc_sq hw, mul_one]

lemma modPow_mul_self (m : Units.modPow L 2) : m * m = 1 := by
  rw [← pow_two]; exact Units.modPow.pow_eq_one m

lemma sqc_eq_of_mul_eq {a b c : L} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (habc : IsSquare (a * b * c)) : sqc a = sqc b * sqc c := by
  have h1 : sqc a * sqc b * sqc c = 1 := by
    rw [← sqc_mul ha hb, ← sqc_mul (mul_ne_zero ha hb) hc]
    exact (sqc_eq_one_iff (mul_ne_zero (mul_ne_zero ha hb) hc)).mpr habc
  calc sqc a = sqc a * ((sqc b * sqc c) * (sqc b * sqc c)) := by
        rw [modPow_mul_self, mul_one]
    _ = (sqc a * sqc b * sqc c) * (sqc b * sqc c) := by
        simp only [mul_assoc]
    _ = sqc b * sqc c := by rw [h1, one_mul]

end SqClass

variable {L : Type*} [Field L] {W : Affine L} [W.IsElliptic] [W.IsCharNeTwoNF]
  {e₁ e₂ e₃ : L}

lemma δ_some_sqc [DecidableEq L] (h : Split W e₁ e₂ e₃) {x y : L} (hP : W.Nonsingular x y) :
    δ h (.ofAdd (.some x y hP)) = (sqc (coord x e₁ e₂ e₃), sqc (coord x e₂ e₁ e₃)) := by
  rw [δ_some, sqc_of_ne (coord_ne_zero x h.ne12 h.ne13),
    sqc_of_ne (coord_ne_zero x h.ne12.symm h.ne23)]

lemma coord_comm [DecidableEq L] (x e e' e'' : L) : coord x e e' e'' = coord x e e'' e' := by
  unfold coord; split_ifs <;> ring

section Valuation

variable {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀] (ν : Valuation L Γ₀)

def EvenVal (c : L) : Prop := ∃ s : L, ν c = ν s ^ 2

def evenClasses : Subgroup (Units.modPow L 2) where
  carrier := {m | ∃ u : Lˣ, QuotientGroup.mk u = m ∧ EvenVal ν u}
  one_mem' := ⟨1, rfl, 1, by simp⟩
  mul_mem' := by
    rintro _ _ ⟨u, rfl, s, hs⟩ ⟨u', rfl, s', hs'⟩
    exact ⟨u * u', rfl, s * s', by simp [map_mul, hs, hs', mul_pow]⟩
  inv_mem' := by
    rintro _ ⟨u, rfl, s, hs⟩
    exact ⟨u⁻¹, rfl, s⁻¹, by simp [map_inv₀, hs, inv_pow]⟩

lemma sqc_mem_evenClasses {c : L} (hc : c ≠ 0) (h : EvenVal ν c) : sqc c ∈ evenClasses ν := by
  rw [sqc_of_ne hc]; exact ⟨_, rfl, h⟩

lemma evenVal_of_mk_mem {u : Lˣ} (h : (QuotientGroup.mk u : Units.modPow L 2) ∈ evenClasses ν) :
    EvenVal ν u := by
  obtain ⟨u', hu', s, hs⟩ := h
  obtain ⟨w, hw⟩ := (Units.modPow.mk_eq_mk_iff 2).mp hu'
  refine ⟨s * w, ?_⟩
  rw [hw]
  simp [map_mul, hs, mul_pow]

theorem evenVal_coord_good [DecidableEq L] (h : Split W e₁ e₂ e₃) (he₁ : ν e₁ ≤ 1) (he₂ : ν e₂ ≤ 1)
    (he₃ : ν e₃ ≤ 1) (h12 : ν (e₁ - e₂) = 1) (h13 : ν (e₁ - e₃) = 1) {x y : L}
    (hxy : W.f.eval x = y ^ 2) : EvenVal ν (coord x e₁ e₂ e₃) := by
  rw [h.eval_f] at hxy
  by_cases hx : x = e₁
  · exact ⟨1, by rw [coord_of_eq _ _ hx, map_mul, h12, h13]; simp⟩
  rw [coord_of_ne _ _ hx]
  by_cases hbig : 1 < ν x
  · have t1 : ν (x - e₁) = ν x := Valuation.map_sub_eq_of_lt_left _ (he₁.trans_lt hbig)
    have t2 : ν (x - e₂) = ν x := Valuation.map_sub_eq_of_lt_left _ (he₂.trans_lt hbig)
    have t3 : ν (x - e₃) = ν x := Valuation.map_sub_eq_of_lt_left _ (he₃.trans_lt hbig)
    have hx0 : ν x ≠ 0 := (zero_lt_one.trans hbig).ne'
    refine ⟨y / x, ?_⟩
    have hy : ν y ^ 2 = ν x ^ 3 := by
      rw [← map_pow, ← hxy, map_mul, map_mul, t1, t2, t3, pow_succ, sq]
    rw [map_div₀, div_pow, hy, t1]
    field_simp
  · push_neg at hbig
    have hle : ν (x - e₁) ≤ 1 := Valuation.map_sub_le _ hbig he₁
    rcases hle.lt_or_eq with hlt | heq
    · have t2 : ν (x - e₂) = 1 := by
        have : x - e₂ = (x - e₁) + (e₁ - e₂) := by ring
        rw [this, Valuation.map_add_eq_of_lt_right _ (h12 ▸ hlt), h12]
      have t3 : ν (x - e₃) = 1 := by
        have : x - e₃ = (x - e₁) + (e₁ - e₃) := by ring
        rw [this, Valuation.map_add_eq_of_lt_right _ (h13 ▸ hlt), h13]
      refine ⟨y, ?_⟩
      rw [← map_pow, ← hxy, map_mul, map_mul, t2, t3, mul_one, mul_one]
    · exact ⟨1, by rw [heq]; simp⟩

theorem range_δ_le_even [DecidableEq L] (h : Split W e₁ e₂ e₃) (he₁ : ν e₁ ≤ 1) (he₂ : ν e₂ ≤ 1)
    (he₃ : ν e₃ ≤ 1) (h12 : ν (e₁ - e₂) = 1) (h13 : ν (e₁ - e₃) = 1) (h23 : ν (e₂ - e₃) = 1) :
    (δ h).range ≤ (evenClasses ν).prod (evenClasses ν) := by
  rintro _ ⟨P, rfl⟩
  obtain ⟨P, rfl⟩ := Multiplicative.ofAdd.surjective P
  rcases P with _ | ⟨x, y, hP⟩
  · rw [show (Point.zero : W.Point) = 0 from rfl, δ_zero]; exact one_mem _
  have hxy := (W.equation_iff_eval_f_eq_sq x y).mp hP.1
  rw [δ_some_sqc]
  refine ⟨sqc_mem_evenClasses ν (coord_ne_zero x h.ne12 h.ne13)
    (evenVal_coord_good ν h he₁ he₂ he₃ h12 h13 hxy),
    sqc_mem_evenClasses ν (coord_ne_zero x h.ne12.symm h.ne23)
    (evenVal_coord_good ν h.swap12 he₂ he₁ he₃ (by rw [Valuation.map_sub_swap, h12]) h23 hxy)⟩

lemma sqc_eq_of_close (hsq : ∀ t : L, ν (t - 1) < 1 → IsSquare t) {c c' : L} (hc' : c' ≠ 0)
    (h : ν (c - c') < ν c') : sqc c = sqc c' := by
  have hc : c ≠ 0 := by
    rintro rfl
    rw [zero_sub, Valuation.map_neg] at h
    exact lt_irrefl _ h
  obtain ⟨s, hs⟩ := hsq (c / c') (by
    have : c / c' - 1 = (c - c') / c' := by field_simp
    rw [this, map_div₀]
    exact (div_lt_one₀ ((Valuation.pos_iff ν).mpr hc')).mpr h)
  have hs0 : s ≠ 0 := by rintro rfl; simp [hc, hc'] at hs
  have : c = c' * s ^ 2 := by
    rw [sq, ← hs]; field_simp
  rw [this, sqc_mul_sq hc' hs0]

theorem isSquare_iff_residue (hsq : ∀ t : L, ν (t - 1) < 1 → IsSquare t) {c : L} (hc : ν c = 1) :
    IsSquare c ↔ ∃ s : L, ν (c - s ^ 2) < 1 := by
  constructor
  · rintro ⟨s, rfl⟩; exact ⟨s, by simp [← sq]⟩
  · rintro ⟨s, hs⟩
    have hc0 : c ≠ 0 := by rintro rfl; simp at hc
    have hs2 : ν (s ^ 2) = 1 := by
      have : s ^ 2 = c - (c - s ^ 2) := by ring
      rw [this, Valuation.map_sub_eq_of_lt_left _ (by rw [hc]; exact hs), hc]
    have hs0 : s ^ 2 ≠ 0 := by rintro h0; rw [h0] at hs2; simp at hs2
    have := sqc_eq_of_close ν hsq hs0 (by rw [hs2]; exact hs)
    rw [← sqc_eq_one_iff hc0, this]
    exact sqc_sq (fun h0 ↦ hs0 (by rw [h0]; ring))

variable (hsq : ∀ t : L, ν (t - 1) < 1 → IsSquare t)
include hsq

lemma coords_near_root [DecidableEq L] {e e' e'' : L} (r : Γ₀) (h' : ν (e - e') = r) (h'' : ν (e - e'') = r)
    (hr : r ≠ 0) {x y : L} (hxy : (x - e) * (x - e') * (x - e'') = y ^ 2) (hx : ν (x - e) < r) :
    sqc (coord x e e' e'') = sqc ((e - e') * (e - e'')) ∧ sqc (coord x e' e e'') = sqc (e - e') ∧
      sqc (coord x e'' e e') = sqc (e - e'') := by
  have d' : e - e' ≠ 0 := fun h0 ↦ hr (by rw [← h', h0, map_zero])
  have d'' : e - e'' ≠ 0 := fun h0 ↦ hr (by rw [← h'', h0, map_zero])
  have t' : x - e' = (x - e) + (e - e') := by ring
  have t'' : x - e'' = (x - e) + (e - e'') := by ring
  have hx' : x ≠ e' := by
    intro h0
    have : ν (x - e') = r := by rw [t', Valuation.map_add_eq_of_lt_right _ (h' ▸ hx), h']
    rw [h0, sub_self, map_zero] at this; exact hr this.symm
  have hx'' : x ≠ e'' := by
    intro h0
    have : ν (x - e'') = r := by rw [t'', Valuation.map_add_eq_of_lt_right _ (h'' ▸ hx), h'']
    rw [h0, sub_self, map_zero] at this; exact hr this.symm
  have c' : sqc (x - e') = sqc (e - e') :=
    sqc_eq_of_close ν hsq d' (by rw [t', add_sub_cancel_right, h']; exact hx)
  have c'' : sqc (x - e'') = sqc (e - e'') :=
    sqc_eq_of_close ν hsq d'' (by rw [t'', add_sub_cancel_right, h'']; exact hx)
  have e2 : sqc (coord x e' e e'') = sqc (e - e') := by rw [coord_of_ne _ _ hx', c']
  have e3 : sqc (coord x e'' e e') = sqc (e - e'') := by rw [coord_of_ne _ _ hx'', c'']
  refine ⟨?_, e2, e3⟩
  by_cases hx0 : x = e
  · rw [coord_of_eq _ _ hx0]
  rw [coord_of_ne _ _ hx0, sqc_mul d' d'', ← c', ← c'']
  exact sqc_eq_of_mul_eq (sub_ne_zero.mpr hx0) (sub_ne_zero.mpr hx') (sub_ne_zero.mpr hx'')
    ⟨y, by rw [← sq, ← hxy]⟩

omit [W.IsElliptic] [W.IsCharNeTwoNF] in

lemma coords_far {r : Γ₀} (h12 : ν (e₁ - e₂) = r) (h13 : ν (e₁ - e₃) = r) {x y : L}
    (hxy : (x - e₁) * (x - e₂) * (x - e₃) = y ^ 2) (hx : r < ν (x - e₁)) :
    sqc (x - e₁) = 1 ∧ sqc (x - e₂) = 1 ∧ sqc (x - e₃) = 1 := by
  have n1 : x - e₁ ≠ 0 := fun h0 ↦ by rw [h0, map_zero] at hx; exact not_lt_zero' hx
  have t2 : x - e₂ = (x - e₁) + (e₁ - e₂) := by ring
  have t3 : x - e₃ = (x - e₁) + (e₁ - e₃) := by ring
  have c2 : sqc (x - e₂) = sqc (x - e₁) :=
    sqc_eq_of_close ν hsq n1 (by rw [t2, add_sub_cancel_left, h12]; exact hx)
  have c3 : sqc (x - e₃) = sqc (x - e₁) :=
    sqc_eq_of_close ν hsq n1 (by rw [t3, add_sub_cancel_left, h13]; exact hx)
  have v2 : ν (x - e₂) = ν (x - e₁) := by
    rw [t2, Valuation.map_add_eq_of_lt_left _ (h12 ▸ hx)]
  have v3 : ν (x - e₃) = ν (x - e₁) := by
    rw [t3, Valuation.map_add_eq_of_lt_left _ (h13 ▸ hx)]
  have n2 : x - e₂ ≠ 0 := fun h0 ↦ n1 ((Valuation.zero_iff ν).mp (by rw [← v2, h0, map_zero]))
  have n3 : x - e₃ ≠ 0 := fun h0 ↦ n1 ((Valuation.zero_iff ν).mp (by rw [← v3, h0, map_zero]))
  have key := sqc_eq_of_mul_eq n1 n2 n3 ⟨y, by rw [← sq, ← hxy]⟩
  rw [c2, c3, modPow_mul_self] at key
  exact ⟨key, c2.trans key, c3.trans key⟩

noncomputable def torsImage (e₁ e₂ e₃ : L) : Set (Units.modPow L 2 × Units.modPow L 2) :=
  {1, (sqc ((e₁ - e₂) * (e₁ - e₃)), sqc (e₁ - e₂)), (sqc (e₂ - e₁), sqc ((e₂ - e₁) * (e₂ - e₃))),
    (sqc (e₃ - e₁), sqc (e₃ - e₂))}

omit hsq in

theorem exists_torsion_of_mem_torsImage [DecidableEq L] (h : Split W e₁ e₂ e₃) {m}
    (hm : m ∈ torsImage e₁ e₂ e₃) : ∃ T : W.Point, 2 • T = 0 ∧ δ h (.ofAdd T) = m := by
  rcases hm with rfl | rfl | rfl | rfl
  · exact ⟨0, by simp, δ_zero h⟩
  · refine ⟨_, W.two_nsmul_some_eq_zero h.eval_f_e₁, ?_⟩
    rw [δ_some_sqc, coord_of_eq _ _ rfl, coord_of_ne _ _ h.ne12]
  · refine ⟨_, W.two_nsmul_some_eq_zero h.swap12.eval_f_e₁, ?_⟩
    rw [δ_some_sqc, coord_of_eq _ _ rfl, coord_of_ne _ _ h.ne12.symm]
  · refine ⟨_, W.two_nsmul_some_eq_zero h.rot.eval_f_e₁, ?_⟩
    rw [δ_some_sqc, coord_of_ne _ _ h.ne13.symm, coord_of_ne _ _ h.ne23.symm]

omit hsq in
theorem torsImage_subset_range [DecidableEq L] (h : Split W e₁ e₂ e₃) :
    torsImage e₁ e₂ e₃ ⊆ (δ h).range := fun _ hm ↦
  let ⟨T, _, hT⟩ := exists_torsion_of_mem_torsImage h hm
  ⟨_, hT⟩

theorem range_δ_eq_torsImage [DecidableEq L] (h : Split W e₁ e₂ e₃) (r : Γ₀) (h12 : ν (e₁ - e₂) = r)
    (h13 : ν (e₁ - e₃) = r) (h23 : ν (e₂ - e₃) = r) (hodd : ∀ s : L, ν s ^ 2 ≠ r ^ 3) :
    ((δ h).range : Set _) = torsImage e₁ e₂ e₃ := by
  refine subset_antisymm ?_ (torsImage_subset_range h)
  have hr : r ≠ 0 := by
    intro h0; apply hodd 0; rw [h0]; simp
  have h21 : ν (e₂ - e₁) = r := by rw [Valuation.map_sub_swap, h12]
  have h31 : ν (e₃ - e₁) = r := by rw [Valuation.map_sub_swap, h13]
  have h32 : ν (e₃ - e₂) = r := by rw [Valuation.map_sub_swap, h23]
  rintro _ ⟨P, rfl⟩
  obtain ⟨P, rfl⟩ := Multiplicative.ofAdd.surjective P
  rcases P with _ | ⟨x, y, hP⟩
  · left; rw [show (Point.zero : W.Point) = 0 from rfl, δ_zero]
  have hxy := (W.equation_iff_eval_f_eq_sq x y).mp hP.1
  rw [h.eval_f] at hxy
  rw [δ_some_sqc]
  by_cases a1 : ν (x - e₁) < r
  · obtain ⟨c1, c2, -⟩ := coords_near_root ν hsq r h12 h13 hr (x := x) (y := y) hxy a1
    right; left
    rw [c1, c2]
  by_cases a2 : ν (x - e₂) < r
  · obtain ⟨c2, c1, -⟩ := coords_near_root ν hsq r h21 h23 hr (x := x) (y := y)
      (by linear_combination hxy) a2
    right; right; left
    rw [c1, c2]
  by_cases a3 : ν (x - e₃) < r
  · obtain ⟨c3, c1, c2⟩ := coords_near_root ν hsq r h31 h32 hr (x := x) (y := y)
      (by linear_combination hxy) a3
    right; right; right
    rw [coord_comm x e₁ e₂ e₃, coord_comm x e₂ e₁ e₃, c1, c2]
    exact Set.mem_singleton _
  push_neg at a1 a2 a3

  have hx1 : x ≠ e₁ := fun h0 ↦ by rw [h0, sub_self, map_zero] at a1; exact hr (le_antisymm a1 zero_le')
  have hx2 : x ≠ e₂ := fun h0 ↦ by rw [h0, sub_self, map_zero] at a2; exact hr (le_antisymm a2 zero_le')
  have hx3 : x ≠ e₃ := fun h0 ↦ by rw [h0, sub_self, map_zero] at a3; exact hr (le_antisymm a3 zero_le')
  rw [coord_of_ne _ _ hx1, coord_of_ne _ _ hx2]
  rcases a1.lt_or_eq with b1 | b1
  · obtain ⟨c1, c2, -⟩ := coords_far ν hsq h12 h13 (x := x) (y := y) hxy b1
    left; rw [c1, c2]; rfl
  rcases a2.lt_or_eq with b2 | b2
  · obtain ⟨c2, c1, -⟩ := coords_far ν hsq h21 h23 (x := x) (y := y) (by linear_combination hxy) b2
    left; rw [c1, c2]; rfl
  rcases a3.lt_or_eq with b3 | b3
  · obtain ⟨c3, c1, c2⟩ := coords_far ν hsq h31 h32 (x := x) (y := y) (by linear_combination hxy) b3
    left; rw [c1, c2]; rfl
  exfalso
  apply hodd y
  rw [← map_pow, ← hxy, map_mul, map_mul, ← b1, ← b2, ← b3, pow_succ, sq]

end Valuation

section TwistLocal

variable {K : Type*} [Field K] [DecidableEq K] {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀]
  (ν : Valuation K Γ₀)

theorem twist_torsImage {a b d : K} (ha : a ≠ 0) (hb : b ≠ 0) (hd : d ≠ 0) :
    torsImage 0 (d * a) (d * b) =
      {1, (sqc (a * b), sqc (-(d * a))), (sqc (d * a), sqc (a * (a - b))),
        (sqc (d * b), sqc (d * (b - a)))} := by
  have e1 : sqc (-(d * a) * -(d * b)) = sqc (a * b) := by
    rw [show -(d * a) * -(d * b) = a * b * d ^ 2 by ring,
      sqc_mul_sq (mul_ne_zero ha hb) hd]
  have e2 : sqc (d * a * (d * a - d * b)) = sqc (a * (a - b)) := by
    by_cases hab : a = b
    · subst hab; simp [sqc_zero]
    rw [show d * a * (d * a - d * b) = a * (a - b) * d ^ 2 by ring,
      sqc_mul_sq (mul_ne_zero ha (sub_ne_zero.mpr hab)) hd]
  simp only [torsImage, zero_sub, sub_zero]
  rw [e1, e2, show d * b - d * a = d * (b - a) by ring]

theorem twist_range_δ_eq {a b d : K} [(twist a b d).IsElliptic]
    (hsq : ∀ t : K, ν (t - 1) < 1 → IsSquare t) (ha : ν a = 1) (hb : ν b = 1)
    (hab : ν (a - b) = 1) (hodd : ∀ s : K, ν s ^ 2 ≠ ν d ^ 3) :
    ((δ (twist_split a b d)).range : Set _) =
      {1, (sqc (a * b), sqc (-(d * a))), (sqc (d * a), sqc (a * (a - b))),
        (sqc (d * b), sqc (d * (b - a)))} := by
  have ha0 : a ≠ 0 := fun h0 ↦ by simp [h0] at ha
  have hb0 : b ≠ 0 := fun h0 ↦ by simp [h0] at hb
  have hd0 : d ≠ 0 := fun h0 ↦ hodd 0 (by simp [h0])
  rw [range_δ_eq_torsImage ν hsq (twist_split a b d) (ν d)
    (by rw [zero_sub, Valuation.map_neg, map_mul, ha, mul_one])
    (by rw [zero_sub, Valuation.map_neg, map_mul, hb, mul_one])
    (by rw [← mul_sub, map_mul, hab, mul_one]) hodd, twist_torsImage ha0 hb0 hd0]

end TwistLocal

end ManinKP.TwistSelmer

end

-- ZywinaLocalImages
section
namespace ManinKP.ZywinaLocal

open WeierstrassCurve WeierstrassCurve.Affine Polynomial IsDedekindDomain NumberField
open ManinKP.TwistSelmer
open scoped NumberField

def kCurve {F : Type*} [CommRing F] (A B : F) : WeierstrassCurve F := ⟨0, A, 0, B, 0⟩

def isoCurve' {F : Type*} [CommRing F] (α β : F) : WeierstrassCurve F :=
  ⟨0, -2 * α, 0, α ^ 2 - 4 * β, 0⟩

theorem isoCurve'_eq {F : Type*} [CommRing F] (α β : F) :
    isoCurve' α β = kCurve (-2 * α) (α ^ 2 - 4 * β) := rfl

structure IsK {F : Type*} [CommRing F] (W : Affine F) (A B : F) : Prop where
  a₁ : W.a₁ = 0
  a₂ : W.a₂ = A
  a₃ : W.a₃ = 0
  a₄ : W.a₄ = B
  a₆ : W.a₆ = 0

theorem isK_kCurve {F : Type*} [CommRing F] (A B : F) : IsK (kCurve A B).toAffine A B :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem IsK.equation_iff {F : Type*} [CommRing F] {W : Affine F} {A B : F} (h : IsK W A B)
    (x y : F) : W.Equation x y ↔ y ^ 2 = x * (x ^ 2 + A * x + B) := by
  rw [Affine.equation_iff, h.a₁, h.a₂, h.a₃, h.a₄, h.a₆]
  constructor <;> intro H <;> linear_combination H

section Kummer

variable {F : Type*} [Field F] [DecidableEq F]

noncomputable def kummerX (W : Affine F) (B : F) : W.Point → Units.modPow F 2
  | .zero => 1
  | .some x _ _ => sqc (if x = 0 then B else x)

theorem resM_sqc (L : Type*) [Field L] [Algebra F L] (c : F) :
    resM L (sqc c) = sqc (algebraMap F L c) := by
  by_cases hc : c = 0
  · simp [hc, sqc]
  · have hc' : algebraMap F L c ≠ 0 := by simpa using hc
    rw [sqc_of_ne hc, sqc_of_ne hc', resM, Units.modPow.map_mk]
    exact congrArg _ (Units.ext (by simp))

theorem kummerX_baseChange (W : Affine F) (B : F) (L : Type*) [Field L] [Algebra F L]
    [DecidableEq L] (P : W.Point) :
    kummerX (W.baseChange L) (algebraMap F L B) (Point.baseChange (W' := W) F L P) =
      resM L (kummerX W B P) := by
  rcases P with _ | ⟨x, y, hP⟩
  · show (1 : Units.modPow L 2) = resM L 1
    rw [map_one]
  · erw [Point.map_some]
    simp only [kummerX]
    rw [resM_sqc]
    congr 1
    by_cases hx : x = 0
    · simp [hx]
    · rw [if_neg hx, if_neg (by simpa using hx)]
      rfl

end Kummer

section Selmer

variable {K : Type*} [Field K] [DecidableEq K]

noncomputable def kLocalCond (A B : K) (L : Type*) [Field L] [Algebra K L] [DecidableEq L] :
    Subgroup (Units.modPow K 2) :=
  (Subgroup.closure (Set.range (kummerX ((kCurve A B).toAffine.baseChange L)
    (algebraMap K L B)))).comap (resM L)

theorem kummerX_mem_kLocalCond (A B : K) (L : Type*) [Field L] [Algebra K L] [DecidableEq L]
    (P : (kCurve A B).toAffine.Point) : kummerX (kCurve A B).toAffine B P ∈ kLocalCond A B L := by
  rw [kLocalCond, Subgroup.mem_comap, ← kummerX_baseChange]
  exact Subgroup.subset_closure ⟨_, rfl⟩

variable [NumberField K]

open Classical in

noncomputable def kSelmer (A B : K) : Subgroup (Units.modPow K 2) :=
  (⨅ v : HeightOneSpectrum (𝓞 K), kLocalCond A B (v.adicCompletion K)) ⊓
    ⨅ w : InfinitePlace K, kLocalCond A B w.Completion

noncomputable def phiSelmer (α β : K) : Subgroup (Units.modPow K 2) :=
  kSelmer (-2 * α) (α ^ 2 - 4 * β)

theorem kummerX_mem_kSelmer (A B : K) (P : (kCurve A B).toAffine.Point) :
    kummerX (kCurve A B).toAffine B P ∈ kSelmer A B := by
  classical
  exact Subgroup.mem_inf.mpr ⟨Subgroup.mem_iInf.mpr fun v ↦ kummerX_mem_kLocalCond A B _ P,
    Subgroup.mem_iInf.mpr fun w ↦ kummerX_mem_kLocalCond A B _ P⟩

theorem isoKummer_mem_phiSelmer (α β : K) (P : (isoCurve' α β).toAffine.Point) :
    kummerX (isoCurve' α β).toAffine (α ^ 2 - 4 * β) P ∈ phiSelmer α β :=
  kummerX_mem_kSelmer (-2 * α) (α ^ 2 - 4 * β) P

end Selmer

section Local

variable {L : Type*} [Field L] {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀]
  (ν : Valuation L Γ₀)

lemma val_small_part {A B x : L} (hA : ν A ≤ 1) (hB : ν B = 1) (hlt : ν x < 1) :
    ν (x ^ 2 + A * x) < ν B := by
  rw [hB]
  refine Valuation.map_add_lt _ ?_ ?_
  · rw [map_pow]; exact pow_lt_one₀ zero_le' hlt two_ne_zero
  · rw [map_mul]
    calc ν A * ν x ≤ 1 * ν x := by gcongr
      _ = ν x := one_mul _
      _ < 1 := hlt

lemma val_big_part {A B x : L} (hA : ν A ≤ 1) (hB : ν B = 1) (hgt : 1 < ν x) :
    ν (A * x + B) < ν (x ^ 2) := by
  rw [map_pow]
  have h1 : ν (A * x) < ν x ^ 2 := by
    rw [map_mul, sq]
    calc ν A * ν x ≤ 1 * ν x := by gcongr
      _ = ν x * 1 := by rw [one_mul, mul_one]
      _ < ν x * ν x := mul_lt_mul_of_pos_left hgt (zero_lt_one.trans hgt)
  have h2 : ν B < ν x ^ 2 := by
    rw [hB]; exact one_lt_pow₀ hgt two_ne_zero
  exact Valuation.map_add_lt _ h1 h2

theorem evenVal_x_of_good {A B : L} (hA : ν A ≤ 1) (hB : ν B = 1) {x y : L}
    (h : y ^ 2 = x * (x ^ 2 + A * x + B)) (hx : x ≠ 0) : EvenVal ν x := by
  rcases lt_trichotomy (ν x) 1 with hlt | heq | hgt
  · have hQ : ν (x ^ 2 + A * x + B) = 1 := by
      rw [Valuation.map_add_eq_of_lt_right _ (val_small_part ν hA hB hlt), hB]
    refine ⟨y, ?_⟩
    rw [← map_pow, h, map_mul, hQ, mul_one]
  · exact ⟨1, by rw [heq]; simp⟩
  · have hQ : ν (x ^ 2 + A * x + B) = ν x ^ 2 := by
      rw [add_assoc, Valuation.map_add_eq_of_lt_left _ (val_big_part ν hA hB hgt), map_pow]
    have hx0 : ν x ≠ 0 := (zero_lt_one.trans hgt).ne'
    refine ⟨y / x, ?_⟩
    rw [map_div₀, div_pow, ← map_pow ν y, h, map_mul, hQ]
    field_simp

theorem sqc_eq_one_of_close (hsq : ∀ t : L, ν (t - 1) < 1 → IsSquare t) {c s : L} (hs : s ≠ 0)
    (h : ν (c - s ^ 2) < ν (s ^ 2)) : sqc c = 1 := by
  rw [sqc_eq_of_close ν hsq (pow_ne_zero 2 hs) h]
  exact sqc_sq hs

omit [LinearOrderedCommGroupWithZero Γ₀] in

theorem isSquare_of_mul_eq_sq {x Q y : L} (hx : x ≠ 0) (hQ0 : Q ≠ 0) (hQ : sqc Q = 1)
    (h : y ^ 2 = x * Q) : IsSquare x := by
  have hy : y ≠ 0 := by
    rintro rfl; exact mul_ne_zero hx hQ0 (by rw [← h]; ring)
  rw [← sqc_eq_one_iff hx]
  have := sqc_mul hx hQ0
  rw [← h, sqc_sq hy, hQ, mul_one] at this
  exact this.symm

theorem isSquare_x_of_case_001 (hsq : ∀ t : L, ν (t - 1) < 1 → IsSquare t) {A B : L}
    (hA : ν A ≤ 1) (hB : ν B = 1) (hBsq : IsSquare B) (h4 : ν (4 : L) = 1)
    (hD : ∀ s : L, ν s ^ 2 ≠ ν (A ^ 2 - 4 * B)) {x y : L}
    (h : y ^ 2 = x * (x ^ 2 + A * x + B)) (hx : x ≠ 0) : IsSquare x := by
  have h40 : (4 : L) ≠ 0 := fun h0 ↦ by rw [h0, map_zero] at h4; exact zero_ne_one h4
  have hB0 : B ≠ 0 := fun h0 ↦ by rw [h0, map_zero] at hB; exact zero_ne_one hB
  rcases lt_trichotomy (ν x) 1 with hlt | heq | hgt
  · have hsmall := val_small_part ν hA hB hlt
    have hQ0 : x ^ 2 + A * x + B ≠ 0 := by
      intro h0
      have : ν (x ^ 2 + A * x + B) = ν B := Valuation.map_add_eq_of_lt_right _ hsmall
      rw [h0, map_zero, hB] at this; exact zero_ne_one this
    have hQ : sqc (x ^ 2 + A * x + B) = 1 := by
      rw [sqc_eq_of_close ν hsq hB0 (by rw [add_sub_cancel_right]; exact hsmall)]
      exact (sqc_eq_one_iff hB0).mpr hBsq
    exact isSquare_of_mul_eq_sq hx hQ0 hQ h
  · set t := x + A / 2 with ht_def
    have h20 : (2 : L) ≠ 0 := fun h0 ↦ h40 (by
      rw [show (4 : L) = 2 * 2 by norm_num, h0, zero_mul])
    have hQt : x ^ 2 + A * x + B = t ^ 2 - (A ^ 2 - 4 * B) / 4 := by
      rw [ht_def]; field_simp; ring
    have hνD4 : ν ((A ^ 2 - 4 * B) / 4) = ν (A ^ 2 - 4 * B) := by
      rw [map_div₀, h4, div_one]
    rcases lt_trichotomy (ν (A ^ 2 - 4 * B)) (ν t ^ 2) with c1 | c2 | c3
    · have ht : t ≠ 0 := by
        rintro h0; rw [h0, map_zero] at c1; simp at c1
      have hclose : ν (x ^ 2 + A * x + B - t ^ 2) < ν (t ^ 2) := by
        rw [hQt, sub_sub_cancel_left, Valuation.map_neg, hνD4, map_pow]; exact c1
      have hQ0 : x ^ 2 + A * x + B ≠ 0 := by
        intro h0
        rw [h0, zero_sub, Valuation.map_neg] at hclose; exact lt_irrefl _ hclose
      exact isSquare_of_mul_eq_sq hx hQ0 (sqc_eq_one_of_close ν hsq ht hclose) h
    · exact absurd c2.symm (hD t)
    · exfalso
      have hlt' : ν (t ^ 2) < ν (-((A ^ 2 - 4 * B) / 4)) := by
        rw [Valuation.map_neg, hνD4, map_pow]; exact c3
      have hQv : ν (x ^ 2 + A * x + B) = ν (A ^ 2 - 4 * B) := by
        rw [hQt, sub_eq_add_neg, Valuation.map_add_eq_of_lt_right _ hlt', Valuation.map_neg,
          hνD4]
      apply hD y
      rw [← map_pow, h, map_mul, heq, one_mul, hQv]
  · have hlow := val_big_part ν hA hB hgt
    have hclose : ν (x ^ 2 + A * x + B - x ^ 2) < ν (x ^ 2) := by
      rw [show x ^ 2 + A * x + B - x ^ 2 = A * x + B by ring]; exact hlow
    have hQ0 : x ^ 2 + A * x + B ≠ 0 := by
      intro h0
      rw [h0, zero_sub, Valuation.map_neg] at hclose; exact lt_irrefl _ hclose
    exact isSquare_of_mul_eq_sq hx hQ0 (sqc_eq_one_of_close ν hsq hx hclose) h

end Local

section Zywina

variable {L : Type*} [Field L] {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀]
  (ν : Valuation L Γ₀)

theorem zywina_A_B (a b d : L) :
    -2 * (4 * a * (a + b) * d) = -(8 * a * (a + b) * d) ∧
      (4 * a * (a + b) * d) ^ 2 - 4 * (2 * a * (a + b) ^ 2 * (a - b) * d ^ 2) =
        8 * a * (a + b) ^ 3 * d ^ 2 := ⟨by ring, by ring⟩

lemma zywina_vals {a b d : L} (h2 : ν (2 : L) = 1) (ha : ν a = 1) (hab : ν (a + b) = 1)
    (hd : ν d = 1) : ν (-(8 * a * (a + b) * d)) = 1 ∧ ν (8 * a * (a + b) ^ 3 * d ^ 2) = 1 := by
  have h8 : ν (8 : L) = 1 := by
    rw [show (8 : L) = 2 ^ 3 by norm_num, map_pow, h2, one_pow]
  constructor
  · rw [Valuation.map_neg, map_mul, map_mul, map_mul, h8, ha, hab, hd]; simp
  · rw [map_mul, map_mul, map_mul, map_pow, map_pow, h8, ha, hab, hd]; simp

theorem localImage_subset_units_of_good {a b d : L} (h2 : ν (2 : L) = 1) (ha : ν a = 1)
    (hab : ν (a + b) = 1) (hd : ν d = 1) {x y : L}
    (hE : (isoCurve' (4 * a * (a + b) * d) (2 * a * (a + b) ^ 2 * (a - b) * d ^ 2)).toAffine.Equation
      x y) (hx : x ≠ 0) : EvenVal ν x := by
  rw [isoCurve'_eq, (isK_kCurve _ _).equation_iff, (zywina_A_B a b d).1,
    (zywina_A_B a b d).2] at hE
  obtain ⟨vA, vB⟩ := zywina_vals ν h2 ha hab hd
  exact evenVal_x_of_good ν vA.le vB hE hx

theorem localImage_trivial_case_001 (hsq : ∀ t : L, ν (t - 1) < 1 → IsSquare t) {a b d : L}
    (h2 : ν (2 : L) = 1) (ha : ν a = 1) (hab : ν (a + b) = 1) (hd : ν d = 1)
    (hlt : ν (a - b) < 1) (hodd : ∀ s : L, ν s ^ 2 ≠ ν (a - b)) :
    IsSquare (8 * a * (a + b) ^ 3 * d ^ 2) ∧
      ∀ x y : L,
        (isoCurve' (4 * a * (a + b) * d) (2 * a * (a + b) ^ 2 * (a - b) * d ^ 2)).toAffine.Equation
          x y → x ≠ 0 → IsSquare x := by
  have h4 : ν (4 : L) = 1 := by
    rw [show (4 : L) = 2 ^ 2 by norm_num, map_pow, h2, one_pow]
  have ha0 : a ≠ 0 := fun h0 ↦ by rw [h0, map_zero] at ha; exact zero_ne_one ha
  have hab0 : a + b ≠ 0 := fun h0 ↦ by rw [h0, map_zero] at hab; exact zero_ne_one hab
  have hd0 : d ≠ 0 := fun h0 ↦ by rw [h0, map_zero] at hd; exact zero_ne_one hd
  have h20 : (2 : L) ≠ 0 := fun h0 ↦ by rw [h0, map_zero] at h2; exact zero_ne_one h2
  obtain ⟨vA, vB⟩ := zywina_vals ν h2 ha hab hd

  have hBsq : IsSquare (8 * a * (a + b) ^ 3 * d ^ 2) := by
    have hne : 2 * a * (a + b) ≠ 0 := mul_ne_zero (mul_ne_zero h20 ha0) hab0
    have hc : sqc (2 * a * (a + b)) = 1 := by
      refine sqc_eq_one_of_close ν hsq (mul_ne_zero h20 ha0) ?_
      rw [show 2 * a * (a + b) - (2 * a) ^ 2 = -(2 * a * (a - b)) by ring]
      simp only [Valuation.map_neg, map_pow, map_mul, h2, ha, one_mul, one_pow]
      exact hlt
    have hB0 : 8 * a * (a + b) ^ 3 * d ^ 2 ≠ 0 := fun h0 ↦ by
      rw [h0, map_zero] at vB; exact zero_ne_one vB
    rw [← sqc_eq_one_iff hB0, show 8 * a * (a + b) ^ 3 * d ^ 2 =
      2 * a * (a + b) * (2 * (a + b) * d) ^ 2 by ring,
      sqc_mul_sq hne (mul_ne_zero (mul_ne_zero h20 hab0) hd0), hc]
  refine ⟨hBsq, fun x y hE hx ↦ ?_⟩
  rw [isoCurve'_eq, (isK_kCurve _ _).equation_iff, (zywina_A_B a b d).1,
    (zywina_A_B a b d).2] at hE
  have hD : (-(8 * a * (a + b) * d)) ^ 2 - 4 * (8 * a * (a + b) ^ 3 * d ^ 2) =
      (2 * (a + b) * d * 2) ^ 2 * (2 * a * (a - b)) := by ring
  have hνD : ν ((-(8 * a * (a + b) * d)) ^ 2 - 4 * (8 * a * (a + b) ^ 3 * d ^ 2)) =
      ν (a - b) := by
    rw [hD]; simp [map_mul, map_pow, h2, ha, hab, hd]
  exact isSquare_x_of_case_001 ν hsq vA.le vB hBsq h4 (fun s ↦ by rw [hνD]; exact hodd s) hE hx

end Zywina

section Real

theorem pos_of_disc_neg {L : Type*} [Field L] [LinearOrder L] [IsStrictOrderedRing L]
    {A B x y : L} (hD : A ^ 2 - 4 * B < 0) (h : y ^ 2 = x * (x ^ 2 + A * x + B)) (hx : x ≠ 0) :
    0 < x := by
  have hQ : 0 < x ^ 2 + A * x + B := by nlinarith [sq_nonneg (2 * x + A)]
  rcases lt_or_gt_of_ne hx with hneg | hpos
  · exfalso
    have := mul_neg_of_neg_of_pos hneg hQ
    nlinarith [sq_nonneg y]
  · exact hpos

theorem localImage_real_trivial {K : Type*} [Field K] [NumberField K] (w : InfinitePlace K)
    (hw : w.IsReal) {α β : K} (hneg : InfinitePlace.embedding_of_isReal hw β < 0) {x y : K}
    (hE : (isoCurve' α β).toAffine.Equation x y) (hx : x ≠ 0) :
    0 < InfinitePlace.embedding_of_isReal hw x := by
  rw [isoCurve'_eq, (isK_kCurve _ _).equation_iff] at hE
  set σ := InfinitePlace.embedding_of_isReal hw
  have hE' : σ y ^ 2 = σ x * (σ x ^ 2 + σ (-2 * α) * σ x + σ (α ^ 2 - 4 * β)) := by
    rw [← map_pow, hE]; simp
  refine pos_of_disc_neg (A := σ (-2 * α)) (B := σ (α ^ 2 - 4 * β)) ?_ hE'
    (by simpa using hx)
  simp only [map_mul, map_neg, map_sub, map_pow, map_ofNat]
  nlinarith [hneg]

end Real

end ManinKP.ZywinaLocal

end

-- ZywinaRegionsGood
section
namespace ManinKP.ZywinaRegions

section FF

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

theorem sum_quadraticChar_sq_sub (hF : ringChar F ≠ 2) {c : F} (hc : c ≠ 0) :
    ∑ x : F, quadraticChar F (x ^ 2 - c) = -1 := by
  have h2 : (2 : F) ≠ 0 := Ring.two_ne_zero hF

  set S : Finset (F × F) := Finset.univ.filter fun z => z.2 ^ 2 = z.1 ^ 2 - c
  have hS : S.card = Fintype.card F - 1 := by
    have : S = (Finset.univ.filter fun u : F => u ≠ 0).image
        (fun u => ((u + c / u) / 2, (c / u - u) / 2)) := by
      ext ⟨x, y⟩
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Prod.mk.injEq]
      constructor
      · intro h
        have hxy : x - y ≠ 0 := by
          intro h0
          have : y = x := by linear_combination -h0
          subst this
          exact hc (by linear_combination h)
        refine ⟨x - y, hxy, ?_, ?_⟩
        · field_simp; linear_combination h
        · field_simp; linear_combination h
      · rintro ⟨u, hu, rfl, rfl⟩
        field_simp; ring
    rw [this, Finset.card_image_of_injOn, Finset.filter_ne' , Finset.card_erase_of_mem
      (Finset.mem_univ _), Finset.card_univ]
    intro u hu w hw h
    simp only [Prod.mk.injEq] at h
    have hu0 : u ≠ 0 := by simpa using hu
    have hw0 : w ≠ 0 := by simpa using hw
    have ku : u = (u + c / u) / 2 - (c / u - u) / 2 := by field_simp; ring
    have kw : w = (w + c / w) / 2 - (c / w - w) / 2 := by field_simp; ring
    rw [ku, kw, h.1, h.2]
  have hfib : ∀ x : F, ((Finset.univ.filter fun y : F => y ^ 2 = x ^ 2 - c).card : ℤ) =
      quadraticChar F (x ^ 2 - c) + 1 := by
    intro x
    rw [← quadraticChar_card_sqrts hF]
    congr 2; ext y; simp
  have hcount : (S.card : ℤ) = ∑ x : F, (quadraticChar F (x ^ 2 - c) + 1) := by
    rw [← Finset.sum_congr rfl fun x _ => hfib x]
    norm_cast
    rw [Finset.card_filter, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.card_filter]
  rw [Finset.sum_add_distrib, hS] at hcount
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at hcount
  have hq : 1 ≤ Fintype.card F := Fintype.card_pos
  push_cast [hq] at hcount
  linarith

theorem sum_quadraticChar_quad (hF : ringChar F ≠ 2) {A B : F} (hD : A ^ 2 - 4 * B ≠ 0) :
    ∑ x : F, quadraticChar F (x ^ 2 + A * x + B) = -1 := by
  have h2 : (2 : F) ≠ 0 := Ring.two_ne_zero hF
  have h4 : (4 : F) ≠ 0 := by
    rw [show (4 : F) = 2 * 2 by norm_num]; exact mul_ne_zero h2 h2
  rw [← sum_quadraticChar_sq_sub hF (c := (A ^ 2 - 4 * B) / 4) (div_ne_zero hD h4)]
  refine Fintype.sum_equiv (Equiv.addRight (A / 2)) _ _ fun x => ?_
  congr 1; simp only [Equiv.coe_addRight]; field_simp; ring

theorem exists_nonsquare_kummer (hF : ringChar F ≠ 2) {A B : F} (hB : B ≠ 0)
    (hD : A ^ 2 - 4 * B ≠ 0) :
    ¬ IsSquare B ∨ (∃ x : F, ¬ IsSquare x ∧ ¬ IsSquare (x ^ 2 + A * x + B)) ∨
      ∃ x : F, ¬ IsSquare x ∧ x ^ 2 + A * x + B = 0 := by
  by_contra hcon
  push_neg at hcon
  obtain ⟨hBsq, hns, hroot⟩ := hcon
  have hle : ∀ x : F, -quadraticChar F x + (if x = 0 then 1 else 0) ≤
      quadraticChar F (x ^ 2 + A * x + B) := by
    intro x
    by_cases hx : x = 0
    · subst hx
      simp [(quadraticChar_one_iff_isSquare hB).2 hBsq]
    · rw [if_neg hx, add_zero]
      by_cases hsq : IsSquare x
      · rw [(quadraticChar_one_iff_isSquare hx).2 hsq]
        rcases eq_or_ne (x ^ 2 + A * x + B) 0 with h0 | h0
        · rw [h0, quadraticChar_zero]; norm_num
        · rcases quadraticChar_dichotomy h0 with h | h <;> rw [h] <;> norm_num
      · rw [quadraticChar_neg_one_iff_not_isSquare.2 hsq,
          (quadraticChar_one_iff_isSquare (hroot x hsq)).2 (hns x hsq)]
        norm_num
  have hsum := Finset.sum_le_sum fun x (_ : x ∈ Finset.univ) => hle x
  rw [sum_quadraticChar_quad hF hD, Finset.sum_add_distrib, Finset.sum_neg_distrib,
    quadraticChar_sum_zero hF, Finset.sum_ite_eq' Finset.univ (0 : F)] at hsum
  simp at hsum

end FF

end ManinKP.ZywinaRegions

namespace ManinKP.ZywinaRegions

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField ManinKP.ZywinaPhiHat

section Good

variable {K : Type*} [Field K] [NumberField K] (p : HeightOneSpectrum (𝓞 K))

theorem isSquare_of_close_int (hp2 : (2 : 𝓞 K) ∉ p.asIdeal) {z : p.adicCompletion K} {c : 𝓞 K}
    (hz : Valued.v (z - algebraMap (𝓞 K) _ c) < 1) (hsq : IsSquare (Ideal.Quotient.mk p.asIdeal c))
    (hc0 : Ideal.Quotient.mk p.asIdeal c ≠ 0) : IsSquare z := by
  obtain ⟨t, ht⟩ := hsq
  obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective t
  set ι := algebraMap (𝓞 K) (p.adicCompletion K)
  have hcs : Ideal.Quotient.mk p.asIdeal c = Ideal.Quotient.mk p.asIdeal (s * s) := by
    rw [ht, map_mul]
  have hsP : s ∉ p.asIdeal := by
    intro hs; apply hc0; rw [ht, Ideal.Quotient.eq_zero_iff_mem.2 hs, zero_mul]
  have hvs : Valued.v (ι s) = 1 := (val_eq_one_iff_not_mem p s).2 hsP
  have hs0 : ι s ≠ 0 := fun h => by rw [h, map_zero] at hvs; exact zero_ne_one hvs
  refine isSquare_of_close p hp2 hs0 ?_
  rw [map_pow, hvs, one_pow]
  have e : z - ι s ^ 2 = (z - ι c) + (ι c - ι (s * s)) := by rw [map_mul]; ring
  rw [e]
  exact lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt hz (val_sub_lt_one_of_mk_eq p hcs))

theorem not_isSquare_of_close_nonsquare (hp2 : (2 : 𝓞 K) ∉ p.asIdeal) {z : p.adicCompletion K}
    {u : 𝓞 K} (hu : u ∉ p.asIdeal) (hnsq : ¬ IsSquare (Ideal.Quotient.mk p.asIdeal u))
    (hz : Valued.v (z - algebraMap (𝓞 K) _ u) < 1) : ¬ IsSquare z := by
  set ι := algebraMap (𝓞 K) (p.adicCompletion K)
  have hvu : Valued.v (ι u) = 1 := (val_eq_one_iff_not_mem p u).2 hu
  have hvz : Valued.v z = 1 := by
    have e : z = ι u + (z - ι u) := by ring
    rw [e, Valuation.map_add_eq_of_lt_left _ (by rw [hvu]; exact hz), hvu]
  have hz0 : z ≠ 0 := fun h => by rw [h, map_zero] at hvz; exact zero_ne_one hvz
  rintro ⟨w, hw⟩
  apply not_isSquare_of_nonsquare p u hu hnsq
  have hc : IsSquare (ι u / z) := by
    refine isSquare_of_close p hp2 one_ne_zero ?_
    rw [one_pow, map_one, show ι u / z - 1 = -(z - ι u) / z by field_simp; ring, map_div₀,
      Valuation.map_neg, hvz, div_one]
    exact hz
  obtain ⟨r, hr⟩ := hc
  exact ⟨r * w, by rw [show r * w * (r * w) = (r * r) * (w * w) by ring, ← hr, ← hw]; field_simp; rfl⟩

theorem unit_sqClass (hp2 : (2 : 𝓞 K) ∉ p.asIdeal) {u : 𝓞 K} (hu : u ∉ p.asIdeal)
    (hnsq : ¬ IsSquare (Ideal.Quotient.mk p.asIdeal u)) {w : p.adicCompletion K}
    (hw : Valued.v w = 1) :
    sqClass w = 1 ∨ sqClass w = sqClass (algebraMap (𝓞 K) (p.adicCompletion K) u) := by
  set ι := algebraMap (𝓞 K) (p.adicCompletion K)
  have hvu : Valued.v (ι u) = 1 := (val_eq_one_iff_not_mem p u).2 hu
  have hu0 : ι u ≠ 0 := fun h => by rw [h, map_zero] at hvu; exact zero_ne_one hvu
  have hw0 : w ≠ 0 := fun h => by rw [h, map_zero] at hw; exact zero_ne_one hw
  rcases unit_isSquare_or p hp2 hu hnsq hw with h | h
  · exact Or.inl ((sqClass_eq_one_iff hw0).2 h)
  · right
    rw [sqClass_eq_iff hw0 hu0, mul_comm]; exact h

theorem finCard_eq_two_of_good (hp2 : (2 : 𝓞 K) ∉ p.asIdeal) {a b d : K}
    (ha : p.valuation K a = 1) (hab : p.valuation K (a + b) = 1)
    (hamb : p.valuation K (a - b) = 1) (hd : p.valuation K d = 1) :
    finCard (-2 * zA a b d) (zA a b d ^ 2 - 4 * zB a b d) p = 2 := by
  classical
  set ι := algebraMap K (p.adicCompletion K)
  set ιO := algebraMap (𝓞 K) (p.adicCompletion K)
  have h2 : Valued.v (2 : p.adicCompletion K) = 1 := ManinKP.TauHilbert.adicCompletion_val_two p hp2
  set A := ι (-2 * zA a b d)
  set B := ι (zA a b d ^ 2 - 4 * zB a b d)
  have va : Valued.v (ι a) = 1 := by rw [val_algebraMap, ha]
  have vab : Valued.v (ι (a + b)) = 1 := by rw [val_algebraMap, hab]
  have vamb : Valued.v (ι (a - b)) = 1 := by rw [val_algebraMap, hamb]
  have vd : Valued.v (ι d) = 1 := by rw [val_algebraMap, hd]
  have vpow2 : ∀ n : ℕ, Valued.v ((2 : p.adicCompletion K) ^ n) = 1 := fun n => by
    rw [map_pow, h2, one_pow]
  have vA : Valued.v A = 1 := by
    have : A = -(2 ^ 3 * ι a * ι (a + b) * ι d) := by
      simp only [A, zA, map_mul, map_neg, map_ofNat, map_add]; ring
    rw [this, Valuation.map_neg]; simp only [map_mul, vpow2, va, vab, vd, mul_one]
  have vB : Valued.v B = 1 := by
    have : B = 2 ^ 3 * ι a * ι (a + b) ^ 3 * ι d ^ 2 := by
      simp only [B, zA, zB, map_mul, map_sub, map_pow, map_ofNat, map_add]; ring
    rw [this]; simp only [map_mul, map_pow, vpow2, va, vab, vd, one_pow, mul_one]
  have vΔ : Valued.v (A ^ 2 - 4 * B) = 1 := by
    have : A ^ 2 - 4 * B = 2 ^ 5 * ι a * ι (a + b) ^ 2 * ι (a - b) * ι d ^ 2 := by
      simp only [A, B, zA, zB, map_mul, map_sub, map_pow, map_ofNat, map_add, map_neg]; ring
    rw [this]; simp only [map_mul, map_pow, vpow2, va, vab, vamb, vd, one_pow, mul_one]
  have hB0 : B ≠ 0 := fun h => by rw [h, map_zero] at vB; exact zero_ne_one vB
  obtain ⟨u, hu, hnsq⟩ := exists_nonsquare_unit p hp2
  set e2 := sqClass (ιO u)
  have hvu : Valued.v (ιO u) = 1 := (val_eq_one_iff_not_mem p u).2 hu
  have hu0 : ιO u ≠ 0 := fun h => by rw [h, map_zero] at hvu; exact zero_ne_one hvu
  have he2 : e2 ≠ 1 := by
    rw [Ne, sqClass_eq_one_iff hu0]; exact not_isSquare_of_nonsquare p u hu hnsq

  have hgen : ∀ c ∈ kummerSet A B, c = 1 ∨ c = e2 := by
    rintro c (rfl | ⟨x, y, hx0, hxy, rfl⟩)
    · exact unit_sqClass p hp2 hu hnsq vB
    · obtain ⟨s, hs⟩ := ManinKP.ZywinaLocal.evenVal_x_of_good Valued.v vA.le vB
        (x := x) (y := y) (by rw [hxy]; ring) hx0
      have hs0 : s ≠ 0 := by
        rintro rfl; rw [map_zero, zero_pow two_ne_zero] at hs
        exact hx0 ((Valuation.zero_iff _).1 hs)
      have hw : Valued.v (x / s ^ 2) = 1 := by
        rw [map_div₀, map_pow, hs, div_self (pow_ne_zero 2 ((Valuation.ne_zero_iff _).2 hs0))]
      have e : sqClass x = sqClass (x / s ^ 2) := by
        rw [← sqClass_mul_sq (div_ne_zero hx0 (pow_ne_zero 2 hs0)) hs0]
        congr 1; field_simp
      rw [e]; exact unit_sqClass p hp2 hu hnsq hw

  have hnontriv : ∃ c ∈ kummerImage A B, c ≠ 1 := by
    obtain ⟨A₀, hA₀⟩ := exists_int_close p A vA.le
    obtain ⟨B₀, hB₀⟩ := exists_int_close p B vB.le
    set mk := Ideal.Quotient.mk p.asIdeal
    have hF := ringChar_res_ne_two p hp2
    have hclose_v : ∀ (z : p.adicCompletion K) (c : 𝓞 K), Valued.v (z - ιO c) < 1 →
        Valued.v z = 1 → mk c ≠ 0 := by
      intro z c hzc hz hc
      have hcP := Ideal.Quotient.eq_zero_iff_mem.1 hc
      have := (val_lt_one_iff_mem p c).2 hcP
      have e : z = (z - ιO c) + ιO c := by ring
      rw [e] at hz
      exact absurd hz (ne_of_lt (lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt hzc this)))
    have hB0' : mk B₀ ≠ 0 := hclose_v B B₀ hB₀ vB
    have hD0' : mk A₀ ^ 2 - 4 * mk B₀ ≠ 0 := by
      have := hclose_v (A ^ 2 - 4 * B) (A₀ ^ 2 - 4 * B₀) ?_ vΔ
      · simpa [map_sub, map_pow, map_mul, map_ofNat] using this
      have e : A ^ 2 - 4 * B - ιO (A₀ ^ 2 - 4 * B₀) =
          (A - ιO A₀) * (A + ιO A₀) - 4 * (B - ιO B₀) := by
        simp only [map_sub, map_pow, map_mul, map_ofNat]; ring
      rw [e]
      have hA1 : Valued.v (A + ιO A₀) ≤ 1 :=
        (Valuation.map_add _ _ _).trans (max_le vA.le (by
          rw [val_algebraMap_int]; exact intValuation_le_one p A₀))
      refine lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt ?_ ?_)
      · rw [map_mul]; exact lt_of_le_of_lt (mul_le_of_le_one_right' hA1) hA₀
      · rw [map_mul, show (4 : p.adicCompletion K) = 2 ^ 2 by norm_num, vpow2, one_mul]; exact hB₀

    have hQclose : ∀ x₀ : 𝓞 K, Valued.v ((ιO x₀) ^ 2 + A * ιO x₀ + B -
        ιO (x₀ ^ 2 + A₀ * x₀ + B₀)) < 1 := by
      intro x₀
      have e : (ιO x₀) ^ 2 + A * ιO x₀ + B - ιO (x₀ ^ 2 + A₀ * x₀ + B₀) =
          (A - ιO A₀) * ιO x₀ + (B - ιO B₀) := by
        simp only [map_add, map_pow, map_mul]; ring
      rw [e]
      have hx1 : Valued.v (ιO x₀) ≤ 1 := by rw [val_algebraMap_int]; exact intValuation_le_one p x₀
      refine lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt ?_ hB₀)
      rw [map_mul]; exact lt_of_le_of_lt (mul_le_of_le_one_right' hx1) hA₀
    rcases exists_nonsquare_kummer hF hB0' hD0' with h1 | ⟨xb, hxb, hQb⟩ | ⟨xb, hxb, hroot⟩
    ·
      refine ⟨sqClass B, Subgroup.subset_closure (Or.inl rfl), ?_⟩
      rw [Ne, sqClass_eq_one_iff hB0]
      exact not_isSquare_of_close_nonsquare p hp2
        (fun h => hB0' (Ideal.Quotient.eq_zero_iff_mem.2 h)) h1 hB₀
    ·
      obtain ⟨x₀, rfl⟩ := Ideal.Quotient.mk_surjective xb
      have hx0P : x₀ ∉ p.asIdeal := fun h => hxb (by
        rw [Ideal.Quotient.eq_zero_iff_mem.2 h]; exact ⟨0, by ring⟩)
      have hvx : Valued.v (ιO x₀) = 1 := (val_eq_one_iff_not_mem p x₀).2 hx0P
      have hx00 : ιO x₀ ≠ 0 := fun h => by rw [h, map_zero] at hvx; exact zero_ne_one hvx
      have hmkx : mk x₀ ≠ 0 := fun h => hx0P (Ideal.Quotient.eq_zero_iff_mem.1 h)
      have hQ0 : mk (x₀ ^ 2 + A₀ * x₀ + B₀) ≠ 0 := by
        intro h; apply hQb; simp only [map_add, map_pow, map_mul] at h; rw [h]; exact ⟨0, by ring⟩
      have hprod : IsSquare (mk (x₀ * (x₀ ^ 2 + A₀ * x₀ + B₀))) := by
        rw [map_mul, ← quadraticChar_one_iff_isSquare (mul_ne_zero hmkx hQ0), map_mul,
          quadraticChar_neg_one_iff_not_isSquare.2 hxb]
        rw [quadraticChar_neg_one_iff_not_isSquare.2 (by
          simpa only [map_add, map_pow, map_mul] using hQb)]
        norm_num
      have hcub : IsSquare (ιO x₀ ^ 3 + A * ιO x₀ ^ 2 + B * ιO x₀) := by
        refine isSquare_of_close_int p hp2 (c := x₀ * (x₀ ^ 2 + A₀ * x₀ + B₀)) ?_ hprod
          (by rw [map_mul]; exact mul_ne_zero hmkx hQ0)
        have e : ιO x₀ ^ 3 + A * ιO x₀ ^ 2 + B * ιO x₀ - ιO (x₀ * (x₀ ^ 2 + A₀ * x₀ + B₀)) =
            ιO x₀ * ((ιO x₀) ^ 2 + A * ιO x₀ + B - ιO (x₀ ^ 2 + A₀ * x₀ + B₀)) := by
          rw [map_mul]; ring
        rw [e, map_mul, hvx, one_mul]; exact hQclose x₀
      obtain ⟨y, hy⟩ := hcub
      refine ⟨sqClass (ιO x₀), Subgroup.subset_closure (Or.inr ⟨ιO x₀, y, hx00, by rw [hy]; ring,
        rfl⟩), ?_⟩
      rw [Ne, sqClass_eq_one_iff hx00]; exact not_isSquare_of_nonsquare p x₀ hx0P hxb
    ·
      obtain ⟨x₀, rfl⟩ := Ideal.Quotient.mk_surjective xb
      have hx0P : x₀ ∉ p.asIdeal := fun h => hxb (by
        rw [Ideal.Quotient.eq_zero_iff_mem.2 h]; exact ⟨0, by ring⟩)
      set x := ιO x₀
      have hvx : Valued.v x = 1 := (val_eq_one_iff_not_mem p x₀).2 hx0P
      have hQx : Valued.v (x ^ 2 + A * x + B) < 1 := by
        have h0 : Valued.v (ιO (x₀ ^ 2 + A₀ * x₀ + B₀)) < 1 := by
          rw [val_lt_one_iff_mem, ← Ideal.Quotient.eq_zero_iff_mem]
          simpa only [map_add, map_pow, map_mul] using hroot
        have e : x ^ 2 + A * x + B = (x ^ 2 + A * x + B - ιO (x₀ ^ 2 + A₀ * x₀ + B₀)) +
            ιO (x₀ ^ 2 + A₀ * x₀ + B₀) := by ring
        rw [e]; exact lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt (hQclose x₀) h0)
      set g := 2 * x + A
      have hΔg : A ^ 2 - 4 * B - g ^ 2 = -(4 * (x ^ 2 + A * x + B)) := by simp only [g]; ring
      have vΔg : Valued.v (A ^ 2 - 4 * B - g ^ 2) < 1 := by
        rw [hΔg, Valuation.map_neg, map_mul, show (4 : p.adicCompletion K) = 2 ^ 2 by norm_num,
          vpow2, one_mul]; exact hQx
      have vg2 : Valued.v (g ^ 2) = 1 := by
        have e : g ^ 2 = (A ^ 2 - 4 * B) - (A ^ 2 - 4 * B - g ^ 2) := by ring
        rw [e, Valuation.map_sub_eq_of_lt_left _ (by rw [vΔ]; exact vΔg), vΔ]
      have hg0 : g ≠ 0 := by rintro h; rw [h] at vg2; simp at vg2
      obtain ⟨r, hr⟩ := isSquare_of_close p hp2 hg0 (by rw [vg2]; exact vΔg)
      have vg : Valued.v g = 1 := by
        rcases lt_trichotomy (Valued.v g) 1 with h | h | h
        · exfalso; rw [map_pow] at vg2
          have : Valued.v g ^ 2 < 1 := pow_lt_one₀ zero_le' h two_ne_zero
          rw [vg2] at this; exact lt_irrefl _ this
        · exact h
        · exfalso; rw [map_pow] at vg2
          have : 1 < Valued.v g ^ 2 := one_lt_pow₀ h two_ne_zero
          rw [vg2] at this; exact lt_irrefl _ this
      have vr : Valued.v r = 1 := by
        rcases lt_trichotomy (Valued.v r) 1 with h | h | h
        · exfalso
          have : Valued.v (r * r) < 1 := by
            rw [map_mul]; exact lt_of_le_of_lt (mul_le_of_le_one_right' h.le) h
          rw [← hr, vΔ] at this; exact lt_irrefl _ this
        · exact h
        · exfalso
          have : 1 < Valued.v (r * r) := by
            rw [map_mul]; exact lt_of_lt_of_le h (le_mul_of_one_le_right' h.le)
          rw [← hr, vΔ] at this; exact lt_irrefl _ this
      obtain ⟨r', hr', hr'g⟩ : ∃ r' : p.adicCompletion K, r' * r' = A ^ 2 - 4 * B ∧
          Valued.v (r' - g) < 1 := by
        have hprod : Valued.v ((r - g) * (r + g)) < 1 := by
          rw [show (r - g) * (r + g) = A ^ 2 - 4 * B - g ^ 2 by rw [hr]; ring]; exact vΔg
        by_cases h1 : Valued.v (r - g) < 1
        · exact ⟨r, hr.symm, h1⟩
        · refine ⟨-r, by rw [hr]; ring, ?_⟩
          rw [show -r - g = -(r + g) by ring, Valuation.map_neg]
          by_contra h2
          have hle1 : Valued.v (r - g) ≤ 1 :=
            (Valuation.map_sub _ _ _).trans (max_le vr.le vg.le)
          have hle2 : Valued.v (r + g) ≤ 1 :=
            (Valuation.map_add _ _ _).trans (max_le vr.le vg.le)
          have e1 : Valued.v (r - g) = 1 := le_antisymm hle1 (not_lt.1 h1)
          have e2' : Valued.v (r + g) = 1 := le_antisymm hle2 (not_lt.1 h2)
          rw [map_mul, e1, e2', one_mul] at hprod; exact lt_irrefl _ hprod
      have h20 : (2 : p.adicCompletion K) ≠ 0 := fun h => by rw [h, map_zero] at h2; exact zero_ne_one h2
      set e := (r' - A) / 2
      have hex : Valued.v (e - x) < 1 := by
        rw [show e - x = (r' - g) / 2 by simp only [e, g]; field_simp; ring, map_div₀, h2, div_one]
        exact hr'g
      have h40 : (4 : p.adicCompletion K) ≠ 0 := by
        rw [show (4 : p.adicCompletion K) = 2 * 2 by norm_num]; exact mul_ne_zero h20 h20
      have hQe : e ^ 3 + A * e ^ 2 + B * e = 0 := by
        have : e ^ 2 + A * e + B = 0 := by
          have : e ^ 2 + A * e + B = (r' * r' - (A ^ 2 - 4 * B)) / 4 := by
            simp only [e]; field_simp; ring
          rw [this, hr', sub_self, zero_div]
        linear_combination e * this
      have hvx' : Valued.v (e - ιO x₀) < 1 := hex
      have he0 : e ≠ 0 := by
        rintro h; rw [h, zero_sub, Valuation.map_neg, hvx] at hvx'; exact lt_irrefl _ hvx'
      refine ⟨sqClass e, Subgroup.subset_closure (Or.inr ⟨e, 0, he0, by rw [hQe]; ring, rfl⟩), ?_⟩
      rw [Ne, sqClass_eq_one_iff he0]
      exact not_isSquare_of_close_nonsquare p hp2 hx0P hxb hvx'

  have hle : kummerImage A B ≤ Subgroup.zpowers e2 := by
    refine (Subgroup.closure_le _).2 fun c hc => ?_
    rcases hgen c hc with rfl | rfl
    · exact (Subgroup.zpowers e2).one_mem
    · exact Subgroup.mem_zpowers e2
  have heq : kummerImage A B = Subgroup.zpowers e2 := by
    refine le_antisymm hle ?_
    obtain ⟨c, hc, hc1⟩ := hnontriv
    obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.1 (hle hc)
    have hce : c = e2 := by
      rw [← hk]
      obtain ⟨j, hj | hj⟩ := Int.even_or_odd' k
      · exfalso; apply hc1
        rw [← hk, hj, zpow_mul, show e2 ^ (2 : ℤ) = 1 by
          rw [zpow_two, sqClass_mul_self], one_zpow]
      · rw [hj, zpow_add, zpow_mul, show e2 ^ (2 : ℤ) = 1 by
          rw [zpow_two, sqClass_mul_self], one_zpow, one_mul, zpow_one]
    rw [Subgroup.zpowers_le, ← hce]; exact hc
  unfold finCard
  change Nat.card (kummerImage A B) = 2
  rw [heq, Nat.card_zpowers]
  exact orderOf_eq_prime (by rw [sq, sqClass_mul_self]) he2

end Good

end ManinKP.ZywinaRegions

namespace ManinKP.ZywinaRegions

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField ManinKP.ZywinaPhiHat

section Vd

variable {K : Type} [Field K] [NumberField K]

noncomputable def Vd (T A : Finset (HeightOneSpectrum (𝓞 K)))
    (Φ : ∀ v : HeightOneSpectrum (𝓞 K), Subgroup (SqCl (v.adicCompletion K))) :
    Subgroup (SqCl K) :=
  selmerGroup (R := 𝓞 K) (K := K) (S := (T : Set _)) (n := 2) ⊓
    ((⨅ v ∈ A, (Φ v).comap (resSq (v.adicCompletion K))) ⊓
      ⨅ w : InfinitePlace K, (⊥ : Subgroup (SqCl w.Completion)).comap (resSq w.Completion))

theorem hSelV_of_regions (a b d : K) (T A : Finset (HeightOneSpectrum (𝓞 K)))
    (Φ : ∀ v : HeightOneSpectrum (𝓞 K), Subgroup (SqCl (v.adicCompletion K)))
    (hΦ : ∀ v ∈ A, kummerImage (algebraMap K (v.adicCompletion K) (-2 * zA a b d))
      (algebraMap K (v.adicCompletion K) (zA a b d ^ 2 - 4 * zB a b d)) ≤ Φ v)
    (hneg : ∀ (w : InfinitePlace K) (hw : w.IsReal),
      InfinitePlace.embedding_of_isReal hw (zB a b d) < 0) :
    ∀ τ ∈ selmerGroup (R := 𝓞 K) (K := K) (S := (T : Set _)) (n := 2),
      τ ∈ selPhi (zA a b d) (zB a b d) → τ ∈ Vd T A Φ := by
  intro τ hτT hτ
  have hτ' := Subgroup.mem_inf.1 hτ
  refine Subgroup.mem_inf.2 ⟨hτT, Subgroup.mem_inf.2 ⟨?_, ?_⟩⟩
  · refine Subgroup.mem_iInf.2 fun v => Subgroup.mem_iInf.2 fun hv => ?_
    exact hΦ v hv (Subgroup.mem_iInf.1 hτ'.1 v)
  · refine Subgroup.mem_iInf.2 fun w => ?_
    have h := Subgroup.mem_iInf.1 hτ'.2 w
    rw [Subgroup.mem_comap] at h ⊢
    rcases w.isReal_or_isComplex with hw | hw
    · rwa [kummerImage_eq_bot_of_isReal w hw (hneg w hw)] at h
    · rwa [kummerImage_eq_bot_of_isComplex w hw] at h

def Lemma33Count (A S2 : Finset (HeightOneSpectrum (𝓞 K))) (V : Subgroup (SqCl K))
    (Φ : ∀ v : HeightOneSpectrum (𝓞 K), Subgroup (SqCl (v.adicCompletion K))) : Prop :=
  Nat.card V * 2 ^ (A.card + Fintype.card (InfinitePlace K)) =
    2 ^ S2.card * ∏ v ∈ A, Nat.card (Φ v)

theorem h33_of_lemma33 (a b d : K) (A S2 : Finset (HeightOneSpectrum (𝓞 K)))
    (V : Subgroup (SqCl K)) (Φ : ∀ v : HeightOneSpectrum (𝓞 K), Subgroup (SqCl (v.adicCompletion K)))
    (n : ℕ) (h33 : Lemma33Count A S2 V Φ) (hV : Nat.card V = 2 ^ (n + 1))
    (hΦ : ∀ v ∈ A, kummerImage (algebraMap K (v.adicCompletion K) (-2 * zA a b d))
      (algebraMap K (v.adicCompletion K) (zA a b d ^ 2 - 4 * zB a b d)) = Φ v)
    (hneg : ∀ (w : InfinitePlace K) (hw : w.IsReal),
      InfinitePlace.embedding_of_isReal hw (zB a b d) < 0) :
    (∏ v ∈ A, finCard (-2 * zA a b d) (zA a b d ^ 2 - 4 * zB a b d) v) *
        (∏ w, infCard (-2 * zA a b d) (zA a b d ^ 2 - 4 * zB a b d) w) * 2 ^ S2.card =
      2 ^ (A.card + Fintype.card (InfinitePlace K)) * 2 ^ (n + 1) := by
  rw [prod_infCard_eq_one hneg, mul_one]
  have hp : ∏ v ∈ A, finCard (-2 * zA a b d) (zA a b d ^ 2 - 4 * zB a b d) v =
      ∏ v ∈ A, Nat.card (Φ v) :=
    Finset.prod_congr rfl fun v hv => by unfold finCard; rw [hΦ v hv]
  unfold Lemma33Count at h33
  rw [hp, ← hV, mul_comm _ (2 ^ S2.card), ← h33, mul_comm]

open Classical in

def DyadicSquareClassCount : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (A : Finset (HeightOneSpectrum (𝓞 K))),
    (∀ v : HeightOneSpectrum (𝓞 K), (2 : 𝓞 K) ∈ v.asIdeal → v ∈ A) →
    ∏ v ∈ A.filter (fun v => (2 : 𝓞 K) ∈ v.asIdeal), Nat.card (SqCl (v.adicCompletion K)) =
      4 ^ (A.filter (fun v => (2 : 𝓞 K) ∈ v.asIdeal)).card * 2 ^ Module.finrank ℚ K

end Vd

end ManinKP.ZywinaRegions

end

-- ZywinaCountCard
section
namespace ManinKP.ZywinaCount

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField ManinKP.ZywinaPhiHat

theorem card_sqCl_congr {F E : Type*} [Field F] [Field E] (e : F ≃+* E) :
    Nat.card (SqCl F) = Nat.card (SqCl E) :=
  Nat.card_congr (QuotientGroup.congrRangePowMonoidHom (Units.mapEquiv e.toMulEquiv) 2).toEquiv

theorem card_sqCl_real : Nat.card (SqCl ℝ) = 2 := by
  rw [Nat.card_eq_two_iff]
  refine ⟨1, QuotientGroup.mk (-1 : ℝˣ), ?_, ?_⟩
  · intro h
    have h' := (Units.modPow.mk_eq_one_iff_isSquare (u := (-1 : ℝˣ))).1 h.symm
    obtain ⟨r, hr⟩ := h'
    have : (0 : ℝ) ≤ r * r := mul_self_nonneg r
    simp at hr
    linarith
  · ext c
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_univ, iff_true]
    induction c using QuotientGroup.induction_on with
    | H u =>
      rcases lt_or_gt_of_ne u.ne_zero with h | h
      · right
        symm
        rw [Units.modPow.mk_eq_mk_iff]
        refine ⟨Units.mk0 (Real.sqrt (-(u : ℝ))) (by
          rw [Ne, Real.sqrt_eq_zero']; push_neg; linarith), ?_⟩
        ext
        simp only [Units.val_neg, Units.val_one, Units.val_mul, Units.val_pow_eq_pow_val,
          Units.val_mk0]
        rw [Real.sq_sqrt (by linarith)]
        ring
      · left
        refine ((Units.modPow.mk_eq_one_iff_isSquare (u := u)).2 ?_)
        exact ⟨Real.sqrt u, (Real.mul_self_sqrt h.le).symm⟩

theorem card_sqCl_complex : Nat.card (SqCl ℂ) = 1 := by
  have := Units.modPow.subsingleton_of_isAlgClosed ℂ (n := 2) two_ne_zero
  exact Nat.card_unique

variable {K : Type} [Field K] [NumberField K]

open Classical in
theorem card_sqCl_infinitePlace (w : InfinitePlace K) :
    Nat.card (SqCl w.Completion) = if w.IsReal then 2 else 1 := by
  split_ifs with h
  · rw [card_sqCl_congr (InfinitePlace.Completion.ringEquivRealOfIsReal h), card_sqCl_real]
  · rw [card_sqCl_congr (InfinitePlace.Completion.ringEquivComplexOfIsComplex
      (InfinitePlace.not_isReal_iff_isComplex.1 h)), card_sqCl_complex]

end ManinKP.ZywinaCount

namespace ManinKP.ZywinaCount

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField ManinKP.ZywinaPhiHat
open scoped nonZeroDivisors

variable {K : Type} [Field K] [NumberField K]

theorem exists_classGroup_trivial :
    ∃ S : Finset (HeightOneSpectrum (𝓞 K)), ∀ T : Finset (HeightOneSpectrum (𝓞 K)), S ⊆ T →
      Subsingleton (ClassGroup ((T : Set (HeightOneSpectrum (𝓞 K))).integer K)) := by
  classical
  have hI : ∀ c : ClassGroup (𝓞 K), ∃ I : (FractionalIdeal (𝓞 K)⁰ K)ˣ, ClassGroup.mk K I = c :=
    fun c => ClassGroup.induction (K := K) (fun I => ⟨I, rfl⟩) c
  choose I hIc using hI
  refine ⟨Finset.univ.biUnion fun c => (FractionalIdeal.toFinsupp (I c)).support, fun T hT => ?_⟩
  have htop : Subgroup.closure (HeightOneSpectrum.classGroupMk ''
      (T : Set (HeightOneSpectrum (𝓞 K)))) = ⊤ := by
    refine eq_top_iff.2 fun c _ => ?_
    rw [← hIc c]
    refine FractionalIdeal.mk_mem_closure_of_count_eq_zero fun v hv => ?_
    by_contra h
    apply hv
    apply hT
    rw [Finset.mem_biUnion]
    exact ⟨c, Finset.mem_univ _, Finsupp.mem_support_iff.2 (by
      rw [FractionalIdeal.toFinsupp_apply]; exact h)⟩
  have e := SInteger.classGroupEquiv K (T : Set (HeightOneSpectrum (𝓞 K)))
  rw [htop] at e
  have : Subsingleton (ClassGroup (𝓞 K) ⧸ (⊤ : Subgroup (ClassGroup (𝓞 K)))) :=
    QuotientGroup.subsingleton_quotient_top
  exact e.toEquiv.subsingleton

end ManinKP.ZywinaCount

namespace ManinKP.ZywinaCount

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField ManinKP.ZywinaPhiHat

variable {K : Type} [Field K] [NumberField K]

theorem val_eq_one_of_sq {v : HeightOneSpectrum (𝓞 K)} {w : K} (h : v.valuation K (w ^ 2) = 1) :
    v.valuation K w = 1 := by
  rw [map_pow] at h
  rcases pow_eq_one_iff.1 h with h | h
  · exact h
  · exact absurd h two_ne_zero

theorem sUnitModPowToSelmer_injective (S : Set (HeightOneSpectrum (𝓞 K))) :
    Function.Injective (sUnitModPowToSelmer K S 2) := by
  rw [injective_iff_map_eq_one]
  intro x hx
  induction x using QuotientGroup.induction_on with
  | H x =>
    have h1 : (QuotientGroup.mk (x : Kˣ) : Units.modPow K 2) = 1 := congrArg Subtype.val hx
    obtain ⟨w, hw⟩ := (Units.modPow.mk_eq_one_iff 2).1 h1
    have hwS : w ∈ S.unit K := fun v hv => by
      apply val_eq_one_of_sq
      have := x.property v hv
      rw [← hw] at this
      simpa using this
    exact (QuotientGroup.eq_one_iff _).2 ⟨⟨w, hwS⟩, Subtype.ext (by simpa using hw)⟩

theorem card_sUnit_modPow_two (S : Set (HeightOneSpectrum (𝓞 K))) (hS : S.Finite) :
    Nat.card (S.unit K ⧸ (powMonoidHom 2 : S.unit K →* S.unit K).range) =
      2 ^ (Fintype.card (InfinitePlace K) + S.ncard) := by
  have hfg := fg_sUnit K S hS
  have e := S.unitEquivUnitsInteger K
  have : Group.FG (S.integer K)ˣ := Group.fg_of_surjective (f := e.toMonoidHom) e.surjective
  have h2 : ringChar (S.integer K) ≠ 2 := by
    rw [ringChar.eq_zero]; norm_num
  rw [Nat.card_congr (QuotientGroup.congrRangePowMonoidHom e 2).toEquiv]
  rw [show ((S.integer K)ˣ ⧸ (powMonoidHom 2 : (S.integer K)ˣ →* (S.integer K)ˣ).range) =
    Units.modPow (S.integer K) 2 from rfl, Units.card_modPow_two _ h2]
  have hr : Module.finrank ℤ (Additive (S.integer K)ˣ) = Module.finrank ℤ (Additive (S.unit K)) :=
    (MulEquiv.toAdditive e.symm).toIntLinearEquiv.finrank_eq
  rw [hr, finrank_sUnit_of_numberField K S hS, NumberField.Units.rank]
  have : 0 < Fintype.card (InfinitePlace K) := Fintype.card_pos
  congr 1
  omega

theorem card_selmerGroup_two (S : Set (HeightOneSpectrum (𝓞 K))) (hS : S.Finite)
    [Subsingleton (ClassGroup (S.integer K))] :
    Nat.card (selmerGroup (R := 𝓞 K) (K := K) (S := S) (n := 2)) =
      2 ^ (Fintype.card (InfinitePlace K) + S.ncard) := by
  rw [← card_sUnit_modPow_two S hS]
  refine (Nat.card_congr (Equiv.ofBijective _ ⟨sUnitModPowToSelmer_injective S, ?_⟩)).symm
  intro x
  obtain ⟨u, hu⟩ := sUnitToSelmer_surjective K S 2 x
  exact ⟨QuotientGroup.mk u, hu⟩

end ManinKP.ZywinaCount

namespace ManinKP.ZywinaCount

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField ManinKP.ZywinaPhiHat
  ManinKP.ZywinaRegions

variable {K : Type} [Field K] [NumberField K]

def GammaSurj (T A : Finset (HeightOneSpectrum (𝓞 K)))
    (Φ : ∀ v : HeightOneSpectrum (𝓞 K), Subgroup (SqCl (v.adicCompletion K))) : Prop :=
  ∀ (x : ∀ v : HeightOneSpectrum (𝓞 K), SqCl (v.adicCompletion K))
    (y : ∀ w : InfinitePlace K, SqCl w.Completion),
    ∃ τ ∈ selmerGroup (R := 𝓞 K) (K := K) (S := (T : Set (HeightOneSpectrum (𝓞 K)))) (n := 2),
      (∀ v ∈ A, resSq (v.adicCompletion K) τ * (x v)⁻¹ ∈ Φ v) ∧
        ∀ w : InfinitePlace K, resSq w.Completion τ = y w

noncomputable def gammaHom (T A : Finset (HeightOneSpectrum (𝓞 K)))
    (Φ : ∀ v : HeightOneSpectrum (𝓞 K), Subgroup (SqCl (v.adicCompletion K))) :
    (selmerGroup (R := 𝓞 K) (K := K) (S := (T : Set (HeightOneSpectrum (𝓞 K)))) (n := 2) ×
      ((v : A) → Φ v)) →*
      ((v : A) → SqCl ((v : HeightOneSpectrum (𝓞 K)).adicCompletion K)) ×
        ((w : InfinitePlace K) → SqCl w.Completion) where
  toFun z := (fun v => resSq _ (z.1 : SqCl K) * (z.2 v).1⁻¹,
    fun w => resSq _ (z.1 : SqCl K))
  map_one' := by
    refine Prod.ext (funext fun v => ?_) (funext fun w => ?_) <;> simp
  map_mul' a b := by
    refine Prod.ext (funext fun v => ?_) (funext fun w => ?_)
    · show resSq _ ((a.1 * b.1 : _) : SqCl K) * ((a.2 * b.2) v).1⁻¹ =
        (resSq _ (a.1 : SqCl K) * (a.2 v).1⁻¹) * (resSq _ (b.1 : SqCl K) * (b.2 v).1⁻¹)
      rw [Subgroup.coe_mul, map_mul, Pi.mul_apply, Subgroup.coe_mul, mul_inv]
      exact mul_mul_mul_comm _ _ _ _
    · simp

theorem gammaHom_surjective (T A : Finset (HeightOneSpectrum (𝓞 K)))
    (Φ : ∀ v : HeightOneSpectrum (𝓞 K), Subgroup (SqCl (v.adicCompletion K)))
    (h : GammaSurj T A Φ) : Function.Surjective (gammaHom T A Φ) := by
  classical
  rintro ⟨p, q⟩
  let x : ∀ v : HeightOneSpectrum (𝓞 K), SqCl (v.adicCompletion K) :=
    fun v => if hv : v ∈ A then p ⟨v, hv⟩ else 1
  obtain ⟨τ, hτ, hA, hw⟩ := h x q
  refine ⟨(⟨τ, hτ⟩, fun v => ⟨_, hA v v.2⟩), Prod.ext (funext fun v => ?_) (funext fun w => ?_)⟩
  · show resSq _ τ * (resSq _ τ * (x v)⁻¹)⁻¹ = p v
    rw [mul_inv, inv_inv, ← mul_assoc, mul_inv_cancel, one_mul]
    simp [x, v.2]
  · exact hw w

theorem card_ker_gammaHom (T A : Finset (HeightOneSpectrum (𝓞 K)))
    (Φ : ∀ v : HeightOneSpectrum (𝓞 K), Subgroup (SqCl (v.adicCompletion K))) :
    Nat.card (gammaHom T A Φ).ker = Nat.card (Vd T A Φ) := by
  refine Nat.card_congr
    { toFun := fun z => ⟨(z.1.1 : SqCl K), ?_⟩
      invFun := fun τ => ⟨(⟨τ.1, (Subgroup.mem_inf.1 τ.2).1⟩, fun v => ⟨resSq _ τ.1, ?_⟩), ?_⟩
      left_inv := ?_
      right_inv := fun τ => rfl }
  · obtain ⟨⟨τ, φ⟩, hz⟩ := z
    have hz' := (MonoidHom.mem_ker).1 hz
    have h1 := congrArg Prod.fst hz'
    have h2 := congrArg Prod.snd hz'
    refine Subgroup.mem_inf.2 ⟨τ.2, Subgroup.mem_inf.2 ⟨?_, ?_⟩⟩
    · refine Subgroup.mem_iInf.2 fun v => Subgroup.mem_iInf.2 fun hv => ?_
      have := congrFun h1 ⟨v, hv⟩
      change resSq _ (τ : SqCl K) * (φ ⟨v, hv⟩).1⁻¹ = 1 at this
      rw [mul_inv_eq_one] at this
      rw [Subgroup.mem_comap, this]
      exact (φ ⟨v, hv⟩).2
    · refine Subgroup.mem_iInf.2 fun w => ?_
      have := congrFun h2 w
      rw [Subgroup.mem_comap, Subgroup.mem_bot]
      exact this
  · have h := (Subgroup.mem_inf.1 (Subgroup.mem_inf.1 τ.2).2).1
    exact Subgroup.mem_comap.1 (Subgroup.mem_iInf.1 (Subgroup.mem_iInf.1 h v) v.2)
  · rw [MonoidHom.mem_ker]
    refine Prod.ext (funext fun v => ?_) (funext fun w => ?_)
    · exact mul_inv_cancel _
    · have h := (Subgroup.mem_inf.1 (Subgroup.mem_inf.1 τ.2).2).2
      exact Subgroup.mem_bot.1 (Subgroup.mem_comap.1 (Subgroup.mem_iInf.1 h w))
  · rintro ⟨⟨τ, φ⟩, hz⟩
    have hz' := (MonoidHom.mem_ker).1 hz
    have h1 := congrArg Prod.fst hz'
    refine Subtype.ext (Prod.ext rfl (funext fun v => Subtype.ext ?_))
    have := congrFun h1 v
    change resSq _ (τ : SqCl K) * (φ v).1⁻¹ = 1 at this
    exact (mul_inv_eq_one.1 this)

theorem card_selmer_mul_eq (T A : Finset (HeightOneSpectrum (𝓞 K)))
    (Φ : ∀ v : HeightOneSpectrum (𝓞 K), Subgroup (SqCl (v.adicCompletion K)))
    (h : GammaSurj T A Φ) :
    Nat.card (selmerGroup (R := 𝓞 K) (K := K) (S := (T : Set (HeightOneSpectrum (𝓞 K))))
        (n := 2)) * ∏ v ∈ A, Nat.card (Φ v) =
      Nat.card (Vd T A Φ) * ((∏ v ∈ A, Nat.card (SqCl (v.adicCompletion K))) *
        ∏ w : InfinitePlace K, Nat.card (SqCl w.Completion)) := by
  have key := MonoidHom.card_ker_mul_card_range (gammaHom T A Φ)
  rw [MonoidHom.range_eq_top.2 (gammaHom_surjective T A Φ h), card_ker_gammaHom,
    Subgroup.card_top, Nat.card_prod, Nat.card_prod, Nat.card_pi, Nat.card_pi, Nat.card_pi] at key
  rw [← Finset.prod_coe_sort A, ← Finset.prod_coe_sort A (fun v => Nat.card (SqCl _))]
  exact key.symm

end ManinKP.ZywinaCount

namespace ManinKP.ZywinaCount

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField ManinKP.ZywinaPhiHat
  ManinKP.ZywinaRegions

variable {K : Type} [Field K] [NumberField K]

theorem prod_card_sqCl_infinitePlace :
    ∏ w : InfinitePlace K, Nat.card (SqCl w.Completion) = 2 ^ InfinitePlace.nrRealPlaces K := by
  classical
  rw [Finset.prod_congr rfl fun w _ => card_sqCl_infinitePlace w, Finset.prod_ite,
    Finset.prod_const, Finset.prod_const_one, mul_one, InfinitePlace.nrRealPlaces,
    Fintype.card_subtype]

theorem prod_card_sqCl_finite (hDy : DyadicSquareClassCount) (A : Finset (HeightOneSpectrum (𝓞 K)))
    (hdy : ∀ v : HeightOneSpectrum (𝓞 K), (2 : 𝓞 K) ∈ v.asIdeal → v ∈ A) :
    ∏ v ∈ A, Nat.card (SqCl (v.adicCompletion K)) = 4 ^ A.card * 2 ^ Module.finrank ℚ K := by
  classical
  rw [← Finset.prod_filter_mul_prod_filter_not A (fun v => (2 : 𝓞 K) ∈ v.asIdeal)]
  have h1 := hDy K A hdy
  have h2 : ∏ v ∈ A.filter (fun v => ¬ (2 : 𝓞 K) ∈ v.asIdeal),
      Nat.card (SqCl (v.adicCompletion K)) = 4 ^ (A.filter (fun v => ¬ (2 : 𝓞 K) ∈ v.asIdeal)).card := by
    rw [Finset.prod_congr rfl fun v hv => card_sqCl_odd v (Finset.mem_filter.1 hv).2,
      Finset.prod_const]
  have h3 := Finset.card_filter_add_card_filter_not (s := A)
    (fun v : HeightOneSpectrum (𝓞 K) => (2 : 𝓞 K) ∈ v.asIdeal)
  convert congrArg₂ (· * ·) h1 h2 using 1
  rw [← h3, pow_add]
  ring

theorem lemma33Count_of_gammaSurj [DecidableEq (HeightOneSpectrum (𝓞 K))] (hDy : DyadicSquareClassCount)
    (A S2 : Finset (HeightOneSpectrum (𝓞 K))) (hdisj : Disjoint A S2)
    (hdy : ∀ v : HeightOneSpectrum (𝓞 K), (2 : 𝓞 K) ∈ v.asIdeal → v ∈ A)
    (Φ : ∀ v : HeightOneSpectrum (𝓞 K), Subgroup (SqCl (v.adicCompletion K)))
    [Subsingleton (ClassGroup (((A ∪ S2 : Finset _) : Set (HeightOneSpectrum (𝓞 K))).integer K))]
    (h : GammaSurj (A ∪ S2) A Φ) :
    Lemma33Count A S2 (Vd (A ∪ S2) A Φ) Φ := by
  have key := card_selmer_mul_eq (A ∪ S2) A Φ h
  rw [card_selmerGroup_two _ (Finset.finite_toSet _), Set.ncard_coe_finset,
    Finset.card_union_of_disjoint hdisj, prod_card_sqCl_finite hDy A hdy,
    prod_card_sqCl_infinitePlace, ← InfinitePlace.card_add_two_mul_card_eq_rank,
    InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces] at key
  unfold Lemma33Count
  rw [InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces]
  generalize InfinitePlace.nrRealPlaces K = r at key ⊢
  generalize InfinitePlace.nrComplexPlaces K = s at key ⊢
  generalize ∏ v ∈ A, Nat.card (Φ v) = P at key ⊢
  generalize Nat.card (Vd (A ∪ S2) A Φ) = V at key ⊢
  generalize A.card = a at key ⊢
  generalize S2.card = b at key ⊢
  have h4 : (4 : ℕ) ^ a = 2 ^ a * 2 ^ a := by
    rw [show (4 : ℕ) = 2 * 2 by norm_num, mul_pow]
  rw [h4] at key
  apply Nat.eq_of_mul_eq_mul_left (show 0 < 2 ^ (a + (r + s)) by positivity)
  calc 2 ^ (a + (r + s)) * (V * 2 ^ (a + (r + s)))
      = V * (2 ^ a * 2 ^ a * 2 ^ (r + 2 * s) * 2 ^ r) := by ring
    _ = 2 ^ (r + s + (a + b)) * P := key.symm
    _ = 2 ^ (a + (r + s)) * (2 ^ b * P) := by ring

end ManinKP.ZywinaCount

namespace ManinKP.ZywinaCount

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField ManinKP.ZywinaPhiHat
  ManinKP.ZywinaRegions

variable {K : Type} [Field K] [NumberField K]

theorem Vd_le_selmer (T A : Finset (HeightOneSpectrum (𝓞 K)))
    (Φ : ∀ v : HeightOneSpectrum (𝓞 K), Subgroup (SqCl (v.adicCompletion K))) :
    Vd T A Φ ≤ selmerGroup (R := 𝓞 K) (K := K) (S := (T : Set (HeightOneSpectrum (𝓞 K)))) (n := 2) :=
  inf_le_left

instance finite_Vd (T A : Finset (HeightOneSpectrum (𝓞 K)))
    (Φ : ∀ v : HeightOneSpectrum (𝓞 K), Subgroup (SqCl (v.adicCompletion K))) :
    Finite (Vd T A Φ) := by
  have := finite_selmerGroup_of_numberField K (T : Set (HeightOneSpectrum (𝓞 K))) 2
    (Finset.finite_toSet T)
  exact Finite.of_injective _ (Subgroup.inclusion_injective (Vd_le_selmer T A Φ))

theorem exists_card_eq_two_pow (V : Subgroup (SqCl K)) [Finite V] :
    ∃ k, Nat.card V = 2 ^ k := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hp : IsPGroup 2 V := fun g => ⟨1, by
    rw [pow_one]; exact Subtype.ext (Units.modPow.pow_eq_one (g : SqCl K))⟩
  exact hp.exists_card_eq

theorem exists_card_Vd (A S2 : Finset (HeightOneSpectrum (𝓞 K))) (V₁ V_D : Subgroup (SqCl K))
    [Finite V₁]
    (Φ₁ Φ_D : ∀ v : HeightOneSpectrum (𝓞 K), Subgroup (SqCl (v.adicCompletion K)))
    (h₁ : Lemma33Count A S2 V₁ Φ₁) (h_D : Lemma33Count A S2 V_D Φ_D)
    (hf : ∏ v ∈ A, Nat.card (Φ₁ v) = ∏ v ∈ A, Nat.card (Φ_D v))
    (P : SqCl K) (hP1 : P ≠ 1) (hP : P ∈ V₁) :
    ∃ n : ℕ, Nat.card V₁ = 2 ^ (n + 1) ∧ Nat.card V_D = 2 ^ (n + 1) := by
  unfold Lemma33Count at h₁ h_D
  have heq : Nat.card V₁ = Nat.card V_D := by
    apply Nat.eq_of_mul_eq_mul_right (show 0 < 2 ^ (A.card + Fintype.card (InfinitePlace K)) by
      positivity)
    rw [h₁, h_D, hf]
  obtain ⟨k, hk⟩ := exists_card_eq_two_pow V₁
  have hk0 : k ≠ 0 := by
    rintro rfl
    rw [pow_zero, Nat.card_eq_one_iff_unique] at hk
    have := hk.1.elim ⟨P, hP⟩ ⟨1, V₁.one_mem⟩
    exact hP1 (congrArg Subtype.val this)
  refine ⟨k - 1, ?_, ?_⟩
  · rw [hk, Nat.sub_add_cancel (Nat.pos_of_ne_zero hk0)]
  · rw [← heq, hk, Nat.sub_add_cancel (Nat.pos_of_ne_zero hk0)]

end ManinKP.ZywinaCount

end

-- ZywinaKill
section
open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField

namespace ManinKP.ZywinaKill

open ManinKP.ZywinaSelmer

section Abstract

variable {G : Type*} [Group G]

theorem two_mul_card_le_of_not_le {H L : Subgroup G} [Finite L] (hle : H ≤ L)
    (hne : ∃ x ∈ L, x ∉ H) : 2 * Nat.card H ≤ Nat.card L := by
  obtain ⟨k, hk⟩ := Subgroup.card_dvd_of_le hle
  have hpos : 0 < Nat.card L := Nat.card_pos
  rcases k with _ | _ | k
  · omega
  · exfalso
    obtain ⟨x, hxL, hxH⟩ := hne
    have : H = L := Subgroup.eq_of_le_of_card_ge hle (by rw [hk]; omega)
    exact hxH (this ▸ hxL)
  · rw [hk]; nlinarith

def PairGood (V : Subgroup G) (P : G) : Prop := ∀ τ ∈ V, τ = 1 ∨ τ = P

theorem pairGood_of_card_le_two {V : Subgroup G} [Finite V] {P : G} (hP : P ∈ V) (hP1 : P ≠ 1)
    (hc : Nat.card V ≤ 2) : PairGood V P := by
  intro τ hτ
  by_contra h
  push_neg at h
  have hs : ({1, P, τ} : Set G) ⊆ (V : Set G) := by
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl
    · exact V.one_mem
    · exact hP
    · exact hτ
  have h3 : ({1, P, τ} : Set G).ncard = 3 :=
    Set.ncard_eq_three.2 ⟨1, P, τ, Ne.symm hP1, Ne.symm h.1, Ne.symm h.2, rfl⟩
  have := Set.ncard_le_ncard hs (Set.toFinite _)
  rw [h3, ← Nat.card_coe_set_eq] at this
  change 3 ≤ Nat.card V at this
  omega

theorem card_le_two_of_pairGood {V : Subgroup G} {P : G} (h : PairGood V P) :
    Nat.card V ≤ 2 := by
  have hs : (V : Set G) ⊆ ({1, P} : Set G) := fun x hx => by
    rcases h x hx with rfl | rfl <;> simp
  have := Set.ncard_le_ncard hs (Set.toFinite _)
  rw [← Nat.card_coe_set_eq] at this
  exact this.trans ((Set.ncard_insert_le _ _).trans (by simp))

variable {ι : Type*} [DecidableEq ι]

theorem exists_kill_finset (N : ι → Subgroup G) (P : G) (hP1 : P ≠ 1)
    (hprime : ∀ (F : Finset ι) (u v : G), u ≠ 1 → u ≠ P → v ≠ 1 → v ≠ P →
      ∃ p, p ∉ F ∧ P ∈ N p ∧ u ∉ N p ∧ v ∉ N p)
    (hpad : ∀ F : Finset ι, ∃ p, p ∉ F ∧ P ∈ N p) (n : ℕ) :
    ∀ (V₁ V₂ : Subgroup G) [Finite V₁] [Finite V₂], P ∈ V₁ → P ∈ V₂ →
      Nat.card V₁ ≤ 2 ^ (n + 1) → Nat.card V₂ ≤ 2 ^ (n + 1) → ∀ F : Finset ι,
      ∃ S : Finset ι, S.card = n ∧ (∀ p ∈ S, p ∉ F) ∧ (∀ p ∈ S, P ∈ N p) ∧
        (∀ τ ∈ V₁, (∀ p ∈ S, τ ∈ N p) → τ = 1 ∨ τ = P) ∧
        (∀ τ ∈ V₂, (∀ p ∈ S, τ ∈ N p) → τ = 1 ∨ τ = P) := by
  induction n with
  | zero =>
    intro V₁ V₂ _ _ h1 h2 c1 c2 F
    refine ⟨∅, rfl, by simp, by simp, fun τ hτ _ => ?_, fun τ hτ _ => ?_⟩
    · exact pairGood_of_card_le_two h1 hP1 (by simpa using c1) τ hτ
    · exact pairGood_of_card_le_two h2 hP1 (by simpa using c2) τ hτ
  | succ n ih =>
    intro V₁ V₂ _ _ h1 h2 c1 c2 F

    have hbad : ∀ V : Subgroup G, ¬ PairGood V P → ∃ u ∈ V, u ≠ 1 ∧ u ≠ P := by
      intro V hV
      by_contra h
      push_neg at h
      exact hV fun τ hτ => by
        by_cases h1 : τ = 1
        · exact Or.inl h1
        · exact Or.inr (h τ hτ h1)
    obtain ⟨p, hpF, hPp, hcut1, hcut2⟩ : ∃ p, p ∉ F ∧ P ∈ N p ∧
        (¬ PairGood V₁ P → ∃ x ∈ V₁, x ∉ N p) ∧ (¬ PairGood V₂ P → ∃ x ∈ V₂, x ∉ N p) := by
      by_cases g1 : PairGood V₁ P <;> by_cases g2 : PairGood V₂ P
      · obtain ⟨p, hp, hP⟩ := hpad F
        exact ⟨p, hp, hP, fun h => absurd g1 h, fun h => absurd g2 h⟩
      · obtain ⟨v, hv, hv1, hvP⟩ := hbad V₂ g2
        obtain ⟨p, hp, hP, -, hv'⟩ := hprime F v v hv1 hvP hv1 hvP
        exact ⟨p, hp, hP, fun h => absurd g1 h, fun _ => ⟨v, hv, hv'⟩⟩
      · obtain ⟨u, hu, hu1, huP⟩ := hbad V₁ g1
        obtain ⟨p, hp, hP, hu', -⟩ := hprime F u u hu1 huP hu1 huP
        exact ⟨p, hp, hP, fun _ => ⟨u, hu, hu'⟩, fun h => absurd g2 h⟩
      · obtain ⟨u, hu, hu1, huP⟩ := hbad V₁ g1
        obtain ⟨v, hv, hv1, hvP⟩ := hbad V₂ g2
        obtain ⟨p, hp, hP, hu', hv'⟩ := hprime F u v hu1 huP hv1 hvP
        exact ⟨p, hp, hP, fun _ => ⟨u, hu, hu'⟩, fun _ => ⟨v, hv, hv'⟩⟩
    have hcard : ∀ V : Subgroup G, [Finite V] → Nat.card V ≤ 2 ^ (n + 1 + 1) →
        (¬ PairGood V P → ∃ x ∈ V, x ∉ N p) → Nat.card (V ⊓ N p : Subgroup G) ≤ 2 ^ (n + 1) := by
      intro V _ cV hcut
      by_cases g : PairGood V P
      · have h2 := card_le_two_of_pairGood g
        have : Nat.card (V ⊓ N p : Subgroup G) ≤ Nat.card V :=
          Subgroup.card_le_of_le inf_le_left
        have : 2 ≤ 2 ^ (n + 1) := by
          calc 2 = 2 ^ 1 := by norm_num
            _ ≤ 2 ^ (n + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
        omega
      · obtain ⟨x, hxV, hxN⟩ := hcut g
        have := two_mul_card_le_of_not_le (H := V ⊓ N p) (L := V) inf_le_left
          ⟨x, hxV, fun h => hxN h.2⟩
        rw [pow_succ] at cV
        omega
    haveI : Finite (V₁ ⊓ N p : Subgroup G) :=
      Finite.of_injective _ (Subgroup.inclusion_injective (inf_le_left : V₁ ⊓ N p ≤ V₁))
    haveI : Finite (V₂ ⊓ N p : Subgroup G) :=
      Finite.of_injective _ (Subgroup.inclusion_injective (inf_le_left : V₂ ⊓ N p ≤ V₂))
    obtain ⟨S, hSc, hSF, hSP, hS1, hS2⟩ := ih (V₁ ⊓ N p) (V₂ ⊓ N p) ⟨h1, hPp⟩ ⟨h2, hPp⟩
      (hcard V₁ c1 hcut1) (hcard V₂ c2 hcut2) (insert p F)
    have hpS : p ∉ S := fun h => hSF p h (Finset.mem_insert_self _ _)
    refine ⟨insert p S, by rw [Finset.card_insert_of_notMem hpS, hSc], ?_, ?_, ?_, ?_⟩
    · intro q hq
      rcases Finset.mem_insert.1 hq with rfl | hq
      · exact hpF
      · exact fun h => hSF q hq (Finset.mem_insert_of_mem h)
    · intro q hq
      rcases Finset.mem_insert.1 hq with rfl | hq
      · exact hPp
      · exact hSP q hq
    · intro τ hτ hloc
      exact hS1 τ ⟨hτ, hloc p (Finset.mem_insert_self _ _)⟩
        fun q hq => hloc q (Finset.mem_insert_of_mem hq)
    · intro τ hτ hloc
      exact hS2 τ ⟨hτ, hloc p (Finset.mem_insert_self _ _)⟩
        fun q hq => hloc q (Finset.mem_insert_of_mem hq)

end Abstract

end ManinKP.ZywinaKill

namespace ManinKP.ZywinaKill

open ManinKP.ZywinaSelmer

section Concrete

variable {K : Type} [Field K] [NumberField K]

theorem modPow_mul_eq_one_iff (u v : Units.modPow K 2) : u * v = 1 ↔ u = v := by
  constructor
  · intro h
    calc u = u * v * v := by rw [mul_assoc, modPow_two_mul_self, mul_one]
      _ = v := by rw [h, one_mul]
  · rintro rfl; exact modPow_two_mul_self u

theorem exists_prime_pattern (hF : MultiquadraticFrobenius) (u v P : Units.modPow K 2)
    (hu1 : u ≠ 1) (huP : u ≠ P) (hv1 : v ≠ 1) (hvP : v ≠ P) (hP1 : P ≠ 1)
    (F : Finset (HeightOneSpectrum (𝓞 K))) :
    ∃ p, p ∉ F ∧ locRes p P = 1 ∧ locRes p u ≠ 1 ∧ locRes p v ≠ 1 := by
  obtain ⟨u', rfl⟩ := QuotientGroup.mk_surjective u
  obtain ⟨v', rfl⟩ := QuotientGroup.mk_surjective v
  obtain ⟨P', rfl⟩ := QuotientGroup.mk_surjective P
  have sq : ∀ x : Kˣ, IsSquare (x : K) ↔ (QuotientGroup.mk x : Units.modPow K 2) = 1 :=
    fun x => Units.modPow.mk_eq_one_iff_isSquare.symm
  have hs8 : ∀ s : Finset (Fin 3), s = ∅ ∨ s = {0} ∨ s = {1} ∨ s = {2} ∨ s = {0, 1} ∨
      s = {0, 2} ∨ s = {1, 2} ∨ s = {0, 1, 2} := by decide
  obtain ⟨p, hpF, hpat⟩ := hF K 3 ![(u' : K), (v' : K), (P' : K)] ![1, 1, 0]
    (fun i => by fin_cases i <;> simp) (fun s hsq => by
      rcases hs8 s with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · simp
      · exfalso; apply hu1; rw [← sq]; simpa using hsq
      · exfalso; apply hv1; rw [← sq]; simpa using hsq
      · exfalso; apply hP1; rw [← sq]; simpa using hsq
      · decide
      · exfalso; apply huP
        rw [← modPow_mul_eq_one_iff, ← QuotientGroup.mk_mul, ← sq]
        simpa using hsq
      · exfalso; apply hvP
        rw [← modPow_mul_eq_one_iff, ← QuotientGroup.mk_mul, ← sq]
        simpa using hsq
      · decide) F
  refine ⟨p, hpF, ?_, ?_, ?_⟩
  · rw [locRes_mk_eq_one_iff]; simpa using (hpat 2).2 (by simp)
  · rw [Ne, locRes_mk_eq_one_iff]
    intro h
    have := (hpat 0).1 (by simpa using h)
    simp at this
  · rw [Ne, locRes_mk_eq_one_iff]
    intro h
    have := (hpat 1).1 (by simpa using h)
    simp at this

theorem exists_prime_locRes_one (hF : MultiquadraticFrobenius) (P : Units.modPow K 2)
    (F : Finset (HeightOneSpectrum (𝓞 K))) : ∃ p, p ∉ F ∧ locRes p P = 1 := by
  obtain ⟨P', rfl⟩ := QuotientGroup.mk_surjective P
  obtain ⟨p, hpF, hpat⟩ := hF K 1 ![(P' : K)] ![0] (fun i => by fin_cases i; simp)
    (fun s _ => by simp) F
  exact ⟨p, hpF, by rw [locRes_mk_eq_one_iff]; simpa using (hpat 0).2 rfl⟩

theorem zywina_lemma34 (hF : MultiquadraticFrobenius) (T : Finset (HeightOneSpectrum (𝓞 K)))
    (V₁ V_D : Subgroup (Units.modPow K 2)) [Finite V₁] [Finite V_D] (P : Units.modPow K 2)
    (hP1 : P ≠ 1) (h1 : P ∈ V₁) (hD : P ∈ V_D) (n : ℕ)
    (c1 : Nat.card V₁ ≤ 2 ^ (n + 1)) (cD : Nat.card V_D ≤ 2 ^ (n + 1))
    (F : Finset (HeightOneSpectrum (𝓞 K))) :
    ∃ (p₀ : HeightOneSpectrum (𝓞 K)) (S₃ : Finset (HeightOneSpectrum (𝓞 K))),
      p₀ ∈ S₃ ∧ S₃.card = n + 1 ∧ (∀ p ∈ S₃, p ∉ F) ∧
      (∀ τ ∈ selmerGroup (R := 𝓞 K) (K := K) (S := (↑T : Set _)) (n := 2), locRes p₀ τ = 1) ∧
      (∀ p ∈ S₃, p ≠ p₀ → locRes p P = 1) ∧
      (∀ τ ∈ V₁, (∀ p ∈ S₃, locRes p τ = 1) → τ = 1 ∨ τ = P) ∧
      (∀ τ ∈ V_D, (∀ p ∈ S₃, locRes p τ = 1) → τ = 1 ∨ τ = P) := by
  classical
  obtain ⟨S, hSc, hSF, hSP, hS1, hSD⟩ := exists_kill_finset (ι := HeightOneSpectrum (𝓞 K)) (G := Units.modPow K 2)
    (fun p => (locRes (K := K) p).ker) P hP1
    (fun F u v hu1 huP hv1 hvP => by
      obtain ⟨p, hp, h0, hu, hv⟩ := exists_prime_pattern hF u v P hu1 huP hv1 hvP hP1 F
      exact ⟨p, hp, h0, hu, hv⟩)
    (fun F => exists_prime_locRes_one hF P F) n V₁ V_D h1 hD c1 cD F
  haveI : Finite (selmerGroup (R := 𝓞 K) (K := K) (S := (↑T : Set _)) (n := 2)) :=
    finite_selmerGroup_of_numberField K _ 2 T.finite_toSet
  obtain ⟨p₀, hp₀, hp₀T⟩ := exists_prime_locRes_trivial hF
    (selmerGroup (R := 𝓞 K) (K := K) (S := (↑T : Set _)) (n := 2)) (F ∪ S)
  have hp₀S : p₀ ∉ S := fun h => hp₀ (Finset.mem_union_right _ h)
  refine ⟨p₀, insert p₀ S, Finset.mem_insert_self _ _, by
    rw [Finset.card_insert_of_notMem hp₀S, hSc], ?_, hp₀T, ?_, ?_, ?_⟩
  · intro p hp
    rcases Finset.mem_insert.1 hp with rfl | hp
    · exact fun h => hp₀ (Finset.mem_union_left _ h)
    · exact hSF p hp
  · intro p hp hne
    rcases Finset.mem_insert.1 hp with rfl | hp
    · exact absurd rfl hne
    · exact hSP p hp
  · intro τ hτ hloc
    exact hS1 τ hτ fun p hp => hloc p (Finset.mem_insert_of_mem hp)
  · intro τ hτ hloc
    exact hSD τ hτ fun p hp => hloc p (Finset.mem_insert_of_mem hp)

theorem hkill_of_lemma34 (T : Set (HeightOneSpectrum (𝓞 K))) (Sel V : Subgroup (Units.modPow K 2))
    (P : Units.modPow K 2) (S₃ : Finset (HeightOneSpectrum (𝓞 K)))
    (hV : ∀ τ ∈ V, (∀ p ∈ S₃, locRes p τ = 1) → τ = 1 ∨ τ = P)
    (hSelV : ∀ τ ∈ selmerGroup (R := 𝓞 K) (K := K) (S := T) (n := 2), τ ∈ Sel → τ ∈ V)
    (hSel₃ : ∀ σ ∈ Sel, ∀ p ∈ S₃, locRes p σ = 1) :
    ∀ τ ∈ selmerGroup (R := 𝓞 K) (K := K) (S := T) (n := 2), τ ∈ Sel → τ = 1 ∨ τ = P :=
  fun τ hτ hτS => hV τ (hSelV τ hτ hτS) (hSel₃ τ hτS)

end Concrete

end ManinKP.ZywinaKill

end

-- ZywinaSelmerPhi
section
open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField

namespace ManinKP.ZywinaSelmer

open ManinKP.ZywinaPhiHat

theorem card_eq_two_of_coe_eq_pair {G : Type*} [Group G] (H : Subgroup G) (g : G)
    (h : (H : Set G) = {1, g}) (hg : g ≠ 1) : Nat.card H = 2 := by
  have : Nat.card H = Nat.card ((H : Set G)) := rfl
  rw [this, h, Nat.card_coe_set_eq, Set.ncard_pair (Ne.symm hg)]

theorem card_selPhi_eq_two_of_data {K : Type*} [Field K] [NumberField K] (a b d : K)
    (T : Set (HeightOneSpectrum (𝓞 K)))
    (q₁ q₂ p₀ : HeightOneSpectrum (𝓞 K)) (hq₁ : q₁ ∉ T) (hq₂ : q₂ ∉ T)
    (A g P : Units.modPow K 2)
    (hSel : selPhi (zA a b d) (zB a b d) ≤
      selmerGroup (R := 𝓞 K) (K := K) (S := T ∪ {q₁, q₂}) (n := 2))
    (hA : A ∈ selmerGroup (R := 𝓞 K) (K := K) (S := T ∪ {q₁, q₂}) (n := 2))
    (hA₁ : q₁.valuationOfNeZeroMod 2 A = Multiplicative.ofAdd 1)
    (hA₂ : q₂.valuationOfNeZeroMod 2 A = 1)
    (hg : g ∈ selPhi (zA a b d) (zB a b d))
    (hg₂ : q₂.valuationOfNeZeroMod 2 g = Multiplicative.ofAdd 1)
    (hT₀ : ∀ τ ∈ selmerGroup (R := 𝓞 K) (K := K) (S := T) (n := 2), locRes p₀ τ = 1)
    (hA₀ : locRes p₀ A ≠ 1) (hSel₀ : ∀ σ ∈ selPhi (zA a b d) (zB a b d), locRes p₀ σ = 1)
    (hkill : ∀ τ ∈ selmerGroup (R := 𝓞 K) (K := K) (S := T) (n := 2),
      τ ∈ selPhi (zA a b d) (zB a b d) → τ = 1 ∨ τ = P)
    (hP : P ∈ selPhi (zA a b d) (zB a b d) → P = 1) (hg1 : g ≠ 1) :
    Nat.card (selPhi (zA a b d) (zB a b d)) = 2 :=
  card_eq_two_of_coe_eq_pair _ g (selmer_eq_of_data T q₁ q₂ p₀ hq₁ hq₂ _ A g P hSel hA hA₁ hA₂
    hg hg₂ hT₀ hA₀ hSel₀ hkill hP) hg1

theorem card_selPhi_eq_two (hF : MultiquadraticFrobenius) {K : Type} [Field K] [NumberField K]
    (T F : Finset (HeightOneSpectrum (𝓞 K))) :
    ∃ (p₀ : HeightOneSpectrum (𝓞 K)) (S₃ : Finset (HeightOneSpectrum (𝓞 K))),
      p₀ ∉ F ∧ (∀ p ∈ S₃, p ∉ F) ∧
      ∀ (a b d : K) (A g : Units.modPow K 2) (q₁ q₂ : HeightOneSpectrum (𝓞 K)), q₁ ∉ T → q₂ ∉ T →
        selPhi (zA a b d) (zB a b d) ≤
          selmerGroup (R := 𝓞 K) (K := K) (S := (↑T ∪ {q₁, q₂} : Set _)) (n := 2) →
        A ∈ selmerGroup (R := 𝓞 K) (K := K) (S := (↑T ∪ {q₁, q₂} : Set _)) (n := 2) →
        q₁.valuationOfNeZeroMod 2 A = Multiplicative.ofAdd 1 →
        q₂.valuationOfNeZeroMod 2 A = 1 →
        g ∈ selPhi (zA a b d) (zB a b d) → q₂.valuationOfNeZeroMod 2 g = Multiplicative.ofAdd 1 →
        locRes p₀ A ≠ 1 → (∀ σ ∈ selPhi (zA a b d) (zB a b d), locRes p₀ σ = 1) →
        (∀ σ ∈ selPhi (zA a b d) (zB a b d), ∀ p ∈ S₃, locRes p σ = 1) → g ≠ 1 →
        Nat.card (selPhi (zA a b d) (zB a b d)) = 2 := by
  obtain ⟨p₀, S₃, h0, h3, h⟩ := phiSelmer_eq hF T F
  exact ⟨p₀, S₃, h0, h3, fun a b d A g q₁ q₂ hq₁ hq₂ hSel hA hA₁ hA₂ hg hg₂ hA₀ hSel₀ hSel₃ hg1 =>
    card_eq_two_of_coe_eq_pair _ g
      (h _ A g q₁ q₂ hq₁ hq₂ hSel hA hA₁ hA₂ hg hg₂ hA₀ hSel₀ hSel₃) hg1⟩

end ManinKP.ZywinaSelmer

end

-- ZywinaKillHilbert
section
open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField Polynomial

namespace ManinKP.ZywinaKill

open ManinKP.ZywinaSelmer ManinKP.TwistSelmer

section Field

variable {L : Type*} [Field L]

theorem hilbertSolvable_comm {a b : L} : HilbertSolvable L a b ↔ HilbertSolvable L b a := by
  constructor <;> rintro ⟨x, y, z, h0, h⟩ <;>
    exact ⟨y, x, z, by tauto, by rw [← h]; ring⟩

theorem hilbertSolvable_of_isSquare_left {a b : L} (h : IsSquare a) : HilbertSolvable L a b := by
  obtain ⟨c, rfl⟩ := h
  exact ⟨1, 0, c, Or.inl one_ne_zero, by ring⟩

theorem hilbertSolvable_mul_sq_right {a b c : L} (hc : c ≠ 0) (h : HilbertSolvable L a b) :
    HilbertSolvable L a (b * c ^ 2) := by
  obtain ⟨x, y, z, h0, h⟩ := h
  refine ⟨x, y / c, z, ?_, ?_⟩
  · rcases h0 with h0 | h0 | h0
    · exact Or.inl h0
    · exact Or.inr (Or.inl (div_ne_zero h0 hc))
    · exact Or.inr (Or.inr h0)
  · rw [← h]; field_simp

end Field

section Valued

variable {L : Type*} [Field L] {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀]
  (ν : Valuation L Γ₀) (hsq : ∀ t : L, ν (t - 1) < 1 → IsSquare t)
include hsq

theorem evenVal_sq_sub_unit_mul_sq {u : L} (hu : ν u = 1) (hns : ¬ IsSquare u) (x z : L) :
    EvenVal ν (z ^ 2 - u * x ^ 2) := by
  by_cases hx : x = 0
  · exact ⟨z, by simp [hx]⟩
  set s := z / x with hs
  have hz : z = s * x := (div_mul_cancel₀ z hx).symm
  have key : ∃ r, ν (s ^ 2 - u) = ν r ^ 2 := by
    rcases lt_trichotomy (ν s) 1 with h | h | h
    · refine ⟨1, ?_⟩
      have : ν (s ^ 2) < ν u := by rw [hu, map_pow]; exact pow_lt_one₀ zero_le' h two_ne_zero
      rw [Valuation.map_sub_eq_of_lt_right _ this, hu]; simp
    · refine ⟨1, ?_⟩
      have hle : ν (s ^ 2 - u) ≤ 1 := by
        refine (Valuation.map_sub _ _ _).trans (max_le ?_ hu.le)
        rw [map_pow, h, one_pow]
      rcases hle.lt_or_eq with hlt | heq
      · exfalso; apply hns
        exact (isSquare_iff_residue ν hsq hu).2 ⟨s, by rw [Valuation.map_sub_swap]; exact hlt⟩
      · rw [heq]; simp
    · refine ⟨s, ?_⟩
      have : ν u < ν (s ^ 2) := by rw [hu, map_pow]; exact one_lt_pow₀ h two_ne_zero
      rw [Valuation.map_sub_eq_of_lt_left _ this, map_pow]
  obtain ⟨r, hr⟩ := key
  refine ⟨x * r, ?_⟩
  have : z ^ 2 - u * x ^ 2 = x ^ 2 * (s ^ 2 - u) := by rw [hz]; ring
  rw [this, map_mul, hr, map_pow, map_mul, mul_pow]

theorem hilbertSolvable_unit_odd_iff {u b : L} (hu : ν u = 1) (hb : ¬ EvenVal ν b) :
    HilbertSolvable L u b ↔ IsSquare u := by
  refine ⟨fun h => ?_, hilbertSolvable_of_isSquare_left⟩
  by_contra hns
  obtain ⟨x, y, z, h0, h⟩ := h
  by_cases hy : y = 0
  · subst hy
    have hx : x ≠ 0 := by
      rintro rfl
      have hz : z = 0 := by
        have : z ^ 2 = 0 := by rw [← h]; ring
        exact pow_eq_zero_iff (two_ne_zero) |>.1 this
      rcases h0 with h0 | h0 | h0
      · exact h0 rfl
      · exact h0 rfl
      · exact h0 hz
    apply hns
    refine ⟨z / x, ?_⟩
    field_simp
    linear_combination h
  · obtain ⟨w, hw⟩ := evenVal_sq_sub_unit_mul_sq ν hsq hu hns x z
    apply hb
    refine ⟨w / y, ?_⟩
    have : b = (z ^ 2 - u * x ^ 2) / y ^ 2 := by
      field_simp
      linear_combination h
    rw [this, map_div₀, hw, map_div₀, div_pow, map_pow]

variable (hres : ∀ u w : L, ν u = 1 → ν w = 1 → ∃ x y : L, ν (u * x ^ 2 + w * y ^ 2 - 1) < 1)
include hres

theorem hilbertSolvable_of_units {u w : L} (hu : ν u = 1) (hw : ν w = 1) :
    HilbertSolvable L u w := by
  obtain ⟨x, y, hxy⟩ := hres u w hu hw
  obtain ⟨z, hz⟩ := hsq _ hxy
  refine ⟨x, y, z, ?_, by rw [hz, sq]⟩
  by_contra hne
  push_neg at hne
  rw [hne.1, hne.2.1] at hxy
  simp at hxy

theorem hilbertSolvable_unit_even {u b : L} (hu : ν u = 1) (hb0 : b ≠ 0) (hb : EvenVal ν b) :
    HilbertSolvable L u b := by
  obtain ⟨s, hs⟩ := hb
  have hs0 : s ≠ 0 := by
    rintro rfl
    simp only [map_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      Valuation.zero_iff] at hs
    exact hb0 hs
  have hw : ν (b / s ^ 2) = 1 := by
    rw [map_div₀, hs, map_pow, div_self (pow_ne_zero 2 ((Valuation.ne_zero_iff ν).2 hs0))]
  have := hilbertSolvable_mul_sq_right hs0 (hilbertSolvable_of_units ν hsq hres hu hw)
  rwa [div_mul_cancel₀ _ (pow_ne_zero 2 hs0)] at this

theorem hilbertSolvable_unit_iff {u b : L} (hu : ν u = 1) (hb0 : b ≠ 0) :
    HilbertSolvable L u b ↔ IsSquare u ∨ EvenVal ν b := by
  by_cases hb : EvenVal ν b
  · exact ⟨fun _ => Or.inr hb, fun _ => hilbertSolvable_unit_even ν hsq hres hu hb0 hb⟩
  · rw [hilbertSolvable_unit_odd_iff ν hsq hu hb]
    exact ⟨Or.inl, fun h => h.resolve_right hb⟩

end Valued

end ManinKP.ZywinaKill

namespace ManinKP.ZywinaKill

open ManinKP.ZywinaSelmer ManinKP.TwistSelmer

section Adic

variable {K : Type*} [Field K] [NumberField K] (v : HeightOneSpectrum (𝓞 K))

theorem adic_val_coe (k : K) :
    Valued.v (algebraMap K (v.adicCompletion K) k) = v.valuation K k :=
  HeightOneSpectrum.valuedAdicCompletion_eq_valuation' v k

theorem adic_val_int (r : 𝓞 K) :
    Valued.v (algebraMap (𝓞 K) (v.adicCompletion K) r) = v.intValuation r := by
  rw [IsScalarTower.algebraMap_apply (𝓞 K) K (v.adicCompletion K), adic_val_coe,
    HeightOneSpectrum.valuation_of_algebraMap]

theorem adic_val_int_le_one (r : 𝓞 K) :
    Valued.v (algebraMap (𝓞 K) (v.adicCompletion K) r) ≤ 1 := by
  rw [adic_val_int]; exact v.intValuation_le_one r

theorem adic_val_int_lt_one_iff (r : 𝓞 K) :
    Valued.v (algebraMap (𝓞 K) (v.adicCompletion K) r) < 1 ↔ r ∈ v.asIdeal := by
  rw [adic_val_int]; exact v.intValuation_lt_one_iff_mem r

theorem adic_exists_int_approx (u : v.adicCompletion K) (hu : Valued.v u ≤ 1) :
    ∃ r : 𝓞 K, Valued.v (u - algebraMap (𝓞 K) (v.adicCompletion K) r) < 1 := by
  obtain ⟨y, hy, k, rfl⟩ := mem_closure_iff_nhds.1
    (HeightOneSpectrum.denseRange_algebraMap (K := K) v u)
    {y | Valued.v (y - u) < (1 : WithZero (Multiplicative ℤ))}
    (Valued.mem_nhds.2 ⟨1, fun y hy => by
      simp only [Set.mem_setOf_eq, Units.val_one, Valuation.restrict_lt_iff_lt_embedding,
        map_one] at hy ⊢
      exact hy⟩)
  simp only [Set.mem_setOf_eq] at hy
  have hk : v.valuation K k ≤ 1 := by
    rw [← adic_val_coe]
    have : algebraMap K (v.adicCompletion K) k = (algebraMap K _ k - u) + u := by ring
    rw [this]
    exact (Valuation.map_add _ _ _).trans (max_le hy.le hu)
  obtain ⟨a, ha⟩ := HeightOneSpectrum.exists_valuation_sub_lt_of_integer v hk 1
  refine ⟨a, ?_⟩
  have e : u - algebraMap (𝓞 K) (v.adicCompletion K) a =
      -(algebraMap K (v.adicCompletion K) k - u) -
        algebraMap K (v.adicCompletion K) (algebraMap (𝓞 K) K a - k) := by
    rw [map_sub, ← IsScalarTower.algebraMap_apply]; ring
  rw [e, sub_eq_add_neg]
  refine Valuation.map_add_lt _ (by rw [Valuation.map_neg]; exact hy) ?_
  rw [Valuation.map_neg, adic_val_coe]
  simpa using ha

theorem adic_hres (hv2 : (2 : 𝓞 K) ∉ v.asIdeal) (u w : v.adicCompletion K)
    (hu : Valued.v u = 1) (hw : Valued.v w = 1) :
    ∃ x y : v.adicCompletion K, Valued.v (u * x ^ 2 + w * y ^ 2 - 1) < 1 := by
  classical
  obtain ⟨r, hr⟩ := adic_exists_int_approx v u hu.le
  obtain ⟨s, hs⟩ := adic_exists_int_approx v w hw.le
  have hrv : r ∉ v.asIdeal := by
    rw [← adic_val_int_lt_one_iff]
    have : algebraMap (𝓞 K) (v.adicCompletion K) r =
        u - (u - algebraMap (𝓞 K) (v.adicCompletion K) r) := by ring
    rw [this, Valuation.map_sub_eq_of_lt_left _ (by rw [hu]; exact hr), hu]
    exact lt_irrefl _
  have hsv : s ∉ v.asIdeal := by
    rw [← adic_val_int_lt_one_iff]
    have : algebraMap (𝓞 K) (v.adicCompletion K) s =
        w - (w - algebraMap (𝓞 K) (v.adicCompletion K) s) := by ring
    rw [this, Valuation.map_sub_eq_of_lt_left _ (by rw [hw]; exact hs), hw]
    exact lt_irrefl _
  haveI : v.asIdeal.IsMaximal := v.isMaximal
  letI : Field (𝓞 K ⧸ v.asIdeal) := Ideal.Quotient.field _
  haveI : Finite (𝓞 K ⧸ v.asIdeal) := Ideal.finiteQuotientOfFreeOfNeBot _ v.ne_bot
  letI : Fintype (𝓞 K ⧸ v.asIdeal) := Fintype.ofFinite _
  have hodd : Fintype.card (𝓞 K ⧸ v.asIdeal) % 2 = 1 := by
    apply FiniteField.odd_card_of_char_ne_two
    intro hc
    apply hv2
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_ofNat]
    have := ringChar.spec (𝓞 K ⧸ v.asIdeal) 2
    rw [hc] at this
    exact_mod_cast this.2 dvd_rfl
  set mk := Ideal.Quotient.mk v.asIdeal
  have hr0 : mk r ≠ 0 := fun h => hrv (Ideal.Quotient.eq_zero_iff_mem.1 h)
  have hs0 : mk s ≠ 0 := fun h => hsv (Ideal.Quotient.eq_zero_iff_mem.1 h)
  obtain ⟨a, b, hab⟩ := FiniteField.exists_root_sum_quadratic
    (f := C (mk r) * X ^ 2 + C 0 * X + C 0) (g := C (mk s) * X ^ 2 + C 0 * X + C (-1))
    (degree_quadratic hr0) (degree_quadratic hs0) hodd
  obtain ⟨α, rfl⟩ := Ideal.Quotient.mk_surjective a
  obtain ⟨β, rfl⟩ := Ideal.Quotient.mk_surjective b
  have hmem : r * α ^ 2 + s * β ^ 2 - 1 ∈ v.asIdeal := by
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    simp only [eval_add, eval_mul, eval_C, eval_pow, eval_X, zero_mul, add_zero] at hab
    simp only [map_sub, map_add, map_mul, map_pow, map_one, mk]
    linear_combination hab
  set i := algebraMap (𝓞 K) (v.adicCompletion K)
  refine ⟨i α, i β, ?_⟩
  have e : u * i α ^ 2 + w * i β ^ 2 - 1 =
      (u - i r) * i α ^ 2 + (w - i s) * i β ^ 2 + i (r * α ^ 2 + s * β ^ 2 - 1) := by
    simp only [map_sub, map_add, map_mul, map_pow, map_one]; ring
  rw [e]
  have hmul : ∀ c d : v.adicCompletion K, Valued.v c < 1 → Valued.v d ≤ 1 →
      Valued.v (c * d) < 1 := fun c d hc hd => by
    rw [map_mul]
    exact (mul_le_mul' le_rfl hd).trans_lt (by rwa [mul_one])
  refine Valuation.map_add_lt _ (Valuation.map_add_lt _ ?_ ?_) ?_
  · exact hmul _ _ hr (by rw [map_pow]; exact pow_le_one₀ zero_le' (adic_val_int_le_one v α))
  · exact hmul _ _ hs (by rw [map_pow]; exact pow_le_one₀ zero_le' (adic_val_int_le_one v β))
  · exact (adic_val_int_lt_one_iff v _).2 hmem

variable (hv2 : (2 : 𝓞 K) ∉ v.asIdeal)
include hv2

theorem adic_hilbertSolvable_of_units {u w : v.adicCompletion K} (hu : Valued.v u = 1)
    (hw : Valued.v w = 1) : HilbertSolvable (v.adicCompletion K) u w :=
  hilbertSolvable_of_units Valued.v
    (ManinKP.TauHilbert.adicCompletion_isSquare_of_val_sub_one_lt v hv2) (adic_hres v hv2) hu hw

theorem adic_hilbertSolvable_unit_odd_iff {u b : v.adicCompletion K} (hu : Valued.v u = 1)
    (hb : ¬ EvenVal Valued.v b) : HilbertSolvable (v.adicCompletion K) u b ↔ IsSquare u :=
  hilbertSolvable_unit_odd_iff Valued.v
    (ManinKP.TauHilbert.adicCompletion_isSquare_of_val_sub_one_lt v hv2) hu hb

theorem adic_hilbertSolvable_unit_even {u b : v.adicCompletion K} (hu : Valued.v u = 1)
    (hb0 : b ≠ 0) (hb : EvenVal Valued.v b) : HilbertSolvable (v.adicCompletion K) u b :=
  hilbertSolvable_unit_even Valued.v
    (ManinKP.TauHilbert.adicCompletion_isSquare_of_val_sub_one_lt v hv2) (adic_hres v hv2)
    hu hb0 hb

theorem adic_hilbertSolvable_unit_iff {u b : v.adicCompletion K} (hu : Valued.v u = 1)
    (hb0 : b ≠ 0) : HilbertSolvable (v.adicCompletion K) u b ↔ IsSquare u ∨ EvenVal Valued.v b :=
  hilbertSolvable_unit_iff Valued.v
    (ManinKP.TauHilbert.adicCompletion_isSquare_of_val_sub_one_lt v hv2) (adic_hres v hv2) hu hb0

end Adic

end ManinKP.ZywinaKill

namespace ManinKP.ZywinaKill

open ManinKP.ZywinaSelmer ManinKP.TwistSelmer

section Exponents

variable {K : Type*} [Field K] [NumberField K] (v : HeightOneSpectrum (𝓞 K))

theorem adic_evenVal_of_exp (x : K) (m : ℤ) (hm : Even m)
    (h : v.valuation K x = WithZero.exp m) :
    EvenVal Valued.v (algebraMap K (v.adicCompletion K) x) := by
  obtain ⟨ϖ, hϖ⟩ := v.valuation_exists_uniformizer K
  obtain ⟨k, rfl⟩ := hm
  refine ⟨algebraMap K _ (ϖ ^ (-k)), ?_⟩
  rw [adic_val_coe, adic_val_coe, h, map_zpow₀, hϖ, ← WithZero.exp_zsmul, sq,
    ← WithZero.exp_add]
  congr 1
  simp only [smul_eq_mul]
  ring

theorem adic_not_evenVal_of_exp_odd (y : v.adicCompletion K) (m : ℤ) (hm : Odd m)
    (h : Valued.v y = WithZero.exp m) : ¬ EvenVal Valued.v y := by
  rintro ⟨s, hs⟩
  rw [h] at hs
  have hs0 : Valued.v s ≠ 0 := by
    intro h0
    rw [h0] at hs
    simp at hs
  rw [← WithZero.exp_log hs0, ← WithZero.exp_nsmul, WithZero.exp_inj] at hs
  exact (Int.not_even_iff_odd.2 hm) ⟨_, by rw [hs, two_nsmul]⟩

end Exponents

section Lemma37

open Classical in

theorem zywina_lemma37 (hQR : QuadraticReciprocityK) {K : Type} [Field K] [NumberField K]
    (π x : K) (hπ : π ≠ 0) (hx : x ≠ 0) (p q : HeightOneSpectrum (𝓞 K)) (hpq : p ≠ q)
    (E : Finset (HeightOneSpectrum (𝓞 K))) (hpE : p ∉ E) (hqE : q ∉ E)
    (hinf : ∀ w : InfinitePlace K, IsInfSq w π)
    (hp2 : (2 : 𝓞 K) ∉ p.asIdeal) (hpπ : ∃ m : ℤ, Odd m ∧ p.valuation K π = WithZero.exp m)
    (hpx : p.valuation K x = 1)
    (hq2 : (2 : 𝓞 K) ∉ q.asIdeal) (hqπ : q.valuation K π = 1)
    (hqx : ∃ m : ℤ, Odd m ∧ q.valuation K x = WithZero.exp m)
    (hE : ∀ v ∈ E, IsLocSq v π ∨ ((2 : 𝓞 K) ∉ v.asIdeal ∧ v.valuation K π = 1 ∧
      ∃ m : ℤ, Odd m ∧ v.valuation K x = WithZero.exp m))
    (hgen : ∀ v, v ∉ E → v ≠ p → v ≠ q → IsLocSq v π ∨ ((2 : 𝓞 K) ∉ v.asIdeal ∧
      v.valuation K π = 1 ∧ ∃ m : ℤ, Even m ∧ v.valuation K x = WithZero.exp m))
    (hη : IsLocSq p x ↔ Odd (E.filter (fun v => ¬ IsLocSq v π)).card) :
    ¬ IsLocSq q π := by
  classical
  intro hqsq
  obtain ⟨Sf, Si, hSf, hSi, hev⟩ := hQR K π x hπ hx
  have hSi0 : Si = ∅ := Finset.eq_empty_of_forall_notMem fun w hw =>
    (hSi w).1 hw (hilbertSolvable_of_isSquare_left (hinf w))
  have hx0 : ∀ v : HeightOneSpectrum (𝓞 K), algebraMap K (v.adicCompletion K) x ≠ 0 :=
    fun v => (_root_.map_ne_zero _).2 hx
  have hloc : ∀ v, v ∈ Sf ↔ (v ∈ E ∧ ¬ IsLocSq v π) ∨ (v = p ∧ ¬ IsLocSq p x) := by
    intro v
    rw [hSf]
    by_cases hvp : v = p
    · subst hvp
      obtain ⟨m, hm, hvm⟩ := hpπ
      have : HilbertSolvable (v.adicCompletion K) (algebraMap K _ π) (algebraMap K _ x) ↔
          IsLocSq v x := by
        rw [hilbertSolvable_comm]
        exact adic_hilbertSolvable_unit_odd_iff v hp2 (by rw [adic_val_coe, hpx])
          (adic_not_evenVal_of_exp_odd v _ m hm (by rw [adic_val_coe, hvm]))
      rw [this]
      simp [hpE]
    by_cases hvq : v = q
    · subst hvq
      obtain ⟨m, hm, hvm⟩ := hqx
      have : HilbertSolvable (v.adicCompletion K) (algebraMap K _ π) (algebraMap K _ x) ↔
          IsLocSq v π :=
        adic_hilbertSolvable_unit_odd_iff v hq2 (by rw [adic_val_coe, hqπ])
          (adic_not_evenVal_of_exp_odd v _ m hm (by rw [adic_val_coe, hvm]))
      rw [this]
      simp [hqE, hvp, hqsq]
    by_cases hvE : v ∈ E
    · rcases hE v hvE with hsq | ⟨h2, hπ1, m, hm, hxm⟩
      · have : HilbertSolvable (v.adicCompletion K) (algebraMap K _ π) (algebraMap K _ x) :=
          hilbertSolvable_of_isSquare_left hsq
        simp [this, hsq, hvp]
      · have : HilbertSolvable (v.adicCompletion K) (algebraMap K _ π) (algebraMap K _ x) ↔
            IsLocSq v π :=
          adic_hilbertSolvable_unit_odd_iff v h2 (by rw [adic_val_coe, hπ1])
            (adic_not_evenVal_of_exp_odd v _ m hm (by rw [adic_val_coe, hxm]))
        rw [this]
        simp [hvE, hvp]
    · rcases hgen v hvE hvp hvq with hsq | ⟨h2, hπ1, m, hm, hxm⟩
      · have : HilbertSolvable (v.adicCompletion K) (algebraMap K _ π) (algebraMap K _ x) :=
          hilbertSolvable_of_isSquare_left hsq
        simp [this, hvE, hvp]
      · have : HilbertSolvable (v.adicCompletion K) (algebraMap K _ π) (algebraMap K _ x) :=
          adic_hilbertSolvable_unit_even v h2 (by rw [adic_val_coe, hπ1]) (hx0 v)
            (adic_evenVal_of_exp v x m hm hxm)
        simp [this, hvE, hvp]
  rw [hSi0, Finset.card_empty, add_zero] at hev
  by_cases hpx' : IsLocSq p x
  · have hS : Sf = E.filter (fun v => ¬ IsLocSq v π) := by
      ext v
      rw [hloc, Finset.mem_filter]
      constructor
      · rintro (h | ⟨-, h⟩)
        · exact h
        · exact absurd hpx' h
      · exact Or.inl
    rw [hS] at hev
    exact (Nat.not_even_iff_odd.2 (hη.1 hpx')) hev
  · have hS : Sf = insert p (E.filter (fun v => ¬ IsLocSq v π)) := by
      ext v
      rw [hloc, Finset.mem_insert, Finset.mem_filter]
      constructor
      · rintro (h | ⟨h, -⟩)
        · exact Or.inr h
        · exact Or.inl h
      · rintro (h | h)
        · exact Or.inr ⟨h, hpx'⟩
        · exact Or.inl h
    have hpF : p ∉ E.filter (fun v => ¬ IsLocSq v π) := fun h => hpE (Finset.mem_filter.1 h).1
    rw [hS, Finset.card_insert_of_notMem hpF] at hev
    have heven : Even (E.filter (fun v => ¬ IsLocSq v π)).card :=
      Nat.not_odd_iff_even.1 (fun h => hpx' (hη.2 h))
    exact Nat.not_even_iff_odd.2 heven.add_one hev

theorem hP_of_lemma37 {K : Type} [Field K] [NumberField K] (π : Kˣ) (q : HeightOneSpectrum (𝓞 K))
    (h37 : ¬ IsLocSq q (π : K)) (Sel : Subgroup (Units.modPow K 2))
    (hSel₃ : ∀ σ ∈ Sel, locRes q σ = 1) :
    (QuotientGroup.mk π : Units.modPow K 2) ∈ Sel → (QuotientGroup.mk π : Units.modPow K 2) = 1 :=
  hP_of_q₃ Sel _ q hSel₃ (by rw [Ne, locRes_mk_eq_one_iff]; exact h37)

end Lemma37

end ManinKP.ZywinaKill

namespace ManinKP.ZywinaKill

open ManinKP.ZywinaSelmer ManinKP.ZywinaPhiHat

theorem card_selPhi_eq_two_zywina {K : Type} [Field K] [NumberField K] (a b d : K)
    (T : Set (HeightOneSpectrum (𝓞 K))) (q₁ q₂ q₃ p₀ : HeightOneSpectrum (𝓞 K))
    (hq₁ : q₁ ∉ T) (hq₂ : q₂ ∉ T) (A g : Units.modPow K 2) (π : Kˣ)
    (S₃ : Finset (HeightOneSpectrum (𝓞 K))) (V : Subgroup (Units.modPow K 2))
    (hSel : selPhi (zA a b d) (zB a b d) ≤
      selmerGroup (R := 𝓞 K) (K := K) (S := T ∪ {q₁, q₂}) (n := 2))
    (hA : A ∈ selmerGroup (R := 𝓞 K) (K := K) (S := T ∪ {q₁, q₂}) (n := 2))
    (hA₁ : q₁.valuationOfNeZeroMod 2 A = Multiplicative.ofAdd 1)
    (hA₂ : q₂.valuationOfNeZeroMod 2 A = 1)
    (hg : g ∈ selPhi (zA a b d) (zB a b d))
    (hg₂ : q₂.valuationOfNeZeroMod 2 g = Multiplicative.ofAdd 1)
    (hT₀ : ∀ τ ∈ selmerGroup (R := 𝓞 K) (K := K) (S := T) (n := 2), locRes p₀ τ = 1)
    (hA₀ : locRes p₀ A ≠ 1) (hSel₀ : ∀ σ ∈ selPhi (zA a b d) (zB a b d), locRes p₀ σ = 1)
    (hV : ∀ τ ∈ V, (∀ p ∈ S₃, locRes p τ = 1) → τ = 1 ∨ τ = QuotientGroup.mk π)
    (hSelV : ∀ τ ∈ selmerGroup (R := 𝓞 K) (K := K) (S := T) (n := 2),
      τ ∈ selPhi (zA a b d) (zB a b d) → τ ∈ V)
    (hSel₃ : ∀ σ ∈ selPhi (zA a b d) (zB a b d), ∀ p ∈ S₃, locRes p σ = 1)
    (hSelq₃ : ∀ σ ∈ selPhi (zA a b d) (zB a b d), locRes q₃ σ = 1)
    (h37 : ¬ IsLocSq q₃ (π : K)) (hg1 : g ≠ 1) :
    Nat.card (selPhi (zA a b d) (zB a b d)) = 2 :=
  card_selPhi_eq_two_of_data a b d T q₁ q₂ p₀ hq₁ hq₂ A g (QuotientGroup.mk π) hSel hA hA₁ hA₂
    hg hg₂ hT₀ hA₀ hSel₀ (hkill_of_lemma34 T _ V _ S₃ hV hSelV hSel₃)
    (hP_of_lemma37 π q₃ h37 _ hSelq₃) hg1

end ManinKP.ZywinaKill

end

-- ZywinaCountRay
section
namespace ManinKP.ZywinaCount

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField ManinKP.ZywinaPhiHat
  ManinKP.ZywinaRegions ManinKP.ZywinaSelmer ManinKP.ZywinaKill ManinKP.TwistSelmer

variable {K : Type} [Field K] [NumberField K]

theorem prime_gen_ne_zero {π : 𝓞 K} {p : HeightOneSpectrum (𝓞 K)}
    (hp : p.asIdeal = Ideal.span {π}) : π ≠ 0 := by
  rintro rfl
  apply p.ne_bot
  rw [hp, Ideal.span_singleton_eq_bot]

theorem val_prime_gen_ne {π : 𝓞 K} {p v : HeightOneSpectrum (𝓞 K)}
    (hp : p.asIdeal = Ideal.span {π}) (hv : v ≠ p) : v.valuation K (π : K) = 1 := by
  rw [valuation_of_algebraMap, intValuation_eq_one_iff]
  intro hmem
  apply hv
  have hle : p.asIdeal ≤ v.asIdeal := by
    rw [hp, Ideal.span_singleton_le_iff_mem]; exact hmem
  exact (HeightOneSpectrum.ext ((p.isMaximal.eq_of_le v.isPrime.ne_top hle))).symm

theorem val_prime_gen_self {π : 𝓞 K} {p : HeightOneSpectrum (𝓞 K)}
    (hp : p.asIdeal = Ideal.span {π}) : p.valuation K (π : K) = WithZero.exp (-1) := by
  rw [valuation_of_algebraMap, p.intValuation_singleton (prime_gen_ne_zero hp) hp]

theorem isLocSq_of_principal_prime (hQR : QuadraticReciprocityK)
    (S0 A : Finset (HeightOneSpectrum (𝓞 K))) (hS0A : S0 ⊆ A) {D : K} (hD0 : D ≠ 0)
    (hdy : ∀ v : HeightOneSpectrum (𝓞 K), (2 : 𝓞 K) ∈ v.asIdeal → v ∈ S0)
    (hD : ∀ v ∉ S0, v.valuation K D = 1) {π : 𝓞 K} {p : HeightOneSpectrum (𝓞 K)}
    (hpA : p ∉ A) (hp : p.asIdeal = Ideal.span {π})
    (hloc : ∀ v ∈ S0, IsLocSq v (π : K)) (hinf : ∀ w : InfinitePlace K, IsInfSq w (π : K)) :
    IsLocSq p D := by
  classical
  have hπ0 : (π : K) ≠ 0 := by
    rw [Ne, map_eq_zero_iff _ (FaithfulSMul.algebraMap_injective (𝓞 K) K)]
    exact prime_gen_ne_zero hp
  have hpS0 : p ∉ S0 := fun h => hpA (hS0A h)
  have hp2 : (2 : 𝓞 K) ∉ p.asIdeal := fun h => hpS0 (hdy p h)
  obtain ⟨Sf, Si, hSf, hSi, hev⟩ := hQR K D π hD0 hπ0
  by_contra hns
  have hpSf : p ∈ Sf := by
    rw [hSf p]
    rw [adic_hilbertSolvable_unit_odd_iff p hp2 (by rw [adic_val_coe]; exact hD p hpS0)
      (adic_not_evenVal_of_exp_odd p _ (-1) (by decide) (by
        rw [adic_val_coe]; exact val_prime_gen_self hp))]
    exact hns
  have hSf1 : Sf = {p} := by
    refine Finset.eq_singleton_iff_unique_mem.2 ⟨hpSf, fun v hv => ?_⟩
    by_contra hvp
    apply (hSf v).1 hv
    by_cases hv0 : v ∈ S0
    · exact hilbertSolvable_comm.1 (hilbertSolvable_of_isSquare_left (hloc v hv0))
    · exact adic_hilbertSolvable_of_units v (fun h => hv0 (hdy v h))
        (by rw [adic_val_coe]; exact hD v hv0)
        (by rw [adic_val_coe]; exact val_prime_gen_ne hp hvp)
  have hSi0 : Si = ∅ := by
    refine Finset.eq_empty_of_forall_notMem fun w hw => (hSi w).1 hw ?_
    exact hilbertSolvable_comm.1 (hilbertSolvable_of_isSquare_left (hinf w))
  rw [hSf1, hSi0, Finset.card_singleton, Finset.card_empty] at hev
  exact Nat.not_even_one hev

end ManinKP.ZywinaCount

namespace ManinKP.ZywinaCount

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField ManinKP.ZywinaPhiHat
  ManinKP.ZywinaRegions ManinKP.ZywinaSelmer ManinKP.ZywinaKill ManinKP.TwistSelmer

def RayClassPrimes : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (A : Finset (HeightOneSpectrum (𝓞 K)))
    (t : ∀ q : HeightOneSpectrum (𝓞 K), (q.adicCompletion K)ˣ)
    (s : ∀ w : InfinitePlace K, (w.Completion)ˣ),
    (∀ q ∈ A, Valued.v (t q : q.adicCompletion K) = 1) →
    ∀ F : Finset (HeightOneSpectrum (𝓞 K)),
      ∃ (π : 𝓞 K) (p : HeightOneSpectrum (𝓞 K)), p ∉ F ∧ p.asIdeal = Ideal.span {π} ∧
        (∀ q ∈ A, IsSquare (algebraMap K (q.adicCompletion K) (π : K) *
          ((t q : q.adicCompletion K))⁻¹)) ∧
        ∀ w : InfinitePlace K, IsSquare (algebraMap K w.Completion (π : K) * ((s w : w.Completion))⁻¹)

variable {K : Type} [Field K] [NumberField K]

def Lemma31g [DecidableEq (HeightOneSpectrum (𝓞 K))] (S0 S1 : Finset (HeightOneSpectrum (𝓞 K)))
    (Φ : ∀ v : HeightOneSpectrum (𝓞 K), Subgroup (SqCl (v.adicCompletion K))) : Prop :=
  ∀ (x : ∀ v : HeightOneSpectrum (𝓞 K), SqCl (v.adicCompletion K))
    (y : ∀ w : InfinitePlace K, SqCl w.Completion),
    ∃ τ ∈ selmerGroup (R := 𝓞 K) (K := K) (S := ((S0 ∪ S1 : Finset _) :
        Set (HeightOneSpectrum (𝓞 K)))) (n := 2),
      ∃ z : ∀ v : HeightOneSpectrum (𝓞 K), (v.adicCompletion K)ˣ,
        (∀ v ∈ S1, Valued.v (z v : v.adicCompletion K) = 1) ∧
        (∀ v ∈ S0, resSq (v.adicCompletion K) τ * (x v)⁻¹ ∈ Φ v) ∧
        (∀ v ∈ S1, resSq (v.adicCompletion K) τ * (QuotientGroup.mk (z v) : SqCl _) * (x v)⁻¹ ∈ Φ v) ∧
        ∀ w : InfinitePlace K, resSq w.Completion τ = y w

theorem sqClass_mem_selmer (S : Set (HeightOneSpectrum (𝓞 K))) {x : K} (hx : x ≠ 0)
    (h : ∀ v ∉ S, v.valuation K x = 1) :
    sqClass x ∈ selmerGroup (R := 𝓞 K) (K := K) (S := S) (n := 2) := by
  have := (sUnitToSelmer K S 2 ⟨Units.mk0 x hx, fun v hv => h v hv⟩).2
  rw [coe_sUnitToSelmer] at this
  rw [sqClass_of_ne hx]
  exact this

theorem sqClass_eq_mk_of_isSquare {E : Type*} [Field E] {x : E} (hx : x ≠ 0) (u : Eˣ)
    (h : IsSquare (x * (u : E)⁻¹)) : sqClass x = (QuotientGroup.mk u : SqCl E) := by
  have hu : (u : E) ≠ 0 := u.ne_zero
  have hxu : x * (u : E)⁻¹ ≠ 0 := mul_ne_zero hx (inv_ne_zero hu)
  calc sqClass x = sqClass (x * (u : E)⁻¹ * u) := by rw [inv_mul_cancel_right₀ hu]
    _ = sqClass (x * (u : E)⁻¹) * sqClass (u : E) := sqClass_mul hxu hu
    _ = QuotientGroup.mk u := by
      rw [(sqClass_eq_one_iff hxu).2 h, one_mul, sqClass_of_ne hu, Units.mk0_val]

end ManinKP.ZywinaCount

namespace ManinKP.ZywinaCount

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField ManinKP.ZywinaPhiHat
  ManinKP.ZywinaRegions ManinKP.ZywinaSelmer ManinKP.ZywinaKill ManinKP.TwistSelmer

variable {K : Type} [Field K] [NumberField K]

theorem zywina_lemma32 [DecidableEq (HeightOneSpectrum (𝓞 K))]
    (hR : RayClassPrimes) (hQR : QuadraticReciprocityK)
    (S0 S1 : Finset (HeightOneSpectrum (𝓞 K))) (hdisj : Disjoint S0 S1) {D : K} (hD0 : D ≠ 0)
    (hdy : ∀ v : HeightOneSpectrum (𝓞 K), (2 : 𝓞 K) ∈ v.asIdeal → v ∈ S0)
    (hD : ∀ v ∉ S0, v.valuation K D = 1) (F : Finset (HeightOneSpectrum (𝓞 K))) :
    ∃ (S2 : Finset (HeightOneSpectrum (𝓞 K))) (π₁ : 𝓞 K) (p₁ : HeightOneSpectrum (𝓞 K)),
      Disjoint (S0 ∪ S1) S2 ∧ (∀ p ∈ S2, p ∉ F) ∧
      (∀ p ∈ S2, ∃ π : 𝓞 K, p.asIdeal = Ideal.span {π}) ∧ (∀ p ∈ S2, IsLocSq p D) ∧
      (∀ Φ : ∀ v : HeightOneSpectrum (𝓞 K), Subgroup (SqCl (v.adicCompletion K)),
        Lemma31g S0 S1 Φ → GammaSurj (S0 ∪ S1 ∪ S2) (S0 ∪ S1) Φ) ∧
      p₁ ∈ S2 ∧ p₁.asIdeal = Ideal.span {π₁} ∧ (∀ v ∈ S0 ∪ S1, IsLocSq v (π₁ : K)) ∧
      ∀ w : InfinitePlace K, IsInfSq w (π₁ : K) := by
  classical
  set A := S0 ∪ S1 with hA
  have hS1odd : ∀ v ∈ S1, (2 : 𝓞 K) ∉ v.asIdeal := fun v hv h =>
    Finset.disjoint_left.1 hdisj (hdy v h) hv
  have hfin : ∀ v ∈ S1, Finite (SqCl (v.adicCompletion K)) := fun v hv =>
    Nat.finite_of_card_ne_zero (by rw [card_sqCl_odd v (hS1odd v hv)]; norm_num)

  have hrep : ∀ (v : HeightOneSpectrum (𝓞 K)) (c : SqCl (v.adicCompletion K)),
      ∃ u : (v.adicCompletion K)ˣ, Valued.v (u : v.adicCompletion K) = 1 ∧
        ((∃ u' : (v.adicCompletion K)ˣ, Valued.v (u' : v.adicCompletion K) = 1 ∧
          (QuotientGroup.mk u' : SqCl _) = c) → (QuotientGroup.mk u : SqCl _) = c) := by
    intro v c
    by_cases h : ∃ u' : (v.adicCompletion K)ˣ, Valued.v (u' : v.adicCompletion K) = 1 ∧
        (QuotientGroup.mk u' : SqCl _) = c
    · obtain ⟨u', hu', hc⟩ := h
      exact ⟨u', hu', fun _ => hc⟩
    · exact ⟨1, by simp, fun h' => absurd h' h⟩
  choose u hu1 huc using hrep

  have hpr : ∀ (v0 : HeightOneSpectrum (𝓞 K)) (c : SqCl (v0.adicCompletion K)),
      ∃ (π : 𝓞 K) (p : HeightOneSpectrum (𝓞 K)), p ∉ F ∧ p ∉ A ∧ p.asIdeal = Ideal.span {π} ∧
        (∀ q ∈ A, q ≠ v0 → IsLocSq q (π : K)) ∧
        IsSquare (algebraMap K (v0.adicCompletion K) (π : K) * ((u v0 c : v0.adicCompletion K))⁻¹) ∧
        ∀ w : InfinitePlace K, IsInfSq w (π : K) := by
    intro v0 c
    let t : ∀ q : HeightOneSpectrum (𝓞 K), (q.adicCompletion K)ˣ :=
      Function.update (fun q => (1 : (q.adicCompletion K)ˣ)) v0 (u v0 c)
    have ht : ∀ q, Valued.v (t q : q.adicCompletion K) = 1 := by
      intro q
      by_cases hq : q = v0
      · subst hq; simp only [t, Function.update_self]; exact hu1 q c
      · simp only [t, Function.update_of_ne hq, Units.val_one, map_one]
    obtain ⟨π, p, hpF, hp, hA', hw⟩ := hR K (insert v0 A) t 1 (fun q _ => ht q) (F ∪ insert v0 A)
    refine ⟨π, p, fun h => hpF (Finset.mem_union_left _ h),
      fun h => hpF (Finset.mem_union_right _ (Finset.mem_insert_of_mem h)), hp,
      fun q hq hqv => ?_, ?_, fun w => ?_⟩
    · have := hA' q (Finset.mem_insert_of_mem hq)
      simp only [t, Function.update_of_ne hqv, Units.val_one, inv_one, mul_one] at this
      exact this
    · have := hA' v0 (Finset.mem_insert_self _ _)
      simp only [t, Function.update_self] at this
      exact this
    · have := hw w
      simp only [Pi.one_apply, Units.val_one, inv_one, mul_one] at this
      exact this
  choose π p hpF hpA hpπ hploc hpv0 hpinf using hpr
  obtain ⟨π₁, p₁, hp₁F, hp₁, hp₁A, hp₁w⟩ := hR K A 1 1 (fun q _ => by simp) (F ∪ A)
  have hp₁loc : ∀ v ∈ A, IsLocSq v (π₁ : K) := fun v hv => by
    have := hp₁A v hv
    simp only [Pi.one_apply, Units.val_one, inv_one, mul_one] at this
    exact this
  have hp₁inf : ∀ w : InfinitePlace K, IsInfSq w (π₁ : K) := fun w => by
    have := hp₁w w
    simp only [Pi.one_apply, Units.val_one, inv_one, mul_one] at this
    exact this

  let S2 : Finset (HeightOneSpectrum (𝓞 K)) := insert p₁ (S1.attach.biUnion fun v0 =>
    haveI := hfin v0.1 v0.2
    (Set.finite_range fun c : SqCl ((v0 : HeightOneSpectrum (𝓞 K)).adicCompletion K) =>
      p v0 c).toFinset)
  have hmemS2 : ∀ v0 ∈ S1, ∀ c, p v0 c ∈ S2 := by
    intro v0 hv0 c
    refine Finset.mem_insert_of_mem (Finset.mem_biUnion.2 ⟨⟨v0, hv0⟩, Finset.mem_attach _ _, ?_⟩)
    rw [Set.Finite.mem_toFinset]
    exact ⟨c, rfl⟩
  have hS2cases : ∀ q ∈ S2, q = p₁ ∨ ∃ v0 ∈ S1, ∃ c, q = p v0 c := by
    intro q hq
    rcases Finset.mem_insert.1 hq with h | h
    · exact Or.inl h
    · obtain ⟨v0, _, hv⟩ := Finset.mem_biUnion.1 h
      rw [Set.Finite.mem_toFinset] at hv
      obtain ⟨c, rfl⟩ := hv
      exact Or.inr ⟨v0.1, v0.2, c, rfl⟩
  have hsplit : ∀ (π' : 𝓞 K) (p' : HeightOneSpectrum (𝓞 K)), p' ∉ A →
      p'.asIdeal = Ideal.span {π'} → (∀ v ∈ S0, IsLocSq v (π' : K)) →
      (∀ w : InfinitePlace K, IsInfSq w (π' : K)) → IsLocSq p' D :=
    fun π' p' hpA' hp' hl hi =>
      isLocSq_of_principal_prime hQR S0 A Finset.subset_union_left hD0 hdy hD hpA' hp' hl hi
  have hπne : ∀ v0 c, ((π v0 c : 𝓞 K) : K) ≠ 0 := fun v0 c => by
    rw [Ne, map_eq_zero_iff _ (FaithfulSMul.algebraMap_injective (𝓞 K) K)]
    exact prime_gen_ne_zero (hpπ v0 c)
  refine ⟨S2, π₁, p₁, ?_, ?_, ?_, ?_, ?_, Finset.mem_insert_self _ _, hp₁, hp₁loc, hp₁inf⟩
  · refine Finset.disjoint_right.2 fun q hq hqA => ?_
    rcases hS2cases q hq with rfl | ⟨v0, _, c, rfl⟩
    · exact hp₁F (Finset.mem_union_right _ hqA)
    · exact hpA v0 c hqA
  · intro q hq
    rcases hS2cases q hq with rfl | ⟨v0, _, c, rfl⟩
    · exact fun h => hp₁F (Finset.mem_union_left _ h)
    · exact hpF v0 c
  · intro q hq
    rcases hS2cases q hq with rfl | ⟨v0, _, c, rfl⟩
    · exact ⟨π₁, hp₁⟩
    · exact ⟨π v0 c, hpπ v0 c⟩
  · intro q hq
    rcases hS2cases q hq with rfl | ⟨v0, hv0, c, rfl⟩
    · exact hsplit π₁ q (fun h => hp₁F (Finset.mem_union_right _ h)) hp₁
        (fun v hv => hp₁loc v (Finset.mem_union_left _ hv)) hp₁inf
    · exact hsplit (π v0 c) (p v0 c) (hpA v0 c) (hpπ v0 c)
        (fun v hv => hploc v0 c v (Finset.mem_union_left _ hv)
          (fun h => Finset.disjoint_left.1 hdisj (h ▸ hv) hv0))
        (hpinf v0 c)
  · intro Φ hg x y
    obtain ⟨τ, hτ, z, hz1, h0, h1, hw⟩ := hg x y
    let g : S1 → SqCl K := fun v0 =>
      sqClass ((π v0 (QuotientGroup.mk (z v0)) : 𝓞 K) : K)
    have hgT : ∀ v0 : S1, g v0 ∈ selmerGroup (R := 𝓞 K) (K := K)
        (S := ((S0 ∪ S1 ∪ S2 : Finset _) : Set (HeightOneSpectrum (𝓞 K)))) (n := 2) :=
      fun v0 => sqClass_mem_selmer _ (hπne _ _) fun v hv =>
        val_prime_gen_ne (hpπ _ _) (fun h => hv (by
          rw [h]; exact Finset.mem_coe.2 (Finset.mem_union_right _ (hmemS2 v0.1 v0.2 _))))
    have hgloc : ∀ (v0 : S1) (q : HeightOneSpectrum (𝓞 K)), q ∈ A → q ≠ v0.1 →
        resSq (q.adicCompletion K) (g v0) = 1 := fun v0 q hq hne => by
      rw [resSq_sqClass, sqClass_eq_one_iff ((map_ne_zero _).2 (hπne _ _))]
      exact hploc v0 _ q hq hne
    have hgv0 : ∀ v0 : S1, resSq (v0.1.adicCompletion K) (g v0) =
        (QuotientGroup.mk (z v0) : SqCl _) := fun v0 => by
      rw [resSq_sqClass, sqClass_eq_mk_of_isSquare ((map_ne_zero _).2 (hπne _ _))
        (u v0 (QuotientGroup.mk (z v0))) (hpv0 v0 _)]
      exact huc v0 _ ⟨z v0, hz1 v0 v0.2, rfl⟩
    have hgw : ∀ (v0 : S1) (w : InfinitePlace K), resSq w.Completion (g v0) = 1 := fun v0 w => by
      rw [resSq_sqClass, sqClass_eq_one_iff ((map_ne_zero _).2 (hπne _ _))]
      exact hpinf v0 _ w
    refine ⟨τ * ∏ v0 ∈ S1.attach, g v0, ?_, fun q hq => ?_, fun w => ?_⟩
    · refine Subgroup.mul_mem _ (selmerGroup.monotone ?_ hτ)
        (Subgroup.prod_mem _ fun v0 _ => hgT v0)
      exact Finset.coe_subset.2 Finset.subset_union_left
    · rw [map_mul, map_prod]
      rcases Finset.mem_union.1 hq with hq0 | hq1
      · rw [Finset.prod_eq_one fun v0 _ => hgloc v0 q hq
          (fun h => Finset.disjoint_left.1 hdisj (h ▸ hq0) v0.2), mul_one]
        exact h0 q hq0
      · rw [Finset.prod_eq_single (⟨q, hq1⟩ : S1)
          (fun v0 _ hne => hgloc v0 q hq (fun h => hne (Subtype.ext h.symm)))
          (fun h => absurd (Finset.mem_attach _ _) h)]
        rw [hgv0 ⟨q, hq1⟩]
        exact h1 q hq1
    · rw [map_mul, map_prod, Finset.prod_eq_one fun v0 _ => hgw v0 w, mul_one]
      exact hw w

end ManinKP.ZywinaCount

namespace ManinKP.ZywinaCount

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField ManinKP.ZywinaPhiHat
  ManinKP.ZywinaRegions ManinKP.ZywinaSelmer ManinKP.ZywinaKill ManinKP.TwistSelmer

variable {K : Type} [Field K] [NumberField K]

theorem sqClass_prime_gen_ne_one {π : 𝓞 K} {p : HeightOneSpectrum (𝓞 K)}
    (hp : p.asIdeal = Ideal.span {π}) : sqClass ((π : 𝓞 K) : K) ≠ 1 := by
  have hπ0 : ((π : 𝓞 K) : K) ≠ 0 := by
    rw [Ne, map_eq_zero_iff _ (FaithfulSMul.algebraMap_injective (𝓞 K) K)]
    exact prime_gen_ne_zero hp
  rw [Ne, sqClass_eq_one_iff hπ0]
  rintro ⟨c, hc⟩
  apply adic_not_evenVal_of_exp_odd p (algebraMap K (p.adicCompletion K) (π : K)) (-1) (by decide)
    (by rw [adic_val_coe]; exact val_prime_gen_self hp)
  exact ⟨algebraMap K _ c, by rw [hc, map_mul, map_mul, sq]⟩

theorem sqClass_prime_gen_mem_Vd (T A : Finset (HeightOneSpectrum (𝓞 K)))
    (Φ : ∀ v : HeightOneSpectrum (𝓞 K), Subgroup (SqCl (v.adicCompletion K)))
    {π : 𝓞 K} {p : HeightOneSpectrum (𝓞 K)} (hp : p.asIdeal = Ideal.span {π}) (hpT : p ∈ T)
    (hloc : ∀ v ∈ A, IsLocSq v (π : K)) (hinf : ∀ w : InfinitePlace K, IsInfSq w (π : K)) :
    sqClass ((π : 𝓞 K) : K) ∈ Vd T A Φ := by
  have hπ0 : ((π : 𝓞 K) : K) ≠ 0 := by
    rw [Ne, map_eq_zero_iff _ (FaithfulSMul.algebraMap_injective (𝓞 K) K)]
    exact prime_gen_ne_zero hp
  refine Subgroup.mem_inf.2 ⟨sqClass_mem_selmer _ hπ0 fun v hv =>
    val_prime_gen_ne hp (fun h => hv (by rw [h]; exact hpT)), Subgroup.mem_inf.2 ⟨?_, ?_⟩⟩
  · refine Subgroup.mem_iInf.2 fun v => Subgroup.mem_iInf.2 fun hv => ?_
    rw [Subgroup.mem_comap, resSq_sqClass, (sqClass_eq_one_iff ((map_ne_zero _).2 hπ0)).2
      (hloc v hv)]
    exact (Φ v).one_mem
  · refine Subgroup.mem_iInf.2 fun w => ?_
    rw [Subgroup.mem_comap, resSq_sqClass, (sqClass_eq_one_iff ((map_ne_zero _).2 hπ0)).2
      (hinf w)]
    exact Subgroup.one_mem _

theorem zywina_lemma33 [DecidableEq (HeightOneSpectrum (𝓞 K))]
    (hR : RayClassPrimes) (hQR : QuadraticReciprocityK) (hDy : DyadicSquareClassCount)
    (S0 S1 : Finset (HeightOneSpectrum (𝓞 K))) (hdisj : Disjoint S0 S1) {D : K} (hD0 : D ≠ 0)
    (hdy : ∀ v : HeightOneSpectrum (𝓞 K), (2 : 𝓞 K) ∈ v.asIdeal → v ∈ S0)
    (hD : ∀ v ∉ S0, v.valuation K D = 1)
    (hPID : ∀ T : Finset (HeightOneSpectrum (𝓞 K)), S0 ⊆ T →
      Subsingleton (ClassGroup ((T : Set (HeightOneSpectrum (𝓞 K))).integer K)))
    (Φ₁ Φ_D : ∀ v : HeightOneSpectrum (𝓞 K), Subgroup (SqCl (v.adicCompletion K)))
    (hg₁ : Lemma31g S0 S1 Φ₁) (hg_D : Lemma31g S0 S1 Φ_D)
    (hf : ∏ v ∈ S0 ∪ S1, Nat.card (Φ₁ v) = ∏ v ∈ S0 ∪ S1, Nat.card (Φ_D v))
    (F : Finset (HeightOneSpectrum (𝓞 K))) :
    ∃ (S2 : Finset (HeightOneSpectrum (𝓞 K))) (π₁ : 𝓞 K) (p₁ : HeightOneSpectrum (𝓞 K)) (n : ℕ),
      Disjoint (S0 ∪ S1) S2 ∧ (∀ p ∈ S2, p ∉ F) ∧
      (∀ p ∈ S2, ∃ π : 𝓞 K, p.asIdeal = Ideal.span {π}) ∧ (∀ p ∈ S2, IsLocSq p D) ∧
      p₁ ∈ S2 ∧ p₁.asIdeal = Ideal.span {π₁} ∧ (∀ v ∈ S0 ∪ S1, IsLocSq v (π₁ : K)) ∧
      (∀ w : InfinitePlace K, IsInfSq w (π₁ : K)) ∧
      GammaSurj (S0 ∪ S1 ∪ S2) (S0 ∪ S1) Φ₁ ∧ GammaSurj (S0 ∪ S1 ∪ S2) (S0 ∪ S1) Φ_D ∧
      Lemma33Count (S0 ∪ S1) S2 (Vd (S0 ∪ S1 ∪ S2) (S0 ∪ S1) Φ₁) Φ₁ ∧
      Lemma33Count (S0 ∪ S1) S2 (Vd (S0 ∪ S1 ∪ S2) (S0 ∪ S1) Φ_D) Φ_D ∧
      Nat.card (Vd (S0 ∪ S1 ∪ S2) (S0 ∪ S1) Φ₁) = 2 ^ (n + 1) ∧
      Nat.card (Vd (S0 ∪ S1 ∪ S2) (S0 ∪ S1) Φ_D) = 2 ^ (n + 1) ∧
      sqClass ((π₁ : 𝓞 K) : K) ≠ 1 ∧
      sqClass ((π₁ : 𝓞 K) : K) ∈ Vd (S0 ∪ S1 ∪ S2) (S0 ∪ S1) Φ₁ ∧
      sqClass ((π₁ : 𝓞 K) : K) ∈ Vd (S0 ∪ S1 ∪ S2) (S0 ∪ S1) Φ_D := by
  obtain ⟨S2, π₁, p₁, hdisj2, hF, hprin, hsplit, hγ, hp₁S2, hp₁, hp₁loc, hp₁inf⟩ :=
    zywina_lemma32 hR hQR S0 S1 hdisj hD0 hdy hD F
  have hdy' : ∀ v : HeightOneSpectrum (𝓞 K), (2 : 𝓞 K) ∈ v.asIdeal → v ∈ S0 ∪ S1 :=
    fun v hv => Finset.mem_union_left _ (hdy v hv)
  haveI := hPID (S0 ∪ S1 ∪ S2) (fun v hv => Finset.mem_union_left _ (Finset.mem_union_left _ hv))
  have hγ₁ := hγ Φ₁ hg₁
  have hγ_D := hγ Φ_D hg_D
  have h33₁ := lemma33Count_of_gammaSurj hDy (S0 ∪ S1) S2 hdisj2 hdy' Φ₁ hγ₁
  have h33_D := lemma33Count_of_gammaSurj hDy (S0 ∪ S1) S2 hdisj2 hdy' Φ_D hγ_D
  have hp₁T : p₁ ∈ S0 ∪ S1 ∪ S2 := Finset.mem_union_right _ hp₁S2
  have hmem₁ := sqClass_prime_gen_mem_Vd (S0 ∪ S1 ∪ S2) (S0 ∪ S1) Φ₁ hp₁ hp₁T hp₁loc hp₁inf
  have hmem_D := sqClass_prime_gen_mem_Vd (S0 ∪ S1 ∪ S2) (S0 ∪ S1) Φ_D hp₁ hp₁T hp₁loc hp₁inf
  have hne := sqClass_prime_gen_ne_one hp₁
  obtain ⟨n, hn₁, hn_D⟩ := exists_card_Vd (S0 ∪ S1) S2 _ _ Φ₁ Φ_D h33₁ h33_D hf _ hne hmem₁
  exact ⟨S2, π₁, p₁, n, hdisj2, hF, hprin, hsplit, hp₁S2, hp₁, hp₁loc, hp₁inf, hγ₁, hγ_D,
    h33₁, h33_D, hn₁, hn_D, hne, hmem₁, hmem_D⟩

end ManinKP.ZywinaCount

end


-- ZywinaRegionsDyadicHensel
section
namespace ManinKP.ZywinaDyadic

open Filter Topology ManinKP.TauHilbert

section Newton

variable {L : Type*} [Field L] {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀]
  [hv : Valued L Γ₀]

lemma val_two_le_one : Valued.v (2 : L) ≤ 1 := by
  rw [show (2 : L) = 1 + 1 by norm_num]
  exact (Valuation.map_add _ _ _).trans (by simp)

lemma val_four_eq : Valued.v (4 : L) = Valued.v (2 : L) * Valued.v (2 : L) := by
  rw [← map_mul]; norm_num

lemma val_four_le_one : Valued.v (4 : L) ≤ 1 := by
  rw [val_four_eq]; exact mul_le_one' val_two_le_one val_two_le_one

lemma four_ne_zero_of_lt {t : L} (ht : Valued.v (t - 1) < Valued.v (4 : L)) : (4 : L) ≠ 0 := by
  intro h; rw [h, map_zero] at ht; exact absurd ht (not_lt_zero')

lemma two_ne_zero_of_lt {t : L} (ht : Valued.v (t - 1) < Valued.v (4 : L)) : (2 : L) ≠ 0 := by
  intro h; apply four_ne_zero_of_lt ht
  rw [show (4 : L) = 2 * 2 by norm_num, h, zero_mul]

lemma ratio_lt_one {t : L} (ht : Valued.v (t - 1) < Valued.v (4 : L)) :
    Valued.v ((t - 1) / 4) < 1 := by
  have h4 := four_ne_zero_of_lt ht
  rw [map_div₀]
  exact (div_lt_one₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 h4))).2 ht

lemma newton4_invariant {t : L} (ht : Valued.v (t - 1) < Valued.v (4 : L)) (n : ℕ) :
    Valued.v (newtonSqrt t n) = 1 ∧
      Valued.v ((newtonSqrt t n ^ 2 - t) / 4) ≤ Valued.v ((t - 1) / 4) ^ (n + 1) := by
  have h4 := four_ne_zero_of_lt ht
  have h2 := two_ne_zero_of_lt ht
  have hc := ratio_lt_one ht
  induction n with
  | zero =>
    refine ⟨by simp [newtonSqrt], ?_⟩
    simp only [newtonSqrt, one_pow, zero_add, pow_one]
    rw [show (1 - t) / 4 = -((t - 1) / 4) by ring, Valuation.map_neg]
  | succ n ih =>
    obtain ⟨hy, he⟩ := ih
    set y := newtonSqrt t n with hy_def
    have hy0 : y ≠ 0 := by intro h; rw [h, map_zero] at hy; exact zero_ne_one hy
    have hc1 : Valued.v ((t - 1) / 4) ^ (n + 1) ≤ Valued.v ((t - 1) / 4) := by
      calc Valued.v ((t - 1) / 4) ^ (n + 1) ≤ Valued.v ((t - 1) / 4) ^ 1 :=
            pow_le_pow_right_of_le_one' hc.le (by omega)
        _ = _ := pow_one _
    have hes : Valued.v ((y ^ 2 - t) / 4) < 1 := lt_of_le_of_lt (he.trans hc1) hc
    have hstep : newtonSqrt t (n + 1) - y = 2 * (-((y ^ 2 - t) / 4) / y) := by
      simp only [newtonSqrt, ← hy_def]; field_simp; ring
    have hstepv : Valued.v (newtonSqrt t (n + 1) - y) ≤ Valued.v ((y ^ 2 - t) / 4) := by
      rw [hstep, map_mul, map_div₀, Valuation.map_neg, hy, div_one]
      calc Valued.v (2 : L) * Valued.v ((y ^ 2 - t) / 4) ≤ 1 * Valued.v ((y ^ 2 - t) / 4) :=
            mul_le_mul_left val_two_le_one _
        _ = _ := one_mul _
    refine ⟨?_, ?_⟩
    · have : newtonSqrt t (n + 1) = y + (newtonSqrt t (n + 1) - y) := by ring
      rw [this, Valuation.map_add_eq_of_lt_left, hy]
      rw [hy]; exact lt_of_le_of_lt hstepv hes
    · have hid : (newtonSqrt t (n + 1) ^ 2 - t) / 4 = ((y ^ 2 - t) / 4) ^ 2 / y ^ 2 := by
        simp only [newtonSqrt, ← hy_def]; field_simp; ring
      rw [hid, map_div₀, map_pow, map_pow, hy, one_pow, div_one, pow_succ _ (n + 1), sq]
      exact mul_le_mul' he (he.trans hc1)

lemma newton4_step {t : L} (ht : Valued.v (t - 1) < Valued.v (4 : L)) (n : ℕ) :
    Valued.v (newtonSqrt t (n + 1) - newtonSqrt t n) ≤ Valued.v ((t - 1) / 4) ^ (n + 1) := by
  obtain ⟨hy, he⟩ := newton4_invariant ht n
  have hy0 : newtonSqrt t n ≠ 0 := by intro h; rw [h, map_zero] at hy; exact zero_ne_one hy
  have h4 := four_ne_zero_of_lt ht
  have h2 := two_ne_zero_of_lt ht
  have hstep : newtonSqrt t (n + 1) - newtonSqrt t n =
      2 * (-((newtonSqrt t n ^ 2 - t) / 4) / newtonSqrt t n) := by
    simp only [newtonSqrt]; field_simp; ring
  rw [hstep, map_mul, map_div₀, Valuation.map_neg, hy, div_one]
  calc Valued.v (2 : L) * Valued.v ((newtonSqrt t n ^ 2 - t) / 4)
      ≤ 1 * Valued.v ((newtonSqrt t n ^ 2 - t) / 4) := mul_le_mul_left val_two_le_one _
    _ ≤ _ := by rw [one_mul]; exact he

lemma newton4_telescope {t : L} (ht : Valued.v (t - 1) < Valued.v (4 : L))
    (N k : ℕ) : Valued.v (newtonSqrt t (N + k) - newtonSqrt t N) ≤
      Valued.v ((t - 1) / 4) ^ (N + 1) := by
  have hc := ratio_lt_one ht
  induction k with
  | zero => simp
  | succ k ih =>
    have hmono : Valued.v ((t - 1) / 4) ^ (N + k + 1) ≤ Valued.v ((t - 1) / 4) ^ (N + 1) :=
      pow_le_pow_right_of_le_one' hc.le (by omega)
    have : newtonSqrt t (N + (k + 1)) - newtonSqrt t N =
        (newtonSqrt t (N + k + 1) - newtonSqrt t (N + k)) +
          (newtonSqrt t (N + k) - newtonSqrt t N) := by
      rw [← add_assoc]; ring
    rw [this]
    exact (Valuation.map_add _ _ _).trans
      (max_le ((newton4_step ht (N + k)).trans hmono) ih)

lemma newton4_close {t : L} (ht : Valued.v (t - 1) < Valued.v (4 : L))
    {N m n : ℕ} (hm : N ≤ m) (hn : N ≤ n) :
    Valued.v (newtonSqrt t n - newtonSqrt t m) ≤ Valued.v ((t - 1) / 4) ^ (N + 1) := by
  obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le hm
  obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le hn
  have : newtonSqrt t (N + b) - newtonSqrt t (N + a) =
      (newtonSqrt t (N + b) - newtonSqrt t N) - (newtonSqrt t (N + a) - newtonSqrt t N) := by ring
  rw [this]
  exact (Valuation.map_sub _ _ _).trans
    (max_le (newton4_telescope ht N b) (newton4_telescope ht N a))

variable [MulArchimedean Γ₀]

lemma newton4_cauchy {t : L} (ht : Valued.v (t - 1) < Valued.v (4 : L)) :
    CauchySeq (newtonSqrt t) := by
  rw [(Valued.hasBasis_uniformity L Γ₀).cauchySeq_iff]
  intro γ _
  obtain ⟨N, hN⟩ := (eventually_pow_small (ratio_lt_one ht) γ).exists_forall_of_atTop
  refine ⟨N, fun m hm n hn => ?_⟩
  refine restrict_lt_of_le ?_ (hN (N + 1) (by omega))
  rw [map_pow]
  exact newton4_close ht hm hn

lemma newton4_sq_tendsto {t : L} (ht : Valued.v (t - 1) < Valued.v (4 : L)) :
    Tendsto (fun n => newtonSqrt t n ^ 2) atTop (𝓝 t) := by
  have h4 := four_ne_zero_of_lt ht
  have hc := ratio_lt_one ht
  have h0 : Tendsto (fun n => (newtonSqrt t n ^ 2 - t) / 4) atTop (𝓝 0) := by
    rw [(Valued.hasBasis_nhds_zero L Γ₀).tendsto_right_iff]
    intro γ _
    filter_upwards [eventually_pow_small hc γ] with n hn
    refine restrict_lt_of_le ?_ hn
    refine (newton4_invariant ht n).2.trans ?_
    rw [map_pow]
    exact pow_le_pow_right_of_le_one' hc.le (Nat.le_succ n)
  have h1 := (h0.const_mul 4).add_const t
  simp only [mul_zero, zero_add] at h1
  refine h1.congr fun n => ?_
  field_simp; ring

theorem isSquare_of_val_sub_one_lt_four [CompleteSpace L] [T2Space L] {t : L}
    (ht : Valued.v (t - 1) < Valued.v (4 : L)) : IsSquare t := by
  obtain ⟨s, hs⟩ := cauchySeq_tendsto_of_complete (newton4_cauchy ht)
  have h1 : Tendsto (fun n => newtonSqrt t n ^ 2) atTop (𝓝 (s ^ 2)) := hs.pow 2
  have := tendsto_nhds_unique h1 (newton4_sq_tendsto ht)
  exact ⟨s, by rw [← this, sq]⟩

end Newton

section NumberField

open IsDedekindDomain NumberField

variable {K : Type*} [Field K] [NumberField K] (v : HeightOneSpectrum (𝓞 K))

theorem adicCompletion_isSquare_of_close (t : v.adicCompletion K)
    (ht : Valued.v (t - 1) < Valued.v (4 : v.adicCompletion K)) : IsSquare t :=
  isSquare_of_val_sub_one_lt_four ht

end NumberField

end ManinKP.ZywinaDyadic

namespace ManinKP.ZywinaDyadic

open Filter Topology ManinKP.ZywinaPhiHat ManinKP.ZywinaRegions

section Close

variable {L : Type*} [Field L] {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀]
  [hv : Valued L Γ₀]

variable (L) in

def HenselFour : Prop := ∀ t : L, Valued.v (t - 1) < Valued.v (4 : L) → IsSquare t

lemma ne_zero_of_close {x y : L} (hx : x ≠ 0)
    (h : Valued.v (y - x) < Valued.v (4 : L) * Valued.v x) : y ≠ 0 := by
  rintro rfl
  rw [zero_sub, Valuation.map_neg] at h
  have : Valued.v (4 : L) * Valued.v x ≤ Valued.v x := by
    calc Valued.v (4 : L) * Valued.v x ≤ 1 * Valued.v x := mul_le_mul_left val_four_le_one _
      _ = _ := one_mul _
  exact absurd (lt_of_lt_of_le h this) (lt_irrefl _)

lemma isSquare_mul_of_close (hsq : HenselFour L) {x y : L} (hx : x ≠ 0)
    (h : Valued.v (y - x) < Valued.v (4 : L) * Valued.v x) : IsSquare (y * x) := by
  have hvx : 0 < Valued.v x := zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hx)
  have ht : Valued.v (y / x - 1) < Valued.v (4 : L) := by
    rw [show y / x - 1 = (y - x) / x by field_simp, map_div₀, div_lt_iff₀ hvx]
    exact h
  obtain ⟨s, hs⟩ := hsq _ ht
  exact ⟨s * x, by rw [show y * x = (y / x) * x ^ 2 by field_simp, hs]; ring⟩

lemma sqClass_eq_of_close (hsq : HenselFour L) {x y : L} (hx : x ≠ 0)
    (h : Valued.v (y - x) < Valued.v (4 : L) * Valued.v x) : sqClass y = sqClass x :=
  (sqClass_eq_iff (ne_zero_of_close hx h) hx).2 (isSquare_mul_of_close hsq hx h)

lemma ball_mem_nhds (x c : L) (hc : c ≠ 0) : {y | Valued.v (y - x) < Valued.v c} ∈ 𝓝 x := by
  have hc' : hv.v.restrict c ≠ 0 := by
    rw [Ne, Valuation.restrict_eq_zero_iff]; exact (Valuation.ne_zero_iff _).2 hc
  refine Valued.mem_nhds.2 ⟨Units.mk0 _ hc', fun y hy => ?_⟩
  simp only [Set.mem_setOf_eq, Units.val_mk0] at hy ⊢
  exact (Valuation.restrict_lt_iff _).1 hy

lemma sqClass_eventually_eq (hsq : HenselFour L) (h4 : (4 : L) ≠ 0) {x : L} (hx : x ≠ 0) :
    ∀ᶠ y in 𝓝 x, sqClass y = sqClass x := by
  filter_upwards [ball_mem_nhds x (4 * x) (mul_ne_zero h4 hx)] with y hy
  rw [map_mul] at hy
  exact sqClass_eq_of_close hsq hx hy

end Close

end ManinKP.ZywinaDyadic

namespace ManinKP.ZywinaDyadic

open Filter Topology ManinKP.ZywinaPhiHat ManinKP.ZywinaRegions
open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField

section Finite

variable {K : Type*} [Field K] [NumberField K] (v : HeightOneSpectrum (𝓞 K))

theorem henselFour_adic : HenselFour (v.adicCompletion K) :=
  fun t ht => adicCompletion_isSquare_of_close v t ht

theorem four_ne_zero_adic : (4 : v.adicCompletion K) ≠ 0 := by
  have : ((4 : K) : v.adicCompletion K) = 4 := by
    rw [← map_ofNat (algebraMap K (v.adicCompletion K)) 4]; rfl
  rw [← map_ofNat (algebraMap K (v.adicCompletion K)) 4]
  exact (map_ne_zero _).2 (by norm_num)

theorem exists_int_close_four (w : v.adicCompletion K) (hw : Valued.v w ≤ 1) :
    ∃ a : 𝓞 K, Valued.v (algebraMap (𝓞 K) (v.adicCompletion K) a - w) <
      Valued.v (4 : v.adicCompletion K) := by
  have h4 := four_ne_zero_adic v
  have hcl : w ∈ closure (Set.range (algebraMap K (v.adicCompletion K))) := by
    rw [(denseRange_algebraMap K v).closure_range]; trivial
  obtain ⟨_, hk, ⟨k, rfl⟩⟩ :=
    mem_closure_iff_nhds.1 hcl _ (ball_mem_nhds w 4 h4)
  simp only [Set.mem_setOf_eq] at hk
  have hk1 : v.valuation K k ≤ 1 := by
    rw [← val_algebraMap]
    have : algebraMap K (v.adicCompletion K) k = w + (algebraMap K _ k - w) := by ring
    rw [this]
    exact (Valuation.map_add _ _ _).trans (max_le hw (hk.le.trans val_four_le_one))
  have h4K : v.valuation K 4 ≠ 0 := by
    rw [Ne, Valuation.zero_iff]; norm_num
  obtain ⟨a, ha⟩ := exists_valuation_sub_lt_of_integer (R := 𝓞 K) v hk1 (Units.mk0 _ h4K)
  refine ⟨a, ?_⟩
  have e : algebraMap (𝓞 K) (v.adicCompletion K) a - w =
      algebraMap K (v.adicCompletion K) (algebraMap (𝓞 K) K a - k) +
        (algebraMap K _ k - w) := by
    rw [map_sub, ← IsScalarTower.algebraMap_apply]; ring
  have hv4 : Valued.v (4 : v.adicCompletion K) = v.valuation K 4 := by
    rw [← val_algebraMap]; congr 1; exact (map_ofNat (algebraMap K (v.adicCompletion K)) 4).symm
  rw [e]
  refine lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt ?_ hk)
  rw [val_algebraMap, hv4]
  simpa using ha

theorem finite_sqCl : Finite (SqCl (v.adicCompletion K)) := by
  classical
  set F := v.adicCompletion K
  have hsq := henselFour_adic v
  have h4 := four_ne_zero_adic v
  obtain ⟨π₀, hπ₀⟩ := v.valuation_exists_uniformizer' K
  have hπ0 : (π₀ : 𝓞 K) ≠ 0 := by
    rintro rfl; simp at hπ₀; exact WithZero.exp_ne_zero hπ₀.symm
  set ι := algebraMap (𝓞 K) F
  have hιπ : Valued.v (ι π₀) = WithZero.exp (-1) := by
    rw [IsScalarTower.algebraMap_apply (𝓞 K) K F, val_algebraMap]; exact hπ₀
  set π : F := ι π₀
  have hπF : π ≠ 0 := fun h => by rw [h, map_zero] at hιπ; exact WithZero.zero_ne_coe hιπ
  set J : Ideal (𝓞 K) := Ideal.span {4 * π₀}
  have hJ : J ≠ ⊥ := by
    rw [Ne, Ideal.span_singleton_eq_bot]; exact mul_ne_zero (by norm_num) hπ0
  haveI : Finite (𝓞 K ⧸ J) := Ideal.finiteQuotientOfFreeOfNeBot J hJ

  have hsmall : ∀ z ∈ J, Valued.v (ι z) < Valued.v (4 : F) := by
    intro z hz
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.1 hz
    have e4 : ι (c * (4 * π₀)) = ι c * (4 * π) := by rw [map_mul, map_mul, map_ofNat]
    rw [e4, map_mul, map_mul, hιπ]
    have hc : Valued.v (ι c) ≤ 1 := by
      rw [val_algebraMap_int]; exact v.intValuation_le_one c
    have h4v : 0 < Valued.v (4 : F) := zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 h4)
    calc Valued.v (ι c) * (Valued.v (4 : F) * WithZero.exp (-1))
        ≤ 1 * (Valued.v (4 : F) * WithZero.exp (-1)) := mul_le_mul_left hc _
      _ = Valued.v (4 : F) * WithZero.exp (-1) := one_mul _
      _ < Valued.v (4 : F) * 1 := by
          refine mul_lt_mul_of_pos_left ?_ h4v
          rw [← WithZero.exp_zero, WithZero.exp_lt_exp]; norm_num
      _ = Valued.v (4 : F) := mul_one _
  let g : (𝓞 K ⧸ J) × Bool → SqCl F := fun qb =>
    sqClass (ι (Quotient.out qb.1) * (if qb.2 then π else 1))
  refine Finite.of_surjective g ?_
  intro c
  obtain ⟨x, hx, rfl⟩ := sqClass_surjective c
  have hvx : Valued.v x ≠ 0 := (Valuation.ne_zero_iff _).2 hx
  set k : ℤ := WithZero.log (Valued.v x)
  have hk : Valued.v x = WithZero.exp k := (WithZero.exp_log hvx).symm
  obtain ⟨u, hu⟩ : ∃ u : F, u = x * π ^ k := ⟨_, rfl⟩
  have hu1 : Valued.v u = 1 := by
    rw [hu, map_mul, map_zpow₀, hιπ, hk, ← WithZero.exp_zsmul, ← WithZero.exp_add]
    rw [← WithZero.exp_zero]; congr 1; simp
  have hu0 : u ≠ 0 := fun h => by rw [h, map_zero] at hu1; exact zero_ne_one hu1
  obtain ⟨a, ha⟩ := exists_int_close_four v u hu1.le
  set q : 𝓞 K ⧸ J := Ideal.Quotient.mk J a
  have hqa : Quotient.out q - a ∈ J := by
    rw [← Ideal.Quotient.eq]
    exact Quotient.out_eq q
  have hclose : Valued.v (ι (Quotient.out q) - u) < Valued.v (4 : F) * Valued.v u := by
    rw [hu1, mul_one]
    have : ι (Quotient.out q) - u = ι (Quotient.out q - a) + (ι a - u) := by
      rw [map_sub]; ring
    rw [this]
    exact lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt (hsmall _ hqa) ha)
  have hq0 := ne_zero_of_close hu0 hclose
  have hcls : sqClass (ι (Quotient.out q)) = sqClass u := sqClass_eq_of_close hsq hu0 hclose
  have hxu : x = u * π ^ (-k) := by
    rw [hu, mul_assoc, ← zpow_add₀ hπF, add_neg_cancel, zpow_zero, mul_one]
  have hev : ∀ (y : F) (n : ℤ), y ≠ 0 → sqClass (y * π ^ (2 * n)) = sqClass y := by
    intro y n hy
    rw [mul_comm (2 : ℤ) n, zpow_mul, zpow_two, ← sq]
    exact sqClass_mul_sq hy (zpow_ne_zero _ hπF)
  obtain ⟨m, hm | hm⟩ := Int.even_or_odd' k
  · refine ⟨(q, false), ?_⟩
    simp only [g, Bool.false_eq_true, ↓reduceIte, mul_one]
    rw [hcls, hxu, hm, show -(2 * m) = 2 * (-m) by ring, hev u _ hu0]
  · refine ⟨(q, true), ?_⟩
    simp only [g, ↓reduceIte]
    rw [sqClass_mul hq0 hπF, hcls, ← sqClass_mul hu0 hπF, hxu, hm,
      show -(2 * m + 1) = 1 + 2 * (-m - 1) by ring, zpow_add₀ hπF, zpow_one, ← mul_assoc,
      hev _ _ (mul_ne_zero hu0 hπF)]

end Finite

end ManinKP.ZywinaDyadic

end

-- ZywinaRegionsDyadicConst
section
namespace ManinKP.ZywinaDyadic

open Filter Topology ManinKP.ZywinaPhiHat ManinKP.ZywinaRegions

section Const

variable {L : Type*} [Field L] {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀]
  [hv : Valued L Γ₀]

lemma lmul_le {a b : Γ₀} (h : a ≤ b) (c : Γ₀) : c * a ≤ c * b := by
  rw [mul_comm c a, mul_comm c b]; exact mul_le_mul_left h c

lemma mem_kummerSet_of_isSquare {α β x : L} (hx : x ≠ 0)
    (h : IsSquare (x * (x ^ 2 + α * x + β))) : sqClass x ∈ kummerSet α β := by
  obtain ⟨y, hy⟩ := h
  exact Or.inr ⟨x, y, hx, by rw [sq y, ← hy]; ring, rfl⟩

lemma isSquare_of_isSquare_mul {a b : L} (hb : b ≠ 0) (hab : IsSquare (a * b))
    (hb' : IsSquare b) : IsSquare a := by
  obtain ⟨s, hs⟩ := hab
  obtain ⟨t, ht⟩ := hb'
  have ht0 : t ≠ 0 := by rintro rfl; simp at ht; exact hb ht
  exact ⟨s / t, by rw [show a = a * b / b by field_simp, hs, ht]; field_simp⟩

lemma exists_lower_bound (hsq : HenselFour L) (h4 : (4 : L) ≠ 0) {α₀ β₀ : L} (hβ₀ : β₀ ≠ 0)
    (hΔ₀ : α₀ ^ 2 - 4 * β₀ ≠ 0) (H : Subgroup (SqCl L)) (hH : kummerSet α₀ β₀ ⊆ H) :
    ∃ c : L, c ≠ 0 ∧ ∀ x : L, x ≠ 0 → sqClass x ∉ H → Valued.v c ≤ Valued.v (x ^ 2 + α₀ * x + β₀) := by
  have h2 : (2 : L) ≠ 0 := by
    intro h; apply h4; rw [show (4 : L) = 2 * 2 by norm_num, h, zero_mul]
  have hv4 : 0 < Valued.v (4 : L) := zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 h4)
  by_cases hsqΔ : IsSquare (α₀ ^ 2 - 4 * β₀)
  · obtain ⟨δ, hδ⟩ := hsqΔ
    set r₁ := (-α₀ + δ) / 2
    set r₂ := (-α₀ - δ) / 2
    have hq : ∀ x : L, x ^ 2 + α₀ * x + β₀ = (x - r₁) * (x - r₂) := by
      intro x
      have : β₀ = (α₀ ^ 2 - δ * δ) / 4 := by rw [← hδ]; field_simp; ring
      rw [this]; simp only [r₁, r₂]; field_simp; ring
    have hprod : r₁ * r₂ = β₀ := by
      have := hq 0; simp at this; linear_combination -this
    have hr₁ : r₁ ≠ 0 := by rintro h; rw [h, zero_mul] at hprod; exact hβ₀ hprod.symm
    have hr₂ : r₂ ≠ 0 := by rintro h; rw [h, mul_zero] at hprod; exact hβ₀ hprod.symm
    have hroot : ∀ r : L, r ≠ 0 → r ^ 2 + α₀ * r + β₀ = 0 → sqClass r ∈ H := by
      intro r hr h0
      exact hH (mem_kummerSet_of_isSquare hr ⟨0, by rw [h0]; ring⟩)
    have hr₁H := hroot r₁ hr₁ (by rw [hq]; ring)
    have hr₂H := hroot r₂ hr₂ (by rw [hq]; ring)
    refine ⟨4 * r₁ * (4 * r₂), mul_ne_zero (mul_ne_zero h4 hr₁) (mul_ne_zero h4 hr₂), ?_⟩
    intro x hx hxH
    have hfar : ∀ r : L, r ≠ 0 → sqClass r ∈ H → Valued.v (4 * r) ≤ Valued.v (x - r) := by
      intro r hr hrH
      by_contra hlt
      push_neg at hlt
      rw [map_mul] at hlt
      have := sqClass_eq_of_close hsq hr hlt
      exact hxH (this ▸ hrH)
    rw [hq, map_mul, map_mul _ (x - r₁)]
    exact mul_le_mul' (hfar r₁ hr₁ hr₁H) (hfar r₂ hr₂ hr₂H)
  · refine ⟨α₀ ^ 2 - 4 * β₀, hΔ₀, fun x _ _ => ?_⟩
    by_contra hlt
    push_neg at hlt
    set z := (2 * x + α₀) ^ 2
    have hz : z - (α₀ ^ 2 - 4 * β₀) = 4 * (x ^ 2 + α₀ * x + β₀) := by simp only [z]; ring
    have hclose : Valued.v (z - (α₀ ^ 2 - 4 * β₀)) <
        Valued.v (4 : L) * Valued.v (α₀ ^ 2 - 4 * β₀) := by
      rw [hz, map_mul]; exact mul_lt_mul_of_pos_left hlt hv4
    have hz0 := ne_zero_of_close hΔ₀ hclose
    have hzsq := isSquare_mul_of_close hsq hΔ₀ hclose
    rw [mul_comm] at hzsq
    exact hsqΔ (isSquare_of_isSquare_mul hz0 hzsq ⟨2 * x + α₀, sq _⟩)

lemma exists_lower_bound' (hsq : HenselFour L) (h4 : (4 : L) ≠ 0) {α₀ β₀ : L} (hβ₀ : β₀ ≠ 0)
    (hΔ₀ : α₀ ^ 2 - 4 * β₀ ≠ 0) (H : Subgroup (SqCl L)) (hH : kummerSet α₀ β₀ ⊆ H) :
    ∃ c : L, c ≠ 0 ∧ ∀ x : L, x ≠ 0 → sqClass x ∉ H →
      Valued.v c ≤ Valued.v (x ^ 2 + α₀ * x + β₀) ∧
        Valued.v c * Valued.v x ^ 2 ≤ Valued.v (x ^ 2 + α₀ * x + β₀) := by
  obtain ⟨c₁, hc₁, hb⟩ := exists_lower_bound hsq h4 hβ₀ hΔ₀ H hH

  obtain ⟨c₂, hc₂0, hc₂1, hc₂b⟩ : ∃ c₂ : L, c₂ ≠ 0 ∧ Valued.v c₂ ≤ 1 ∧ Valued.v c₂ ≤ Valued.v c₁ := by
    by_cases h : Valued.v c₁ ≤ 1
    · exact ⟨c₁, hc₁, h, le_rfl⟩
    · push_neg at h; exact ⟨1, one_ne_zero, by simp, by simpa using h.le⟩

  obtain ⟨w, hw0, hw1, hwα, hwβ⟩ : ∃ w : L, w ≠ 0 ∧ 1 ≤ Valued.v w ∧ Valued.v α₀ ≤ Valued.v w ∧
      Valued.v β₀ ≤ Valued.v w := by
    obtain ⟨w₁, hw₁0, hw₁1, hw₁α⟩ : ∃ w₁ : L, w₁ ≠ 0 ∧ 1 ≤ Valued.v w₁ ∧ Valued.v α₀ ≤ Valued.v w₁ := by
      by_cases h : Valued.v α₀ ≤ 1
      · exact ⟨1, one_ne_zero, by simp, by simpa using h⟩
      · push_neg at h
        exact ⟨α₀, fun h0 => by rw [h0, map_zero] at h; exact absurd h (not_lt_zero'), h.le, le_rfl⟩
    by_cases h : Valued.v β₀ ≤ Valued.v w₁
    · exact ⟨w₁, hw₁0, hw₁1, hw₁α, h⟩
    · push_neg at h
      exact ⟨β₀, hβ₀, hw₁1.trans h.le, hw₁α.trans h.le, le_rfl⟩
  have hvw0 : Valued.v w ≠ 0 := (Valuation.ne_zero_iff _).2 hw0
  refine ⟨c₂ / w ^ 2, div_ne_zero hc₂0 (pow_ne_zero 2 hw0), fun x hx hxH => ?_⟩
  have hbx := hb x hx hxH
  have hcw : Valued.v (c₂ / w ^ 2) * Valued.v w ^ 2 = Valued.v c₂ := by
    rw [map_div₀, map_pow, div_mul_cancel₀ _ (pow_ne_zero 2 hvw0)]
  have hw2 : 1 ≤ Valued.v w ^ 2 := one_le_pow₀ hw1
  have hcle : Valued.v (c₂ / w ^ 2) ≤ Valued.v c₂ := by
    rw [← hcw]; exact le_mul_of_one_le_right' hw2
  refine ⟨hcle.trans (hc₂b.trans hbx), ?_⟩
  by_cases hxw : Valued.v x ≤ Valued.v w
  · calc Valued.v (c₂ / w ^ 2) * Valued.v x ^ 2 ≤ Valued.v (c₂ / w ^ 2) * Valued.v w ^ 2 :=
          lmul_le (pow_le_pow_left₀ zero_le' hxw 2) _
      _ = Valued.v c₂ := hcw
      _ ≤ _ := hc₂b.trans hbx
  · push_neg at hxw
    have hx1 : 1 < Valued.v x := lt_of_le_of_lt hw1 hxw
    have hvx0 : 0 < Valued.v x := lt_trans zero_lt_one hx1
    have hlt : Valued.v (α₀ * x + β₀) < Valued.v (x ^ 2) := by
      refine lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt ?_ ?_)
      · rw [map_mul, map_pow, sq]
        exact mul_lt_mul_of_pos_right (lt_of_le_of_lt hwα hxw) hvx0
      · rw [map_pow, sq]
        calc Valued.v β₀ ≤ Valued.v w := hwβ
          _ < Valued.v x := hxw
          _ = 1 * Valued.v x := (one_mul _).symm
          _ ≤ Valued.v x * Valued.v x := mul_le_mul_left hx1.le _
    have heq : Valued.v (x ^ 2 + α₀ * x + β₀) = Valued.v x ^ 2 := by
      rw [add_assoc, Valuation.map_add_eq_of_lt_left _ hlt, map_pow]
    rw [heq]
    calc Valued.v (c₂ / w ^ 2) * Valued.v x ^ 2 ≤ 1 * Valued.v x ^ 2 :=
          mul_le_mul_left (hcle.trans hc₂1) _
      _ = _ := one_mul _

end Const

end ManinKP.ZywinaDyadic

namespace ManinKP.ZywinaDyadic

open Filter Topology ManinKP.ZywinaPhiHat ManinKP.ZywinaRegions

section Const2

variable {L : Type*} [Field L] {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀]
  [hv : Valued L Γ₀]

lemma eventually_fst_close (p₀ : L × L) {c : L} (hc : c ≠ 0) :
    ∀ᶠ p : L × L in 𝓝 p₀, Valued.v (p.1 - p₀.1) < Valued.v c :=
  (continuous_fst.tendsto p₀).eventually (ball_mem_nhds p₀.1 c hc)

lemma eventually_snd_close (p₀ : L × L) {c : L} (hc : c ≠ 0) :
    ∀ᶠ p : L × L in 𝓝 p₀, Valued.v (p.2 - p₀.2) < Valued.v c :=
  (continuous_snd.tendsto p₀).eventually (ball_mem_nhds p₀.2 c hc)

lemma isSquare_of_close_quad (hsq : HenselFour L) {x q q₀ : L} (hq₀ : q₀ ≠ 0)
    (hclose : Valued.v (q - q₀) < Valued.v (4 : L) * Valued.v q₀) (h : IsSquare (x * q₀)) :
    IsSquare (x * q) := by
  have hq := ne_zero_of_close hq₀ hclose
  obtain ⟨s, hs⟩ := isSquare_mul_of_close hsq hq₀ hclose
  obtain ⟨y, hy⟩ := h
  exact ⟨y * s / q₀, by
    rw [show x * q = (x * q₀) * (q * q₀) / q₀ ^ 2 by field_simp, hy, hs]; field_simp⟩

theorem kummerSet_eventually_subset (hsq : HenselFour L) (h4 : (4 : L) ≠ 0) {α₀ β₀ : L}
    (hβ₀ : β₀ ≠ 0) (hΔ₀ : α₀ ^ 2 - 4 * β₀ ≠ 0) (H : Subgroup (SqCl L))
    (hH : kummerSet α₀ β₀ ⊆ H) :
    ∀ᶠ p : L × L in 𝓝 (α₀, β₀), kummerSet p.1 p.2 ⊆ H := by
  obtain ⟨c, hc0, hb⟩ := exists_lower_bound' hsq h4 hβ₀ hΔ₀ H hH
  have hv4 : 0 < Valued.v (4 : L) := zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 h4)
  filter_upwards [eventually_fst_close (α₀, β₀) (mul_ne_zero h4 hc0),
    eventually_snd_close (α₀, β₀) (mul_ne_zero h4 hc0),
    eventually_snd_close (α₀, β₀) (mul_ne_zero h4 hβ₀)] with p h1 h2 h3
  obtain ⟨α, β⟩ := p
  simp only at h1 h2 h3 ⊢
  rw [map_mul] at h1 h2 h3
  rintro _ (rfl | ⟨x, y, hx, hxy, rfl⟩)
  · rw [sqClass_eq_of_close hsq hβ₀ h3]; exact hH (Or.inl rfl)
  · by_contra hxH
    obtain ⟨hb1, hb2⟩ := hb x hx hxH
    have hq₀ : x ^ 2 + α₀ * x + β₀ ≠ 0 := by
      intro h0; rw [h0, map_zero] at hb1
      exact hc0 ((Valuation.zero_iff _).1 (le_antisymm hb1 zero_le'))
    have hE : Valued.v ((x ^ 2 + α * x + β) - (x ^ 2 + α₀ * x + β₀)) <
        Valued.v (4 : L) * Valued.v (x ^ 2 + α₀ * x + β₀) := by
      rw [show (x ^ 2 + α * x + β) - (x ^ 2 + α₀ * x + β₀) = (α - α₀) * x + (β - β₀) by ring]
      refine lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt ?_ ?_)
      · rw [map_mul]
        by_cases hx1 : Valued.v x ≤ 1
        · calc Valued.v (α - α₀) * Valued.v x ≤ Valued.v (α - α₀) * 1 := lmul_le hx1 _
            _ = Valued.v (α - α₀) := mul_one _
            _ < Valued.v (4 : L) * Valued.v c := h1
            _ ≤ _ := lmul_le hb1 _
        · push_neg at hx1
          have hvx : 0 < Valued.v x ^ 2 := pow_pos (lt_trans zero_lt_one hx1) 2
          calc Valued.v (α - α₀) * Valued.v x ≤ Valued.v (α - α₀) * Valued.v x ^ 2 := by
                refine lmul_le ?_ _
                rw [sq]; exact le_mul_of_one_le_left' hx1.le
            _ < Valued.v (4 : L) * Valued.v c * Valued.v x ^ 2 := mul_lt_mul_of_pos_right h1 hvx
            _ ≤ _ := by rw [mul_assoc]; exact lmul_le hb2 _
      · exact lt_of_lt_of_le h2 (lmul_le hb1 _)
    have hsq₁ : IsSquare (x * (x ^ 2 + α * x + β)) := ⟨y, by rw [← sq, hxy]; ring⟩

    have hE' : Valued.v ((x ^ 2 + α₀ * x + β₀) - (x ^ 2 + α * x + β)) <
        Valued.v (4 : L) * Valued.v (x ^ 2 + α * x + β) := by
      have hq := ne_zero_of_close hq₀ hE
      have hval : Valued.v (x ^ 2 + α * x + β) = Valued.v (x ^ 2 + α₀ * x + β₀) := by
        have : x ^ 2 + α * x + β = (x ^ 2 + α₀ * x + β₀) +
            ((x ^ 2 + α * x + β) - (x ^ 2 + α₀ * x + β₀)) := by ring
        rw [this, Valuation.map_add_eq_of_lt_left]
        exact lt_of_lt_of_le hE (by
          calc Valued.v (4 : L) * Valued.v (x ^ 2 + α₀ * x + β₀)
              ≤ 1 * Valued.v (x ^ 2 + α₀ * x + β₀) := mul_le_mul_left val_four_le_one _
            _ = _ := one_mul _)
      rw [hval, ← Valuation.map_neg, neg_sub]; exact hE
    have hq := ne_zero_of_close hq₀ hE
    exact hxH (hH (mem_kummerSet_of_isSquare hx (isSquare_of_close_quad hsq hq hE' hsq₁)))

end Const2

end ManinKP.ZywinaDyadic

namespace ManinKP.ZywinaDyadic

open Filter Topology ManinKP.ZywinaPhiHat ManinKP.ZywinaRegions

section Const3

variable {L : Type*} [Field L] {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀]
  [hv : Valued L Γ₀]

lemma kummerSet_nontors_eventually (hsq : HenselFour L) (h4 : (4 : L) ≠ 0) {α₀ β₀ x : L}
    (hx : x ≠ 0) (hq₀ : x ^ 2 + α₀ * x + β₀ ≠ 0) (h : IsSquare (x * (x ^ 2 + α₀ * x + β₀))) :
    ∀ᶠ p : L × L in 𝓝 (α₀, β₀), sqClass x ∈ kummerSet p.1 p.2 := by
  have hc : 4 * (x ^ 2 + α₀ * x + β₀) ≠ 0 := mul_ne_zero h4 hq₀
  filter_upwards [eventually_fst_close (α₀, β₀) (div_ne_zero hc hx),
    eventually_snd_close (α₀, β₀) hc] with p h1 h2
  obtain ⟨α, β⟩ := p
  simp only at h1 h2 ⊢
  have hvx : 0 < Valued.v x := zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hx)
  have hE : Valued.v ((x ^ 2 + α * x + β) - (x ^ 2 + α₀ * x + β₀)) <
      Valued.v (4 : L) * Valued.v (x ^ 2 + α₀ * x + β₀) := by
    rw [show (x ^ 2 + α * x + β) - (x ^ 2 + α₀ * x + β₀) = (α - α₀) * x + (β - β₀) by ring,
      ← map_mul]
    refine lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt ?_ h2)
    rw [map_mul]
    calc Valued.v (α - α₀) * Valued.v x < Valued.v (4 * (x ^ 2 + α₀ * x + β₀) / x) * Valued.v x :=
          mul_lt_mul_of_pos_right h1 hvx
      _ = _ := by rw [map_div₀, div_mul_cancel₀ _ hvx.ne']
  exact mem_kummerSet_of_isSquare hx (isSquare_of_close_quad hsq hq₀ hE h)

lemma exists_nontors_of_root [MulArchimedean Γ₀] (hsq : HenselFour L) (h4 : (4 : L) ≠ 0)
    (hϖ : ∃ ϖ : L, ϖ ≠ 0 ∧ Valued.v ϖ < 1) {α₀ β₀ x : L} (hx : x ≠ 0)
    (hroot : x ^ 2 + α₀ * x + β₀ = 0) (hΔ₀ : α₀ ^ 2 - 4 * β₀ ≠ 0) :
    ∃ x₁ : L, x₁ ≠ 0 ∧ x₁ ^ 2 + α₀ * x₁ + β₀ ≠ 0 ∧ IsSquare (x₁ * (x₁ ^ 2 + α₀ * x₁ + β₀)) ∧
      sqClass x₁ = sqClass x := by
  obtain ⟨ϖ, hϖ0, hϖ1⟩ := hϖ
  set A := 2 * x + α₀
  have hA : A ≠ 0 := by
    intro h0; apply hΔ₀
    have : A ^ 2 = 4 * (x ^ 2 + α₀ * x + β₀) + (α₀ ^ 2 - 4 * β₀) := by simp only [A]; ring
    rw [h0, hroot] at this; linear_combination -this
  have hz : Tendsto (fun n : ℕ => ϖ ^ n) atTop (𝓝 0) := Valued.tendsto_zero_pow_of_v_lt_one hϖ1
  have hz2 := hz.pow 2
  rw [zero_pow two_ne_zero] at hz2
  have hε : Tendsto (fun n : ℕ => A * (ϖ ^ n) ^ 2) atTop (𝓝 0) := by
    simpa using hz2.const_mul A
  have hG : Tendsto (fun n : ℕ => (1 + A * (ϖ ^ n) ^ 2) * (1 + x * (ϖ ^ n) ^ 2) - 1) atTop
      (𝓝 0) := by
    have := (((hz2.const_mul A).const_add 1).mul ((hz2.const_mul x).const_add 1)).sub_const 1
    simpa using this
  have hball := ball_mem_nhds (0 : L) 4 h4
  obtain ⟨n, hn1, hn2⟩ := ((hε.eventually hball).and (hG.eventually hball)).exists
  simp only [Set.mem_setOf_eq, sub_zero] at hn1 hn2
  set z := ϖ ^ n
  have hz0 : z ≠ 0 := pow_ne_zero _ hϖ0
  have h1v : Valued.v (1 : L) = 1 := map_one _

  have hcl1 : Valued.v ((1 + A * z ^ 2) - 1) < Valued.v (4 : L) * Valued.v (1 : L) := by
    rw [h1v, mul_one, add_sub_cancel_left]; exact hn1
  have hε0 := ne_zero_of_close one_ne_zero hcl1
  have hεsq : IsSquare (1 + A * z ^ 2) := by
    have := isSquare_mul_of_close hsq one_ne_zero hcl1; rwa [mul_one] at this
  have hcl2 : Valued.v ((1 + A * z ^ 2) * (1 + x * z ^ 2) - 1) <
      Valued.v (4 : L) * Valued.v (1 : L) := by rw [h1v, mul_one]; exact hn2
  have hG0 := ne_zero_of_close one_ne_zero hcl2
  have hGsq : IsSquare ((1 + A * z ^ 2) * (1 + x * z ^ 2)) := by
    have := isSquare_mul_of_close hsq one_ne_zero hcl2; rwa [mul_one] at this
  have hxz0 : 1 + x * z ^ 2 ≠ 0 := fun h0 => hG0 (by rw [h0, mul_zero])
  refine ⟨x * (1 + A * z ^ 2), mul_ne_zero hx hε0, ?_, ?_, ?_⟩
  · have e : (x * (1 + A * z ^ 2)) ^ 2 + α₀ * (x * (1 + A * z ^ 2)) + β₀ =
        x * A ^ 2 * z ^ 2 * (1 + x * z ^ 2) := by
      simp only [A]; linear_combination (1 + (2 * x + α₀) * z ^ 2) ^ 2 * 0 + hroot
    rw [e]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero hx (pow_ne_zero 2 hA)) (pow_ne_zero 2 hz0)) hxz0
  · have e : x * (1 + A * z ^ 2) * ((x * (1 + A * z ^ 2)) ^ 2 + α₀ * (x * (1 + A * z ^ 2)) + β₀) =
        (x * A * z) ^ 2 * ((1 + A * z ^ 2) * (1 + x * z ^ 2)) := by
      simp only [A]; linear_combination x * (1 + (2 * x + α₀) * z ^ 2) * hroot
    rw [e]
    obtain ⟨s, hs⟩ := hGsq
    exact ⟨x * A * z * s, by rw [hs]; ring⟩
  · rw [sqClass_mul hx hε0, (sqClass_eq_one_iff hε0).2 hεsq, mul_one]

lemma kummerSet_eventually_mem [MulArchimedean Γ₀] (hsq : HenselFour L) (h4 : (4 : L) ≠ 0)
    (hϖ : ∃ ϖ : L, ϖ ≠ 0 ∧ Valued.v ϖ < 1) {α₀ β₀ : L} (hβ₀ : β₀ ≠ 0)
    (hΔ₀ : α₀ ^ 2 - 4 * β₀ ≠ 0) {c : SqCl L} (hc : c ∈ kummerSet α₀ β₀) :
    ∀ᶠ p : L × L in 𝓝 (α₀, β₀), c ∈ kummerSet p.1 p.2 := by
  rcases hc with rfl | ⟨x, y, hx, hxy, rfl⟩
  · filter_upwards [eventually_snd_close (α₀, β₀) (mul_ne_zero h4 hβ₀)] with p hp
    rw [map_mul] at hp
    exact Or.inl (sqClass_eq_of_close hsq hβ₀ hp).symm
  · by_cases hq₀ : x ^ 2 + α₀ * x + β₀ = 0
    · obtain ⟨x₁, hx₁, hq₁, hsq₁, hcl⟩ := exists_nontors_of_root hsq h4 hϖ hx hq₀ hΔ₀
      rw [← hcl]
      exact kummerSet_nontors_eventually hsq h4 hx₁ hq₁ hsq₁
    · exact kummerSet_nontors_eventually hsq h4 hx hq₀ ⟨y, by rw [← sq, hxy]; ring⟩

theorem kummerImage_eventually_eq [MulArchimedean Γ₀] [Finite (SqCl L)] (hsq : HenselFour L)
    (h4 : (4 : L) ≠ 0) (hϖ : ∃ ϖ : L, ϖ ≠ 0 ∧ Valued.v ϖ < 1) {α₀ β₀ : L} (hβ₀ : β₀ ≠ 0)
    (hΔ₀ : α₀ ^ 2 - 4 * β₀ ≠ 0) :
    ∀ᶠ p : L × L in 𝓝 (α₀, β₀), kummerImage p.1 p.2 = kummerImage α₀ β₀ := by
  have hU := kummerSet_eventually_subset hsq h4 hβ₀ hΔ₀ (kummerImage α₀ β₀) Subgroup.subset_closure
  have hL : ∀ᶠ p : L × L in 𝓝 (α₀, β₀), ∀ c ∈ kummerSet α₀ β₀, c ∈ kummerSet p.1 p.2 :=
    (eventually_all_finite (Set.toFinite _)).2 fun c hc =>
      kummerSet_eventually_mem hsq h4 hϖ hβ₀ hΔ₀ hc
  filter_upwards [hU, hL] with p h1 h2
  exact le_antisymm ((Subgroup.closure_le _).2 h1) (Subgroup.closure_mono h2)

end Const3

end ManinKP.ZywinaDyadic

end

-- ZywinaRegionsDyadicPhi
section
namespace ManinKP.ZywinaDyadic

open Filter Topology ManinKP.ZywinaPhiHat ManinKP.ZywinaRegions
open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField

section Regions

variable {K : Type} [Field K] [NumberField K] (v : HeightOneSpectrum (𝓞 K))

theorem exists_small_adic : ∃ ϖ : v.adicCompletion K, ϖ ≠ 0 ∧ Valued.v ϖ < 1 := by
  obtain ⟨π₀, hπ₀⟩ := v.valuation_exists_uniformizer K
  have hπ : Valued.v (algebraMap K (v.adicCompletion K) π₀) = WithZero.exp (-1) := by
    rw [val_algebraMap, hπ₀]
  refine ⟨algebraMap K _ π₀, fun h => by rw [h, map_zero] at hπ; exact WithZero.zero_ne_coe hπ, ?_⟩
  rw [hπ, ← WithZero.exp_zero, WithZero.exp_lt_exp]; norm_num

def phiCoeffs {F : Type*} [Field F] (d : F) (q : F × F) : F × F :=
  (-2 * zA q.1 q.2 d, zA q.1 q.2 d ^ 2 - 4 * zB q.1 q.2 d)

theorem continuous_phiCoeffs (d : v.adicCompletion K) : Continuous (phiCoeffs d) := by
  have h1 : Continuous fun q : v.adicCompletion K × v.adicCompletion K => q.1 := continuous_fst
  have h2 : Continuous fun q : v.adicCompletion K × v.adicCompletion K => q.2 := continuous_snd
  have hA : Continuous fun q : v.adicCompletion K × v.adicCompletion K => zA q.1 q.2 d := by
    unfold zA; exact ((continuous_const.mul h1).mul (h1.add h2)).mul continuous_const
  have hB : Continuous fun q : v.adicCompletion K × v.adicCompletion K => zB q.1 q.2 d := by
    unfold zB
    exact (((continuous_const.mul h1).mul ((h1.add h2).pow 2)).mul (h1.sub h2)).mul continuous_const
  exact Continuous.prodMk (continuous_const.mul hA) ((hA.pow 2).sub (continuous_const.mul hB))

theorem phiCoeffs_nondeg {F : Type*} [Field F] (h2 : (2 : F) ≠ 0) {a₀ b₀ d : F} (ha : a₀ ≠ 0)
    (hab : a₀ + b₀ ≠ 0) (hamb : a₀ - b₀ ≠ 0) (hd : d ≠ 0) :
    (phiCoeffs d (a₀, b₀)).2 ≠ 0 ∧
      (phiCoeffs d (a₀, b₀)).1 ^ 2 - 4 * (phiCoeffs d (a₀, b₀)).2 ≠ 0 := by
  simp only [phiCoeffs, zA, zB]
  constructor
  · rw [show (4 * a₀ * (a₀ + b₀) * d) ^ 2 - 4 * (2 * a₀ * (a₀ + b₀) ^ 2 * (a₀ - b₀) * d ^ 2) =
        2 * 2 * 2 * a₀ * (a₀ + b₀) ^ 3 * d ^ 2 by ring]
    simp [h2, ha, hab, hd]
  · rw [show (-2 * (4 * a₀ * (a₀ + b₀) * d)) ^ 2 -
        4 * ((4 * a₀ * (a₀ + b₀) * d) ^ 2 - 4 * (2 * a₀ * (a₀ + b₀) ^ 2 * (a₀ - b₀) * d ^ 2)) =
        2 * 2 * 2 * 2 * 2 * a₀ * (a₀ + b₀) ^ 2 * (a₀ - b₀) * d ^ 2 by ring]
    simp [h2, ha, hab, hamb, hd]

noncomputable def phiCentre (d : K) (a₀ b₀ : v.adicCompletion K) :
    Subgroup (SqCl (v.adicCompletion K)) :=
  kummerImage (phiCoeffs (algebraMap K (v.adicCompletion K) d) (a₀, b₀)).1
    (phiCoeffs (algebraMap K (v.adicCompletion K) d) (a₀, b₀)).2

def regionU (d : K) (a₀ b₀ : v.adicCompletion K) : Set (v.adicCompletion K × v.adicCompletion K) :=
  {q | kummerImage (phiCoeffs (algebraMap K (v.adicCompletion K) d) q).1
      (phiCoeffs (algebraMap K (v.adicCompletion K) d) q).2 = phiCentre v d a₀ b₀ ∧
    Valued.v q.1 = Valued.v a₀ ∧ Valued.v (q.1 + q.2) = Valued.v (a₀ + b₀) ∧
    Valued.v (q.1 - q.2) = Valued.v (a₀ - b₀)}

theorem regionU_mem_nhds (d : K) (hd : d ≠ 0) {a₀ b₀ : v.adicCompletion K} (ha : a₀ ≠ 0)
    (hab : a₀ + b₀ ≠ 0) (hamb : a₀ - b₀ ≠ 0) : regionU v d a₀ b₀ ∈ 𝓝 (a₀, b₀) := by
  haveI := finite_sqCl v
  have h4 := four_ne_zero_adic v
  have h2 : (2 : v.adicCompletion K) ≠ 0 := by
    intro h; apply h4; rw [show (4 : v.adicCompletion K) = 2 * 2 by norm_num, h, zero_mul]
  have hdF : algebraMap K (v.adicCompletion K) d ≠ 0 := (map_ne_zero _).2 hd
  obtain ⟨hβ, hΔ⟩ := phiCoeffs_nondeg h2 ha hab hamb hdF
  have hk := kummerImage_eventually_eq (henselFour_adic v) h4 (exists_small_adic v) hβ hΔ
  rw [Prod.mk.eta] at hk
  have hk' := ((continuous_phiCoeffs v (algebraMap K (v.adicCompletion K) d)).tendsto (a₀, b₀)).eventually hk
  have hva := (continuous_fst.tendsto (a₀, b₀)).eventually
    (Valued.locally_const ((Valuation.ne_zero_iff _).2 ha))
  have hvab := ((continuous_fst.add continuous_snd).tendsto (a₀, b₀)).eventually
    (Valued.locally_const ((Valuation.ne_zero_iff _).2 hab))
  have hvamb := ((continuous_fst.sub continuous_snd).tendsto (a₀, b₀)).eventually
    (Valued.locally_const ((Valuation.ne_zero_iff _).2 hamb))
  filter_upwards [hk', hva, hvab, hvamb] with q h1 h2 h3 h4
  exact ⟨h1, h2, h3, h4⟩

theorem phiCoeffs_algebraMap (a b d : K) :
    phiCoeffs (algebraMap K (v.adicCompletion K) d)
        (algebraMap K (v.adicCompletion K) a, algebraMap K (v.adicCompletion K) b) =
      (algebraMap K (v.adicCompletion K) (-2 * zA a b d),
        algebraMap K (v.adicCompletion K) (zA a b d ^ 2 - 4 * zB a b d)) := by
  ext <;> simp only [phiCoeffs, zA, zB, map_mul, map_sub, map_add, map_pow, map_neg, map_ofNat]

theorem kummerImage_eq_phiCentre (d : K) {a₀ b₀ : v.adicCompletion K} {a b : K}
    (h : (algebraMap K (v.adicCompletion K) a, algebraMap K (v.adicCompletion K) b) ∈
      regionU v d a₀ b₀) :
    kummerImage (algebraMap K (v.adicCompletion K) (-2 * zA a b d))
      (algebraMap K (v.adicCompletion K) (zA a b d ^ 2 - 4 * zB a b d)) = phiCentre v d a₀ b₀ := by
  have := h.1
  rw [phiCoeffs_algebraMap] at this
  exact this

theorem valuation_eq_of_mem_regionU (d : K) {a₀ b₀ : v.adicCompletion K} {a b : K}
    (h : (algebraMap K (v.adicCompletion K) a, algebraMap K (v.adicCompletion K) b) ∈
      regionU v d a₀ b₀) :
    v.valuation K a = Valued.v a₀ ∧ v.valuation K (a + b) = Valued.v (a₀ + b₀) ∧
      v.valuation K (a - b) = Valued.v (a₀ - b₀) := by
  obtain ⟨-, h1, h2, h3⟩ := h
  refine ⟨?_, ?_, ?_⟩
  · rw [← val_algebraMap]; exact h1
  · rw [← val_algebraMap, map_add]; exact h2
  · rw [← val_algebraMap, map_sub]; exact h3

theorem zywina_hΦ (d : K) (A : Finset (HeightOneSpectrum (𝓞 K)))
    (c : ∀ v : HeightOneSpectrum (𝓞 K), v.adicCompletion K × v.adicCompletion K) (a b : K)
    (hU : ∀ v ∈ A, (algebraMap K (v.adicCompletion K) a, algebraMap K (v.adicCompletion K) b) ∈
      regionU v d (c v).1 (c v).2) :
    ∀ v ∈ A, kummerImage (algebraMap K (v.adicCompletion K) (-2 * zA a b d))
      (algebraMap K (v.adicCompletion K) (zA a b d ^ 2 - 4 * zB a b d)) =
        phiCentre v d (c v).1 (c v).2 :=
  fun v hv => kummerImage_eq_phiCentre v d (hU v hv)

theorem zywina_hΦ_le (d : K) (A : Finset (HeightOneSpectrum (𝓞 K)))
    (c : ∀ v : HeightOneSpectrum (𝓞 K), v.adicCompletion K × v.adicCompletion K) (a b : K)
    (hU : ∀ v ∈ A, (algebraMap K (v.adicCompletion K) a, algebraMap K (v.adicCompletion K) b) ∈
      regionU v d (c v).1 (c v).2) :
    ∀ v ∈ A, kummerImage (algebraMap K (v.adicCompletion K) (-2 * zA a b d))
      (algebraMap K (v.adicCompletion K) (zA a b d ^ 2 - 4 * zB a b d)) ≤
        phiCentre v d (c v).1 (c v).2 :=
  fun v hv => (zywina_hΦ d A c a b hU v hv).le

theorem hSelV_of_lemma31 (a b d : K) (T A : Finset (HeightOneSpectrum (𝓞 K)))
    (c : ∀ v : HeightOneSpectrum (𝓞 K), v.adicCompletion K × v.adicCompletion K)
    (hU : ∀ v ∈ A, (algebraMap K (v.adicCompletion K) a, algebraMap K (v.adicCompletion K) b) ∈
      regionU v d (c v).1 (c v).2)
    (hneg : ∀ (w : InfinitePlace K) (hw : w.IsReal),
      InfinitePlace.embedding_of_isReal hw (zB a b d) < 0) :
    ∀ τ ∈ selmerGroup (R := 𝓞 K) (K := K) (S := (T : Set _)) (n := 2),
      τ ∈ selPhi (zA a b d) (zB a b d) →
        τ ∈ Vd T A (fun v => phiCentre v d (c v).1 (c v).2) :=
  hSelV_of_regions a b d T A _ (zywina_hΦ_le d A c a b hU) hneg

theorem h33_of_lemma31 (a b d : K) (A S2 : Finset (HeightOneSpectrum (𝓞 K)))
    (c : ∀ v : HeightOneSpectrum (𝓞 K), v.adicCompletion K × v.adicCompletion K)
    (V : Subgroup (SqCl K)) (n : ℕ)
    (h33 : Lemma33Count A S2 V (fun v => phiCentre v d (c v).1 (c v).2))
    (hV : Nat.card V = 2 ^ (n + 1))
    (hU : ∀ v ∈ A, (algebraMap K (v.adicCompletion K) a, algebraMap K (v.adicCompletion K) b) ∈
      regionU v d (c v).1 (c v).2)
    (hneg : ∀ (w : InfinitePlace K) (hw : w.IsReal),
      InfinitePlace.embedding_of_isReal hw (zB a b d) < 0) :
    (∏ v ∈ A, finCard (-2 * zA a b d) (zA a b d ^ 2 - 4 * zB a b d) v) *
        (∏ w, infCard (-2 * zA a b d) (zA a b d ^ 2 - 4 * zB a b d) w) * 2 ^ S2.card =
      2 ^ (A.card + Fintype.card (InfinitePlace K)) * 2 ^ (n + 1) :=
  h33_of_lemma33 a b d A S2 V _ n h33 hV (zywina_hΦ d A c a b hU) hneg

end Regions

end ManinKP.ZywinaDyadic

end

-- ZywinaRegionsDyadicGlobal
section
namespace ManinKP.ZywinaDyadic

open Filter Topology ManinKP.ZywinaPhiHat ManinKP.ZywinaRegions
open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField

section Sizes

lemma card_eq_four_of_two_gens {G : Type*} [CommGroup G] [Finite G] (hG : Nat.card G = 4)
    (H : Subgroup G) {s t : G} (hs : s ∈ H) (ht : t ∈ H) (hs1 : s ≠ 1) (ht1 : t ≠ 1)
    (hst : s ≠ t) (hst1 : s * t ≠ 1) (hsts : s * t ≠ s) (hstt : s * t ≠ t) :
    Nat.card H = 4 := by
  refine le_antisymm (hG ▸ Subgroup.card_le_card_group H) ?_
  have hsub : ({1, s, t, s * t} : Set G) ⊆ (H : Set G) := by
    intro z hz
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
    rcases hz with rfl | rfl | rfl | rfl
    · exact H.one_mem
    · exact hs
    · exact ht
    · exact H.mul_mem hs ht
  have hcard : ({1, s, t, s * t} : Set G).ncard = 4 := by
    rw [Set.ncard_insert_of_notMem, Set.ncard_insert_of_notMem, Set.ncard_pair hstt.symm]
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
      exact ⟨hst, hsts.symm⟩
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
      exact ⟨hs1.symm, ht1.symm, hst1.symm⟩
  calc 4 = ({1, s, t, s * t} : Set G).ncard := hcard.symm
    _ ≤ (H : Set G).ncard := Set.ncard_le_ncard hsub
    _ = Nat.card H := (Nat.card_coe_set_eq _).symm

variable {K : Type*} [Field K] [NumberField K] (p : HeightOneSpectrum (𝓞 K))

lemma val_le_one_add {F : Type*} [Field F] {Γ : Type*} [LinearOrderedCommGroupWithZero Γ]
    [Valued F Γ] {z w : F} (hz : Valued.v z ≤ 1) (hw : Valued.v w ≤ 1) :
    Valued.v (z + w) ≤ 1 := (Valuation.map_add _ _ _).trans (max_le hz hw)

lemma val_le_one_mul {F : Type*} [Field F] {Γ : Type*} [LinearOrderedCommGroupWithZero Γ]
    [Valued F Γ] {z w : F} (hz : Valued.v z ≤ 1) (hw : Valued.v w ≤ 1) :
    Valued.v (z * w) ≤ 1 := by rw [map_mul]; exact mul_le_one' hz hw

theorem finCard_eq_four_of_case010_nonsq (hp2 : (2 : 𝓞 K) ∉ p.asIdeal) {a b d : K}
    (ha : p.valuation K a = 1) (hab : p.valuation K (a + b) = WithZero.exp (-1))
    (hd : p.valuation K d = 1)
    (hnsq : ¬ IsSquare (algebraMap K (p.adicCompletion K) d)) :
    finCard (-2 * zA a b d) (zA a b d ^ 2 - 4 * zB a b d) p = 4 := by
  set ι := algebraMap K (p.adicCompletion K)
  have h2 : Valued.v (2 : p.adicCompletion K) = 1 := ManinKP.TauHilbert.adicCompletion_val_two p hp2
  have h20 : (2 : p.adicCompletion K) ≠ 0 := fun h => by rw [h, map_zero] at h2; exact zero_ne_one h2
  have v8 : Valued.v (8 : p.adicCompletion K) = 1 := by
    rw [show (8 : p.adicCompletion K) = 2 ^ 3 by norm_num, map_pow, h2, one_pow]
  have v4 : Valued.v (4 : p.adicCompletion K) = 1 := by
    rw [show (4 : p.adicCompletion K) = 2 ^ 2 by norm_num, map_pow, h2, one_pow]
  set A := ι (-2 * zA a b d)
  set B := ι (zA a b d ^ 2 - 4 * zB a b d)
  set ϖ := ι (a + b)
  have hA : A = -8 * ι a * ϖ * ι d := by
    simp only [A, ϖ, zA, map_mul, map_neg, map_ofNat, map_add]; ring
  have hB : B = 8 * ι a * ϖ ^ 3 * ι d ^ 2 := by
    simp only [B, ϖ, zA, zB, map_mul, map_sub, map_pow, map_ofNat, map_add]; ring
  have va : Valued.v (ι a) = 1 := by rw [val_algebraMap, ha]
  have vϖ : Valued.v ϖ = WithZero.exp (-1) := by rw [val_algebraMap, hab]
  have vd : Valued.v (ι d) = 1 := by rw [val_algebraMap, hd]
  have ha0 : ι a ≠ 0 := fun h => by rw [h, map_zero] at va; exact zero_ne_one va
  have hd0 : ι d ≠ 0 := fun h => by rw [h, map_zero] at vd; exact zero_ne_one vd
  have hϖ0 : ϖ ≠ 0 := fun h => by rw [h, map_zero] at vϖ; exact WithZero.zero_ne_coe vϖ
  have hϖ1 : Valued.v ϖ ≤ 1 := by
    rw [vϖ, ← WithZero.exp_zero, WithZero.exp_le_exp]; norm_num
  have h80 : (8 : p.adicCompletion K) ≠ 0 := fun h => by rw [h, map_zero] at v8; exact zero_ne_one v8

  obtain ⟨e, he⟩ : ∃ e : p.adicCompletion K, e = (ι d - 1) / (8 * ι a) := ⟨_, rfl⟩
  have he8 : 8 * ι a * e = ι d - 1 := by rw [he]; field_simp
  have ve : Valued.v e ≤ 1 := by
    rw [he, map_div₀, map_mul, v8, va, mul_one, div_one]
    exact (Valuation.map_sub _ _ _).trans (max_le vd.le (by simp))
  have vϖe : Valued.v (ϖ * e) < 1 := by
    rw [map_mul, vϖ]
    calc WithZero.exp (-1) * Valued.v e ≤ WithZero.exp (-1) * 1 := lmul_le ve _
      _ < 1 := by rw [mul_one, ← WithZero.exp_zero, WithZero.exp_lt_exp]; norm_num
  have hcl : Valued.v ((ι d + ϖ * e) - ι d) < Valued.v (4 : p.adicCompletion K) * Valued.v (ι d) := by
    rw [v4, vd, one_mul, add_sub_cancel_left]; exact vϖe
  have hc0 : ι d + ϖ * e ≠ 0 := ne_zero_of_close hd0 hcl
  have hcd : sqClass (ι d + ϖ * e) = sqClass (ι d) := sqClass_eq_of_close (henselFour_adic p) hd0 hcl
  set x := ϖ ^ 2 * (ι d + ϖ * e)
  have hx0 : x ≠ 0 := mul_ne_zero (pow_ne_zero 2 hϖ0) hc0
  set R := 2 * ι d ^ 2 * e + ι d * e + 3 * ι d * e ^ 2 * ϖ + e ^ 3 * ϖ ^ 2
  have hkey : x ^ 3 + A * x ^ 2 + B * x - (ϖ ^ 3 * ι d) ^ 2 = ϖ ^ 7 * R := by
    simp only [x, R]; rw [hA, hB]
    linear_combination (-(ϖ ^ 6) * (ι d + ϖ * e) * ι d) * he8
  have v3 : Valued.v (3 : p.adicCompletion K) ≤ 1 := by
    rw [show (3 : p.adicCompletion K) = 1 + 2 by norm_num]
    exact val_le_one_add (by simp) h2.le
  have vR : Valued.v R ≤ 1 := by
    simp only [R]
    refine val_le_one_add (val_le_one_add (val_le_one_add ?_ ?_) ?_) ?_
    · exact val_le_one_mul (val_le_one_mul h2.le (by rw [map_pow, vd, one_pow])) ve
    · exact val_le_one_mul vd.le ve
    · exact val_le_one_mul (val_le_one_mul (val_le_one_mul v3 vd.le)
        (by rw [map_pow]; exact pow_le_one₀ zero_le' ve)) hϖ1
    · exact val_le_one_mul (by rw [map_pow]; exact pow_le_one₀ zero_le' ve)
        (by rw [map_pow]; exact pow_le_one₀ zero_le' hϖ1)
  have hs0 : ϖ ^ 3 * ι d ≠ 0 := mul_ne_zero (pow_ne_zero 3 hϖ0) hd0
  have hsqr : IsSquare (x ^ 3 + A * x ^ 2 + B * x) := by
    refine isSquare_of_close p hp2 hs0 ?_
    rw [hkey, map_mul, map_pow, map_pow, map_mul, map_pow, vϖ, vd, mul_one]
    calc WithZero.exp (-1) ^ 7 * Valued.v R ≤ WithZero.exp (-1) ^ 7 * 1 := lmul_le vR _
      _ < (WithZero.exp (-1) ^ 3) ^ 2 := by
        rw [mul_one, ← pow_mul, ← WithZero.exp_nsmul, ← WithZero.exp_nsmul, WithZero.exp_lt_exp]
        norm_num
  obtain ⟨y, hy⟩ := hsqr
  have hdmem : sqClass (ι d) ∈ kummerImage A B := by
    have hxm : sqClass x ∈ kummerImage A B :=
      Subgroup.subset_closure (Or.inr ⟨x, y, hx0, by rw [hy]; ring, rfl⟩)
    rwa [show x = (ι d + ϖ * e) * ϖ ^ 2 by simp only [x]; ring, sqClass_mul_sq hc0 hϖ0, hcd] at hxm
  have hBmem : sqClass B ∈ kummerImage A B := Subgroup.subset_closure (Or.inl rfl)

  have vB : Valued.v B = WithZero.exp (-3) := by
    rw [hB, map_mul, map_mul, map_mul, map_pow, map_pow, v8, va, vϖ, vd, one_mul, one_mul, one_pow,
      mul_one, ← WithZero.exp_nsmul]; congr 1
  have hB0 : B ≠ 0 := fun h => by rw [h, map_zero] at vB; exact WithZero.zero_ne_coe vB
  have hBns : ¬ IsSquare B := not_isSquare_of_val_exp (by decide) vB
  have hdBns : ¬ IsSquare (ι d * B) := by
    refine not_isSquare_of_val_exp (m := -3) (by decide) ?_
    rw [map_mul, vd, one_mul, vB]
  have hs1 : sqClass (ι d) ≠ 1 := fun h => hnsq ((sqClass_eq_one_iff hd0).1 h)
  have ht1 : sqClass B ≠ 1 := fun h => hBns ((sqClass_eq_one_iff hB0).1 h)
  have hst : sqClass (ι d) ≠ sqClass B := fun h => hdBns ((sqClass_eq_iff hd0 hB0).1 h)
  have hst1 : sqClass (ι d) * sqClass B ≠ 1 := by
    rw [← sqClass_mul hd0 hB0]; exact fun h => hdBns ((sqClass_eq_one_iff (mul_ne_zero hd0 hB0)).1 h)
  have hsts : sqClass (ι d) * sqClass B ≠ sqClass (ι d) := fun h =>
    ht1 (by simpa using h)
  have hstt : sqClass (ι d) * sqClass B ≠ sqClass B := fun h =>
    hs1 (by simpa using h)
  haveI := finite_sqCl p
  unfold finCard
  change Nat.card (kummerImage A B) = 4
  exact card_eq_four_of_two_gens (card_sqCl_odd p hp2) _ hdmem hBmem hs1 ht1 hst hst1 hsts hstt

end Sizes

end ManinKP.ZywinaDyadic

namespace ManinKP.ZywinaDyadic

open Filter Topology ManinKP.ZywinaPhiHat ManinKP.ZywinaRegions ManinKP.ZywinaCount
open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField

section Global

variable {K : Type} [Field K] [NumberField K]

theorem finite_sqCl_inf (w : InfinitePlace K) : Finite (SqCl w.Completion) := by
  classical
  refine Finite.of_surjective (fun b : Bool => if b then sqClass (-1 : w.Completion) else 1) ?_
  intro c
  obtain ⟨z, hz0, rfl⟩ := sqClass_surjective c
  rcases w.isReal_or_isComplex with hw | hw
  · set e := InfinitePlace.Completion.ringEquivRealOfIsReal hw
    have hsq : ∀ u : w.Completion, 0 < e u → IsSquare u := by
      intro u hu
      refine ⟨e.symm (Real.sqrt (e u)), ?_⟩
      apply e.injective
      rw [map_mul, RingEquiv.apply_symm_apply, Real.mul_self_sqrt hu.le]
    have hez : e z ≠ 0 := by simpa using hz0
    rcases lt_or_gt_of_ne hez with hn | hp
    · refine ⟨true, ?_⟩
      simp only [↓reduceIte]
      rw [sqClass_eq_iff (neg_ne_zero.2 one_ne_zero) hz0]
      exact hsq _ (by rw [map_mul, map_neg, map_one]; linarith)
    · refine ⟨false, ?_⟩
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact ((sqClass_eq_one_iff hz0).2 (hsq z hp)).symm
  · refine ⟨false, ?_⟩
    simp only [Bool.false_eq_true, ↓reduceIte]
    set e := InfinitePlace.Completion.ringEquivComplexOfIsComplex hw
    obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq (e z) (by norm_num : 0 < 2)
    refine ((sqClass_eq_one_iff hz0).2 ⟨e.symm r, ?_⟩).symm
    apply e.injective
    rw [map_mul, RingEquiv.apply_symm_apply, ← sq, hr]

theorem finite_setOf_valuation_ne_one {x : K} (hx : x ≠ 0) :
    {v : HeightOneSpectrum (𝓞 K) | v.valuation K x ≠ 1}.Finite := by
  refine ((HeightOneSpectrum.Support.finite (𝓞 K) x).union
    (HeightOneSpectrum.Support.finite (𝓞 K) x⁻¹)).subset fun v hv => ?_
  simp only [Set.mem_setOf_eq] at hv
  simp only [Set.mem_union, HeightOneSpectrum.Support, Set.mem_setOf_eq]
  rcases lt_or_gt_of_ne hv with h | h
  · right
    have h0 : 0 < v.valuation K x := zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hx)
    rw [map_inv₀]; exact (one_lt_inv₀ h0).2 h
  · left; exact h

theorem exists_surj_selmer [DecidableEq (HeightOneSpectrum (𝓞 K))] (hW : ManinKP.ZywinaSelmer.WeakApproxSquareClasses)
    (T₀ : Finset (HeightOneSpectrum (𝓞 K))) :
    ∃ S1' : Finset (HeightOneSpectrum (𝓞 K)), Disjoint T₀ S1' ∧
      ∀ (x : ∀ v : HeightOneSpectrum (𝓞 K), SqCl (v.adicCompletion K))
        (y : ∀ w : InfinitePlace K, SqCl w.Completion),
        ∃ τ ∈ selmerGroup (R := 𝓞 K) (K := K) (S := ((T₀ ∪ S1' : Finset _) :
            Set (HeightOneSpectrum (𝓞 K)))) (n := 2),
          (∀ v ∈ T₀, resSq (v.adicCompletion K) τ = x v) ∧
            ∀ w : InfinitePlace K, resSq w.Completion τ = y w := by
  classical
  haveI : ∀ v : HeightOneSpectrum (𝓞 K), Finite (SqCl (v.adicCompletion K)) := finite_sqCl
  haveI : ∀ w : InfinitePlace K, Finite (SqCl w.Completion) := finite_sqCl_inf
  let I := (∀ v : T₀, SqCl ((v : HeightOneSpectrum (𝓞 K)).adicCompletion K)) ×
    (∀ w : InfinitePlace K, SqCl w.Completion)
  have rep : ∀ {E : Type} [Field E] (c : SqCl E), ∃ u : Eˣ, (QuotientGroup.mk u : SqCl E) = c :=
    fun c => QuotientGroup.mk_surjective c
  have hex : ∀ i : I, ∃ x : K, x ≠ 0 ∧
      (∀ v (hv : v ∈ T₀), sqClass (algebraMap K (v.adicCompletion K) x) = i.1 ⟨v, hv⟩) ∧
      ∀ w, sqClass (algebraMap K w.Completion x) = i.2 w := by
    intro i
    obtain ⟨x, hx0, h1, h2⟩ := hW K T₀
      (fun p => if hp : p ∈ T₀ then (rep (i.1 ⟨p, hp⟩)).choose else 1)
      (fun w => (rep (i.2 w)).choose)
    refine ⟨x, hx0, fun v hv => ?_, fun w => ?_⟩
    · have h := h1 v hv
      rw [dif_pos hv] at h
      rw [sqClass_eq_mk_of_isSquare ((map_ne_zero _).2 hx0) _ h]
      exact (rep (i.1 ⟨v, hv⟩)).choose_spec
    · rw [sqClass_eq_mk_of_isSquare ((map_ne_zero _).2 hx0) _ (h2 w)]
      exact (rep (i.2 w)).choose_spec
  choose X hX0 hX1 hX2 using hex
  have hfin : (⋃ i : I, {v : HeightOneSpectrum (𝓞 K) | v.valuation K (X i) ≠ 1}).Finite :=
    Set.finite_iUnion fun i => finite_setOf_valuation_ne_one (hX0 i)
  refine ⟨hfin.toFinset \ T₀, Finset.disjoint_sdiff, fun x y => ?_⟩
  let i : I := (fun v => x v, y)
  refine ⟨sqClass (X i), sqClass_mem_selmer _ (hX0 i) fun v hv => ?_, fun v hv => ?_, fun w => ?_⟩
  · by_contra hne
    apply hv
    have hm : v ∈ hfin.toFinset := by
      rw [Set.Finite.mem_toFinset]; exact Set.mem_iUnion.2 ⟨i, hne⟩
    by_cases hT : v ∈ T₀
    · exact Finset.mem_coe.2 (Finset.mem_union_left _ hT)
    · exact Finset.mem_coe.2 (Finset.mem_union_right _ (Finset.mem_sdiff.2 ⟨hm, hT⟩))
  · rw [resSq_sqClass, hX1 i v hv]
  · rw [resSq_sqClass, hX2 i w]

variable (v : HeightOneSpectrum (𝓞 K))

noncomputable def unif : v.adicCompletion K :=
  algebraMap K (v.adicCompletion K) (v.valuation_exists_uniformizer K).choose

theorem val_unif : Valued.v (unif v) = WithZero.exp (-1) := by
  rw [unif, val_algebraMap]; exact (v.valuation_exists_uniformizer K).choose_spec

theorem unif_ne_zero : unif v ≠ 0 := fun h => by
  have := val_unif v; rw [h, map_zero] at this; exact WithZero.zero_ne_coe this

theorem exists_unit_of_even {w : v.adicCompletion K} (hw : w ≠ 0) {j : ℤ}
    (hj : Valued.v w = WithZero.exp (2 * j)) :
    ∃ u : v.adicCompletion K, Valued.v u = 1 ∧ u ≠ 0 ∧ sqClass u = sqClass w := by
  have hπ := unif_ne_zero v
  refine ⟨w * unif v ^ (2 * j), ?_, mul_ne_zero hw (zpow_ne_zero _ hπ), ?_⟩
  · rw [map_mul, map_zpow₀, val_unif, hj, ← WithZero.exp_zsmul, ← WithZero.exp_add]
    rw [← WithZero.exp_zero]; congr 1; simp
  · rw [mul_comm (2 : ℤ) j, zpow_mul, zpow_two, ← sq]
    exact sqClass_mul_sq hw (zpow_ne_zero _ hπ)

theorem exists_unit_mem_of_odd (Φ : Subgroup (SqCl (v.adicCompletion K)))
    {t : v.adicCompletion K} (ht0 : t ≠ 0) {m : ℤ} (hm : Odd m)
    (ht : Valued.v t = WithZero.exp m) (htΦ : sqClass t ∈ Φ) (g : SqCl (v.adicCompletion K)) :
    ∃ z : (v.adicCompletion K)ˣ, Valued.v (z : v.adicCompletion K) = 1 ∧
      g * (QuotientGroup.mk z : SqCl _) ∈ Φ := by
  obtain ⟨w, hw0, rfl⟩ := sqClass_surjective g
  have hvw : Valued.v w ≠ 0 := (Valuation.ne_zero_iff _).2 hw0
  set k := WithZero.log (Valued.v w)
  have hk : Valued.v w = WithZero.exp k := (WithZero.exp_log hvw).symm
  have mkinv : ∀ (u : v.adicCompletion K) (hu : u ≠ 0),
      (QuotientGroup.mk (Units.mk0 u⁻¹ (inv_ne_zero hu)) : SqCl _) = sqClass u := by
    intro u hu
    rw [← sqClass_of_ne (inv_ne_zero hu)]
    calc sqClass u⁻¹ = sqClass (u * (u⁻¹) ^ 2) := by congr 1; field_simp
      _ = sqClass u := sqClass_mul_sq hu (inv_ne_zero hu)
  obtain ⟨j, hj | hj⟩ := Int.even_or_odd' k
  · obtain ⟨u, hu1, hu0, hcl⟩ := exists_unit_of_even v hw0 (j := j) (by rw [hk, hj])
    refine ⟨Units.mk0 u⁻¹ (inv_ne_zero hu0), by simp [map_inv₀, hu1], ?_⟩
    rw [mkinv u hu0, ← hcl, sqClass_mul_self]; exact Φ.one_mem
  · obtain ⟨n, hn⟩ := hm
    have hw' : Valued.v (w / t) = WithZero.exp (2 * (j - n)) := by
      rw [map_div₀, hk, ht, ← WithZero.exp_sub]; congr 1; rw [hj, hn]; ring
    obtain ⟨u, hu1, hu0, hcl⟩ := exists_unit_of_even v (div_ne_zero hw0 ht0) hw'
    refine ⟨Units.mk0 u⁻¹ (inv_ne_zero hu0), by simp [map_inv₀, hu1], ?_⟩
    rw [mkinv u hu0, hcl]
    have e1 : sqClass w = sqClass (w / t) * sqClass t := by
      rw [← sqClass_mul (div_ne_zero hw0 ht0) ht0, div_mul_cancel₀ w ht0]
    rw [e1, mul_right_comm, sqClass_mul_self, one_mul]; exact htΦ

theorem lemma31g_of_surj [DecidableEq (HeightOneSpectrum (𝓞 K))]
    (S0 S1o S1' : Finset (HeightOneSpectrum (𝓞 K))) (hdisj : Disjoint (S0 ∪ S1o) S1')
    (Φ : ∀ v : HeightOneSpectrum (𝓞 K), Subgroup (SqCl (v.adicCompletion K)))
    (hsurj : ∀ (x : ∀ v : HeightOneSpectrum (𝓞 K), SqCl (v.adicCompletion K))
        (y : ∀ w : InfinitePlace K, SqCl w.Completion),
        ∃ τ ∈ selmerGroup (R := 𝓞 K) (K := K) (S := ((S0 ∪ S1o ∪ S1' : Finset _) :
            Set (HeightOneSpectrum (𝓞 K)))) (n := 2),
          (∀ v ∈ S0 ∪ S1o, resSq (v.adicCompletion K) τ = x v) ∧
            ∀ w : InfinitePlace K, resSq w.Completion τ = y w)
    (hodd : ∀ v ∈ S1', ∃ t : v.adicCompletion K, t ≠ 0 ∧ (∃ m : ℤ, Odd m ∧
      Valued.v t = WithZero.exp m) ∧ sqClass t ∈ Φ v) :
    Lemma31g S0 (S1o ∪ S1') Φ := by
  classical
  intro x y
  obtain ⟨τ, hτ, hx, hy⟩ := hsurj x y
  have hz : ∀ v ∈ S1', ∃ z : (v.adicCompletion K)ˣ, Valued.v (z : v.adicCompletion K) = 1 ∧
      resSq (v.adicCompletion K) τ * (x v)⁻¹ * (QuotientGroup.mk z : SqCl _) ∈ Φ v := by
    intro v hv
    obtain ⟨t, ht0, ⟨m, hm, ht⟩, htΦ⟩ := hodd v hv
    exact exists_unit_mem_of_odd v (Φ v) ht0 hm ht htΦ _
  choose Z hZ1 hZΦ using hz
  refine ⟨τ, by rwa [← Finset.union_assoc], fun v => if h : v ∈ S1' then Z v h else 1,
    fun v hv => ?_, fun v hv => ?_, fun v hv => ?_, hy⟩
  · dsimp only
    by_cases h : v ∈ S1'
    · rw [dif_pos h]; exact hZ1 v h
    · rw [dif_neg h]; simp
  · rw [hx v (Finset.mem_union_left _ hv), mul_inv_cancel]; exact (Φ v).one_mem
  · dsimp only
    rcases Finset.mem_union.1 hv with h1 | h1
    · have hn : v ∉ S1' := fun h => Finset.disjoint_left.1 hdisj (Finset.mem_union_right _ h1) h
      rw [dif_neg hn, hx v (Finset.mem_union_right _ h1)]
      simp
    · rw [dif_pos h1, mul_right_comm]; exact hZΦ v h1

end Global

end ManinKP.ZywinaDyadic

namespace ManinKP.ZywinaDyadic

open Filter Topology ManinKP.ZywinaPhiHat ManinKP.ZywinaRegions ManinKP.ZywinaCount
open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField

section Twist

variable {F : Type*} [Field F]

lemma kummerSet_twist_subset {s : F} (hs : s ≠ 0) (α β : F) :
    kummerSet (s ^ 2 * α) (s ^ 4 * β) ⊆ kummerSet α β := by
  rintro _ (rfl | ⟨x, y, hx, hxy, rfl⟩)
  · rcases eq_or_ne β 0 with hβ | hβ
    · left; simp [hβ]
    · left
      rw [show s ^ 4 * β = β * (s ^ 2) ^ 2 by ring]
      exact sqClass_mul_sq hβ (pow_ne_zero 2 hs)
  · right
    refine ⟨x / s ^ 2, y / s ^ 3, div_ne_zero hx (pow_ne_zero 2 hs), ?_, ?_⟩
    · rw [div_pow, hxy]; field_simp
    · calc sqClass x = sqClass (x / s ^ 2 * s ^ 2) := by rw [div_mul_cancel₀ x (pow_ne_zero 2 hs)]
        _ = sqClass (x / s ^ 2) := sqClass_mul_sq (div_ne_zero hx (pow_ne_zero 2 hs)) hs

theorem kummerImage_twist_sq {s : F} (hs : s ≠ 0) (α β : F) :
    kummerImage (s ^ 2 * α) (s ^ 4 * β) = kummerImage α β := by
  refine le_antisymm (Subgroup.closure_mono (kummerSet_twist_subset hs α β))
    (Subgroup.closure_mono ?_)
  have h := kummerSet_twist_subset (inv_ne_zero hs) (s ^ 2 * α) (s ^ 4 * β)
  rwa [show s⁻¹ ^ 2 * (s ^ 2 * α) = α by field_simp,
    show s⁻¹ ^ 4 * (s ^ 4 * β) = β by field_simp] at h

end Twist

section Case100

variable {K : Type} [Field K] [NumberField K] (v : HeightOneSpectrum (𝓞 K))

theorem val_le_exp_neg_one_of_lt_one {x : v.adicCompletion K} (hx : x ≠ 0)
    (h : Valued.v x < 1) : Valued.v x ≤ WithZero.exp (-1) := by
  have hvx : Valued.v x ≠ 0 := (Valuation.ne_zero_iff _).2 hx
  rw [← WithZero.exp_log hvx] at h ⊢
  rw [← WithZero.exp_zero, WithZero.exp_lt_exp] at h
  rw [WithZero.exp_le_exp]; omega

theorem kummerImage_eq_closure_of_dominant (hv2 : (2 : 𝓞 K) ∉ v.asIdeal)
    {α β : v.adicCompletion K} (hβ : Valued.v β = WithZero.exp (-1))
    (hα : Valued.v α ≤ WithZero.exp (-1)) :
    kummerImage α β = Subgroup.closure {sqClass β} := by
  have hsq := henselFour_adic v
  have h2 := ManinKP.TauHilbert.adicCompletion_val_two v hv2
  have v4 : Valued.v (4 : v.adicCompletion K) = 1 := by
    rw [show (4 : v.adicCompletion K) = 2 * 2 by norm_num, map_mul, h2, one_mul]
  have he1 : WithZero.exp (-1 : ℤ) < 1 := by
    rw [← WithZero.exp_zero, WithZero.exp_lt_exp]; norm_num
  have he0 : (0 : WithZero (Multiplicative ℤ)) < WithZero.exp (-1) := by
    exact zero_lt_iff.2 WithZero.exp_ne_zero
  have hβ0 : β ≠ 0 := fun h => by rw [h, map_zero] at hβ; exact WithZero.zero_ne_coe hβ
  refine le_antisymm ((Subgroup.closure_le _).2 ?_)
    ((Subgroup.closure_le _).2 (Set.singleton_subset_iff.2 (Subgroup.subset_closure (Or.inl rfl))))
  rintro _ (rfl | ⟨x, y, hx, hxy, rfl⟩)
  · exact Subgroup.subset_closure rfl
  · set V := Valued.v x
    have hV0 : 0 < V := zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hx)
    have hf : IsSquare (x ^ 3 + α * x ^ 2 + β * x) := ⟨y, by rw [← sq, hxy]⟩
    by_cases hV : 1 ≤ V
    ·
      have hM : x ^ 3 ≠ 0 := pow_ne_zero 3 hx
      have hcl : Valued.v ((x ^ 3 + α * x ^ 2 + β * x) - x ^ 3) <
          Valued.v (4 : v.adicCompletion K) * Valued.v (x ^ 3) := by
        rw [v4, one_mul, show (x ^ 3 + α * x ^ 2 + β * x) - x ^ 3 = α * x ^ 2 + β * x by ring]
        have hV2 : 0 < V ^ 2 := pow_pos hV0 2
        refine lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt ?_ ?_)
        · rw [map_mul, map_pow, map_pow, mul_comm]
          calc V ^ 2 * Valued.v α < V ^ 2 * V :=
                mul_lt_mul_of_pos_left (lt_of_le_of_lt hα (lt_of_lt_of_le he1 hV)) hV2
            _ = V ^ 3 := (pow_succ V 2).symm
        · rw [map_mul, map_pow]
          calc Valued.v β * V < V ^ 2 * V := by
                refine mul_lt_mul_of_pos_right ?_ hV0
                rw [hβ]; exact lt_of_lt_of_le he1 (one_le_pow₀ hV)
            _ = V ^ 3 := (pow_succ V 2).symm
      have hc := sqClass_eq_of_close hsq hM hcl
      have hf0 := ne_zero_of_close hM hcl
      rw [(sqClass_eq_one_iff hf0).2 hf, show x ^ 3 = x * x ^ 2 by ring,
        sqClass_mul_sq hx hx] at hc
      rw [← hc]; exact (Subgroup.closure _).one_mem
    ·
      push_neg at hV
      have hVe := val_le_exp_neg_one_of_lt_one v hx hV
      have hM : β * x ≠ 0 := mul_ne_zero hβ0 hx
      have hcl : Valued.v ((x ^ 3 + α * x ^ 2 + β * x) - β * x) <
          Valued.v (4 : v.adicCompletion K) * Valued.v (β * x) := by
        rw [v4, one_mul, show (x ^ 3 + α * x ^ 2 + β * x) - β * x = x ^ 3 + α * x ^ 2 by ring,
          map_mul, hβ]
        have hV2 : V ^ 2 < V := by
          rw [sq]; calc V * V < 1 * V := mul_lt_mul_of_pos_right hV hV0
            _ = V := one_mul V
        refine lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt ?_ ?_)
        · rw [map_pow, show V ^ 3 = V ^ 2 * V from pow_succ V 2]
          refine mul_lt_mul_of_pos_right ?_ hV0
          calc V ^ 2 ≤ WithZero.exp (-1) ^ 2 := pow_le_pow_left₀ hV0.le hVe 2
            _ = WithZero.exp (-1) * WithZero.exp (-1) := sq _
            _ < 1 * WithZero.exp (-1) := mul_lt_mul_of_pos_right he1 he0
            _ = _ := one_mul _
        · rw [map_mul, map_pow]
          calc Valued.v α * V ^ 2 ≤ WithZero.exp (-1) * V ^ 2 := mul_le_mul_left hα _
            _ < WithZero.exp (-1) * V := mul_lt_mul_of_pos_left hV2 he0
      have hc := sqClass_eq_of_close hsq hM hcl
      have hf0 := ne_zero_of_close hM hcl
      rw [(sqClass_eq_one_iff hf0).2 hf, sqClass_mul hβ0 hx] at hc
      have : sqClass x = sqClass β := by
        calc sqClass x = sqClass β * (sqClass β * sqClass x) := by
              rw [← mul_assoc, sqClass_mul_self, one_mul]
          _ = sqClass β := by rw [← hc, mul_one]
      rw [this]; exact Subgroup.subset_closure rfl

noncomputable def centre100 : v.adicCompletion K × v.adicCompletion K := (unif v, 1)

theorem val_unif_add_one : Valued.v (unif v + 1) = 1 := by
  rw [add_comm, Valuation.map_add_eq_of_lt_left, map_one]
  rw [map_one, val_unif, ← WithZero.exp_zero, WithZero.exp_lt_exp]; norm_num

theorem val_unif_sub_one : Valued.v (unif v - 1) = 1 := by
  rw [sub_eq_add_neg, add_comm, Valuation.map_add_eq_of_lt_left, Valuation.map_neg, map_one]
  rw [Valuation.map_neg, map_one, val_unif, ← WithZero.exp_zero, WithZero.exp_lt_exp]; norm_num

theorem centre100_nondeg : (centre100 v).1 ≠ 0 ∧ (centre100 v).1 + (centre100 v).2 ≠ 0 ∧
    (centre100 v).1 - (centre100 v).2 ≠ 0 := by
  refine ⟨unif_ne_zero v, fun h => ?_, fun h => ?_⟩
  · have := val_unif_add_one v; simp only [centre100] at h; rw [h, map_zero] at this
    exact zero_ne_one this
  · have := val_unif_sub_one v; simp only [centre100] at h; rw [h, map_zero] at this
    exact zero_ne_one this

theorem phiCentre_centre100 (hv2 : (2 : 𝓞 K) ∉ v.asIdeal) {d : K} (hd : v.valuation K d = 1) :
    Valued.v (phiCoeffs (algebraMap K (v.adicCompletion K) d) (centre100 v)).2 =
        WithZero.exp (-1) ∧
      phiCentre v d (centre100 v).1 (centre100 v).2 =
        Subgroup.closure {sqClass (phiCoeffs (algebraMap K (v.adicCompletion K) d)
          (centre100 v)).2} := by
  set ι := algebraMap K (v.adicCompletion K)
  have h2 := ManinKP.TauHilbert.adicCompletion_val_two v hv2
  have v8 : Valued.v (8 : v.adicCompletion K) = 1 := by
    rw [show (8 : v.adicCompletion K) = 2 ^ 3 by norm_num, map_pow, h2, one_pow]
  have vd : Valued.v (ι d) = 1 := by rw [val_algebraMap, hd]
  have hβ : (phiCoeffs (ι d) (centre100 v)).2 = 8 * unif v * (unif v + 1) ^ 3 * ι d ^ 2 := by
    simp only [phiCoeffs, centre100, zA, zB]; ring
  have hα : (phiCoeffs (ι d) (centre100 v)).1 = -(8 * unif v * (unif v + 1) * ι d) := by
    simp only [phiCoeffs, centre100, zA]; ring
  have vβ : Valued.v (phiCoeffs (ι d) (centre100 v)).2 = WithZero.exp (-1) := by
    rw [hβ, map_mul, map_mul, map_mul, map_pow, map_pow, v8, val_unif, val_unif_add_one, vd]
    simp
  refine ⟨vβ, ?_⟩
  refine kummerImage_eq_closure_of_dominant v hv2 vβ (le_of_eq ?_)
  rw [hα, Valuation.map_neg, map_mul, map_mul, map_mul, v8, val_unif, val_unif_add_one, vd]
  simp

theorem phiCentre_centre100_indep (hv2 : (2 : 𝓞 K) ∉ v.asIdeal) {D : K}
    (hD : v.valuation K D = 1) :
    phiCentre v 1 (centre100 v).1 (centre100 v).2 = phiCentre v D (centre100 v).1 (centre100 v).2 := by
  rw [(phiCentre_centre100 v hv2 (d := 1) (by simp)).2, (phiCentre_centre100 v hv2 hD).2]
  have hD0 : algebraMap K (v.adicCompletion K) D ≠ 0 := by
    refine (map_ne_zero _).2 fun h => ?_; rw [h, map_zero] at hD; exact zero_ne_one hD
  have hb1 : (phiCoeffs (algebraMap K (v.adicCompletion K) 1) (centre100 v)).2 ≠ 0 := by
    intro h
    have := (phiCentre_centre100 v hv2 (d := 1) (by simp)).1
    rw [h, map_zero] at this; exact WithZero.zero_ne_coe this
  congr 2
  rw [show (phiCoeffs (algebraMap K (v.adicCompletion K) D) (centre100 v)).2 =
      (phiCoeffs (algebraMap K (v.adicCompletion K) 1) (centre100 v)).2 *
        (algebraMap K (v.adicCompletion K) D) ^ 2 by
      simp only [phiCoeffs, zA, zB, map_one]; ring]
  exact (sqClass_mul_sq hb1 hD0).symm

theorem phiCentre_eq_of_isSquare {D : K} (hD0 : D ≠ 0)
    (hsq : IsSquare (algebraMap K (v.adicCompletion K) D)) (a₀ b₀ : v.adicCompletion K) :
    phiCentre v D a₀ b₀ = phiCentre v 1 a₀ b₀ := by
  obtain ⟨s, hs⟩ := hsq
  have hs0 : s ≠ 0 := by
    rintro rfl; rw [mul_zero] at hs; exact hD0 ((map_eq_zero _).1 hs)
  unfold phiCentre
  conv_rhs => rw [← kummerImage_twist_sq hs0]
  congr 1 <;> simp only [phiCoeffs, zA, zB, map_one, hs] <;> ring

end Case100

section Assemble

variable {K : Type} [Field K] [NumberField K]

theorem zywina_lemma31g [DecidableEq (HeightOneSpectrum (𝓞 K))]
    (hW : ManinKP.ZywinaSelmer.WeakApproxSquareClasses) (S0 S1o : Finset (HeightOneSpectrum (𝓞 K)))
    (hdy : ∀ v : HeightOneSpectrum (𝓞 K), (2 : 𝓞 K) ∈ v.asIdeal → v ∈ S0) {D : K}
    (hD : ∀ v ∉ S0, v.valuation K D = 1)
    (c : ∀ v : HeightOneSpectrum (𝓞 K), v.adicCompletion K × v.adicCompletion K) :
    ∃ (S1' : Finset (HeightOneSpectrum (𝓞 K)))
      (c' : ∀ v : HeightOneSpectrum (𝓞 K), v.adicCompletion K × v.adicCompletion K),
      Disjoint (S0 ∪ S1o) S1' ∧ (∀ v ∉ S1', c' v = c v) ∧
      (∀ v ∈ S1', (c' v).1 ≠ 0 ∧ (c' v).1 + (c' v).2 ≠ 0 ∧ (c' v).1 - (c' v).2 ≠ 0) ∧
      Lemma31g S0 (S1o ∪ S1') (fun v => phiCentre v 1 (c' v).1 (c' v).2) ∧
      Lemma31g S0 (S1o ∪ S1') (fun v => phiCentre v D (c' v).1 (c' v).2) ∧
      ∀ v ∈ S1', phiCentre v 1 (c' v).1 (c' v).2 = phiCentre v D (c' v).1 (c' v).2 := by
  classical
  obtain ⟨S1', hdisj, hsurj⟩ := exists_surj_selmer hW (S0 ∪ S1o)
  have hS0 : ∀ v ∈ S1', v ∉ S0 := fun v hv h0 =>
    Finset.disjoint_left.1 hdisj (Finset.mem_union_left _ h0) hv
  have h2 : ∀ v ∈ S1', (2 : 𝓞 K) ∉ v.asIdeal := fun v hv h => hS0 v hv (hdy v h)
  let c' : ∀ v : HeightOneSpectrum (𝓞 K), v.adicCompletion K × v.adicCompletion K :=
    fun v => if v ∈ S1' then centre100 v else c v
  have hc' : ∀ v ∈ S1', c' v = centre100 v := fun v hv => if_pos hv
  have hodd : ∀ d : K, (∀ v ∈ S1', v.valuation K d = 1) → ∀ v ∈ S1',
      ∃ t : v.adicCompletion K, t ≠ 0 ∧ (∃ m : ℤ, Odd m ∧ Valued.v t = WithZero.exp m) ∧
        sqClass t ∈ phiCentre v d (c' v).1 (c' v).2 := by
    intro d hd v hv
    obtain ⟨hvβ, hΦ⟩ := phiCentre_centre100 v (h2 v hv) (hd v hv)
    refine ⟨_, fun h => by rw [h, map_zero] at hvβ; exact WithZero.zero_ne_coe hvβ,
      ⟨-1, by decide, hvβ⟩, ?_⟩
    rw [hc' v hv, hΦ]; exact Subgroup.subset_closure rfl
  refine ⟨S1', c', hdisj, fun v hv => if_neg hv,
    (fun v hv => by rw [hc' v hv]; exact centre100_nondeg v), ?_, ?_, fun v hv => ?_⟩
  · exact lemma31g_of_surj S0 S1o S1' hdisj _ hsurj (hodd 1 fun v _ => by simp)
  · exact lemma31g_of_surj S0 S1o S1' hdisj _ hsurj (hodd D fun v hv => hD v (hS0 v hv))
  · rw [hc' v hv]; exact phiCentre_centre100_indep v (h2 v hv) (hD v (hS0 v hv))

theorem zywina_lemma31f [DecidableEq (HeightOneSpectrum (𝓞 K))]
    (S0 S1o S1' : Finset (HeightOneSpectrum (𝓞 K))) (hdisj : Disjoint (S0 ∪ S1o) S1')
    (Φ₁ Φ_D : ∀ v : HeightOneSpectrum (𝓞 K), Subgroup (SqCl (v.adicCompletion K)))
    (hf0 : ∏ v ∈ S0 ∪ S1o, Nat.card (Φ₁ v) = ∏ v ∈ S0 ∪ S1o, Nat.card (Φ_D v))
    (heq : ∀ v ∈ S1', Φ₁ v = Φ_D v) :
    ∏ v ∈ S0 ∪ (S1o ∪ S1'), Nat.card (Φ₁ v) = ∏ v ∈ S0 ∪ (S1o ∪ S1'), Nat.card (Φ_D v) := by
  rw [← Finset.union_assoc, Finset.prod_union hdisj, Finset.prod_union hdisj, hf0]
  congr 1
  exact Finset.prod_congr rfl fun v hv => by rw [heq v hv]

end Assemble

end ManinKP.ZywinaDyadic

end

-- DischargeDyadic
section
namespace ManinKP.DischargeDyadic

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField WithZero
open ManinKP.ZywinaPhiHat ManinKP.ZywinaRegions ManinKP.ZywinaDyadic

variable {K : Type} [Field K] [NumberField K] (v : HeightOneSpectrum (𝓞 K))

lemma lt_exp_succ_iff (x : ℤᵐ⁰) (m : ℤ) : x < exp (m + 1) ↔ x ≤ exp m := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · rw [← exp_log hx, exp_lt_exp, exp_le_exp]; omega

lemma eq_one_of_mul_self {x : ℤᵐ⁰} (h : x * x = 1) : x = 1 := by
  have hx : x ≠ 0 := by rintro rfl; simp at h
  rw [← exp_log hx, ← exp_add, ← exp_zero, exp_inj] at h
  rw [← exp_log hx, ← exp_zero, exp_inj]; omega

def U : Subgroup (v.adicCompletion K)ˣ where
  carrier := {u | Valued.v (u : v.adicCompletion K) = 1}
  mul_mem' {a b} ha hb := by
    simp only [Set.mem_setOf_eq, Units.val_mul, map_mul] at *; rw [ha, hb, one_mul]
  one_mem' := by simp
  inv_mem' {a} ha := by
    simp only [Set.mem_setOf_eq, Units.val_inv_eq_inv_val, map_inv₀] at *; rw [ha, inv_one]

lemma val_eq_one_of_sub_lt {x : v.adicCompletion K} (h : Valued.v (x - 1) < 1) :
    Valued.v x = 1 := by
  have := Valuation.map_one_add_of_lt (Valued.v : Valuation (v.adicCompletion K) ℤᵐ⁰) h
  rwa [add_sub_cancel] at this

def Un (n : ℕ) : Subgroup (v.adicCompletion K)ˣ where
  carrier := {u | Valued.v ((u : v.adicCompletion K) - 1) < exp (-(n : ℤ))}
  mul_mem' {a b} ha hb := by
    simp only [Set.mem_setOf_eq, Units.val_mul] at *
    have hr : exp (-(n : ℤ)) ≤ 1 := by rw [← exp_zero, exp_le_exp]; omega
    have ha1 := val_eq_one_of_sub_lt v (lt_of_lt_of_le ha hr)
    have e : (a : v.adicCompletion K) * b - 1 = a * (b - 1) + (a - 1) := by ring
    rw [e]
    refine lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt ?_ ha)
    rw [map_mul, ha1, one_mul]; exact hb
  one_mem' := by simp
  inv_mem' {a} ha := by
    simp only [Set.mem_setOf_eq, Units.val_inv_eq_inv_val] at *
    have hr : exp (-(n : ℤ)) ≤ 1 := by rw [← exp_zero, exp_le_exp]; omega
    have ha1 := val_eq_one_of_sub_lt v (lt_of_lt_of_le ha hr)
    have ha0 : (a : v.adicCompletion K) ≠ 0 := a.ne_zero
    have e : (a : v.adicCompletion K)⁻¹ - 1 = -((a - 1) * (a : v.adicCompletion K)⁻¹) := by
      field_simp; ring
    rw [e, Valuation.map_neg, map_mul, map_inv₀, ha1, inv_one, mul_one]; exact ha

lemma Un_le_U (n : ℕ) : Un v n ≤ U v := by
  intro u hu
  have hr : exp (-(n : ℤ)) ≤ 1 := by rw [← exp_zero, exp_le_exp]; omega
  exact val_eq_one_of_sub_lt v (lt_of_lt_of_le hu hr)

lemma Un_anti {m n : ℕ} (h : m ≤ n) : Un v n ≤ Un v m := by
  intro u hu
  exact lt_of_lt_of_le hu (show exp (-(n : ℤ)) ≤ exp (-(m : ℤ)) by rw [exp_le_exp]; omega)

noncomputable abbrev Sq : Subgroup (v.adicCompletion K)ˣ := (powMonoidHom 2 : (v.adicCompletion K)ˣ →* _).range

lemma map_U : (U v).map (powMonoidHom 2) = Sq v ⊓ U v := by
  ext s
  simp only [Subgroup.mem_map, Subgroup.mem_inf, MonoidHom.mem_range, powMonoidHom_apply]
  constructor
  · rintro ⟨r, hr, rfl⟩
    refine ⟨⟨r, rfl⟩, ?_⟩
    show Valued.v ((r ^ 2 : (v.adicCompletion K)ˣ) : v.adicCompletion K) = 1
    rw [Units.val_pow_eq_pow_val, map_pow, show Valued.v (r : v.adicCompletion K) = 1 from hr, one_pow]
  · rintro ⟨⟨r, rfl⟩, hs⟩
    refine ⟨r, ?_, rfl⟩
    show Valued.v (r : v.adicCompletion K) = 1
    have : Valued.v ((r ^ 2 : (v.adicCompletion K)ˣ) : v.adicCompletion K) = 1 := hs
    rw [Units.val_pow_eq_pow_val, map_pow, sq] at this
    exact eq_one_of_mul_self this

end ManinKP.DischargeDyadic
namespace ManinKP.DischargeDyadic

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField WithZero
open ManinKP.ZywinaPhiHat ManinKP.ZywinaRegions ManinKP.ZywinaDyadic

variable {K : Type} [Field K] [NumberField K] (v : HeightOneSpectrum (𝓞 K))

lemma mul_lt_exp {a b : ℤᵐ⁰} {m k : ℤ} (ha : a < exp m) (hb : b ≤ exp k) :
    a * b < exp (m + k) := by
  rcases eq_or_ne a 0 with rfl | ha0
  · rw [zero_mul]; exact zero_lt_iff.2 (exp_ne_zero)
  rcases eq_or_ne b 0 with rfl | hb0
  · rw [mul_zero]; exact zero_lt_iff.2 (exp_ne_zero)
  rw [← exp_log ha0, exp_lt_exp] at ha
  rw [← exp_log hb0, exp_le_exp] at hb
  rw [← exp_log ha0, ← exp_log hb0, ← exp_add, exp_lt_exp]; omega

lemma exp_le_mul {a b : ℤᵐ⁰} {m k : ℤ} (ha : exp m ≤ a) (hb : exp k ≤ b) :
    exp (m + k) ≤ a * b := by
  have ha0 : a ≠ 0 := fun h => by rw [h] at ha; exact exp_ne_zero (le_zero_iff.1 ha)
  have hb0 : b ≠ 0 := fun h => by rw [h] at hb; exact exp_ne_zero (le_zero_iff.1 hb)
  rw [← exp_log ha0, exp_le_exp] at ha
  rw [← exp_log hb0, exp_le_exp] at hb
  rw [← exp_log ha0, ← exp_log hb0, ← exp_add, exp_le_exp]; omega

lemma mem_zpowers_neg_one {G : Type*} [Group G] [HasDistribNeg G] {z : G}
    (hz : z ∈ Subgroup.zpowers (-1 : G)) : z = 1 ∨ z = -1 := by
  obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.1 hz
  rcases Int.even_or_odd k with hk | hk
  · left; exact hk.neg_one_zpow
  · right; exact hk.neg_one_zpow

section E

variable {e : ℕ} (he : Valued.v (2 : v.adicCompletion K) = exp (-(e : ℤ)))
include he

lemma val_four_e : Valued.v (4 : v.adicCompletion K) = exp (-((2 * e : ℕ) : ℤ)) := by
  rw [val_four_eq, he, ← exp_add]; congr 1; push_cast; ring

lemma hensel_le : Un v (2 * e) ≤ (U v).map (powMonoidHom 2) := by
  intro t ht
  have ht' : Valued.v ((t : v.adicCompletion K) - 1) < Valued.v (4 : v.adicCompletion K) := by
    rw [val_four_e v he]; exact ht
  obtain ⟨r, hr⟩ := henselFour_adic v _ ht'
  have hr0 : r ≠ 0 := by rintro rfl; rw [mul_zero] at hr; exact t.ne_zero hr
  have ht1 : Valued.v (t : v.adicCompletion K) = 1 := Un_le_U v _ ht
  refine ⟨Units.mk0 r hr0, ?_, ?_⟩
  · show Valued.v r = 1
    rw [hr, map_mul] at ht1; exact eq_one_of_mul_self ht1
  · ext; simp [hr, sq]

lemma neg_one_not_mem : (-1 : (v.adicCompletion K)ˣ) ∉ Un v e := by
  intro h
  have h' : Valued.v (((-1 : (v.adicCompletion K)ˣ) : v.adicCompletion K) - 1) <
      exp (-(e : ℤ)) := h
  rw [Units.val_neg, Units.val_one, show (-1 : v.adicCompletion K) - 1 = -2 by ring,
    Valuation.map_neg, he] at h'
  exact lt_irrefl _ h'

lemma val_add_one_le {y : v.adicCompletion K} (hy : Valued.v (y - 1) < exp (-(e : ℤ))) :
    Valued.v (y + 1) ≤ exp (-(e : ℤ)) := by
  rw [show y + 1 = (y - 1) + 2 by ring]
  exact (Valuation.map_add _ _ _).trans (max_le hy.le he.le)

lemma root : (Un v (2 * e)).comap (powMonoidHom 2) ⊓ U v =
    Un v e ⊔ Subgroup.zpowers (-1 : (v.adicCompletion K)ˣ) := by
  ext x
  simp only [Subgroup.mem_inf, Subgroup.mem_comap, powMonoidHom_apply]
  constructor
  · rintro ⟨hx2, hxU⟩
    have hx2' : Valued.v (((x ^ 2 : (v.adicCompletion K)ˣ) : v.adicCompletion K) - 1) <
        exp (-((2 * e : ℕ) : ℤ)) := hx2
    rw [Units.val_pow_eq_pow_val,
      show (x : v.adicCompletion K) ^ 2 - 1 = (x - 1) * (x + 1) by ring, map_mul] at hx2'
    by_cases h1 : Valued.v ((x : v.adicCompletion K) - 1) < exp (-(e : ℤ))
    · exact Subgroup.mem_sup.2 ⟨x, h1, 1, Subgroup.one_mem _, mul_one x⟩
    by_cases h2 : Valued.v ((x : v.adicCompletion K) + 1) < exp (-(e : ℤ))
    · refine Subgroup.mem_sup.2 ⟨-x, ?_, -1, Subgroup.mem_zpowers _, by simp⟩
      show Valued.v (((-x : (v.adicCompletion K)ˣ) : v.adicCompletion K) - 1) < exp (-(e : ℤ))
      rw [Units.val_neg, show -(x : v.adicCompletion K) - 1 = -(x + 1) by ring, Valuation.map_neg]
      exact h2
    exfalso
    have := exp_le_mul (not_lt.1 h1) (not_lt.1 h2)
    have h3 : exp (-(e : ℤ) + -(e : ℤ)) = exp (-((2 * e : ℕ) : ℤ)) := by
      congr 1; push_cast; ring
    rw [h3] at this
    exact lt_irrefl _ (lt_of_le_of_lt this hx2')
  · intro hx
    obtain ⟨y, hy, z, hz, rfl⟩ := Subgroup.mem_sup.1 hx
    have hz2 : z ^ 2 = 1 := by
      rcases mem_zpowers_neg_one hz with rfl | rfl <;> simp
    have hzU : z ∈ U v := by
      rcases mem_zpowers_neg_one hz with rfl | rfl
      · exact Subgroup.one_mem _
      · show Valued.v (((-1 : (v.adicCompletion K)ˣ) : v.adicCompletion K)) = 1
        rw [Units.val_neg, Units.val_one, Valuation.map_neg, map_one]
    refine ⟨?_, Subgroup.mul_mem _ (Un_le_U v e hy) hzU⟩
    rw [mul_pow, hz2, mul_one]
    show Valued.v (((y ^ 2 : (v.adicCompletion K)ˣ) : v.adicCompletion K) - 1) <
      exp (-((2 * e : ℕ) : ℤ))
    rw [Units.val_pow_eq_pow_val,
      show (y : v.adicCompletion K) ^ 2 - 1 = (y - 1) * (y + 1) by ring, map_mul]
    have := mul_lt_exp (show Valued.v ((y : v.adicCompletion K) - 1) < exp (-(e : ℤ)) from hy)
      (val_add_one_le v he hy)
    convert this using 2; push_cast; ring

lemma relIndex_T : (Un v e).relIndex (Un v e ⊔ Subgroup.zpowers (-1)) = 2 := by
  rw [Subgroup.relIndex_sup_left, ← Subgroup.inf_relIndex_right]
  have hbot : Un v e ⊓ Subgroup.zpowers (-1 : (v.adicCompletion K)ˣ) = ⊥ := by
    rw [eq_bot_iff]
    rintro z ⟨hz1, hz2⟩
    rcases mem_zpowers_neg_one hz2 with h | h
    · exact (Subgroup.mem_bot).2 h
    · rw [h] at hz1; exact absurd hz1 (neg_one_not_mem v he)
  rw [hbot, Subgroup.relIndex_bot_left, Nat.card_zpowers]
  have hne : (-1 : (v.adicCompletion K)ˣ) ≠ 1 := fun h =>
    neg_one_not_mem v he (by rw [h]; exact Subgroup.one_mem _)
  exact orderOf_eq_prime (by simp) hne

end E

end ManinKP.DischargeDyadic
namespace ManinKP.DischargeDyadic

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField WithZero
open ManinKP.ZywinaPhiHat ManinKP.ZywinaRegions ManinKP.ZywinaDyadic

variable {K : Type} [Field K] [NumberField K] (v : HeightOneSpectrum (𝓞 K))

lemma inv_mul_mem_Un_iff {x y : (v.adicCompletion K)ˣ} (hx : Valued.v (x : v.adicCompletion K) = 1)
    (n : ℕ) : x⁻¹ * y ∈ Un v n ↔ Valued.v ((y : v.adicCompletion K) - x) < exp (-(n : ℤ)) := by
  have hx0 : (x : v.adicCompletion K) ≠ 0 := x.ne_zero
  show Valued.v (((x⁻¹ * y : (v.adicCompletion K)ˣ) : v.adicCompletion K) - 1) < _ ↔ _
  have e : (((x⁻¹ * y : (v.adicCompletion K)ˣ) : v.adicCompletion K) - 1) =
      ((y : v.adicCompletion K) - x) * (x : v.adicCompletion K)⁻¹ := by
    rw [Units.val_mul, Units.val_inv_eq_inv_val]; field_simp
  rw [e, map_mul, map_inv₀, hx, inv_one, mul_one]

theorem exists_int_close_exp (w : v.adicCompletion K) (hw : Valued.v w ≤ 1) (n : ℕ) :
    ∃ a : 𝓞 K, Valued.v (w - algebraMap (𝓞 K) (v.adicCompletion K) a) < exp (-(n : ℤ)) := by
  obtain ⟨π₀, hπ₀⟩ := v.valuation_exists_uniformizer' K
  set c : v.adicCompletion K := algebraMap (𝓞 K) (v.adicCompletion K) π₀ ^ n
  have hc : Valued.v c = exp (-(n : ℤ)) := by
    rw [map_pow, IsScalarTower.algebraMap_apply (𝓞 K) K (v.adicCompletion K), val_algebraMap, hπ₀,
      ← exp_nsmul]; congr 1; simp
  have hc0 : c ≠ 0 := fun h => by rw [h, map_zero] at hc; exact exp_ne_zero hc.symm
  have hcl : w ∈ closure (Set.range (algebraMap K (v.adicCompletion K))) := by
    rw [(denseRange_algebraMap K v).closure_range]; trivial
  obtain ⟨_, hk, ⟨k, rfl⟩⟩ := mem_closure_iff_nhds.1 hcl _ (ball_mem_nhds w c hc0)
  simp only [Set.mem_setOf_eq] at hk
  have hk1 : v.valuation K k ≤ 1 := by
    rw [← val_algebraMap]
    have : algebraMap K (v.adicCompletion K) k = w + (algebraMap K _ k - w) := by ring
    rw [this]
    refine (Valuation.map_add _ _ _).trans (max_le hw (hk.le.trans ?_))
    rw [hc, ← exp_zero, exp_le_exp]; omega
  obtain ⟨a, ha⟩ := exists_valuation_sub_lt_of_integer (R := 𝓞 K) v hk1
    (Units.mk0 (exp (-(n : ℤ))) exp_ne_zero)
  refine ⟨a, ?_⟩
  have e : w - algebraMap (𝓞 K) (v.adicCompletion K) a =
      -((algebraMap K (v.adicCompletion K) k - w) +
        algebraMap K (v.adicCompletion K) (algebraMap (𝓞 K) K a - k)) := by
    rw [map_sub, ← IsScalarTower.algebraMap_apply]; ring
  rw [e, Valuation.map_neg]
  refine lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt (hc ▸ hk) ?_)
  rw [val_algebraMap]
  simpa using ha

theorem relIndex_Un_U_ne_zero (n : ℕ) : (Un v n).relIndex (U v) ≠ 0 := by
  classical
  set ι := algebraMap (𝓞 K) (v.adicCompletion K)
  set J : Ideal (𝓞 K) := v.asIdeal ^ (n + 1)
  have hJ : J ≠ ⊥ := pow_ne_zero _ v.ne_bot
  haveI : Finite (𝓞 K ⧸ J) := Ideal.finiteQuotientOfFreeOfNeBot J hJ
  have hr : exp (-(n : ℤ)) ≤ 1 := by rw [← exp_zero, exp_le_exp]; omega
  let g : 𝓞 K → (U v) ⧸ (Un v n).subgroupOf (U v) := fun b =>
    if h : Valued.v (ι b) = 1 then
      QuotientGroup.mk (⟨Units.mk0 (ι b) (fun h0 => by rw [h0, map_zero] at h; exact zero_ne_one h), h⟩ : U v)
    else 1
  haveI : Finite ((U v) ⧸ (Un v n).subgroupOf (U v)) := by
    refine Finite.of_surjective (fun q : 𝓞 K ⧸ J => g (Classical.choose (Ideal.Quotient.mk_surjective q))) ?_
    intro c
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective c
    have hx1 : Valued.v ((x : (v.adicCompletion K)ˣ) : v.adicCompletion K) = 1 := x.2
    obtain ⟨a, ha⟩ := exists_int_close_exp v ((x : (v.adicCompletion K)ˣ) : v.adicCompletion K)
      hx1.le n
    refine ⟨Ideal.Quotient.mk J a, ?_⟩
    set b := Classical.choose (Ideal.Quotient.mk_surjective (Ideal.Quotient.mk J a))
    have hba : b - a ∈ J := Ideal.Quotient.eq.1 (Classical.choose_spec (Ideal.Quotient.mk_surjective (Ideal.Quotient.mk J a)))
    have hvb : Valued.v (ι b - ι a) ≤ exp (-((n + 1 : ℕ) : ℤ)) := by
      rw [← map_sub, val_algebraMap_int, intValuation_le_pow_iff_mem]; exact hba
    have hxb : Valued.v (((x : (v.adicCompletion K)ˣ) : v.adicCompletion K) - ι b) <
        exp (-(n : ℤ)) := by
      have e : ((x : (v.adicCompletion K)ˣ) : v.adicCompletion K) - ι b =
          (((x : (v.adicCompletion K)ˣ) : v.adicCompletion K) - ι a) + -(ι b - ι a) := by ring
      rw [e]
      refine lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt ha ?_)
      rw [Valuation.map_neg]
      exact lt_of_le_of_lt hvb (by rw [exp_lt_exp]; push_cast; omega)
    have hb1 : Valued.v (ι b) = 1 := by
      have e : ι b = ((x : (v.adicCompletion K)ˣ) : v.adicCompletion K) +
          -(((x : (v.adicCompletion K)ˣ) : v.adicCompletion K) - ι b) := by ring
      rw [e, Valuation.map_add_eq_of_lt_left, hx1]
      rw [Valuation.map_neg, hx1]; exact lt_of_lt_of_le hxb hr
    have hb0 : ι b ≠ 0 := fun h0 => by rw [h0, map_zero] at hb1; exact zero_ne_one hb1
    change g b = _
    rw [show g b = QuotientGroup.mk (⟨Units.mk0 (ι b) hb0, hb1⟩ : U v) from dif_pos hb1]
    rw [QuotientGroup.eq, Subgroup.mem_subgroupOf]
    rw [Subgroup.coe_mul, Subgroup.coe_inv]
    exact (inv_mul_mem_Un_iff v (x := Units.mk0 (ι b) hb0) (by rw [Units.val_mk0]; exact hb1) n).2
      (by rw [Units.val_mk0]; exact hxb)
  exact Subgroup.index_ne_zero_of_finite

end ManinKP.DischargeDyadic
namespace ManinKP.DischargeDyadic

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField WithZero
open ManinKP.ZywinaPhiHat ManinKP.ZywinaRegions ManinKP.ZywinaDyadic

variable {K : Type} [Field K] [NumberField K] (v : HeightOneSpectrum (𝓞 K))

lemma val_int_le_one (a : 𝓞 K) :
    Valued.v (algebraMap (𝓞 K) (v.adicCompletion K) a) ≤ 1 := by
  rw [val_algebraMap_int]; exact v.intValuation_le_one a

lemma mul_exp_lt_iff (x : ℤᵐ⁰) (e : ℕ) :
    exp (-((e : ℤ) + 1)) * x < exp (-((2 * e : ℕ) : ℤ)) ↔ x ≤ exp (-(e : ℤ)) := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp only [mul_zero]
    exact ⟨fun _ => zero_le', fun _ => zero_lt_iff.2 exp_ne_zero⟩
  · rw [← exp_log hx, ← exp_add, exp_lt_exp, exp_le_exp]; push_cast; omega

section Psi

variable {e : ℕ} (π₀ : 𝓞 K)
  (hπ : Valued.v (algebraMap (𝓞 K) (v.adicCompletion K) π₀) = exp (-1))

noncomputable def varpi : v.adicCompletion K :=
  algebraMap (𝓞 K) (v.adicCompletion K) π₀ ^ (e + 1)

include hπ in
lemma val_varpi : Valued.v (varpi v (e := e) π₀) = exp (-((e : ℤ) + 1)) := by
  rw [varpi, map_pow, hπ, ← exp_nsmul]; congr 1; simp

include hπ in
lemma val_varpi_mul_le (a : 𝓞 K) :
    Valued.v (varpi v (e := e) π₀ * algebraMap (𝓞 K) (v.adicCompletion K) a) ≤
      exp (-((e : ℤ) + 1)) := by
  rw [map_mul, val_varpi v π₀ hπ]
  calc exp (-((e : ℤ) + 1)) * Valued.v (algebraMap (𝓞 K) (v.adicCompletion K) a)
      ≤ exp (-((e : ℤ) + 1)) * 1 := mul_le_mul' le_rfl (val_int_le_one v a)
    _ = _ := mul_one _

include hπ in
lemma one_add_ne_zero (a : 𝓞 K) :
    1 + varpi v (e := e) π₀ * algebraMap (𝓞 K) (v.adicCompletion K) a ≠ 0 := by
  have h1 : Valued.v (varpi v (e := e) π₀ * algebraMap (𝓞 K) (v.adicCompletion K) a) < 1 :=
    lt_of_le_of_lt (val_varpi_mul_le v π₀ hπ a) (by rw [← exp_zero, exp_lt_exp]; omega)
  intro h
  have := Valuation.map_one_add_of_lt _ h1
  rw [h, map_zero] at this; exact zero_ne_one this

noncomputable def uOf (a : 𝓞 K) : (v.adicCompletion K)ˣ :=
  Units.mk0 _ (one_add_ne_zero v π₀ hπ (e := e) a)

lemma uOf_val (a : 𝓞 K) : ((uOf v π₀ hπ (e := e) a : (v.adicCompletion K)ˣ) : v.adicCompletion K) =
    1 + varpi v (e := e) π₀ * algebraMap (𝓞 K) (v.adicCompletion K) a := rfl

lemma uOf_mem (a : 𝓞 K) : uOf v π₀ hπ (e := e) a ∈ Un v e := by
  show Valued.v (((uOf v π₀ hπ (e := e) a : (v.adicCompletion K)ˣ) : v.adicCompletion K) - 1) < _
  rw [uOf_val, add_sub_cancel_left]
  exact lt_of_le_of_lt (val_varpi_mul_le v π₀ hπ a) (by rw [exp_lt_exp]; omega)

lemma classEq (x y : Un v e) :
    (QuotientGroup.mk x : Un v e ⧸ (Un v (2 * e)).subgroupOf (Un v e)) = QuotientGroup.mk y ↔
      Valued.v (((y : (v.adicCompletion K)ˣ) : v.adicCompletion K) -
        ((x : (v.adicCompletion K)ˣ) : v.adicCompletion K)) < exp (-((2 * e : ℕ) : ℤ)) := by
  rw [QuotientGroup.eq, Subgroup.mem_subgroupOf, Subgroup.coe_mul, Subgroup.coe_inv]
  exact inv_mul_mem_Un_iff v (Un_le_U v e x.2) (2 * e)

noncomputable def psi : 𝓞 K →+ Additive (Un v e ⧸ (Un v (2 * e)).subgroupOf (Un v e)) where
  toFun a := Additive.ofMul (QuotientGroup.mk ⟨uOf v π₀ hπ a, uOf_mem v π₀ hπ a⟩)
  map_zero' := by
    have h0 : (⟨uOf v π₀ hπ (e := e) 0, uOf_mem v π₀ hπ 0⟩ : Un v e) = 1 := by
      ext; simp [uOf_val]
    rw [h0, QuotientGroup.mk_one, ofMul_one]
  map_add' a b := by
    rw [← ofMul_mul, ← QuotientGroup.mk_mul]
    congr 1
    rw [classEq]
    show Valued.v ((uOf v π₀ hπ (e := e) a : v.adicCompletion K) * (uOf v π₀ hπ (e := e) b) -
      (uOf v π₀ hπ (e := e) (a + b))) < _
    rw [uOf_val, uOf_val, uOf_val, map_add]
    have e1 : (1 + varpi v (e := e) π₀ * algebraMap (𝓞 K) (v.adicCompletion K) a) *
        (1 + varpi v (e := e) π₀ * algebraMap (𝓞 K) (v.adicCompletion K) b) -
        (1 + varpi v (e := e) π₀ * (algebraMap (𝓞 K) (v.adicCompletion K) a +
          algebraMap (𝓞 K) (v.adicCompletion K) b)) =
        (varpi v (e := e) π₀ * algebraMap (𝓞 K) (v.adicCompletion K) a) *
          (varpi v (e := e) π₀ * algebraMap (𝓞 K) (v.adicCompletion K) b) := by ring
    rw [e1, map_mul]
    have h := mul_lt_exp (lt_of_le_of_lt (val_varpi_mul_le v (e := e) π₀ hπ a)
      (show exp (-((e : ℤ) + 1)) < exp (-((e : ℤ) + 1) + 1) by rw [exp_lt_exp]; omega))
      (val_varpi_mul_le v (e := e) π₀ hπ b)
    exact lt_of_lt_of_le h (by rw [exp_le_exp]; push_cast; omega)

lemma psi_ker : (psi v π₀ hπ (e := e)).ker = (v.asIdeal ^ e).toAddSubgroup := by
  ext a
  rw [AddMonoidHom.mem_ker, Submodule.mem_toAddSubgroup, ← intValuation_le_pow_iff_mem,
    ← val_algebraMap_int]
  show Additive.ofMul _ = 0 ↔ _
  rw [ofMul_eq_zero, ← QuotientGroup.mk_one, eq_comm, classEq]
  show Valued.v ((uOf v π₀ hπ (e := e) a : v.adicCompletion K) - 1) < _ ↔ _
  rw [uOf_val, add_sub_cancel_left, map_mul, val_varpi v π₀ hπ]
  exact mul_exp_lt_iff _ e

lemma psi_surjective : Function.Surjective (psi v π₀ hπ (e := e)) := by
  intro z
  obtain ⟨x, hx⟩ := QuotientGroup.mk_surjective (Additive.toMul z)
  set u : v.adicCompletion K := ((x : (v.adicCompletion K)ˣ) : v.adicCompletion K)
  have hu : Valued.v (u - 1) < exp (-(e : ℤ)) := x.2
  have hu' : Valued.v (u - 1) ≤ exp (-((e : ℤ) + 1)) := by
    rw [← lt_exp_succ_iff]; convert hu using 2; ring
  have hϖ := val_varpi v (e := e) π₀ hπ
  have hϖ0 : varpi v (e := e) π₀ ≠ 0 := fun h => by
    rw [h, map_zero] at hϖ; exact exp_ne_zero hϖ.symm
  set w := (u - 1) * (varpi v (e := e) π₀)⁻¹
  have hw : Valued.v w ≤ 1 := by
    rw [map_mul, map_inv₀, hϖ]
    calc Valued.v (u - 1) * (exp (-((e : ℤ) + 1)))⁻¹
        ≤ exp (-((e : ℤ) + 1)) * (exp (-((e : ℤ) + 1)))⁻¹ := mul_le_mul' hu' le_rfl
      _ = 1 := mul_inv_cancel₀ exp_ne_zero
  obtain ⟨a, ha⟩ := exists_int_close_exp v w hw e
  refine ⟨a, ?_⟩
  change Additive.ofMul _ = Additive.ofMul (Additive.toMul z)
  rw [← hx]

  congr 1
  rw [classEq]
  show Valued.v (u - (uOf v π₀ hπ (e := e) a : v.adicCompletion K)) < _
  rw [uOf_val]
  have e1 : u - (1 + varpi v (e := e) π₀ * algebraMap (𝓞 K) (v.adicCompletion K) a) =
      (w - algebraMap (𝓞 K) (v.adicCompletion K) a) * varpi v (e := e) π₀ := by
    simp only [w]; field_simp; ring
  rw [e1, map_mul]
  exact lt_of_lt_of_le (mul_lt_exp ha hϖ.le) (by rw [exp_le_exp]; push_cast; omega)

include hπ in

theorem relIndex_W_V : (Un v (2 * e)).relIndex (Un v e) = Ideal.absNorm (v.asIdeal ^ e) := by
  have h1 : (Un v (2 * e)).relIndex (Un v e) =
      Nat.card (Additive (Un v e ⧸ (Un v (2 * e)).subgroupOf (Un v e))) := rfl
  rw [h1, ← Nat.card_congr (QuotientAddGroup.quotientKerEquivOfSurjective _
    (psi_surjective v π₀ hπ (e := e))).toEquiv, psi_ker]
  rw [Ideal.absNorm_apply, Submodule.cardQuot_apply]; rfl

end Psi

end ManinKP.DischargeDyadic
namespace ManinKP.DischargeDyadic

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField
open ManinKP.ZywinaPhiHat

variable {K : Type} [Field K] [NumberField K]

theorem absNorm_span_two :
    Ideal.absNorm (Ideal.span {(2 : 𝓞 K)}) = 2 ^ Module.finrank ℚ K := by
  rw [Ideal.absNorm_span_singleton]
  have : (2 : 𝓞 K) = algebraMap ℤ (𝓞 K) 2 := (map_ofNat _ 2).symm
  rw [this, Algebra.norm_algebraMap, RingOfIntegers.rank]
  simp

open Classical in
theorem prod_of_local (A : Finset (HeightOneSpectrum (𝓞 K)))
    (hA : ∀ v : HeightOneSpectrum (𝓞 K), (2 : 𝓞 K) ∈ v.asIdeal → v ∈ A)
    (hloc : ∀ v : HeightOneSpectrum (𝓞 K), Nat.card (SqCl (v.adicCompletion K)) =
      4 * Ideal.absNorm (v.maxPowDividing (Ideal.span {(2 : 𝓞 K)}))) :
    ∏ v ∈ A.filter (fun v => (2 : 𝓞 K) ∈ v.asIdeal), Nat.card (SqCl (v.adicCompletion K)) =
      4 ^ (A.filter (fun v => (2 : 𝓞 K) ∈ v.asIdeal)).card * 2 ^ Module.finrank ℚ K := by
  set I : Ideal (𝓞 K) := Ideal.span {(2 : 𝓞 K)}
  have hI : I ≠ 0 := by
    rw [Ne, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot]; norm_num
  have hsupp : Function.mulSupport (fun v : HeightOneSpectrum (𝓞 K) => v.maxPowDividing I) ⊆
      ↑(A.filter (fun v => (2 : 𝓞 K) ∈ v.asIdeal)) := by
    intro v hv
    rw [Function.mem_mulSupport] at hv
    have hc : (Associates.mk v.asIdeal).count (Associates.mk I).factors ≠ 0 := by
      intro h0; apply hv; rw [maxPowDividing, h0, pow_zero]
    rw [Associates.count_ne_zero_iff_dvd hI v.irreducible, Ideal.dvd_span_singleton] at hc
    simp only [Finset.coe_filter, Set.mem_setOf_eq]
    exact ⟨hA v hc, hc⟩
  have h := Ideal.finprod_heightOneSpectrum_factorization hI
  rw [finprod_eq_prod_of_mulSupport_subset _ hsupp] at h
  rw [Finset.prod_congr rfl (fun v _ => hloc v), Finset.prod_mul_distrib, Finset.prod_const,
    ← map_prod, h, absNorm_span_two]

end ManinKP.DischargeDyadic
namespace ManinKP.DischargeDyadic

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField WithZero
open ManinKP.ZywinaPhiHat ManinKP.ZywinaRegions ManinKP.ZywinaDyadic

variable {K : Type} [Field K] [NumberField K] (v : HeightOneSpectrum (𝓞 K))

section Two

variable (π₀ : 𝓞 K) (hπ : Valued.v (algebraMap (𝓞 K) (v.adicCompletion K) π₀) = exp (-1))
include hπ

lemma pi_ne_zero : algebraMap (𝓞 K) (v.adicCompletion K) π₀ ≠ 0 := fun h => by
  rw [h, map_zero] at hπ; exact exp_ne_zero hπ.symm

noncomputable def piU : (v.adicCompletion K)ˣ := Units.mk0 _ (pi_ne_zero v π₀ hπ)

lemma val_piU_zpow (k : ℤ) :
    Valued.v (((piU v π₀ hπ ^ k : (v.adicCompletion K)ˣ)) : v.adicCompletion K) = exp (-k) := by
  rw [Units.val_zpow_eq_zpow_val, map_zpow₀]
  show Valued.v (algebraMap (𝓞 K) (v.adicCompletion K) π₀) ^ k = _
  rw [hπ, ← exp_zsmul]; congr 1; simp

lemma mem_sup_iff (b : (v.adicCompletion K)ˣ) :
    b ∈ U v ⊔ Sq v ↔ ∃ k : ℤ, Valued.v (b : v.adicCompletion K) = exp (2 * k) := by
  constructor
  · intro hb
    obtain ⟨y, hy, z, ⟨r, rfl⟩, rfl⟩ := Subgroup.mem_sup.1 hb
    have hy1 : Valued.v (y : v.adicCompletion K) = 1 := hy
    have hr0 : Valued.v (r : v.adicCompletion K) ≠ 0 := (Valuation.ne_zero_iff _).2 r.ne_zero
    refine ⟨log (Valued.v (r : v.adicCompletion K)), ?_⟩
    rw [powMonoidHom_apply, Units.val_mul, Units.val_pow_eq_pow_val, map_mul, map_pow, hy1, one_mul,
      ← exp_log hr0, ← exp_nsmul, log_exp]
    congr 1
  · rintro ⟨k, hk⟩
    have e1 : b = (b * piU v π₀ hπ ^ (2 * k)) * (piU v π₀ hπ ^ (-k)) ^ 2 := by
      rw [← zpow_natCast, ← zpow_mul, mul_assoc, ← zpow_add]
      rw [show 2 * k + -k * ((2 : ℕ) : ℤ) = 0 by push_cast; ring, zpow_zero, mul_one]
    rw [e1]
    refine Subgroup.mul_mem_sup ?_ ⟨piU v π₀ hπ ^ (-k), rfl⟩
    show Valued.v (((b * piU v π₀ hπ ^ (2 * k) : (v.adicCompletion K)ˣ)) : v.adicCompletion K) = 1
    rw [Units.val_mul, map_mul, hk, val_piU_zpow, ← exp_add, ← exp_zero]; congr 1; ring

lemma index_sup : (U v ⊔ Sq v).index = 2 := by
  rw [Subgroup.index_eq_two_iff]
  refine ⟨piU v π₀ hπ, fun b => ?_⟩
  rw [mem_sup_iff v π₀ hπ, mem_sup_iff v π₀ hπ, Units.val_mul, map_mul]
  have hb0 : Valued.v (b : v.adicCompletion K) ≠ 0 := (Valuation.ne_zero_iff _).2 b.ne_zero
  have hp : Valued.v ((piU v π₀ hπ : (v.adicCompletion K)ˣ) : v.adicCompletion K) = exp (-1) := hπ
  rw [hp, ← exp_log hb0, ← exp_add]
  simp only [exp_inj]
  set m := log (Valued.v (b : v.adicCompletion K))
  rcases Int.even_or_odd' m with ⟨j, hj | hj⟩
  · exact Or.inr ⟨⟨j, by omega⟩, fun ⟨k, hk⟩ => by omega⟩
  · exact Or.inl ⟨⟨j, by omega⟩, fun ⟨k, hk⟩ => by omega⟩

end Two

theorem card_sqCl_local :
    Nat.card (SqCl (v.adicCompletion K)) =
      4 * Ideal.absNorm (v.maxPowDividing (Ideal.span {(2 : 𝓞 K)})) := by
  set e := (Associates.mk v.asIdeal).count (Associates.mk (Ideal.span {(2 : 𝓞 K)})).factors
  have he : Valued.v (2 : v.adicCompletion K) = exp (-(e : ℤ)) := by
    rw [← map_ofNat (algebraMap (𝓞 K) (v.adicCompletion K)) 2, val_algebraMap_int,
      intValuation_if_neg _ (by norm_num)]
  obtain ⟨π₀, hπ₀⟩ := v.valuation_exists_uniformizer' K
  have hπ : Valued.v (algebraMap (𝓞 K) (v.adicCompletion K) π₀) = exp (-1) := by
    rw [IsScalarTower.algebraMap_apply (𝓞 K) K (v.adicCompletion K), val_algebraMap]; exact hπ₀
  show (Sq v).index = 4 * Ideal.absNorm (v.asIdeal ^ e)
  have hT : Subgroup.zpowers (-1 : (v.adicCompletion K)ˣ) ≤ U v := by
    rw [Subgroup.zpowers_le]
    show Valued.v (((-1 : (v.adicCompletion K)ˣ)) : v.adicCompletion K) = 1
    rw [Units.val_neg, Units.val_one, Valuation.map_neg, map_one]
  have hmapU : (U v).map (powMonoidHom 2) ≤ U v := by rw [map_U]; exact inf_le_right
  have hsupU : Un v e ⊔ Subgroup.zpowers (-1) ≤ U v := sup_le (Un_le_U v e) hT

  rw [← Subgroup.relIndex_mul_index (le_sup_right : Sq v ≤ U v ⊔ Sq v), index_sup v π₀ hπ,
    Subgroup.relIndex_sup_right, ← Subgroup.inf_relIndex_right, ← map_U]

  have h1 := Subgroup.relIndex_mul_relIndex (Un v (2 * e)) ((U v).map (powMonoidHom 2)) (U v)
    (hensel_le v he) hmapU
  have h2 := Subgroup.relIndex_mul_relIndex (Un v (2 * e)) (Un v e ⊔ Subgroup.zpowers (-1)) (U v)
    ((Un_anti v (by omega)).trans le_sup_left) hsupU
  have h3 := Subgroup.relIndex_mul_relIndex (Un v (2 * e)) (Un v e) (Un v e ⊔ Subgroup.zpowers (-1))
    (Un_anti v (by omega)) le_sup_left
  rw [← Subgroup.relIndex_comap, ← Subgroup.inf_relIndex_right, root v he] at h1
  rw [relIndex_T v he, relIndex_W_V v π₀ hπ] at h3
  have hx : (Un v e ⊔ Subgroup.zpowers (-1 : (v.adicCompletion K)ˣ)).relIndex (U v) ≠ 0 := by
    intro h0
    have := Subgroup.relIndex_dvd_of_le_left (U v) (le_sup_left :
      Un v e ≤ Un v e ⊔ Subgroup.zpowers (-1 : (v.adicCompletion K)ˣ))
    rw [h0, zero_dvd_iff] at this
    exact relIndex_Un_U_ne_zero v e this
  rw [← h3, ← h1] at h2
  have key := Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hx) ((mul_comm _ _).trans h2)
  rw [← key]; ring

theorem dyadicSquareClassCount_proved : ZywinaRegions.DyadicSquareClassCount := by
  intro K _ _ A hA
  exact prod_of_local A hA (fun v => card_sqCl_local v)

end ManinKP.DischargeDyadic

end

-- KPTwistSelmerFinite
section
namespace ManinKP.TwistSelmer

open WeierstrassCurve WeierstrassCurve.Affine Polynomial IsDedekindDomain NumberField
open scoped NumberField

variable {K : Type*} [Field K] [NumberField K] [DecidableEq K] {W : Affine K} [W.IsElliptic]
  [W.IsCharNeTwoNF] {e₁ e₂ e₃ : K}

abbrev KS2 (K : Type*) [Field K] [NumberField K] (S : Set (HeightOneSpectrum (𝓞 K))) :
    Subgroup (Units.modPow K 2) :=
  selmerGroup (R := 𝓞 K) (K := K) (S := S) (n := 2)

def GoodOutside (e₁ e₂ e₃ : K) (S : Set (HeightOneSpectrum (𝓞 K))) : Prop :=
  ∀ v ∉ S, v.valuation K e₁ ≤ 1 ∧ v.valuation K e₂ ≤ 1 ∧ v.valuation K e₃ ≤ 1 ∧
    v.valuation K (e₁ - e₂) = 1 ∧ v.valuation K (e₁ - e₃) = 1 ∧ v.valuation K (e₂ - e₃) = 1

lemma valued_algebraMap (v : HeightOneSpectrum (𝓞 K)) (k : K) :
    Valued.v (algebraMap K (v.adicCompletion K) k) = v.valuation K k :=
  HeightOneSpectrum.valuedAdicCompletion_eq_valuation' v k

lemma valuationOfNeZeroMod_eq_one_of_mem (v : HeightOneSpectrum (𝓞 K)) (u : Kˣ)
    (hu : resM (v.adicCompletion K) (QuotientGroup.mk u) ∈
      evenClasses (Valued.v : Valuation (v.adicCompletion K) (WithZero (Multiplicative ℤ)))) :
    v.valuationOfNeZeroMod 2 (QuotientGroup.mk u) = 1 := by
  rw [resM, Units.modPow.map_mk] at hu
  obtain ⟨s, hs⟩ := evenVal_of_mk_mem _ hu
  simp only [Units.coe_map, MonoidHom.coe_coe, RingHom.toMonoidHom_eq_coe] at hs
  rw [valued_algebraMap, ← HeightOneSpectrum.valuationOfNeZero_eq] at hs
  have hs0 : Valued.v s ≠ 0 := by
    intro h0; rw [h0] at hs; simp at hs
  obtain ⟨g, hg⟩ := WithZero.ne_zero_iff_exists.mp hs0
  rw [← hg, ← WithZero.coe_pow, WithZero.coe_inj] at hs
  rw [HeightOneSpectrum.valuationOfNeZeroMod_mk_eq_one_iff, hs, toAdd_pow]
  exact ⟨Multiplicative.toAdd g, by push_cast; ring⟩

theorem selmer_le_selmerGroup (h : Split W e₁ e₂ e₃) (S : Set (HeightOneSpectrum (𝓞 K)))
    (hS : GoodOutside e₁ e₂ e₃ S) : selmer h ≤ (KS2 K S).prod (KS2 K S) := by
  intro m hm
  obtain ⟨m₁, m₂⟩ := m
  obtain ⟨u, rfl⟩ := QuotientGroup.mk_surjective m₁
  obtain ⟨u', rfl⟩ := QuotientGroup.mk_surjective m₂
  have key : ∀ v ∉ S,
      (resM (v.adicCompletion K) (QuotientGroup.mk u),
        resM (v.adicCompletion K) (QuotientGroup.mk u')) ∈
        (evenClasses (Valued.v : Valuation (v.adicCompletion K) (WithZero (Multiplicative ℤ)))).prod
          (evenClasses (Valued.v : Valuation (v.adicCompletion K) (WithZero (Multiplicative ℤ)))) := by
    intro v hv
    classical
    have hloc := Subgroup.mem_iInf.mp (Subgroup.mem_inf.mp hm).1 v
    rw [localCondition, Subgroup.mem_comap] at hloc
    obtain ⟨g1, g2, g3, g12, g13, g23⟩ := hS v hv
    refine range_δ_le_even _ (h.baseChange _) ?_ ?_ ?_ ?_ ?_ ?_ hloc
    · rw [valued_algebraMap]; exact g1
    · rw [valued_algebraMap]; exact g2
    · rw [valued_algebraMap]; exact g3
    · rw [← map_sub, valued_algebraMap]; exact g12
    · rw [← map_sub, valued_algebraMap]; exact g13
    · rw [← map_sub, valued_algebraMap]; exact g23
  refine ⟨fun v hv ↦ valuationOfNeZeroMod_eq_one_of_mem v u (key v hv).1,
    fun v hv ↦ valuationOfNeZeroMod_eq_one_of_mem v u' (key v hv).2⟩

theorem finite_selmer (h : Split W e₁ e₂ e₃) (S : Set (HeightOneSpectrum (𝓞 K)))
    (hSf : S.Finite) (hS : GoodOutside e₁ e₂ e₃ S) : Finite (selmer h) := by
  have : Finite (KS2 K S) := finite_selmerGroup_of_numberField K S 2 hSf
  have : Finite ((KS2 K S).prod (KS2 K S)) :=
    Finite.of_equiv _ (Subgroup.prodEquiv (KS2 K S) (KS2 K S)).toEquiv.symm
  exact Finite.of_injective _ (Subgroup.inclusion_injective (selmer_le_selmerGroup h S hS))

theorem selmer_le_of_criterion (h : Split W e₁ e₂ e₃) (S : Set (HeightOneSpectrum (𝓞 K)))
    (hS : GoodOutside e₁ e₂ e₃ S) (T : Set (HeightOneSpectrum (𝓞 K)))
    (G : Subgroup (Units.modPow K 2 × Units.modPow K 2))
    (hcrit : ∀ m ∈ (KS2 K S).prod (KS2 K S),
      (∀ p ∈ T, m ∈ (open Classical in localCondition h (p.adicCompletion K))) → m ∈ G) :
    selmer h ≤ G := by
  intro m hm
  refine hcrit m (selmer_le_selmerGroup h S hS hm) fun p _ ↦ ?_
  classical
  convert Subgroup.mem_iInf.mp (Subgroup.mem_inf.mp hm).1 p

theorem eq_two_smul_add_of_selmer_le (h : Split W e₁ e₂ e₃)
    (hmin : ∀ m ∈ selmer h, m ∈ torsImage e₁ e₂ e₃) (P : W.Point) :
    ∃ T Q : W.Point, 2 • T = 0 ∧ P = T + 2 • Q := by
  obtain ⟨T, hT2, hT⟩ := exists_torsion_of_mem_torsImage h
    (hmin _ (range_δ_le_selmer h ⟨.ofAdd P, rfl⟩))
  obtain ⟨Q, hQ⟩ := two_dvd_of_δ_eq_one h (P - T) (by
    rw [ofAdd_sub, _root_.map_div, hT, div_self'])
  exact ⟨T, Q, hT2, by rw [← hQ]; abel⟩

end ManinKP.TwistSelmer

end

-- ZywinaLocalBridge
section
namespace ManinKP.ZywinaLocal

open WeierstrassCurve WeierstrassCurve.Affine Polynomial IsDedekindDomain NumberField
open ManinKP.TwistSelmer
open scoped NumberField

section Generic

variable {L : Type*} [Field L]

theorem sqClass_eq_sqc (x : L) : ZywinaPhiHat.sqClass x = sqc x := by
  by_cases hx : x = 0
  · rw [hx, sqc_zero]; unfold ZywinaPhiHat.sqClass; exact dif_pos rfl
  · rw [sqc_of_ne hx]; unfold ZywinaPhiHat.sqClass; exact dif_neg hx

lemma zywina_eq_iff {a b d x y : L}
    (h : y ^ 2 = x ^ 3 + (-2 * ZywinaPhiHat.zA a b d) * x ^ 2 +
      (ZywinaPhiHat.zA a b d ^ 2 - 4 * ZywinaPhiHat.zB a b d) * x) :
    (isoCurve' (4 * a * (a + b) * d) (2 * a * (a + b) ^ 2 * (a - b) * d ^ 2)).toAffine.Equation
      x y := by
  rw [isoCurve'_eq, (isK_kCurve _ _).equation_iff]
  simp only [ZywinaPhiHat.zA, ZywinaPhiHat.zB] at h
  linear_combination h

variable {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀] (ν : Valuation L Γ₀)

theorem kummerImage_zywina_le_even {a b d : L} (h2 : ν (2 : L) = 1) (ha : ν a = 1)
    (hab : ν (a + b) = 1) (hd : ν d = 1) :
    ZywinaPhiHat.kummerImage (-2 * ZywinaPhiHat.zA a b d)
        (ZywinaPhiHat.zA a b d ^ 2 - 4 * ZywinaPhiHat.zB a b d) ≤ evenClasses ν := by
  rw [ZywinaPhiHat.kummerImage, Subgroup.closure_le]
  obtain ⟨-, vB⟩ := zywina_vals ν h2 ha hab hd
  have eB : ZywinaPhiHat.zA a b d ^ 2 - 4 * ZywinaPhiHat.zB a b d =
      8 * a * (a + b) ^ 3 * d ^ 2 := (ZywinaPhiHat.zywina_isogenous_coeffs a b d).2
  rintro c (rfl | ⟨x, y, hx, hxy, rfl⟩)
  · rw [sqClass_eq_sqc, eB]
    have hB0 : 8 * a * (a + b) ^ 3 * d ^ 2 ≠ 0 := fun h0 ↦ by
      rw [h0, map_zero] at vB; exact zero_ne_one vB
    exact sqc_mem_evenClasses ν hB0 ⟨1, by rw [vB]; simp⟩
  · rw [sqClass_eq_sqc]
    exact sqc_mem_evenClasses ν hx
      (localImage_subset_units_of_good ν h2 ha hab hd (zywina_eq_iff hxy) hx)

theorem kummerImage_zywina_eq_bot (hsq : ∀ t : L, ν (t - 1) < 1 → IsSquare t) {a b d : L}
    (h2 : ν (2 : L) = 1) (ha : ν a = 1) (hab : ν (a + b) = 1) (hd : ν d = 1)
    (hlt : ν (a - b) < 1) (hodd : ∀ s : L, ν s ^ 2 ≠ ν (a - b)) :
    ZywinaPhiHat.kummerImage (-2 * ZywinaPhiHat.zA a b d)
        (ZywinaPhiHat.zA a b d ^ 2 - 4 * ZywinaPhiHat.zB a b d) = ⊥ := by
  obtain ⟨hBsq, hx⟩ := localImage_trivial_case_001 ν hsq h2 ha hab hd hlt hodd
  rw [ZywinaPhiHat.kummerImage, Subgroup.closure_eq_bot_iff]
  have eB : ZywinaPhiHat.zA a b d ^ 2 - 4 * ZywinaPhiHat.zB a b d =
      8 * a * (a + b) ^ 3 * d ^ 2 := (ZywinaPhiHat.zywina_isogenous_coeffs a b d).2
  obtain ⟨-, vB⟩ := zywina_vals ν h2 ha hab hd
  rintro c (rfl | ⟨x, y, hx0, hxy, rfl⟩)
  · rw [sqClass_eq_sqc, eB]
    have hB0 : 8 * a * (a + b) ^ 3 * d ^ 2 ≠ 0 := fun h0 ↦ by
      rw [h0, map_zero] at vB; exact zero_ne_one vB
    exact (sqc_eq_one_iff hB0).mpr hBsq
  · rw [sqClass_eq_sqc]
    exact (sqc_eq_one_iff hx0).mpr (hx x y (zywina_eq_iff hxy) hx0)

end Generic

section NumberField

variable {K : Type*} [Field K] [NumberField K]

lemma kummerImage_algebraMap (L : Type*) [Field L] [Algebra K L] (a b d : K) :
    ZywinaPhiHat.kummerImage (algebraMap K L (-2 * ZywinaPhiHat.zA a b d))
        (algebraMap K L (ZywinaPhiHat.zA a b d ^ 2 - 4 * ZywinaPhiHat.zB a b d)) =
      ZywinaPhiHat.kummerImage
        (-2 * ZywinaPhiHat.zA (algebraMap K L a) (algebraMap K L b) (algebraMap K L d))
        (ZywinaPhiHat.zA (algebraMap K L a) (algebraMap K L b) (algebraMap K L d) ^ 2 -
          4 * ZywinaPhiHat.zB (algebraMap K L a) (algebraMap K L b) (algebraMap K L d)) := by
  congr 1 <;> simp only [ZywinaPhiHat.zA, ZywinaPhiHat.zB, map_mul, map_neg, map_sub, map_add,
    map_pow, map_ofNat]

lemma local_mem (a b d : K) (σ : Units.modPow K 2)
    (hσ : σ ∈ ZywinaPhiHat.selPhi (ZywinaPhiHat.zA a b d) (ZywinaPhiHat.zB a b d))
    (v : HeightOneSpectrum (𝓞 K)) :
    ZywinaPhiHat.resSq (v.adicCompletion K) σ ∈ ZywinaPhiHat.kummerImage
        (-2 * ZywinaPhiHat.zA (algebraMap K (v.adicCompletion K) a)
          (algebraMap K (v.adicCompletion K) b) (algebraMap K (v.adicCompletion K) d))
        (ZywinaPhiHat.zA (algebraMap K (v.adicCompletion K) a)
            (algebraMap K (v.adicCompletion K) b) (algebraMap K (v.adicCompletion K) d) ^ 2 -
          4 * ZywinaPhiHat.zB (algebraMap K (v.adicCompletion K) a)
            (algebraMap K (v.adicCompletion K) b) (algebraMap K (v.adicCompletion K) d)) := by
  rw [← kummerImage_algebraMap]
  have := Subgroup.mem_iInf.mp (Subgroup.mem_inf.mp hσ).1 v
  exact this

theorem selPhi_le_selmerGroup (a b d : K) (S : Set (HeightOneSpectrum (𝓞 K)))
    (hgood : ∀ v ∉ S, (2 : 𝓞 K) ∉ v.asIdeal ∧ v.valuation K a = 1 ∧
      v.valuation K (a + b) = 1 ∧ v.valuation K d = 1) :
    ZywinaPhiHat.selPhi (ZywinaPhiHat.zA a b d) (ZywinaPhiHat.zB a b d) ≤
      selmerGroup (R := 𝓞 K) (K := K) (S := S) (n := 2) := by
  classical
  intro σ hσ v hv
  obtain ⟨u, rfl⟩ := QuotientGroup.mk_surjective σ
  obtain ⟨h2, ha, hab, hd⟩ := hgood v hv
  have hloc := local_mem a b d _ hσ v
  refine valuationOfNeZeroMod_eq_one_of_mem v u ?_
  refine kummerImage_zywina_le_even _ (TauHilbert.adicCompletion_val_two v h2) ?_ ?_ ?_ hloc
  · rw [valued_algebraMap]; exact ha
  · rw [← map_add, valued_algebraMap]; exact hab
  · rw [valued_algebraMap]; exact hd

lemma sq_ne_exp_neg_one {L : Type*} [Field L] (ν : Valuation L (WithZero (Multiplicative ℤ)))
    (s : L) : ν s ^ 2 ≠ WithZero.exp (-1 : ℤ) := by
  by_cases hs : ν s = 0
  · rw [hs]; simp [WithZero.exp]
  obtain ⟨g, hg⟩ := WithZero.ne_zero_iff_exists.mp hs
  rw [← hg, ← WithZero.coe_pow,
    show WithZero.exp (-1 : ℤ) = ((Multiplicative.ofAdd (-1 : ℤ) : Multiplicative ℤ) :
      WithZero (Multiplicative ℤ)) from rfl, Ne, WithZero.coe_inj]
  intro h
  have := congrArg Multiplicative.toAdd h
  rw [toAdd_pow, toAdd_ofAdd, nsmul_eq_mul] at this
  push_cast at this
  omega

lemma kummerImage_eq_bot_at (a b d : K) (p : HeightOneSpectrum (𝓞 K))
    (hp2 : (2 : 𝓞 K) ∉ p.asIdeal) (ha : p.valuation K a = 1) (hab : p.valuation K (a + b) = 1)
    (hd : p.valuation K d = 1) (hamb : p.valuation K (a - b) = WithZero.exp (-1 : ℤ)) :
    ZywinaPhiHat.kummerImage
        (-2 * ZywinaPhiHat.zA (algebraMap K (p.adicCompletion K) a)
          (algebraMap K (p.adicCompletion K) b) (algebraMap K (p.adicCompletion K) d))
        (ZywinaPhiHat.zA (algebraMap K (p.adicCompletion K) a)
            (algebraMap K (p.adicCompletion K) b) (algebraMap K (p.adicCompletion K) d) ^ 2 -
          4 * ZywinaPhiHat.zB (algebraMap K (p.adicCompletion K) a)
            (algebraMap K (p.adicCompletion K) b) (algebraMap K (p.adicCompletion K) d)) = ⊥ := by
  have hv : Valued.v (algebraMap K (p.adicCompletion K) a - algebraMap K (p.adicCompletion K) b) =
      WithZero.exp (-1 : ℤ) := by
    classical
    rw [← map_sub, valued_algebraMap, hamb]
  classical
  refine kummerImage_zywina_eq_bot _ (TauHilbert.adicCompletion_isSquare_of_val_sub_one_lt p hp2)
    (TauHilbert.adicCompletion_val_two p hp2) ?_ ?_ ?_ ?_ ?_
  · rw [valued_algebraMap]; exact ha
  · rw [← map_add, valued_algebraMap]; exact hab
  · rw [valued_algebraMap]; exact hd
  · rw [hv]; exact WithZero.exp_lt_exp.mpr (by norm_num)
  · intro s; rw [hv]; exact sq_ne_exp_neg_one _ s

theorem selPhi_locRes_eq_one (a b d : K) (p : HeightOneSpectrum (𝓞 K))
    (hp2 : (2 : 𝓞 K) ∉ p.asIdeal) (ha : p.valuation K a = 1) (hab : p.valuation K (a + b) = 1)
    (hd : p.valuation K d = 1) (hamb : p.valuation K (a - b) = WithZero.exp (-1 : ℤ)) :
    ∀ σ ∈ ZywinaPhiHat.selPhi (ZywinaPhiHat.zA a b d) (ZywinaPhiHat.zB a b d),
      ZywinaSelmer.locRes p σ = 1 := by
  intro σ hσ
  have h := local_mem a b d σ hσ p
  rw [kummerImage_eq_bot_at a b d p hp2 ha hab hd hamb, Subgroup.mem_bot] at h
  exact h

theorem finCard_eq_one_of_case001 (a b d : K) (p : HeightOneSpectrum (𝓞 K))
    (hp2 : (2 : 𝓞 K) ∉ p.asIdeal) (ha : p.valuation K a = 1) (hab : p.valuation K (a + b) = 1)
    (hd : p.valuation K d = 1) (hamb : p.valuation K (a - b) = WithZero.exp (-1 : ℤ)) :
    ZywinaPhiHat.finCard (-2 * ZywinaPhiHat.zA a b d)
      (ZywinaPhiHat.zA a b d ^ 2 - 4 * ZywinaPhiHat.zB a b d) p = 1 := by
  rw [ZywinaPhiHat.finCard, kummerImage_algebraMap, kummerImage_eq_bot_at a b d p hp2 ha hab hd hamb]
  exact Subgroup.card_bot

theorem isSquare_iff_residue_adic (p : HeightOneSpectrum (𝓞 K)) (hp2 : (2 : 𝓞 K) ∉ p.asIdeal)
    {c : p.adicCompletion K} (hc : Valued.v c = 1) :
    IsSquare c ↔ ∃ s : p.adicCompletion K, Valued.v (c - s ^ 2) < 1 :=
  isSquare_iff_residue Valued.v (TauHilbert.adicCompletion_isSquare_of_val_sub_one_lt p hp2) hc

open Classical in

theorem twist_range_δ_eq_adic (p : HeightOneSpectrum (𝓞 K)) (hp2 : (2 : 𝓞 K) ∉ p.asIdeal)
    {a b d : p.adicCompletion K} [(twist a b d).IsElliptic] (ha : Valued.v a = 1)
    (hb : Valued.v b = 1) (hab : Valued.v (a - b) = 1)
    (hodd : ∀ s : p.adicCompletion K, Valued.v s ^ 2 ≠ Valued.v d ^ 3) :
    ((δ (twist_split a b d)).range : Set _) =
      {1, (sqc (a * b), sqc (-(d * a))), (sqc (d * a), sqc (a * (a - b))),
        (sqc (d * b), sqc (d * (b - a)))} :=
  twist_range_δ_eq Valued.v (TauHilbert.adicCompletion_isSquare_of_val_sub_one_lt p hp2)
    ha hb hab hodd

end NumberField

end ManinKP.ZywinaLocal

end

-- DischargeCassels
section
namespace ManinKP.DischargeCassels

open Module

section Abstract

variable {G : Type*} [CommGroup G]

theorem two_nsmul_additive (hG : ∀ g : G, g * g = 1) (x : Additive G) : (2 : ℕ) • x = 0 := by
  rw [two_nsmul]
  exact hG (Additive.toMul x)

theorem zmod2_add_self (z : ZMod 2) : z + z = 0 := by
  have h : ∀ z : ZMod 2, z + z = 0 := by decide
  exact h z

variable [Finite G]

theorem card_inf_mul_card_eq (hG : ∀ g : G, g * g = 1)
    (P : G → G → ZMod 2) (hmul : ∀ a b c, P a (b * c) = P a b + P a c)
    (hsymm : ∀ a b, P a b = P b a) (hnd : ∀ a, (∀ b, P a b = 0) → a = 1)
    (W L Lh : Subgroup G) (hiso : ∀ a ∈ W, ∀ b ∈ W, P a b = 0)
    (hW : Nat.card W * Nat.card W = Nat.card G)
    (hLh : ∀ a, a ∈ Lh ↔ ∀ b ∈ L, P a b = 0) :
    Nat.card (W ⊓ L : Subgroup G) * Nat.card W = Nat.card (W ⊓ Lh : Subgroup G) * Nat.card L := by
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  letI : Module (ZMod 2) (Additive G) := AddCommGroup.zmodModule (two_nsmul_additive hG)
  have hP1 : ∀ a, P a 1 = 0 := fun a => by
    have h := hmul a 1 1
    rw [mul_one] at h
    have : P a 1 + P a 1 = 0 := by
      exact zmod2_add_self _
    rw [← h] at this
    exact this
  let inner : Additive G → (Additive G →ₗ[ZMod 2] ZMod 2) := fun a =>
    AddMonoidHom.toZModLinearMap 2
      { toFun := fun b => P (Additive.toMul a) (Additive.toMul b)
        map_zero' := hP1 _
        map_add' := fun b c => hmul _ _ _ }
  let B : LinearMap.BilinForm (ZMod 2) (Additive G) :=
    AddMonoidHom.toZModLinearMap 2
      { toFun := inner
        map_zero' := by
          ext b
          show P 1 _ = 0
          rw [hsymm]; exact hP1 _
        map_add' := fun a a' => by
          ext b
          show P (Additive.toMul a * Additive.toMul a') (Additive.toMul b) =
            P (Additive.toMul a) (Additive.toMul b) + P (Additive.toMul a') (Additive.toMul b)
          rw [hsymm, hmul, hsymm (Additive.toMul b), hsymm (Additive.toMul b)] }
  have hB : ∀ a b, B a b = P (Additive.toMul a) (Additive.toMul b) := fun _ _ => rfl
  have hBnd : B.Nondegenerate := by
    refine ⟨fun m hm => hnd (Additive.toMul m) fun b => hm (Additive.ofMul b),
      fun m hm => hnd (Additive.toMul m) fun b => by rw [hsymm]; exact hm (Additive.ofMul b)⟩
  let sub : Subgroup G → Submodule (ZMod 2) (Additive G) := fun H =>
    AddSubgroup.toZModSubmodule 2 (Subgroup.toAddSubgroup H)
  have hmem : ∀ (H : Subgroup G) (x : Additive G), x ∈ sub H ↔ Additive.toMul x ∈ H :=
    fun _ _ => Iff.rfl
  have hcard : ∀ H : Subgroup G, Nat.card H = Nat.card (sub H) := fun H =>
    Nat.card_congr (Equiv.subtypeEquiv Additive.ofMul fun _ => Iff.rfl)
  have : Finite (Additive G) := inferInstanceAs (Finite G)
  have : Module.Finite (ZMod 2) (Additive G) := Module.Finite.of_finite
  have hpow : ∀ N : Submodule (ZMod 2) (Additive G), Nat.card N = 2 ^ finrank (ZMod 2) N := by
    intro N
    rw [Module.natCard_eq_pow_finrank (K := ZMod 2), Nat.card_zmod]
  have hpowV : Nat.card G = 2 ^ finrank (ZMod 2) (Additive G) := by
    rw [show Nat.card G = Nat.card (Additive G) from rfl,
      Module.natCard_eq_pow_finrank (K := ZMod 2), Nat.card_zmod]

  have hle : sub W ≤ B.orthogonal (sub W) := fun x hx y hy => by
    show B y x = 0
    rw [hB]; exact hiso _ hy _ hx
  have hdim : 2 * finrank (ZMod 2) (sub W) = finrank (ZMod 2) (Additive G) := by
    have h := hW
    rw [hcard, hpow, ← pow_add, hpowV] at h
    have := Nat.pow_right_injective (le_refl 2) h
    omega
  have hWfin := Submodule.finrank_le (R := ZMod 2) (sub W)
  have horth : B.orthogonal (sub W) = sub W := by
    symm
    apply Submodule.eq_of_le_of_finrank_eq hle
    rw [LinearMap.BilinForm.finrank_orthogonal hBnd]; omega
  have hLh' : sub Lh = B.orthogonal (sub L) := by
    ext x
    rw [hmem, hLh, LinearMap.BilinForm.mem_orthogonal_iff]
    constructor
    · intro h y hy; show B y x = 0; rw [hB, hsymm]; exact h _ hy
    · intro h b hb
      have := h (Additive.ofMul b) hb
      rw [hsymm]; exact this
  have hsupo : B.orthogonal (sub W ⊔ sub L) = B.orthogonal (sub W) ⊓ B.orthogonal (sub L) := by
    ext x
    simp only [Submodule.mem_inf, LinearMap.BilinForm.mem_orthogonal_iff]
    constructor
    · intro h
      exact ⟨fun n hn => h n (Submodule.mem_sup_left hn),
        fun n hn => h n (Submodule.mem_sup_right hn)⟩
    · rintro ⟨h1, h2⟩ n hn
      obtain ⟨a, ha, c, hc, rfl⟩ := Submodule.mem_sup.1 hn
      rw [map_add, LinearMap.add_apply, h1 a ha, h2 c hc, add_zero]
  have hinf : sub (W ⊓ Lh) = B.orthogonal (sub W ⊔ sub L) := by
    rw [hsupo, horth, ← hLh']; rfl
  have hinf2 : sub (W ⊓ L) = sub W ⊓ sub L := rfl
  rw [hcard, hcard W, hcard (W ⊓ Lh), hcard L, hinf, hinf2, hpow, hpow, hpow, hpow,
    LinearMap.BilinForm.finrank_orthogonal hBnd, ← pow_add, ← pow_add]
  have hsi := Submodule.finrank_sup_add_finrank_inf_eq (sub W) (sub L)
  have hsle := Submodule.finrank_le (R := ZMod 2) (sub W ⊔ sub L)
  congr 1
  omega

end Abstract

end ManinKP.DischargeCassels
namespace ManinKP.DischargeCassels

open IsDedekindDomain NumberField ManinKP.ZywinaPhiHat ManinKP.ZywinaSelmer
open ManinKP.ZywinaRegions ManinKP.ZywinaKill

section LocalPairing

variable {F : Type*} [Field F]

theorem hs_congr_left {a a' b : F} (ha : a ≠ 0) (ha' : a' ≠ 0) (h : sqClass a = sqClass a') :
    HilbertSolvable F a b ↔ HilbertSolvable F a' b := by
  have key : ∀ {a a' : F}, a ≠ 0 → a' ≠ 0 → sqClass a = sqClass a' →
      HilbertSolvable F a b → HilbertSolvable F a' b := by
    intro a a' ha ha' h hab
    obtain ⟨t, ht⟩ := (sqClass_eq_iff ha ha').1 h
    have ht0 : t ≠ 0 := by
      rintro rfl; rw [mul_zero] at ht; exact mul_ne_zero ha ha' ht
    have e : a * (t / a) ^ 2 = a' := by
      field_simp
      rw [sq]; exact ht.symm
    rw [hilbertSolvable_comm] at hab ⊢
    rw [← e]
    exact hilbertSolvable_mul_sq_right (div_ne_zero ht0 ha) hab
  exact ⟨key ha ha' h, key ha' ha h.symm⟩

theorem hs_congr {a a' b b' : F} (ha : a ≠ 0) (ha' : a' ≠ 0) (hb : b ≠ 0) (hb' : b' ≠ 0)
    (h : sqClass a = sqClass a') (h' : sqClass b = sqClass b') :
    HilbertSolvable F a b ↔ HilbertSolvable F a' b' := by
  rw [hs_congr_left ha ha' h, hilbertSolvable_comm, hs_congr_left hb hb' h',
    hilbertSolvable_comm]

noncomputable def hrep (x : SqCl F) : F := (sqClass_surjective x).choose

theorem hrep_ne (x : SqCl F) : hrep x ≠ 0 := (sqClass_surjective x).choose_spec.1

theorem sqClass_hrep (x : SqCl F) : sqClass (hrep x) = x :=
  (sqClass_surjective x).choose_spec.2.symm

open Classical in

noncomputable def hpair (x y : SqCl F) : ZMod 2 :=
  if HilbertSolvable F (hrep x) (hrep y) then 0 else 1

open Classical in
theorem hpair_sqClass {a b : F} (ha : a ≠ 0) (hb : b ≠ 0) :
    hpair (sqClass a) (sqClass b) = if HilbertSolvable F a b then 0 else 1 := by
  classical
  unfold hpair
  rw [if_congr (hs_congr (hrep_ne _) ha (hrep_ne _) hb (sqClass_hrep _) (sqClass_hrep _)) rfl rfl]

theorem hpair_eq_zero_iff {a b : F} (ha : a ≠ 0) (hb : b ≠ 0) :
    hpair (sqClass a) (sqClass b) = 0 ↔ HilbertSolvable F a b := by
  classical
  rw [hpair_sqClass ha hb]
  split_ifs with h
  · exact ⟨fun _ => h, fun _ => rfl⟩
  · exact ⟨fun h1 => absurd h1 (by decide), fun h1 => absurd h1 h⟩

theorem hpair_symm (x y : SqCl F) : hpair x y = hpair y x := by
  classical
  unfold hpair
  rw [if_congr hilbertSolvable_comm rfl rfl]

theorem hpair_one (x : SqCl F) : hpair x 1 = 0 := by
  rw [← sqClass_hrep x, ← sqClass_one, hpair_eq_zero_iff (hrep_ne x) one_ne_zero]
  exact hilbertSolvable_comm.1 (hilbertSolvable_of_isSquare_left ⟨1, by ring⟩)

def HilbertPairingNondeg (F : Type*) [Field F] : Prop :=
  (∀ a b c : F, a ≠ 0 → b ≠ 0 → c ≠ 0 →
    (HilbertSolvable F a (b * c) ↔ (HilbertSolvable F a b ↔ HilbertSolvable F a c))) ∧
  ∀ a : F, a ≠ 0 → (∀ b : F, b ≠ 0 → HilbertSolvable F a b) → IsSquare a

theorem hpair_mul (hF : HilbertPairingNondeg F) (x y z : SqCl F) :
    hpair x (y * z) = hpair x y + hpair x z := by
  classical
  rw [← sqClass_hrep x, ← sqClass_hrep y, ← sqClass_hrep z,
    ← sqClass_mul (hrep_ne y) (hrep_ne z),
    hpair_sqClass (hrep_ne x) (mul_ne_zero (hrep_ne y) (hrep_ne z)),
    hpair_sqClass (hrep_ne x) (hrep_ne y), hpair_sqClass (hrep_ne x) (hrep_ne z),
    hF.1 _ _ _ (hrep_ne x) (hrep_ne y) (hrep_ne z)]
  by_cases h1 : HilbertSolvable F (hrep x) (hrep y) <;>
    by_cases h2 : HilbertSolvable F (hrep x) (hrep z) <;> simp [h1, h2] <;> decide

theorem hpair_nondeg (hF : HilbertPairingNondeg F) (x : SqCl F) (h : ∀ y, hpair x y = 0) :
    x = 1 := by
  rw [← sqClass_hrep x, sqClass_eq_one_iff (hrep_ne x)]
  refine hF.2 _ (hrep_ne x) fun b hb => ?_
  have := h (sqClass b)
  rwa [← sqClass_hrep x, hpair_eq_zero_iff (hrep_ne x) hb] at this

def KummerDuality (F : Type*) [Field F] : Prop :=
  ∀ α β : F, β * (α ^ 2 - 4 * β) ≠ 0 → ∀ a : F, a ≠ 0 →
    (sqClass a ∈ kummerImage α β ↔
      ∀ b : F, b ≠ 0 → sqClass b ∈ kummerImage (-2 * α) (α ^ 2 - 4 * β) → HilbertSolvable F a b)

theorem kummerDuality_pair (hK : KummerDuality F) {α β : F} (hne : β * (α ^ 2 - 4 * β) ≠ 0)
    (x : SqCl F) :
    x ∈ kummerImage α β ↔ ∀ y ∈ kummerImage (-2 * α) (α ^ 2 - 4 * β), hpair x y = 0 := by
  rw [← sqClass_hrep x, hK α β hne _ (hrep_ne x)]
  constructor
  · intro h y hy
    rw [← sqClass_hrep y] at hy ⊢
    rw [hpair_eq_zero_iff (hrep_ne x) (hrep_ne y)]
    exact h _ (hrep_ne y) hy
  · intro h b hb hbm
    rw [← hpair_eq_zero_iff (hrep_ne x) hb]
    exact h _ hbm

end LocalPairing

end ManinKP.DischargeCassels
namespace ManinKP.DischargeCassels

open IsDedekindDomain NumberField ManinKP.ZywinaPhiHat ManinKP.ZywinaSelmer
open ManinKP.ZywinaRegions ManinKP.ZywinaKill ManinKP.TwistSelmer

section Good

variable {L : Type*} [Field L] {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀]
  (ν : Valuation L Γ₀)

theorem kummerImage_le_even {α β : L} (hA : ν α ≤ 1) (hB : ν β = 1) :
    kummerImage α β ≤ evenClasses ν := by
  rw [kummerImage, Subgroup.closure_le]
  rintro c (rfl | ⟨x, y, hx, hxy, rfl⟩)
  · rw [ZywinaLocal.sqClass_eq_sqc]
    have hB0 : β ≠ 0 := fun h0 => by rw [h0, map_zero] at hB; exact zero_ne_one hB
    exact sqc_mem_evenClasses ν hB0 ⟨1, by rw [hB]; simp⟩
  · rw [ZywinaLocal.sqClass_eq_sqc]
    exact sqc_mem_evenClasses ν hx
      (ZywinaLocal.evenVal_x_of_good ν hA hB (by rw [hxy]; ring) hx)

theorem exists_unit_of_mem_even {x : SqCl L} (hx : x ∈ evenClasses ν) :
    ∃ u : L, u ≠ 0 ∧ ν u = 1 ∧ x = sqClass u := by
  obtain ⟨u, rfl, s, hs⟩ := hx
  have hs0 : s ≠ 0 := by
    rintro rfl
    rw [map_zero, zero_pow two_ne_zero] at hs
    exact u.ne_zero ((map_eq_zero ν).1 hs)
  refine ⟨u / s ^ 2, div_ne_zero u.ne_zero (pow_ne_zero 2 hs0), ?_, ?_⟩
  · rw [map_div₀, map_pow, hs, div_self (pow_ne_zero 2 ((map_ne_zero ν).2 hs0))]
  · rw [div_eq_mul_inv, ← inv_pow, sqClass_mul_sq u.ne_zero (inv_ne_zero hs0),
      sqClass_of_ne u.ne_zero]
    congr 1; ext; rfl

end Good

section GoodAdic

variable {K : Type*} [Field K] [NumberField K] (v : HeightOneSpectrum (𝓞 K))
  (hv2 : (2 : 𝓞 K) ∉ v.asIdeal)
include hv2

theorem hpair_even (x y : SqCl (v.adicCompletion K)) (hx : x ∈ evenClasses Valued.v)
    (hy : y ∈ evenClasses Valued.v) : hpair x y = 0 := by
  obtain ⟨u, hu0, hu, rfl⟩ := exists_unit_of_mem_even _ hx
  obtain ⟨w, hw0, hw, rfl⟩ := exists_unit_of_mem_even _ hy
  rw [hpair_eq_zero_iff hu0 hw0]
  exact adic_hilbertSolvable_of_units v hv2 hu hw

theorem even_le_kummerImage (hK : KummerDuality (v.adicCompletion K)) {α β : v.adicCompletion K}
    (hne : β * (α ^ 2 - 4 * β) ≠ 0) (hA : Valued.v (-2 * α) ≤ 1)
    (hB : Valued.v (α ^ 2 - 4 * β) = 1) :
    evenClasses Valued.v ≤ kummerImage α β := by
  intro x hx
  rw [kummerDuality_pair hK hne]
  intro y hy
  exact hpair_even v hv2 x y hx (kummerImage_le_even _ hA hB hy)

theorem card_evenClasses :
    Nat.card (evenClasses (Valued.v : Valuation (v.adicCompletion K)
      (WithZero (Multiplicative ℤ)))) = 2 := by
  classical
  have h4 := card_sqCl_odd v hv2
  have : Finite (SqCl (v.adicCompletion K)) := Nat.finite_of_card_ne_zero (by rw [h4]; norm_num)
  set H := evenClasses (Valued.v : Valuation (v.adicCompletion K) (WithZero (Multiplicative ℤ)))
  have hdvd := Subgroup.card_subgroup_dvd_card H
  rw [h4, show (4 : ℕ) = 2 ^ 2 by norm_num] at hdvd
  obtain ⟨k, hk, hkH⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 hdvd

  have hnb : H ≠ ⊥ := by
    obtain ⟨u, hu, hnsq⟩ := exists_nonsquare_unit v hv2
    have hvu := (val_eq_one_iff_not_mem v u).2 hu
    have hu0 : algebraMap (𝓞 K) (v.adicCompletion K) u ≠ 0 := fun h => by
      rw [h, map_zero] at hvu; exact zero_ne_one hvu
    intro hb
    have hmem : sqClass (algebraMap (𝓞 K) (v.adicCompletion K) u) ∈ H := by
      rw [ZywinaLocal.sqClass_eq_sqc]
      exact sqc_mem_evenClasses _ hu0 ⟨1, by rw [hvu]; simp⟩
    rw [hb, Subgroup.mem_bot, sqClass_eq_one_iff hu0] at hmem
    exact not_isSquare_of_nonsquare v u hu hnsq hmem
  have hnt : H ≠ ⊤ := by
    obtain ⟨π₀, hπ₀⟩ := v.valuation_exists_uniformizer K
    have hπ : Valued.v (algebraMap K (v.adicCompletion K) π₀) = WithZero.exp (-1) := by
      rw [val_algebraMap, hπ₀]
    have hπ0 : algebraMap K (v.adicCompletion K) π₀ ≠ 0 := fun h => by
      rw [h, map_zero] at hπ; exact WithZero.zero_ne_coe hπ
    intro ht
    have hmem : sqClass (algebraMap K (v.adicCompletion K) π₀) ∈ H := by rw [ht]; trivial
    rw [sqClass_of_ne hπ0] at hmem
    obtain ⟨s, hs⟩ := evenVal_of_mk_mem _ hmem
    exact ZywinaLocal.sq_ne_exp_neg_one _ s (by rw [← hs]; exact hπ)
  interval_cases k
  · exact absurd (Subgroup.eq_bot_of_card_eq H hkH) hnb
  · exact hkH
  · exact absurd (Subgroup.eq_top_of_card_eq H (by rw [hkH, h4]; norm_num)) hnt

end GoodAdic

end ManinKP.DischargeCassels
namespace ManinKP.DischargeCassels

open IsDedekindDomain NumberField ManinKP.ZywinaPhiHat ManinKP.ZywinaSelmer
open ManinKP.ZywinaRegions ManinKP.ZywinaKill ManinKP.TwistSelmer
open scoped nonZeroDivisors

section Pi

variable {K : Type} [Field K] [NumberField K]

theorem exists_sGenerator (S : Set (HeightOneSpectrum (𝓞 K)))
    [Subsingleton (ClassGroup (S.integer K))] (q : HeightOneSpectrum (𝓞 K)) (hq : q ∉ S) :
    ∃ π : K, π ≠ 0 ∧ q.valuation K π = WithZero.exp (-1) ∧
      ∀ v ∉ S, v ≠ q → v.valuation K π = 1 := by
  set P := SInteger.primeOfNotMem K S hq
  have hPne : P.asIdeal ∈ (Ideal (S.integer K))⁰ :=
    mem_nonZeroDivisors_of_ne_zero P.ne_bot
  have hprin : (P.asIdeal).IsPrincipal :=
    (ClassGroup.mk0_eq_one_iff hPne).1 (Subsingleton.elim _ _)
  obtain ⟨g, hg⟩ := hprin
  have hg0 : g ≠ 0 := by
    rintro rfl
    apply P.ne_bot
    rw [hg]; simp
  have hgK : (g : K) ≠ 0 := fun h => hg0 (Subtype.ext h)
  have hval : ∀ v (hv : v ∉ S), v.valuation K (g : K) =
      (SInteger.primeOfNotMem K S hv).intValuation g := by
    intro v hv
    rw [← SInteger.valuation_heightOneSpectrumEquiv K S ⟨v, hv⟩ (g : K)]
    exact HeightOneSpectrum.valuation_of_algebraMap _ g
  refine ⟨g, hgK, ?_, fun v hv hvq => ?_⟩
  · rw [hval q hq]
    exact HeightOneSpectrum.intValuation_singleton _ hg0 hg
  · rw [hval v hv, HeightOneSpectrum.intValuation_eq_one_iff]
    intro hmem
    have hle : P.asIdeal ≤ (SInteger.primeOfNotMem K S hv).asIdeal := by
      rw [hg, Ideal.submodule_span_eq, Ideal.span_singleton_le_iff_mem]; exact hmem
    have hmax : P.asIdeal.IsMaximal := SInteger.isMaximal_map_asIdeal K S hq
    have heq := hmax.eq_of_le (SInteger.primeOfNotMem K S hv).isPrime.ne_top hle
    apply hvq
    have := congrArg Subtype.val ((SInteger.heightOneSpectrumEquiv K S).injective
      (a₁ := ⟨v, hv⟩) (a₂ := ⟨q, hq⟩) (HeightOneSpectrum.ext heq.symm))
    exact this

end Pi

end ManinKP.DischargeCassels
namespace ManinKP.DischargeCassels

open IsDedekindDomain NumberField ManinKP.ZywinaPhiHat ManinKP.ZywinaSelmer
open ManinKP.ZywinaRegions ManinKP.ZywinaKill ManinKP.TwistSelmer

section Global

variable {K : Type} [Field K] [NumberField K]

theorem resSq_mem_even_of_mem (S : Set (HeightOneSpectrum (𝓞 K))) {x : SqCl K}
    (hx : x ∈ selmerGroup (R := 𝓞 K) (K := K) (S := S) (n := 2)) {v : HeightOneSpectrum (𝓞 K)}
    (hv : v ∉ S) : resSq (v.adicCompletion K) x ∈ evenClasses Valued.v := by
  obtain ⟨u, rfl⟩ := QuotientGroup.mk_surjective x
  have h := hx v hv
  rw [HeightOneSpectrum.valuationOfNeZeroMod_mk_eq_one_iff] at h
  obtain ⟨k, hk⟩ := h
  obtain ⟨π₀, hπ₀⟩ := v.valuation_exists_uniformizer K
  have hπ : Valued.v (algebraMap K (v.adicCompletion K) π₀) = WithZero.exp (-1) := by
    rw [val_algebraMap, hπ₀]
  rw [resSq, Units.modPow.map_mk]
  refine ⟨_, rfl, (algebraMap K (v.adicCompletion K) π₀) ^ (-k), ?_⟩
  rw [val_zpow_unif v hπ]
  simp only [Units.coe_map, MonoidHom.coe_coe, RingHom.toMonoidHom_eq_coe]
  rw [val_algebraMap, ← HeightOneSpectrum.valuationOfNeZero_eq]
  rw [← ofAdd_toAdd (v.valuationOfNeZero u), hk, ← WithZero.exp_nsmul]
  simp [WithZero.exp]

end Global

end ManinKP.DischargeCassels
namespace ManinKP.DischargeCassels

open IsDedekindDomain NumberField ManinKP.ZywinaPhiHat ManinKP.ZywinaSelmer
open ManinKP.ZywinaRegions ManinKP.ZywinaKill ManinKP.TwistSelmer

section Global2

variable {K : Type} [Field K] [NumberField K]

abbrev GS (K : Type) [Field K] [NumberField K] (S : Finset (HeightOneSpectrum (𝓞 K))) :=
  (∀ v : S, SqCl ((v : HeightOneSpectrum (𝓞 K)).adicCompletion K)) ×
    (∀ w : InfinitePlace K, SqCl w.Completion)

noncomputable def resG (S : Finset (HeightOneSpectrum (𝓞 K))) : SqCl K →* GS K S :=
  MonoidHom.prod (MonoidHom.pi fun v => resSq ((v : HeightOneSpectrum (𝓞 K)).adicCompletion K))
    (MonoidHom.pi fun w => resSq w.Completion)

noncomputable def gpair (S : Finset (HeightOneSpectrum (𝓞 K))) (g h : GS K S) : ZMod 2 :=
  ∑ v, hpair (g.1 v) (h.1 v) + ∑ w, hpair (g.2 w) (h.2 w)

theorem sum_ite_card {ι : Type*} (s : Finset ι) (p : ι → Prop) [DecidablePred p] :
    ∑ i ∈ s, (if p i then (0 : ZMod 2) else 1) = ((s.filter (fun i => ¬ p i)).card : ZMod 2) := by
  rw [Finset.sum_ite]; simp

open Classical in

theorem gpair_res_eq_zero (hQR : QuadraticReciprocityK) (S : Finset (HeightOneSpectrum (𝓞 K)))
    {a b : K} (ha : a ≠ 0) (hb : b ≠ 0)
    (hgood : ∀ v ∉ S, HilbertSolvable (v.adicCompletion K) (algebraMap K _ a) (algebraMap K _ b)) :
    gpair S (resG S (sqClass a)) (resG S (sqClass b)) = 0 := by
  obtain ⟨Sf, Si, hSf, hSi, hev⟩ := hQR K a b ha hb
  have e1 : ∑ v : S, hpair ((resG S (sqClass a)).1 v) ((resG S (sqClass b)).1 v) =
      (Sf.card : ZMod 2) := by
    have : ∀ v : S, hpair ((resG S (sqClass a)).1 v) ((resG S (sqClass b)).1 v) =
        if HilbertSolvable ((v : HeightOneSpectrum (𝓞 K)).adicCompletion K)
          (algebraMap K _ a) (algebraMap K _ b) then 0 else 1 := fun v => by
      show hpair (resSq _ (sqClass a)) (resSq _ (sqClass b)) = _
      rw [resSq_sqClass, resSq_sqClass, hpair_sqClass ((map_ne_zero _).2 ha) ((map_ne_zero _).2 hb)]
    rw [Finset.sum_congr rfl fun v _ => this v,
      Finset.sum_coe_sort S (fun v => if HilbertSolvable (v.adicCompletion K)
        (algebraMap K _ a) (algebraMap K _ b) then (0 : ZMod 2) else 1), sum_ite_card]
    congr 2
    ext v
    rw [Finset.mem_filter, hSf]
    constructor
    · exact fun h => h.2
    · intro h
      refine ⟨?_, h⟩
      by_contra hv
      exact h (hgood v hv)
  have e2 : ∑ w, hpair ((resG S (sqClass a)).2 w) ((resG S (sqClass b)).2 w) =
      (Si.card : ZMod 2) := by
    have : ∀ w, hpair ((resG S (sqClass a)).2 w) ((resG S (sqClass b)).2 w) =
        if HilbertSolvable w.Completion (algebraMap K _ a) (algebraMap K _ b) then 0 else 1 :=
      fun w => by
        show hpair (resSq _ (sqClass a)) (resSq _ (sqClass b)) = _
        rw [resSq_sqClass, resSq_sqClass,
          hpair_sqClass ((map_ne_zero _).2 ha) ((map_ne_zero _).2 hb)]
    rw [Finset.sum_congr rfl fun w _ => this w, sum_ite_card]
    congr 2
    ext w
    rw [Finset.mem_filter, hSi]
    simp
  unfold gpair
  rw [e1, e2, ← Nat.cast_add, ZMod.natCast_eq_zero_iff_even]
  exact hev

theorem resSq_eq_one_isSquare {F : Type*} [Field F] [Algebra K F] {x : SqCl K}
    (h : resSq F x = 1) : IsSquare (algebraMap K F (hrep x)) := by
  rw [← sqClass_hrep x, resSq_sqClass, sqClass_eq_one_iff
    ((map_ne_zero _).2 (hrep_ne x))] at h
  exact h

theorem hilbertSolvable_of_even {S : Set (HeightOneSpectrum (𝓞 K))}
    (hodd : ∀ v ∉ S, (2 : 𝓞 K) ∉ v.asIdeal) {v : HeightOneSpectrum (𝓞 K)} (hv : v ∉ S)
    {a b : K} (ha : a ≠ 0) (hb : b ≠ 0)
    (hea : sqClass (algebraMap K (v.adicCompletion K) a) ∈ evenClasses Valued.v)
    (heb : sqClass (algebraMap K (v.adicCompletion K) b) ∈ evenClasses Valued.v) :
    HilbertSolvable (v.adicCompletion K) (algebraMap K _ a) (algebraMap K _ b) := by
  rw [← hpair_eq_zero_iff ((map_ne_zero _).2 ha) ((map_ne_zero _).2 hb)]
  exact hpair_even v (hodd v hv) _ _ hea heb

theorem gpair_res_KS (hQR : QuadraticReciprocityK) (S : Finset (HeightOneSpectrum (𝓞 K)))
    (hodd : ∀ v ∉ S, (2 : 𝓞 K) ∉ v.asIdeal) {x y : SqCl K}
    (hx : x ∈ selmerGroup (R := 𝓞 K) (K := K) (S := (S : Set (HeightOneSpectrum (𝓞 K)))) (n := 2))
    (hy : y ∈ selmerGroup (R := 𝓞 K) (K := K) (S := (S : Set (HeightOneSpectrum (𝓞 K)))) (n := 2)) :
    gpair S (resG S x) (resG S y) = 0 := by
  rw [← sqClass_hrep x, ← sqClass_hrep y]
  refine gpair_res_eq_zero hQR S (hrep_ne x) (hrep_ne y) fun v hv => ?_
  have hv' : v ∉ (S : Set (HeightOneSpectrum (𝓞 K))) := by simpa using hv
  have h1 := resSq_mem_even_of_mem _ hx hv'
  have h2 := resSq_mem_even_of_mem _ hy hv'
  rw [← sqClass_hrep x, resSq_sqClass] at h1
  rw [← sqClass_hrep y, resSq_sqClass] at h2
  exact hilbertSolvable_of_even (S := (S : Set _)) (fun v hv => hodd v (by simpa using hv)) hv'
    (hrep_ne x) (hrep_ne y) h1 h2

theorem eq_one_of_resG (hQR : QuadraticReciprocityK) (hMF : MultiquadraticFrobenius)
    (S : Finset (HeightOneSpectrum (𝓞 K)))
    [Subsingleton (ClassGroup ((S : Set (HeightOneSpectrum (𝓞 K))).integer K))]
    (hodd : ∀ v ∉ S, (2 : 𝓞 K) ∉ v.asIdeal) {x : SqCl K}
    (hx : x ∈ selmerGroup (R := 𝓞 K) (K := K) (S := (S : Set (HeightOneSpectrum (𝓞 K)))) (n := 2))
    (h1 : resG S x = 1) : x = 1 := by
  set a := hrep x with ha_def
  have ha0 : a ≠ 0 := hrep_ne x
  have hxa : sqClass a = x := sqClass_hrep x
  have hfin : ∀ v (hv : v ∈ S), IsSquare (algebraMap K (v.adicCompletion K) a) := fun v hv =>
    resSq_eq_one_isSquare (congrFun (congrArg Prod.fst h1) ⟨v, hv⟩)
  have hinf : ∀ w : InfinitePlace K, IsSquare (algebraMap K w.Completion a) := fun w =>
    resSq_eq_one_isSquare (congrFun (congrArg Prod.snd h1) w)
  have hevS : ∀ v ∉ S, sqClass (algebraMap K (v.adicCompletion K) a) ∈ evenClasses Valued.v :=
    fun v hv => by
      have := resSq_mem_even_of_mem _ hx (v := v) (by simpa using hv)
      rwa [← hxa, resSq_sqClass] at this
  have hloc : ∀ q : HeightOneSpectrum (𝓞 K), IsLocSq q a := by
    intro q
    by_cases hq : q ∈ S
    · exact hfin q hq
    obtain ⟨π, hπ0, hπq, hπv⟩ :=
      exists_sGenerator (S : Set (HeightOneSpectrum (𝓞 K))) q (by simpa using hq)
    obtain ⟨Sf, Si, hSf, hSi, hev⟩ := hQR K a π ha0 hπ0
    have hSi0 : Si = ∅ := by
      ext w
      rw [hSi]
      simp only [Finset.notMem_empty, iff_false, not_not]
      exact hilbertSolvable_of_isSquare_left (hinf w)
    have hSfq : Sf ⊆ {q} := by
      intro v hv
      rw [hSf] at hv
      rw [Finset.mem_singleton]
      by_contra hvq
      apply hv
      by_cases hvS : v ∈ S
      · exact hilbertSolvable_of_isSquare_left (hfin v hvS)
      · have hπ1 : Valued.v (algebraMap K (v.adicCompletion K) π) = 1 := by
          rw [val_algebraMap]; exact hπv v (by simpa using hvS) hvq
        have hπ0' : algebraMap K (v.adicCompletion K) π ≠ 0 := (map_ne_zero _).2 hπ0
        refine hilbertSolvable_of_even (S := (S : Set _)) (fun v hv => hodd v (by simpa using hv))
          (by simpa using hvS) ha0 hπ0 (hevS v hvS) ?_
        rw [ZywinaLocal.sqClass_eq_sqc]
        exact sqc_mem_evenClasses _ hπ0' ⟨1, by rw [hπ1]; simp⟩
    have hSf0 : Sf = ∅ := by
      have hc : Sf.card ≤ 1 := (Finset.card_le_card hSfq).trans (Finset.card_singleton q).le
      rw [hSi0, Finset.card_empty, add_zero] at hev
      have : Sf.card = 0 := by
        rcases Nat.even_or_odd Sf.card with h | h
        · obtain ⟨k, hk⟩ := h; omega
        · exact absurd h (by rw [Nat.not_odd_iff_even]; exact hev)
      exact Finset.card_eq_zero.1 this
    have hHS : HilbertSolvable (q.adicCompletion K) (algebraMap K _ a) (algebraMap K _ π) := by
      by_contra h
      have := (hSf q).2 h
      rw [hSf0] at this
      simp at this
    obtain ⟨u, hu0, hu1, hus⟩ := exists_unit_of_mem_even _ (hevS q hq)
    have hHS' := (hs_congr_left ((map_ne_zero _).2 ha0) hu0 hus).1 hHS
    have hnev : ¬ EvenVal Valued.v (algebraMap K (q.adicCompletion K) π) := by
      rintro ⟨s, hs⟩
      rw [val_algebraMap, hπq] at hs
      exact ZywinaLocal.sq_ne_exp_neg_one _ s hs.symm
    have husq := (adic_hilbertSolvable_unit_odd_iff q (hodd q hq) hu1 hnev).1 hHS'
    show IsSquare (algebraMap K (q.adicCompletion K) a)
    rw [← sqClass_eq_one_iff ((map_ne_zero _).2 ha0), hus, sqClass_eq_one_iff hu0]
    exact husq
  by_contra hne1
  have hnsq : ¬ IsSquare a := fun h => hne1 (by rw [← hxa, sqClass_eq_one_iff ha0]; exact h)
  obtain ⟨p, -, hp⟩ := hMF K 1 (fun _ => a) (fun _ => 1) (fun _ => ha0) (fun s hs => by
    rcases s.eq_empty_or_nonempty with rfl | ⟨i, hi⟩
    · simp
    · have hs1 : s = {0} := by
        ext j
        simp only [Finset.mem_singleton]
        constructor
        · intro _; exact Subsingleton.elim _ _
        · intro hj; rw [hj, Subsingleton.elim (0 : Fin 1) i]; exact hi
      subst hs1
      simp only [Finset.prod_singleton] at hs
      exact absurd hs hnsq) ∅
  exact absurd ((hp 0).1 (hloc p)) (by decide)

end Global2

end ManinKP.DischargeCassels
namespace ManinKP.DischargeCassels

open IsDedekindDomain NumberField ManinKP.ZywinaPhiHat ManinKP.ZywinaSelmer
open ManinKP.ZywinaRegions ManinKP.ZywinaKill ManinKP.TwistSelmer

section Assembly

variable {K : Type} [Field K] [NumberField K]

theorem mem_selmer_iff (a b : K) (x : SqCl K) :
    x ∈ ZywinaPhiHat.selmer a b ↔
      (∀ v : HeightOneSpectrum (𝓞 K), resSq (v.adicCompletion K) x ∈
        kummerImage (algebraMap K (v.adicCompletion K) a) (algebraMap K (v.adicCompletion K) b)) ∧
      ∀ w : InfinitePlace K, resSq w.Completion x ∈
        kummerImage (algebraMap K w.Completion a) (algebraMap K w.Completion b) := by
  unfold ZywinaPhiHat.selmer
  simp only [Subgroup.mem_inf, Subgroup.mem_iInf, Subgroup.mem_comap]

noncomputable def Lprod (a b : K) (S : Finset (HeightOneSpectrum (𝓞 K))) : Subgroup (GS K S) :=
  (Subgroup.pi Set.univ fun v : S => kummerImage
      (algebraMap K ((v : HeightOneSpectrum (𝓞 K)).adicCompletion K) a)
      (algebraMap K ((v : HeightOneSpectrum (𝓞 K)).adicCompletion K) b)).prod
    (Subgroup.pi Set.univ fun w : InfinitePlace K =>
      kummerImage (algebraMap K w.Completion a) (algebraMap K w.Completion b))

theorem mem_Lprod (a b : K) (S : Finset (HeightOneSpectrum (𝓞 K))) (g : GS K S) :
    g ∈ Lprod a b S ↔ (∀ v : S, g.1 v ∈ kummerImage
      (algebraMap K ((v : HeightOneSpectrum (𝓞 K)).adicCompletion K) a)
      (algebraMap K ((v : HeightOneSpectrum (𝓞 K)).adicCompletion K) b)) ∧
      ∀ w : InfinitePlace K, g.2 w ∈
        kummerImage (algebraMap K w.Completion a) (algebraMap K w.Completion b) := by
  unfold Lprod
  rw [Subgroup.mem_prod, Subgroup.mem_pi, Subgroup.mem_pi]
  simp

theorem card_Lprod (a b : K) (S : Finset (HeightOneSpectrum (𝓞 K))) :
    Nat.card (Lprod a b S) = (∏ v ∈ S, finCard a b v) * ∏ w, infCard a b w := by
  rw [← Finset.prod_coe_sort S]
  have e : Lprod a b S ≃ (∀ v : S, kummerImage
      (algebraMap K ((v : HeightOneSpectrum (𝓞 K)).adicCompletion K) a)
      (algebraMap K ((v : HeightOneSpectrum (𝓞 K)).adicCompletion K) b)) ×
      (∀ w : InfinitePlace K,
        kummerImage (algebraMap K w.Completion a) (algebraMap K w.Completion b)) :=
    { toFun := fun g => (fun v => ⟨g.1.1 v, ((mem_Lprod a b S g.1).1 g.2).1 v⟩,
        fun w => ⟨g.1.2 w, ((mem_Lprod a b S g.1).1 g.2).2 w⟩)
      invFun := fun h => ⟨(fun v => (h.1 v).1, fun w => (h.2 w).1),
        (mem_Lprod a b S _).2 ⟨fun v => (h.1 v).2, fun w => (h.2 w).2⟩⟩
      left_inv := fun g => rfl
      right_inv := fun h => rfl }
  rw [Nat.card_congr e, Nat.card_prod, Nat.card_pi, Nat.card_pi]
  rfl

theorem card_map_of_injOn {A B : Type*} [Group A] [Group B] (f : A →* B) (H : Subgroup A)
    (hinj : ∀ x ∈ H, f x = 1 → x = 1) : Nat.card (H.map f) = Nat.card H := by
  refine (Nat.card_congr (Equiv.ofBijective (fun x : H => (⟨f x, Subgroup.mem_map_of_mem f x.2⟩ :
    H.map f)) ⟨fun x y hxy => ?_, fun y => ?_⟩)).symm
  · have h := congrArg Subtype.val hxy
    simp only at h
    have : x.1 * y.1⁻¹ = 1 := hinj _ (H.mul_mem x.2 (H.inv_mem y.2))
      (by rw [map_mul, map_inv, h, mul_inv_cancel])
    exact Subtype.ext (mul_inv_eq_one.1 this)
  · obtain ⟨x, hx, hxy⟩ := Subgroup.mem_map.1 y.2
    exact ⟨⟨x, hx⟩, Subtype.ext hxy⟩

theorem selmer_le_KS (a b : K) (S : Finset (HeightOneSpectrum (𝓞 K)))
    (hle : ∀ v ∉ S, kummerImage (algebraMap K (v.adicCompletion K) a)
      (algebraMap K (v.adicCompletion K) b) ≤ evenClasses Valued.v) :
    ZywinaPhiHat.selmer a b ≤ selmerGroup (R := 𝓞 K) (K := K) (S := (S : Set (HeightOneSpectrum (𝓞 K))))
      (n := 2) := by
  classical
  intro x hx v hv
  obtain ⟨u, rfl⟩ := QuotientGroup.mk_surjective x
  exact valuationOfNeZeroMod_eq_one_of_mem v u
    (hle v (by simpa using hv) (((mem_selmer_iff a b _).1 hx).1 v))

theorem map_selmer_eq (a b : K) (S : Finset (HeightOneSpectrum (𝓞 K)))
    (hKS : ZywinaPhiHat.selmer a b ≤ selmerGroup (R := 𝓞 K) (K := K)
      (S := (S : Set (HeightOneSpectrum (𝓞 K)))) (n := 2))
    (hev : ∀ v ∉ S, evenClasses Valued.v ≤ kummerImage (algebraMap K (v.adicCompletion K) a)
      (algebraMap K (v.adicCompletion K) b)) :
    (ZywinaPhiHat.selmer a b).map (resG S) =
      (selmerGroup (R := 𝓞 K) (K := K) (S := (S : Set (HeightOneSpectrum (𝓞 K)))) (n := 2)).map
        (resG S) ⊓ Lprod a b S := by
  ext g
  rw [Subgroup.mem_inf, Subgroup.mem_map, Subgroup.mem_map]
  constructor
  · rintro ⟨x, hx, rfl⟩
    refine ⟨⟨x, hKS hx, rfl⟩, (mem_Lprod a b S _).2 ⟨fun v => ?_, fun w => ?_⟩⟩
    · exact ((mem_selmer_iff a b x).1 hx).1 v
    · exact ((mem_selmer_iff a b x).1 hx).2 w
  · rintro ⟨⟨x, hxKS, rfl⟩, hL⟩
    refine ⟨x, (mem_selmer_iff a b x).2 ⟨fun v => ?_, fun w => ((mem_Lprod a b S _).1 hL).2 w⟩, rfl⟩
    by_cases hv : v ∈ S
    · exact ((mem_Lprod a b S _).1 hL).1 ⟨v, hv⟩
    · exact hev v hv (resSq_mem_even_of_mem _ hxKS (by simpa using hv))

end Assembly

end ManinKP.DischargeCassels
namespace ManinKP.DischargeCassels

open IsDedekindDomain NumberField ManinKP.ZywinaPhiHat ManinKP.ZywinaSelmer
open ManinKP.ZywinaRegions ManinKP.ZywinaKill ManinKP.TwistSelmer

section Core

variable {K : Type} [Field K] [NumberField K]

theorem ne_zero_alg {F : Type*} [Field F] [Algebra K F] {α β : K}
    (hne : β * (α ^ 2 - 4 * β) ≠ 0) :
    algebraMap K F β * (algebraMap K F α ^ 2 - 4 * algebraMap K F β) ≠ 0 := by
  have := (map_ne_zero (algebraMap K F)).2 hne
  simpa [map_mul, map_sub, map_pow, map_ofNat] using this

theorem dual_at {F : Type*} [Field F] [Algebra K F] (hK : KummerDuality F) {α β : K}
    (hne : β * (α ^ 2 - 4 * β) ≠ 0) (x : SqCl F) :
    x ∈ kummerImage (algebraMap K F α) (algebraMap K F β) ↔
      ∀ y ∈ kummerImage (algebraMap K F (-2 * α)) (algebraMap K F (α ^ 2 - 4 * β)),
        hpair x y = 0 := by
  have e : kummerImage (algebraMap K F (-2 * α)) (algebraMap K F (α ^ 2 - 4 * β)) =
      kummerImage (-2 * algebraMap K F α) (algebraMap K F α ^ 2 - 4 * algebraMap K F β) := by
    simp [map_mul, map_sub, map_pow, map_ofNat]
  rw [e]
  exact kummerDuality_pair hK (ne_zero_alg hne) x

theorem gpair_single_fin [DecidableEq (HeightOneSpectrum (𝓞 K))]
    (S : Finset (HeightOneSpectrum (𝓞 K))) (g : GS K S) (v : S)
    (y : SqCl ((v : HeightOneSpectrum (𝓞 K)).adicCompletion K)) :
    gpair S g (Pi.mulSingle v y, 1) = hpair (g.1 v) y := by
  unfold gpair
  simp only
  rw [Finset.sum_eq_single v (fun b _ hb => by rw [Pi.mulSingle_eq_of_ne hb, hpair_one])
    (by simp), Pi.mulSingle_eq_same]
  simp [hpair_one]

theorem gpair_single_inf [DecidableEq (InfinitePlace K)] (S : Finset (HeightOneSpectrum (𝓞 K))) (g : GS K S)
    (w : InfinitePlace K) (y : SqCl w.Completion) :
    gpair S g (1, Pi.mulSingle w y) = hpair (g.2 w) y := by
  classical
  unfold gpair
  simp only
  rw [Finset.sum_eq_single w (fun b _ hb => by rw [Pi.mulSingle_eq_of_ne hb, hpair_one])
    (by simp), Pi.mulSingle_eq_same]
  simp [hpair_one]

theorem cassels_core (hQR : QuadraticReciprocityK) (hMF : MultiquadraticFrobenius)
    (hNd : ∀ v : HeightOneSpectrum (𝓞 K), HilbertPairingNondeg (v.adicCompletion K))
    (hNdI : ∀ w : InfinitePlace K, HilbertPairingNondeg w.Completion)
    (hKD : ∀ v : HeightOneSpectrum (𝓞 K), KummerDuality (v.adicCompletion K))
    (hKDI : ∀ w : InfinitePlace K, KummerDuality w.Completion)
    (α β : K) (hne : β * (α ^ 2 - 4 * β) ≠ 0) (S : Finset (HeightOneSpectrum (𝓞 K)))
    [Subsingleton (ClassGroup ((S : Set (HeightOneSpectrum (𝓞 K))).integer K))]
    (hgood : ∀ v ∉ S, (2 : 𝓞 K) ∉ v.asIdeal ∧ v.valuation K α ≤ 1 ∧ v.valuation K β = 1 ∧
      v.valuation K (α ^ 2 - 4 * β) = 1) :
    Nat.card (selPhi α β) * 2 ^ (S.card + Fintype.card (InfinitePlace K)) =
      Nat.card (selPhiHat α β) *
        ((∏ v ∈ S, finCard (-2 * α) (α ^ 2 - 4 * β) v) *
          ∏ w, infCard (-2 * α) (α ^ 2 - 4 * β) w) := by
  classical
  have hodd : ∀ v ∉ S, (2 : 𝓞 K) ∉ v.asIdeal := fun v hv => (hgood v hv).1
  set KS := selmerGroup (R := 𝓞 K) (K := K) (S := (S : Set (HeightOneSpectrum (𝓞 K)))) (n := 2)
    with hKSdef

  have hval : ∀ v ∉ S,
      Valued.v (algebraMap K (v.adicCompletion K) α) ≤ 1 ∧
      Valued.v (algebraMap K (v.adicCompletion K) β) = 1 ∧
      Valued.v (algebraMap K (v.adicCompletion K) (-2 * α)) ≤ 1 ∧
      Valued.v (algebraMap K (v.adicCompletion K) (α ^ 2 - 4 * β)) = 1 ∧
      Valued.v (-2 * algebraMap K (v.adicCompletion K) α) ≤ 1 ∧
      Valued.v (algebraMap K (v.adicCompletion K) α ^ 2 - 4 * algebraMap K (v.adicCompletion K) β)
        = 1 ∧
      Valued.v (-2 * algebraMap K (v.adicCompletion K) (-2 * α)) ≤ 1 ∧
      Valued.v (algebraMap K (v.adicCompletion K) (-2 * α) ^ 2 -
        4 * algebraMap K (v.adicCompletion K) (α ^ 2 - 4 * β)) = 1 := by
    intro v hv
    obtain ⟨h2, hα, hβ, hβ'⟩ := hgood v hv
    have v2 : Valued.v (2 : v.adicCompletion K) = 1 := TauHilbert.adicCompletion_val_two v h2
    have vα : Valued.v (algebraMap K (v.adicCompletion K) α) ≤ 1 := by rw [val_algebraMap]; exact hα
    have vβ : Valued.v (algebraMap K (v.adicCompletion K) β) = 1 := by rw [val_algebraMap]; exact hβ
    have vβ' : Valued.v (algebraMap K (v.adicCompletion K) (α ^ 2 - 4 * β)) = 1 := by
      rw [val_algebraMap]; exact hβ'
    have vm2 : Valued.v (-2 : v.adicCompletion K) = 1 := by rw [Valuation.map_neg, v2]
    have vα' : Valued.v (-2 * algebraMap K (v.adicCompletion K) α) ≤ 1 := by
      rw [map_mul, vm2, one_mul]; exact vα
    have e1 : algebraMap K (v.adicCompletion K) (-2 * α) =
        -2 * algebraMap K (v.adicCompletion K) α := by
      rw [map_mul, map_neg, map_ofNat]
    have e2 : algebraMap K (v.adicCompletion K) α ^ 2 - 4 * algebraMap K (v.adicCompletion K) β =
        algebraMap K (v.adicCompletion K) (α ^ 2 - 4 * β) := by
      rw [map_sub, map_mul, map_pow, map_ofNat]
    have e3 : algebraMap K (v.adicCompletion K) (-2 * α) ^ 2 -
        4 * algebraMap K (v.adicCompletion K) (α ^ 2 - 4 * β) =
        2 ^ 4 * algebraMap K (v.adicCompletion K) β := by
      simp only [map_mul, map_sub, map_neg, map_pow, map_ofNat]; ring
    refine ⟨vα, vβ, by rw [e1]; exact vα', vβ', vα', by rw [e2]; exact vβ', ?_, ?_⟩
    · rw [map_mul, vm2, one_mul, e1]; exact vα'
    · rw [e3, map_mul, map_pow, v2, vβ]; simp
  have hleH : ∀ v ∉ S, kummerImage (algebraMap K (v.adicCompletion K) α)
      (algebraMap K (v.adicCompletion K) β) ≤ evenClasses Valued.v := fun v hv =>
    kummerImage_le_even _ (hval v hv).1 (hval v hv).2.1
  have hleP : ∀ v ∉ S, kummerImage (algebraMap K (v.adicCompletion K) (-2 * α))
      (algebraMap K (v.adicCompletion K) (α ^ 2 - 4 * β)) ≤ evenClasses Valued.v := fun v hv =>
    kummerImage_le_even _ (hval v hv).2.2.1 (hval v hv).2.2.2.1
  have hne' : (α ^ 2 - 4 * β) * ((-2 * α) ^ 2 - 4 * (α ^ 2 - 4 * β)) ≠ 0 := by
    have : (α ^ 2 - 4 * β) * ((-2 * α) ^ 2 - 4 * (α ^ 2 - 4 * β)) =
        16 * (β * (α ^ 2 - 4 * β)) := by ring
    rw [this]; exact mul_ne_zero (by norm_num) hne
  have hevH : ∀ v ∉ S, evenClasses Valued.v ≤ kummerImage (algebraMap K (v.adicCompletion K) α)
      (algebraMap K (v.adicCompletion K) β) := fun v hv =>
    even_le_kummerImage v (hodd v hv) (hKD v) (ne_zero_alg hne) (hval v hv).2.2.2.2.1
      (hval v hv).2.2.2.2.2.1
  have hevP : ∀ v ∉ S, evenClasses Valued.v ≤ kummerImage
      (algebraMap K (v.adicCompletion K) (-2 * α))
      (algebraMap K (v.adicCompletion K) (α ^ 2 - 4 * β)) := fun v hv =>
    even_le_kummerImage v (hodd v hv) (hKD v) (ne_zero_alg hne') (hval v hv).2.2.2.2.2.2.1
      (hval v hv).2.2.2.2.2.2.2

  have hKSH : selmer α β ≤ KS := selmer_le_KS α β S hleH
  have hKSP : selmer (-2 * α) (α ^ 2 - 4 * β) ≤ KS := selmer_le_KS _ _ S hleP
  have hinj : ∀ x ∈ KS, resG S x = 1 → x = 1 := fun x hx h1 =>
    eq_one_of_resG hQR hMF S hodd hx h1
  set W := KS.map (resG S)

  have hcardKS : Nat.card KS = 2 ^ (Fintype.card (InfinitePlace K) + S.card) := by
    rw [hKSdef, ZywinaCount.card_selmerGroup_two _ (Finset.finite_toSet S), Set.ncard_coe_finset]
  have hcardW : Nat.card W = 2 ^ (Fintype.card (InfinitePlace K) + S.card) := by
    rw [card_map_of_injOn _ _ hinj, hcardKS]
  have hdy : ∀ v : HeightOneSpectrum (𝓞 K), (2 : 𝓞 K) ∈ v.asIdeal → v ∈ S := fun v h2 => by
    by_contra hv; exact hodd v hv h2
  have hcardG : Nat.card (GS K S) = 2 ^ (Fintype.card (InfinitePlace K) + S.card) *
      2 ^ (Fintype.card (InfinitePlace K) + S.card) := by
    rw [Nat.card_prod, Nat.card_pi, Nat.card_pi,
      Finset.prod_coe_sort S (fun v => Nat.card (SqCl (v.adicCompletion K))),
      ZywinaCount.prod_card_sqCl_finite DischargeDyadic.dyadicSquareClassCount_proved S hdy,
      ZywinaCount.prod_card_sqCl_infinitePlace,
      ← InfinitePlace.card_add_two_mul_card_eq_rank,
      InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces]
    rw [← pow_add, show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul, ← pow_add, ← pow_add]
    congr 1
    ring
  have : Finite (GS K S) := Nat.finite_of_card_ne_zero (by rw [hcardG]; positivity)
  have hcardSelH : Nat.card (selPhiHat α β) = Nat.card (W ⊓ Lprod α β S : Subgroup (GS K S)) := by
    rw [← map_selmer_eq α β S hKSH hevH, card_map_of_injOn _ _ fun x hx => hinj x (hKSH hx)]
    rfl
  have hcardSelP : Nat.card (selPhi α β) = Nat.card (W ⊓ Lprod (-2 * α) (α ^ 2 - 4 * β) S : Subgroup (GS K S)) := by
    rw [← map_selmer_eq _ _ S hKSP hevP, card_map_of_injOn _ _ fun x hx => hinj x (hKSP hx)]
    rfl

  have key := card_inf_mul_card_eq (G := GS K S)
    (fun g => Prod.ext (funext fun v => sqClass_mul_self _) (funext fun w => sqClass_mul_self _))
    (gpair S)
    (fun g h k => by
      unfold gpair
      simp only [Prod.fst_mul, Prod.snd_mul, Pi.mul_apply]
      have e1 : ∀ v : S, hpair (g.1 v) (h.1 v * k.1 v) = hpair (g.1 v) (h.1 v) +
          hpair (g.1 v) (k.1 v) := fun v => hpair_mul (hNd (v : HeightOneSpectrum (𝓞 K))) _ _ _
      have e2 : ∀ w : InfinitePlace K, hpair (g.2 w) (h.2 w * k.2 w) = hpair (g.2 w) (h.2 w) +
          hpair (g.2 w) (k.2 w) := fun w => hpair_mul (hNdI w) _ _ _
      simp only [e1, e2, Finset.sum_add_distrib]
      ring)
    (fun g h => by
      unfold gpair
      rw [Finset.sum_congr rfl fun v _ => hpair_symm (g.1 v) (h.1 v),
        Finset.sum_congr rfl fun w _ => hpair_symm (g.2 w) (h.2 w)])
    (fun g hg => Prod.ext (funext fun (v : S) =>
        hpair_nondeg (hNd (v : HeightOneSpectrum (𝓞 K))) _ fun y => by
        rw [← gpair_single_fin S g v y]; exact hg _)
      (funext fun w => hpair_nondeg (hNdI w) _ fun y => by
        rw [← gpair_single_inf S g w y]; exact hg _))
    W (Lprod (-2 * α) (α ^ 2 - 4 * β) S) (Lprod α β S)
    (fun a ha b hb => by
      obtain ⟨x, hx, rfl⟩ := Subgroup.mem_map.1 ha
      obtain ⟨y, hy, rfl⟩ := Subgroup.mem_map.1 hb
      exact gpair_res_KS hQR S hodd hx hy)
    (by rw [hcardW, hcardG])
    (fun g => by
      rw [mem_Lprod]
      constructor
      · rintro ⟨h1, h2⟩ h hh
        rw [mem_Lprod] at hh
        unfold gpair
        rw [Finset.sum_eq_zero fun (v : S) _ =>
            (dual_at (hKD (v : HeightOneSpectrum (𝓞 K))) hne _).1 (h1 v) _ (hh.1 v),
          Finset.sum_eq_zero fun (w : InfinitePlace K) _ =>
            (dual_at (hKDI w) hne _).1 (h2 w) _ (hh.2 w), add_zero]
      · intro H
        refine ⟨fun (v : S) => (dual_at (hKD (v : HeightOneSpectrum (𝓞 K))) hne _).2
          fun y hy => ?_,
          fun w => (dual_at (hKDI w) hne _).2 fun y hy => ?_⟩
        · rw [← gpair_single_fin S g v y]
          refine H _ ((mem_Lprod _ _ S _).2 ⟨fun v' => ?_, fun w => one_mem _⟩)
          by_cases h : v' = v
          · subst h; dsimp only; rw [Pi.mulSingle_eq_same]; exact hy
          · dsimp only; rw [Pi.mulSingle_eq_of_ne h]; exact one_mem _
        · rw [← gpair_single_inf S g w y]
          refine H _ ((mem_Lprod _ _ S _).2 ⟨fun v => one_mem _, fun w' => ?_⟩)
          by_cases h : w' = w
          · subst h; dsimp only; rw [Pi.mulSingle_eq_same]; exact hy
          · dsimp only; rw [Pi.mulSingle_eq_of_ne h]; exact one_mem _)
  rw [hcardSelP, hcardSelH, ← card_Lprod, ← key, hcardW, add_comm S.card]

end Core

end ManinKP.DischargeCassels
namespace ManinKP.DischargeCassels

open IsDedekindDomain NumberField ManinKP.ZywinaPhiHat ManinKP.ZywinaSelmer
open ManinKP.ZywinaRegions ManinKP.ZywinaKill ManinKP.TwistSelmer

section Final

def LocalHilbertNondeg : Prop :=
  ∀ (K : Type) [Field K] [NumberField K],
    (∀ v : HeightOneSpectrum (𝓞 K), HilbertPairingNondeg (v.adicCompletion K)) ∧
    ∀ w : InfinitePlace K, HilbertPairingNondeg w.Completion

def LocalKummerDuality : Prop :=
  ∀ (K : Type) [Field K] [NumberField K],
    (∀ v : HeightOneSpectrum (𝓞 K), KummerDuality (v.adicCompletion K)) ∧
    ∀ w : InfinitePlace K, KummerDuality w.Completion

def LocalCasselsDuality : Prop := LocalHilbertNondeg ∧ LocalKummerDuality

variable {K : Type} [Field K] [NumberField K]

theorem local_images_good (hKD : ∀ v : HeightOneSpectrum (𝓞 K), KummerDuality (v.adicCompletion K))
    (α β : K) (hne : β * (α ^ 2 - 4 * β) ≠ 0) (v : HeightOneSpectrum (𝓞 K))
    (h2 : (2 : 𝓞 K) ∉ v.asIdeal) (hα : v.valuation K α ≤ 1) (hβ : v.valuation K β = 1)
    (hβ' : v.valuation K (α ^ 2 - 4 * β) = 1) :
    kummerImage (algebraMap K (v.adicCompletion K) (-2 * α))
        (algebraMap K (v.adicCompletion K) (α ^ 2 - 4 * β)) = evenClasses Valued.v ∧
      kummerImage (algebraMap K (v.adicCompletion K) α) (algebraMap K (v.adicCompletion K) β) =
        evenClasses Valued.v := by
  have v2 : Valued.v (2 : v.adicCompletion K) = 1 := TauHilbert.adicCompletion_val_two v h2
  have vα : Valued.v (algebraMap K (v.adicCompletion K) α) ≤ 1 := by rw [val_algebraMap]; exact hα
  have vβ : Valued.v (algebraMap K (v.adicCompletion K) β) = 1 := by rw [val_algebraMap]; exact hβ
  have vβ' : Valued.v (algebraMap K (v.adicCompletion K) (α ^ 2 - 4 * β)) = 1 := by
    rw [val_algebraMap]; exact hβ'
  have vm2 : Valued.v (-2 : v.adicCompletion K) = 1 := by rw [Valuation.map_neg, v2]
  have vα' : Valued.v (-2 * algebraMap K (v.adicCompletion K) α) ≤ 1 := by
    rw [map_mul, vm2, one_mul]; exact vα
  have e1 : algebraMap K (v.adicCompletion K) (-2 * α) =
      -2 * algebraMap K (v.adicCompletion K) α := by
    rw [map_mul, map_neg, map_ofNat]
  have e2 : algebraMap K (v.adicCompletion K) α ^ 2 - 4 * algebraMap K (v.adicCompletion K) β =
      algebraMap K (v.adicCompletion K) (α ^ 2 - 4 * β) := by
    rw [map_sub, map_mul, map_pow, map_ofNat]
  have e3 : algebraMap K (v.adicCompletion K) (-2 * α) ^ 2 -
      4 * algebraMap K (v.adicCompletion K) (α ^ 2 - 4 * β) =
      2 ^ 4 * algebraMap K (v.adicCompletion K) β := by
    simp only [map_mul, map_sub, map_neg, map_pow, map_ofNat]; ring
  have hne' : (α ^ 2 - 4 * β) * ((-2 * α) ^ 2 - 4 * (α ^ 2 - 4 * β)) ≠ 0 := by
    have : (α ^ 2 - 4 * β) * ((-2 * α) ^ 2 - 4 * (α ^ 2 - 4 * β)) =
        16 * (β * (α ^ 2 - 4 * β)) := by ring
    rw [this]; exact mul_ne_zero (by norm_num) hne
  refine ⟨le_antisymm (kummerImage_le_even _ (by rw [e1]; exact vα') vβ')
      (even_le_kummerImage v h2 (hKD v) (ne_zero_alg hne')
        (by rw [map_mul, vm2, one_mul, e1]; exact vα')
        (by rw [e3, map_mul, map_pow, v2, vβ]; simp)),
    le_antisymm (kummerImage_le_even _ vα vβ)
      (even_le_kummerImage v h2 (hKD v) (ne_zero_alg hne) vα' (by rw [e2]; exact vβ'))⟩

theorem two_not_mem_of_val {v : HeightOneSpectrum (𝓞 K)} (h : v.valuation K (2 : K) = 1) :
    (2 : 𝓞 K) ∉ v.asIdeal := by
  refine (val_eq_one_iff_not_mem v 2).1 ?_
  rw [map_ofNat, ← map_ofNat (algebraMap K (v.adicCompletion K)) 2, val_algebraMap]
  exact h

theorem exists_good_finset (α β : K) (hne : β * (α ^ 2 - 4 * β) ≠ 0) :
    ∃ S₀ : Finset (HeightOneSpectrum (𝓞 K)), ∀ v ∉ S₀, (2 : 𝓞 K) ∉ v.asIdeal ∧
      v.valuation K α ≤ 1 ∧ v.valuation K β = 1 ∧ v.valuation K (α ^ 2 - 4 * β) = 1 := by
  classical
  have hβ0 : β ≠ 0 := left_ne_zero_of_mul hne
  have hβ'0 : α ^ 2 - 4 * β ≠ 0 := right_ne_zero_of_mul hne
  set α₁ : K := if α = 0 then 1 else α
  have hα₁ : α₁ ≠ 0 := by simp only [α₁]; split_ifs with h; exacts [one_ne_zero, h]
  have hfin := ((((ZywinaDyadic.finite_setOf_valuation_ne_one (K := K) (two_ne_zero' K)).union
    (ZywinaDyadic.finite_setOf_valuation_ne_one hα₁)).union (ZywinaDyadic.finite_setOf_valuation_ne_one hβ0)).union
    (ZywinaDyadic.finite_setOf_valuation_ne_one hβ'0))
  refine ⟨hfin.toFinset, fun v hv => ?_⟩
  simp only [Set.Finite.mem_toFinset, Set.mem_union, Set.mem_setOf_eq, not_or, not_not] at hv
  obtain ⟨⟨⟨h2, hα⟩, hβ⟩, hβ'⟩ := hv
  refine ⟨two_not_mem_of_val h2, ?_, hβ, hβ'⟩
  by_cases h : α = 0
  · rw [h, map_zero]; exact zero_le'
  · simp only [α₁, if_neg h] at hα; exact hα.le

theorem casselsSelmerRatio_of (hQR : QuadraticReciprocityK) (hMF : MultiquadraticFrobenius)
    (hLoc : LocalCasselsDuality) : CasselsSelmerRatio := by
  intro K _ _ α β hne
  classical
  obtain ⟨hNd, hNdI⟩ := hLoc.1 K
  obtain ⟨hKD, hKDI⟩ := hLoc.2 K
  obtain ⟨Scl, hScl⟩ := ZywinaCount.exists_classGroup_trivial (K := K)
  obtain ⟨Sb, hSb⟩ := exists_good_finset α β hne
  set S₀ := Scl ∪ Sb
  have hgood : ∀ v ∉ S₀, (2 : 𝓞 K) ∉ v.asIdeal ∧ v.valuation K α ≤ 1 ∧ v.valuation K β = 1 ∧
      v.valuation K (α ^ 2 - 4 * β) = 1 := fun v hv =>
    hSb v fun h => hv (Finset.mem_union_right _ h)
  have himg := fun v (hv : v ∉ S₀) => local_images_good hKD α β hne v (hgood v hv).1
    (hgood v hv).2.1 (hgood v hv).2.2.1 (hgood v hv).2.2.2
  have hfinKS := finite_selmerGroup_of_numberField K (S₀ : Set (HeightOneSpectrum (𝓞 K))) 2
    (Finset.finite_toSet S₀)
  refine ⟨?_, ?_, ⟨S₀, fun v hv => ?_⟩, fun T hT => ?_⟩
  · exact Finite.of_injective _ (Subgroup.inclusion_injective
      (selmer_le_KS _ _ S₀ fun v hv => (himg v hv).1.le))
  · exact Finite.of_injective _ (Subgroup.inclusion_injective
      (selmer_le_KS _ _ S₀ fun v hv => (himg v hv).2.le))
  · unfold finCard
    rw [(himg v hv).1]
    exact card_evenClasses v (hgood v hv).1
  · set S := T ∪ (S₀ \ T)
    have hS : Scl ⊆ S := fun v hv => by
      by_cases hvT : v ∈ T
      · exact Finset.mem_union_left _ hvT
      · exact Finset.mem_union_right _ (Finset.mem_sdiff.2 ⟨Finset.mem_union_left _ hv, hvT⟩)
    haveI := hScl S hS
    have hgoodS : ∀ v ∉ S, (2 : 𝓞 K) ∉ v.asIdeal ∧ v.valuation K α ≤ 1 ∧
        v.valuation K β = 1 ∧ v.valuation K (α ^ 2 - 4 * β) = 1 := fun v hv => by
      refine hgood v fun h => hv ?_
      by_cases hvT : v ∈ T
      · exact Finset.mem_union_left _ hvT
      · exact Finset.mem_union_right _ (Finset.mem_sdiff.2 ⟨h, hvT⟩)
    have core := cassels_core hQR hMF hNd hNdI hKD hKDI α β hne S hgoodS
    have hdisj : Disjoint T (S₀ \ T) := Finset.disjoint_sdiff
    have h2 : ∏ v ∈ S₀ \ T, finCard (-2 * α) (α ^ 2 - 4 * β) v = 2 ^ (S₀ \ T).card := by
      rw [Finset.prod_congr rfl fun v hv => hT v (Finset.mem_sdiff.1 hv).2, Finset.prod_const]
    rw [Finset.prod_union hdisj, h2, Finset.card_union_of_disjoint hdisj] at core
    apply Nat.eq_of_mul_eq_mul_right (show 0 < 2 ^ (S₀ \ T).card by positivity)
    calc Nat.card (selPhi α β) * 2 ^ (T.card + Fintype.card (InfinitePlace K)) *
          2 ^ (S₀ \ T).card
        = Nat.card (selPhi α β) * 2 ^ (T.card + (S₀ \ T).card + Fintype.card (InfinitePlace K)) := by
          rw [mul_assoc, ← pow_add]; congr 2; ring
      _ = _ := by rw [core]; ring

end Final

end ManinKP.DischargeCassels

end


section
namespace ManinKP.DischargeReciprocity
open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField
theorem hilbertSolvable_iff_exists {F : Type*} [Field F] (h2 : (2 : F) ≠ 0) {a b : F}
    (ha : a ≠ 0) :
    ZywinaSelmer.HilbertSolvable F a b ↔ ∃ x y : F, b = x ^ 2 - a * y ^ 2 := by
  constructor
  · rintro ⟨X, Y, Z, hne, h⟩
    by_cases hY : Y = 0
    · subst hY
      have hX : X ≠ 0 := by
        rintro rfl
        have hZ : Z = 0 := by
          have : Z ^ 2 = 0 := by rw [← h]; ring
          exact pow_eq_zero_iff (two_ne_zero) |>.mp this
        rcases hne with h1 | h1 | h1
        · exact h1 rfl
        · exact h1 rfl
        · exact h1 hZ
      have has : a = (Z / X) ^ 2 := by
        field_simp
        linear_combination h
      set s := Z / X with hs
      have hs0 : s ≠ 0 := by
        rintro h0
        rw [h0] at has
        exact ha (by simpa using has)
      refine ⟨(b + 1) / 2, (b - 1) / (2 * s), ?_⟩
      rw [has]
      field_simp
      ring
    · refine ⟨Z / Y, X / Y, ?_⟩
      field_simp
      linear_combination h
  · rintro ⟨x, y, h⟩
    refine ⟨y, 1, x, Or.inr (Or.inl one_ne_zero), ?_⟩
    rw [h]; ring

theorem hilbertSolvable_ringEquiv {F L : Type*} [Field F] [Field L] (e : F ≃+* L) (a b : F) :
    ZywinaSelmer.HilbertSolvable F a b ↔ ZywinaSelmer.HilbertSolvable L (e a) (e b) := by
  constructor
  · rintro ⟨x, y, z, hne, h⟩
    refine ⟨e x, e y, e z, ?_, ?_⟩
    · rcases hne with h1 | h1 | h1
      · exact Or.inl ((map_ne_zero e).mpr h1)
      · exact Or.inr (Or.inl ((map_ne_zero e).mpr h1))
      · exact Or.inr (Or.inr ((map_ne_zero e).mpr h1))
    · have := congrArg e h
      simpa [map_add, map_mul, map_pow] using this
  · rintro ⟨x, y, z, hne, h⟩
    refine ⟨e.symm x, e.symm y, e.symm z, ?_, ?_⟩
    · rcases hne with h1 | h1 | h1
      · exact Or.inl ((map_ne_zero e.symm).mpr h1)
      · exact Or.inr (Or.inl ((map_ne_zero e.symm).mpr h1))
      · exact Or.inr (Or.inr ((map_ne_zero e.symm).mpr h1))
    · apply e.injective
      simpa [map_add, map_mul, map_pow] using h

theorem hilbertSolvable_of_isSquare_right {F : Type*} [Field F] (a : F) {b : F}
    (hb : IsSquare b) : ZywinaSelmer.HilbertSolvable F a b := by
  obtain ⟨r, hr⟩ := hb
  exact ⟨0, 1, r, Or.inr (Or.inl one_ne_zero), by rw [hr]; ring⟩

variable {K : Type} [Field K] [NumberField K]

theorem two_ne_zero_of_algebra {L : Type*} [Field L] [Algebra K L] : (2 : L) ≠ 0 := by
  have : (algebraMap K L) 2 ≠ 0 := (map_ne_zero _).mpr two_ne_zero
  rwa [map_ofNat] at this

lemma ringEquivReal_algebraMap' (w : InfinitePlace K) (hw : w.IsReal) (x : K) :
    InfinitePlace.Completion.ringEquivRealOfIsReal hw (algebraMap K w.Completion x) =
      InfinitePlace.embedding_of_isReal hw x := by
  rw [InfinitePlace.Completion.ringEquivRealOfIsReal_apply, InfinitePlace.Completion.algebraMap_apply]
  exact InfinitePlace.Completion.extensionEmbeddingOfIsReal_coe hw _

lemma isSquare_complexCompletion (w : InfinitePlace K) (hw : w.IsComplex) (u : w.Completion) :
    IsSquare u := by
  set e := InfinitePlace.Completion.ringEquivComplexOfIsComplex hw
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq (e u) (by norm_num : 0 < 2)
  refine ⟨e.symm r, ?_⟩
  apply e.injective
  rw [map_mul, RingEquiv.apply_symm_apply, ← sq, hr]

end ManinKP.DischargeReciprocity
end

-- DischargeCasselsLocal
section
namespace ManinKP.DischargeCassels

open IsDedekindDomain NumberField ManinKP.ZywinaPhiHat ManinKP.ZywinaSelmer
open ManinKP.ZywinaRegions ManinKP.ZywinaKill ManinKP.TwistSelmer

section NormGroup

variable {F : Type*} [Field F]

theorem hs_congr_right {a b b' : F} (hb : b ≠ 0) (hb' : b' ≠ 0) (h : sqClass b = sqClass b') :
    HilbertSolvable F a b ↔ HilbertSolvable F a b' := by
  rw [hilbertSolvable_comm, hs_congr_left hb hb' h, hilbertSolvable_comm]

theorem hs_mul (h2 : (2 : F) ≠ 0) {a b c : F} (ha : a ≠ 0) (hb : HilbertSolvable F a b)
    (hc : HilbertSolvable F a c) : HilbertSolvable F a (b * c) := by
  obtain ⟨x, y, rfl⟩ := (DischargeReciprocity.hilbertSolvable_iff_exists h2 ha).1 hb
  obtain ⟨z, w, rfl⟩ := (DischargeReciprocity.hilbertSolvable_iff_exists h2 ha).1 hc
  exact (DischargeReciprocity.hilbertSolvable_iff_exists h2 ha).2
    ⟨x * z + a * y * w, x * w + y * z, by ring⟩

noncomputable def normSub (h2 : (2 : F) ≠ 0) (a : F) (ha : a ≠ 0) : Subgroup (SqCl F) where
  carrier := {x | HilbertSolvable F a (hrep x)}
  one_mem' := by
    show HilbertSolvable F a (hrep 1)
    have h := sqClass_hrep (1 : SqCl F)
    rw [sqClass_eq_one_iff (hrep_ne _)] at h
    exact DischargeReciprocity.hilbertSolvable_of_isSquare_right a h
  mul_mem' := by
    intro x y hx hy
    show HilbertSolvable F a (hrep (x * y))
    rw [hs_congr_right (hrep_ne _) (mul_ne_zero (hrep_ne x) (hrep_ne y))
      (by rw [sqClass_mul (hrep_ne x) (hrep_ne y), sqClass_hrep, sqClass_hrep, sqClass_hrep])]
    exact hs_mul h2 ha hx hy
  inv_mem' := by
    intro x hx
    rw [inv_eq_of_mul_eq_one_right (sqClass_mul_self x)]
    exact hx

theorem mem_normSub (h2 : (2 : F) ≠ 0) {a : F} (ha : a ≠ 0) {b : F} (hb : b ≠ 0) :
    sqClass b ∈ normSub h2 a ha ↔ HilbertSolvable F a b :=
  hs_congr_right (hrep_ne _) hb (sqClass_hrep _)

def QuadraticNormIndex (F : Type*) [Field F] : Prop :=
  ∃ h2 : (2 : F) ≠ 0, ∀ (a : F) (ha : a ≠ 0), ¬ IsSquare a → (normSub h2 a ha).index = 2

theorem hilbertPairingNondeg_of_normIndex (h : QuadraticNormIndex F) : HilbertPairingNondeg F := by
  obtain ⟨h2, hI⟩ := h
  refine ⟨fun a b c ha hb hc => ?_, fun a ha hall => ?_⟩
  · by_cases hsq : IsSquare a
    · simp only [hilbertSolvable_of_isSquare_left hsq]
    · have := Subgroup.mul_mem_iff_of_index_two (hI a ha hsq) (a := sqClass b) (b := sqClass c)
      rwa [← sqClass_mul hb hc, mem_normSub h2 ha (mul_ne_zero hb hc), mem_normSub h2 ha hb,
        mem_normSub h2 ha hc] at this
  · by_contra hsq
    have hne : normSub h2 a ha ≠ ⊤ := by
      intro ht
      have := hI a ha hsq
      rw [ht, Subgroup.index_top] at this
      exact absurd this (by norm_num)
    apply hne
    rw [eq_top_iff]
    intro x _
    exact hall _ (hrep_ne x)

theorem index_two_of_card {H : Subgroup (SqCl F)} {n : ℕ} (hG : Nat.card (SqCl F) = 2 * n)
    (hH : Nat.card H = n) (hn : n ≠ 0) : H.index = 2 := by
  have := H.card_mul_index
  rw [hH, hG] at this
  exact (Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hn) (by rw [this]; ring)).symm.symm

end NormGroup

section OddPlace

variable {K : Type*} [Field K] [NumberField K] (v : HeightOneSpectrum (𝓞 K))
  (hv2 : (2 : 𝓞 K) ∉ v.asIdeal)
include hv2

theorem quadraticNormIndex_odd : QuadraticNormIndex (v.adicCompletion K) := by
  classical
  have h2 : (2 : v.adicCompletion K) ≠ 0 := fun h => by
    have := TauHilbert.adicCompletion_val_two v hv2
    rw [h, map_zero] at this; exact zero_ne_one this
  refine ⟨h2, fun a ha hsq => ?_⟩
  set N := normSub h2 a ha
  have h4 := card_sqCl_odd v hv2
  have : Finite (SqCl (v.adicCompletion K)) := Nat.finite_of_card_ne_zero (by rw [h4]; norm_num)

  obtain ⟨⟨x, hxN, hx1⟩, ⟨y, hyN⟩⟩ : (∃ x ∈ N, x ≠ 1) ∧ ∃ y, y ∉ N := by
    obtain ⟨π₀, hπ₀⟩ := v.valuation_exists_uniformizer K
    have hπ : Valued.v (algebraMap K (v.adicCompletion K) π₀) = WithZero.exp (-1) := by
      rw [val_algebraMap, hπ₀]
    have hπ0 : algebraMap K (v.adicCompletion K) π₀ ≠ 0 := fun h => by
      rw [h, map_zero] at hπ; exact WithZero.zero_ne_coe hπ
    have hπodd : ¬ EvenVal Valued.v (algebraMap K (v.adicCompletion K) π₀) :=
      adic_not_evenVal_of_exp_odd v _ (-1) (by decide) hπ
    by_cases hev : sqClass a ∈ evenClasses Valued.v
    · obtain ⟨u, hu0, hu1, hus⟩ := exists_unit_of_mem_even _ hev
      have hunsq : ¬ IsSquare u := fun h => hsq (by
        rw [← sqClass_eq_one_iff ha, hus, sqClass_eq_one_iff hu0]; exact h)
      refine ⟨⟨sqClass u, ?_, ?_⟩, ⟨sqClass (algebraMap K (v.adicCompletion K) π₀), ?_⟩⟩
      · rw [mem_normSub h2 ha hu0, hs_congr_left ha hu0 hus]
        exact adic_hilbertSolvable_of_units v hv2 hu1 hu1
      · rw [Ne, sqClass_eq_one_iff hu0]; exact hunsq
      · rw [mem_normSub h2 ha hπ0, hs_congr_left ha hu0 hus,
          adic_hilbertSolvable_unit_odd_iff v hv2 hu1 hπodd]
        exact hunsq
    · have haodd : ¬ EvenVal Valued.v a := fun h => hev (by
        rw [ZywinaLocal.sqClass_eq_sqc]; exact sqc_mem_evenClasses _ ha h)
      obtain ⟨u, hu, hnsq⟩ := exists_nonsquare_unit v hv2
      have hvu := (val_eq_one_iff_not_mem v u).2 hu
      have hu0 : algebraMap (𝓞 K) (v.adicCompletion K) u ≠ 0 := fun h => by
        rw [h, map_zero] at hvu; exact zero_ne_one hvu
      have hunsq := not_isSquare_of_nonsquare v u hu hnsq
      have hna : -a ≠ 0 := neg_ne_zero.2 ha
      refine ⟨⟨sqClass (-a), ?_, ?_⟩, ⟨sqClass (algebraMap (𝓞 K) (v.adicCompletion K) u), ?_⟩⟩
      · rw [mem_normSub h2 ha hna]
        exact ⟨1, 1, 0, Or.inl one_ne_zero, by ring⟩
      · intro h1
        apply hev
        have hm1 : sqClass a = sqClass (-1 : v.adicCompletion K) := by
          rw [sqClass_eq_iff ha (neg_ne_zero.2 one_ne_zero)]
          rw [sqClass_eq_one_iff hna] at h1
          simpa using h1
        rw [hm1, ZywinaLocal.sqClass_eq_sqc]
        exact sqc_mem_evenClasses _ (neg_ne_zero.2 one_ne_zero) ⟨1, by simp⟩
      · rw [mem_normSub h2 ha hu0, hilbertSolvable_comm,
          adic_hilbertSolvable_unit_odd_iff v hv2 hvu haodd]
        exact hunsq

  have hdvd := Subgroup.card_subgroup_dvd_card N
  rw [h4, show (4 : ℕ) = 2 ^ 2 by norm_num] at hdvd
  obtain ⟨k, hk, hkN⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 hdvd
  interval_cases k
  · exact absurd (by rw [Subgroup.eq_bot_of_card_eq N hkN] at hxN; exact hxN) hx1
  · exact index_two_of_card (n := 2) (by rw [h4]) hkN (by norm_num)
  · exact absurd (by rw [Subgroup.eq_top_of_card_eq N (by rw [hkN, h4]; norm_num)]; trivial) hyN

end OddPlace

section Infinite

variable {K : Type} [Field K] [NumberField K]

theorem quadraticNormIndex_complex (w : InfinitePlace K) (hw : w.IsComplex) :
    QuadraticNormIndex w.Completion :=
  ⟨DischargeReciprocity.two_ne_zero_of_algebra (K := K), fun a _ hsq =>
    absurd (DischargeReciprocity.isSquare_complexCompletion w hw a) hsq⟩

theorem real_not_hs_self {a : ℝ} (ha : a < 0) : ¬ HilbertSolvable ℝ a a := by
  rintro ⟨x, y, z, hne, h⟩
  have h1 : a * x ^ 2 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg ha.le (sq_nonneg x)
  have h2 : a * y ^ 2 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg ha.le (sq_nonneg y)
  have h3 : 0 ≤ z ^ 2 := sq_nonneg z
  have hx : x = 0 := by
    have : a * x ^ 2 = 0 := by linarith
    exact pow_eq_zero_iff (n := 2) (by norm_num) |>.1 ((mul_eq_zero.1 this).resolve_left ha.ne)
  have hy : y = 0 := by
    have : a * y ^ 2 = 0 := by linarith
    exact pow_eq_zero_iff (n := 2) (by norm_num) |>.1 ((mul_eq_zero.1 this).resolve_left ha.ne)
  have hz : z = 0 := by
    subst hx hy
    have : z ^ 2 = 0 := by rw [← h]; ring
    exact pow_eq_zero_iff (n := 2) (by norm_num) |>.1 this
  rcases hne with h1 | h1 | h1 <;> contradiction

theorem quadraticNormIndex_real (w : InfinitePlace K) (hw : w.IsReal) :
    QuadraticNormIndex w.Completion := by
  classical
  have h2 := DischargeReciprocity.two_ne_zero_of_algebra (K := K) (L := w.Completion)
  refine ⟨h2, fun a ha hsq => ?_⟩
  set e := InfinitePlace.Completion.ringEquivRealOfIsReal hw
  have hea : e a < 0 := by
    by_contra h
    push_neg at h
    apply hsq
    refine ⟨e.symm (Real.sqrt (e a)), e.injective ?_⟩
    rw [map_mul, RingEquiv.apply_symm_apply, Real.mul_self_sqrt h]
  have hN : normSub h2 a ha = ⊥ := by
    have hc := ZywinaCount.card_sqCl_infinitePlace w
    rw [if_pos hw] at hc
    have : Finite (SqCl w.Completion) := Nat.finite_of_card_ne_zero (by rw [hc]; norm_num)
    have hdvd := Subgroup.card_subgroup_dvd_card (normSub h2 a ha)
    rw [hc] at hdvd
    rcases (Nat.dvd_prime Nat.prime_two).1 hdvd with h1 | h1
    · exact Subgroup.eq_bot_of_card_eq _ h1
    · exfalso
      have ht := Subgroup.eq_top_of_card_eq _ (h1.trans hc.symm)
      have hmem : sqClass a ∈ normSub h2 a ha := by rw [ht]; trivial
      rw [mem_normSub h2 ha ha, DischargeReciprocity.hilbertSolvable_ringEquiv e] at hmem
      exact real_not_hs_self hea hmem
  have hc := ZywinaCount.card_sqCl_infinitePlace w
  rw [if_pos hw] at hc
  exact index_two_of_card (n := 1) (by rw [hc]) (by rw [hN, Subgroup.card_bot]) one_ne_zero

theorem kummerDuality_complex (w : InfinitePlace K) (hw : w.IsComplex) :
    KummerDuality w.Completion := by
  intro α β _ a ha
  have h1 : ∀ x : w.Completion, x ≠ 0 → sqClass x = 1 := fun x hx =>
    (sqClass_eq_one_iff hx).2 (DischargeReciprocity.isSquare_complexCompletion w hw x)
  rw [h1 a ha]
  exact ⟨fun _ b _ _ => hilbertSolvable_of_isSquare_left
    (DischargeReciprocity.isSquare_complexCompletion w hw a), fun _ => Subgroup.one_mem _⟩

end Infinite

end ManinKP.DischargeCassels
namespace ManinKP.DischargeCassels

open IsDedekindDomain NumberField ManinKP.ZywinaPhiHat ManinKP.ZywinaSelmer

section Reduced

def DyadicQuadraticNormIndex : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (v : HeightOneSpectrum (𝓞 K)),
    (2 : 𝓞 K) ∈ v.asIdeal → QuadraticNormIndex (v.adicCompletion K)

def KummerDualityFiniteReal : Prop :=
  ∀ (K : Type) [Field K] [NumberField K],
    (∀ v : HeightOneSpectrum (𝓞 K), KummerDuality (v.adicCompletion K)) ∧
    ∀ w : InfinitePlace K, w.IsReal → KummerDuality w.Completion

theorem localHilbertNondeg_of_dyadic (hDy : DyadicQuadraticNormIndex) : LocalHilbertNondeg := by
  intro K _ _
  refine ⟨fun v => hilbertPairingNondeg_of_normIndex ?_, fun w => hilbertPairingNondeg_of_normIndex ?_⟩
  · by_cases h2 : (2 : 𝓞 K) ∈ v.asIdeal
    · exact hDy K v h2
    · exact quadraticNormIndex_odd v h2
  · by_cases hw : w.IsReal
    · exact quadraticNormIndex_real w hw
    · exact quadraticNormIndex_complex w (InfinitePlace.not_isReal_iff_isComplex.1 hw)

theorem localKummerDuality_of (hK : KummerDualityFiniteReal) : LocalKummerDuality := by
  intro K _ _
  refine ⟨(hK K).1, fun w => ?_⟩
  by_cases hw : w.IsReal
  · exact (hK K).2 w hw
  · exact kummerDuality_complex w (InfinitePlace.not_isReal_iff_isComplex.1 hw)

theorem casselsSelmerRatio_of_reduced (hQR : QuadraticReciprocityK)
    (hMF : MultiquadraticFrobenius) (hDy : DyadicQuadraticNormIndex)
    (hK : KummerDualityFiniteReal) : CasselsSelmerRatio :=
  casselsSelmerRatio_of hQR hMF ⟨localHilbertNondeg_of_dyadic hDy, localKummerDuality_of hK⟩

end Reduced

end ManinKP.DischargeCassels

end

-- ZywinaIsogenyDescent
section
namespace ManinKP

open WeierstrassCurve WeierstrassCurve.Affine Polynomial
open scoped WeierstrassCurve.Affine

section Curves

variable {K : Type*} [Field K]

def isoCurve (α β : K) : WeierstrassCurve K := ⟨0, α, 0, β, 0⟩

def isoCurve' (α β : K) : WeierstrassCurve K := ⟨0, -2 * α, 0, α ^ 2 - 4 * β, 0⟩

theorem isoCurve'_eq (α β : K) : isoCurve' α β = isoCurve (-2 * α) (α ^ 2 - 4 * β) := rfl

theorem zywinaCurve_eq_isoCurve (a b d : K) :
    zywinaCurve a b d = isoCurve (4 * a * (a + b) * d) (2 * a * (a + b) ^ 2 * (a - b) * d ^ 2) :=
  rfl

instance isoCurve_isCharNeTwoNF (A B : K) : (isoCurve A B).IsCharNeTwoNF := ⟨rfl, rfl⟩

instance isoCurve'_isCharNeTwoNF (A B : K) : (isoCurve' A B).IsCharNeTwoNF := ⟨rfl, rfl⟩

theorem isoCurve_Δ (A B : K) : (isoCurve A B).Δ = 16 * B ^ 2 * (A ^ 2 - 4 * B) := by
  simp only [isoCurve, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  ring

theorem isoCurve_isElliptic [CharZero K] {A B : K} (h : B * (A ^ 2 - 4 * B) ≠ 0) :
    (isoCurve A B).IsElliptic := by
  refine ⟨isUnit_iff_ne_zero.mpr ?_⟩
  rw [isoCurve_Δ]
  have hB : B ≠ 0 := left_ne_zero_of_mul h
  have hd : A ^ 2 - 4 * B ≠ 0 := right_ne_zero_of_mul h
  have h16 : (16 : K) ≠ 0 := by norm_num
  exact mul_ne_zero (mul_ne_zero h16 (pow_ne_zero _ hB)) hd

theorem iso_disc' [CharZero K] {α β : K} (h : β * (α ^ 2 - 4 * β) ≠ 0) :
    (α ^ 2 - 4 * β) * ((-2 * α) ^ 2 - 4 * (α ^ 2 - 4 * β)) ≠ 0 := by
  have hB : β ≠ 0 := left_ne_zero_of_mul h
  have hd : α ^ 2 - 4 * β ≠ 0 := right_ne_zero_of_mul h
  have e : (-2 * α) ^ 2 - 4 * (α ^ 2 - 4 * β) = 16 * β := by ring
  rw [e]
  exact mul_ne_zero hd (mul_ne_zero (by norm_num) hB)

theorem isoCurve'_isElliptic [CharZero K] {α β : K} (h : β * (α ^ 2 - 4 * β) ≠ 0) :
    (isoCurve' α β).IsElliptic :=
  isoCurve_isElliptic (iso_disc' h)

theorem iso_equation_iff {A B x y : K} :
    (isoCurve A B).toAffine.Equation x y ↔ y ^ 2 = x ^ 3 + A * x ^ 2 + B * x := by
  rw [equation_iff]
  simp [isoCurve]

theorem iso_negY (A B x y : K) : (isoCurve A B).toAffine.negY x y = -y := by
  simp [negY, isoCurve]

end Curves

section Line

variable {K : Type*} [Field K] [CharZero K] [DecidableEq K] {A B : K} [(isoCurve A B).IsElliptic]

noncomputable def isoT (A B : K) [(isoCurve A B).IsElliptic] : (isoCurve A B).toAffine.Point :=
  .some 0 0 (equation_iff_nonsingular.mp (iso_equation_iff.mpr (by ring)))

theorem some_eq_isoT {y : K} (h : (isoCurve A B).toAffine.Nonsingular 0 y) :
    (Point.some 0 y h : (isoCurve A B).toAffine.Point) = isoT A B := by
  have hy : y = 0 := by
    have := iso_equation_iff.mp h.1
    simpa using this
  exact Point.some_eq_some _ rfl hy

theorem isoT_add_isoT : isoT A B + isoT A B = 0 :=
  Point.add_of_Y_eq rfl (by rw [iso_negY, neg_zero])

theorem iso_line_of_sum_eq_zero {x₁ y₁ x₂ y₂ x₃ y₃ : K}
    (h₁ : (isoCurve A B).toAffine.Nonsingular x₁ y₁)
    (h₂ : (isoCurve A B).toAffine.Nonsingular x₂ y₂)
    (h₃ : (isoCurve A B).toAffine.Nonsingular x₃ y₃)
    (hs : Point.some x₁ y₁ h₁ + Point.some x₂ y₂ h₂ + Point.some x₃ y₃ h₃ = 0) :
    ∃ l m : K, y₁ = l * x₁ + m ∧ y₂ = l * x₂ + m ∧ y₃ = l * x₃ + m ∧
      x₁ + x₂ + x₃ = l ^ 2 - A ∧ x₁ * x₂ + x₁ * x₃ + x₂ * x₃ = B - 2 * l * m ∧
      x₁ * x₂ * x₃ = m ^ 2 := by
  have hxy : ¬(x₁ = x₂ ∧ y₁ = (isoCurve A B).toAffine.negY x₂ y₂) := by
    rintro ⟨hx, hy⟩
    rw [Point.add_of_Y_eq hx hy, zero_add] at hs
    exact Point.some_ne_zero _ hs
  have h3 := eq_neg_of_add_eq_zero_right hs
  rw [Point.add_some hxy, Point.neg_some, Point.some.injEq] at h3
  obtain ⟨hx3, hy3⟩ := h3
  set l := (isoCurve A B).toAffine.slope x₁ x₂ y₁ y₂ with hl
  refine ⟨l, y₁ - l * x₁, by ring, ?_, ?_, ?_, ?_, ?_⟩
  · by_cases hx : x₁ = x₂
    · have hy : y₁ ≠ (isoCurve A B).toAffine.negY x₂ y₂ := fun h => hxy ⟨hx, h⟩
      have := Y_eq_of_Y_ne h₁.1 h₂.1 hx hy
      rw [← hx, ← this]; ring
    · have hs' : l = (y₁ - y₂) / (x₁ - x₂) := slope_of_X_ne hx
      have hne : x₁ - x₂ ≠ 0 := sub_ne_zero.mpr hx
      rw [hs']
      field_simp
      ring
  · rw [hy3, addY, iso_negY, iso_negY, neg_neg, negAddY, ← hx3]
    ring
  · rw [hx3]
    simp [addX, isoCurve]
  · have hc := addPolynomial_slope h₁.1 h₂.1 hxy
    rw [addPolynomial_eq, neg_inj, Cubic.prod_X_sub_C_eq, ← hl, ← hx3] at hc
    have hc' := (Cubic.toPoly_injective _ _).mp hc
    simp only [Cubic.mk.injEq, isoCurve] at hc'
    obtain ⟨-, -, e1, -⟩ := hc'
    linear_combination -e1
  · have hc := addPolynomial_slope h₁.1 h₂.1 hxy
    rw [addPolynomial_eq, neg_inj, Cubic.prod_X_sub_C_eq, ← hl, ← hx3] at hc
    have hc' := (Cubic.toPoly_injective _ _).mp hc
    simp only [Cubic.mk.injEq, isoCurve] at hc'
    obtain ⟨-, -, -, e0⟩ := hc'
    linear_combination e0

theorem iso_sum_eq_zero_of_line {x₁ y₁ x₂ y₂ x₃ y₃ l m : K}
    (h₁ : (isoCurve A B).toAffine.Nonsingular x₁ y₁)
    (h₂ : (isoCurve A B).toAffine.Nonsingular x₂ y₂)
    (h₃ : (isoCurve A B).toAffine.Nonsingular x₃ y₃)
    (hy₁ : y₁ = l * x₁ + m) (hy₂ : y₂ = l * x₂ + m) (hy₃ : y₃ = l * x₃ + m)
    (e1 : x₁ + x₂ + x₃ = l ^ 2 - A) (e2 : x₁ * x₂ + x₁ * x₃ + x₂ * x₃ = B - 2 * l * m)
    (e3 : x₁ * x₂ * x₃ = m ^ 2) :
    Point.some x₁ y₁ h₁ + Point.some x₂ y₂ h₂ + Point.some x₃ y₃ h₃ = 0 := by
  have key : (isoCurve A B).toAffine.slope x₁ x₂ y₁ y₂ = l ∧
      ¬(x₁ = x₂ ∧ y₁ = (isoCurve A B).toAffine.negY x₂ y₂) := by
    by_cases hx : x₁ = x₂
    · subst hx
      have ht : 3 * x₁ ^ 2 + 2 * A * x₁ + B = 2 * l * y₁ := by
        linear_combination 2 * x₁ * e1 - e2 - 2 * l * hy₁
      have hy0 : y₁ ≠ 0 := by
        intro hy0
        have hf : (isoCurve A B).toAffine.f.eval x₁ = 0 := by
          have := iso_equation_iff.mp h₁.1
          rw [eval_f]
          simp only [isoCurve]
          rw [hy0] at this
          linear_combination -this
        apply deriv_f_ne_zero (W := (isoCurve A B).toAffine) hf
        simp only [isoCurve]
        rw [ht, hy0, mul_zero]
      have hy₁₂ : y₁ = y₂ := by rw [hy₁, hy₂]
      have hne : y₁ ≠ (isoCurve A B).toAffine.negY x₁ y₂ := by
        rw [iso_negY, ← hy₁₂]
        intro h
        apply hy0
        linear_combination h / 2
      refine ⟨?_, fun h => hne h.2⟩
      rw [slope_of_Y_ne rfl hne, iso_negY]
      simp only [isoCurve]
      have h2y : y₁ - -y₁ ≠ 0 := by
        intro h; apply hy0; linear_combination h / 2
      rw [div_eq_iff h2y]
      linear_combination ht
    · refine ⟨?_, fun h => hx h.1⟩
      rw [slope_of_X_ne hx]
      have hne : x₁ - x₂ ≠ 0 := sub_ne_zero.mpr hx
      field_simp
      rw [hy₁, hy₂]
      ring
  obtain ⟨hsl, hxy⟩ := key
  rw [Point.add_some hxy]
  apply Point.add_of_Y_eq
  · rw [hsl]
    simp only [addX, isoCurve]
    linear_combination -e1
  · rw [addY, iso_negY, iso_negY, hsl, negAddY, hy₃]
    simp only [addX, isoCurve]
    linear_combination l * e1 - hy₁

end Line

theorem iso'_negY {K : Type*} [Field K] (α β x y : K) : (isoCurve' α β).toAffine.negY x y = -y := by
  simp [negY, isoCurve']

theorem vieta_sq {K : Type*} [CommRing K] {v₁ v₂ v₃ E₁ E₂ E₃ : K} (h₁ : v₁ + v₂ + v₃ = E₁)
    (h₂ : v₁ * v₂ + v₁ * v₃ + v₂ * v₃ = E₂) (h₃ : v₁ * v₂ * v₃ = E₃) :
    v₁ ^ 2 + v₂ ^ 2 + v₃ ^ 2 = E₁ ^ 2 - 2 * E₂ ∧
      v₁ ^ 2 * v₂ ^ 2 + v₁ ^ 2 * v₃ ^ 2 + v₂ ^ 2 * v₃ ^ 2 = E₂ ^ 2 - 2 * E₁ * E₃ ∧
      v₁ ^ 2 * v₂ ^ 2 * v₃ ^ 2 = E₃ ^ 2 := by
  refine ⟨by rw [← h₁, ← h₂]; ring, by rw [← h₁, ← h₂, ← h₃]; ring, by rw [← h₃]; ring⟩

section Phi

variable {K : Type*} [Field K] [CharZero K] [DecidableEq K] {α β : K}

theorem phi_nonsingular (h : β * (α ^ 2 - 4 * β) ≠ 0) {x y : K}
    (he : (isoCurve α β).toAffine.Equation x y) (hx : x ≠ 0) :
    (isoCurve' α β).toAffine.Nonsingular (y ^ 2 / x ^ 2) (y * (β - x ^ 2) / x ^ 2) := by
  haveI := isoCurve'_isElliptic h
  apply equation_iff_nonsingular.mp
  rw [isoCurve'_eq, iso_equation_iff]
  rw [iso_equation_iff] at he
  rw [show (y * (β - x ^ 2) / x ^ 2) ^ 2 = y ^ 2 * (β - x ^ 2) ^ 2 / (x ^ 2) ^ 2 by ring, he]
  field_simp
  ring

noncomputable def phiFun (α β : K) (h : β * (α ^ 2 - 4 * β) ≠ 0) :
    (isoCurve α β).toAffine.Point → (isoCurve' α β).toAffine.Point
  | .zero => 0
  | .some x y hxy => if hx : x = 0 then 0 else
      .some (y ^ 2 / x ^ 2) (y * (β - x ^ 2) / x ^ 2) (phi_nonsingular h hxy.1 hx)

variable (h : β * (α ^ 2 - 4 * β) ≠ 0)

@[simp] theorem phiFun_zero : phiFun α β h 0 = 0 := rfl

theorem phiFun_some_zero {y : K} (hxy : (isoCurve α β).toAffine.Nonsingular 0 y) :
    phiFun α β h (.some 0 y hxy) = 0 := by
  simp [phiFun]

theorem phiFun_some {x y : K} (hxy : (isoCurve α β).toAffine.Nonsingular x y) (hx : x ≠ 0) :
    phiFun α β h (.some x y hxy) =
      .some (y ^ 2 / x ^ 2) (y * (β - x ^ 2) / x ^ 2) (phi_nonsingular h hxy.1 hx) := by
  simp [phiFun, hx]

theorem phiFun_neg (P : (isoCurve α β).toAffine.Point) :
    phiFun α β h (-P) = -phiFun α β h P := by
  rcases P with _ | ⟨x, y, hxy⟩
  · rfl
  · rw [Point.neg_some]
    by_cases hx : x = 0
    · subst hx
      rw [phiFun_some_zero, phiFun_some_zero, neg_zero]
    · rw [phiFun_some h _ hx, phiFun_some h _ hx, Point.neg_some]
      refine Point.some_eq_some _ ?_ ?_
      · rw [iso_negY]; ring
      · rw [iso_negY, iso'_negY]; ring

theorem phi_line {x y l m : K} (hm : m ≠ 0) (hx : x ≠ 0)
    (he : y ^ 2 = x ^ 3 + α * x ^ 2 + β * x) (hy : y = l * x + m) :
    y * (β - x ^ 2) / x ^ 2 = (β - l * m) / m * (y ^ 2 / x ^ 2) + (l * α - m - l ^ 2 * β / m) := by
  have key : m * (y * (β - x ^ 2)) =
      (β - l * m) * y ^ 2 + (l * α * m - m ^ 2 - l ^ 2 * β) * x ^ 2 := by
    rw [hy] at he ⊢
    linear_combination (l * m) * he
  have e : y * (β - x ^ 2) / x ^ 2 -
      ((β - l * m) / m * (y ^ 2 / x ^ 2) + (l * α - m - l ^ 2 * β / m)) =
      (m * (y * (β - x ^ 2)) - ((β - l * m) * y ^ 2 + (l * α * m - m ^ 2 - l ^ 2 * β) * x ^ 2)) /
        (m * x ^ 2) := by
    field_simp
    try ring
  rw [key, sub_self, zero_div] at e
  exact sub_eq_zero.mp e

theorem phiFun_sum_eq_zero {x₁ y₁ x₂ y₂ x₃ y₃ : K}
    (h₁ : (isoCurve α β).toAffine.Nonsingular x₁ y₁)
    (h₂ : (isoCurve α β).toAffine.Nonsingular x₂ y₂)
    (h₃ : (isoCurve α β).toAffine.Nonsingular x₃ y₃)
    (hx₁ : x₁ ≠ 0) (hx₂ : x₂ ≠ 0) (hx₃ : x₃ ≠ 0)
    (hs : Point.some x₁ y₁ h₁ + Point.some x₂ y₂ h₂ + Point.some x₃ y₃ h₃ = 0) :
    phiFun α β h (.some x₁ y₁ h₁) + phiFun α β h (.some x₂ y₂ h₂) +
      phiFun α β h (.some x₃ y₃ h₃) = 0 := by
  haveI : (isoCurve α β).IsElliptic := isoCurve_isElliptic h
  haveI : (isoCurve (-2 * α) (α ^ 2 - 4 * β)).IsElliptic := isoCurve_isElliptic (iso_disc' h)
  obtain ⟨l, m, hy₁, hy₂, hy₃, e1, e2, e3⟩ := iso_line_of_sum_eq_zero h₁ h₂ h₃ hs
  have hm : m ≠ 0 := by
    intro hm
    rw [hm] at e3
    exact mul_ne_zero (mul_ne_zero hx₁ hx₂) hx₃ (by rw [e3]; ring)
  have he₁ := iso_equation_iff.mp h₁.1
  have he₂ := iso_equation_iff.mp h₂.1
  have he₃ := iso_equation_iff.mp h₃.1

  have s1 : 1 / x₁ + 1 / x₂ + 1 / x₃ = (β - 2 * l * m) / m ^ 2 := by
    rw [← e2, ← e3]; field_simp; ring
  have s2 : 1 / x₁ * (1 / x₂) + 1 / x₁ * (1 / x₃) + 1 / x₂ * (1 / x₃) = (l ^ 2 - α) / m ^ 2 := by
    rw [← e1, ← e3]; field_simp; ring
  have s3 : 1 / x₁ * (1 / x₂) * (1 / x₃) = 1 / m ^ 2 := by
    rw [← e3]; field_simp
  have hv₁ : y₁ / x₁ = l + m * (1 / x₁) := by rw [hy₁]; field_simp
  have hv₂ : y₂ / x₂ = l + m * (1 / x₂) := by rw [hy₂]; field_simp
  have hv₃ : y₃ / x₃ = l + m * (1 / x₃) := by rw [hy₃]; field_simp
  have ev1 : y₁ / x₁ + y₂ / x₂ + y₃ / x₃ = l + β / m := by
    rw [hv₁, hv₂, hv₃,
      show l + m * (1 / x₁) + (l + m * (1 / x₂)) + (l + m * (1 / x₃)) =
        3 * l + m * (1 / x₁ + 1 / x₂ + 1 / x₃) by ring, s1]
    field_simp; ring
  have ev2 : y₁ / x₁ * (y₂ / x₂) + y₁ / x₁ * (y₃ / x₃) + y₂ / x₂ * (y₃ / x₃) =
      2 * l * β / m - α := by
    rw [hv₁, hv₂, hv₃,
      show (l + m * (1 / x₁)) * (l + m * (1 / x₂)) + (l + m * (1 / x₁)) * (l + m * (1 / x₃)) +
          (l + m * (1 / x₂)) * (l + m * (1 / x₃)) =
        3 * l ^ 2 + 2 * l * m * (1 / x₁ + 1 / x₂ + 1 / x₃) +
          m ^ 2 * (1 / x₁ * (1 / x₂) + 1 / x₁ * (1 / x₃) + 1 / x₂ * (1 / x₃)) by ring, s1, s2]
    field_simp; ring
  have ev3 : y₁ / x₁ * (y₂ / x₂) * (y₃ / x₃) = -(l * α - m - l ^ 2 * β / m) := by
    rw [hv₁, hv₂, hv₃,
      show (l + m * (1 / x₁)) * (l + m * (1 / x₂)) * (l + m * (1 / x₃)) =
        l ^ 3 + l ^ 2 * m * (1 / x₁ + 1 / x₂ + 1 / x₃) +
          l * m ^ 2 * (1 / x₁ * (1 / x₂) + 1 / x₁ * (1 / x₃) + 1 / x₂ * (1 / x₃)) +
          m ^ 3 * (1 / x₁ * (1 / x₂) * (1 / x₃)) by ring, s1, s2, s3]
    field_simp; ring
  obtain ⟨f1, f2, f3⟩ := vieta_sq ev1 ev2 ev3
  simp only [div_pow] at f1 f2 f3
  rw [phiFun_some h _ hx₁, phiFun_some h _ hx₂, phiFun_some h _ hx₃]
  refine iso_sum_eq_zero_of_line (A := -2 * α) (B := α ^ 2 - 4 * β)
    (l := (β - l * m) / m) (m := l * α - m - l ^ 2 * β / m) _ _ _
    (phi_line hm hx₁ he₁ hy₁) (phi_line hm hx₂ he₂ hy₂) (phi_line hm hx₃ he₃ hy₃) ?_ ?_ ?_
  · rw [f1]; field_simp; ring
  · rw [f2]; field_simp; ring
  · rw [f3]; ring

variable [(isoCurve α β).IsElliptic]

theorem phiFun_isoT : phiFun α β h (isoT α β) = 0 := phiFun_some_zero h _

theorem phiFun_add_isoT (P : (isoCurve α β).toAffine.Point) :
    phiFun α β h (P + isoT α β) = phiFun α β h P := by
  rcases P with _ | ⟨x, y, hxy⟩
  · change phiFun α β h (0 + isoT α β) = phiFun α β h 0
    rw [zero_add, phiFun_isoT, phiFun_zero]
  by_cases hx : x = 0
  · subst hx
    rw [some_eq_isoT hxy, isoT_add_isoT, phiFun_zero, phiFun_isoT]
  · have hne : ¬(x = 0 ∧ y = (isoCurve α β).toAffine.negY 0 0) := fun h' => hx h'.1
    have he := iso_equation_iff.mp hxy.1
    have hB : β ≠ 0 := left_ne_zero_of_mul h
    unfold isoT
    rw [Point.add_some hne]
    have hsl : (isoCurve α β).toAffine.slope x 0 y 0 = y / x := by
      rw [slope_of_X_ne hx]; simp
    have hX : (isoCurve α β).toAffine.addX x 0 ((isoCurve α β).toAffine.slope x 0 y 0) = β / x := by
      rw [hsl]
      simp only [addX, isoCurve]
      rw [div_pow, he]
      field_simp
      ring
    have hY : (isoCurve α β).toAffine.addY x 0 y ((isoCurve α β).toAffine.slope x 0 y 0) =
        -(β * y / x ^ 2) := by
      rw [addY, iso_negY, negAddY, hX, hsl]
      field_simp
      ring
    have hX0 : (isoCurve α β).toAffine.addX x 0 ((isoCurve α β).toAffine.slope x 0 y 0) ≠ 0 := by
      rw [hX]; exact div_ne_zero hB hx
    rw [phiFun_some h _ hX0, phiFun_some h _ hx]
    refine Point.some_eq_some _ ?_ ?_
    · rw [hX, hY]; field_simp
    · rw [hX, hY]; field_simp; ring

theorem phiFun_add (P Q : (isoCurve α β).toAffine.Point) :
    phiFun α β h (P + Q) = phiFun α β h P + phiFun α β h Q := by
  rcases P with _ | ⟨x₁, y₁, h₁⟩
  · change phiFun α β h (0 + Q) = phiFun α β h 0 + phiFun α β h Q
    rw [zero_add, phiFun_zero, zero_add]
  rcases Q with _ | ⟨x₂, y₂, h₂⟩
  · change phiFun α β h (_ + 0) = _ + phiFun α β h 0
    rw [add_zero, phiFun_zero, add_zero]
  by_cases hx₁ : x₁ = 0
  · subst hx₁
    rw [some_eq_isoT h₁, add_comm, phiFun_add_isoT, phiFun_isoT, zero_add]
  by_cases hx₂ : x₂ = 0
  · subst hx₂
    rw [some_eq_isoT h₂, phiFun_add_isoT, phiFun_isoT, add_zero]
  set P := Point.some x₁ y₁ h₁ with hP
  set Q := Point.some x₂ y₂ h₂ with hQ
  rcases hR : -(P + Q) with _ | ⟨x₃, y₃, h₃⟩
  · have hPQ : P + Q = 0 := neg_eq_zero.mp hR
    have hQ' : Q = -P := eq_neg_of_add_eq_zero_right hPQ
    rw [hPQ, phiFun_zero, hQ', phiFun_neg, add_neg_cancel]
  · have hPQ : P + Q = -Point.some x₃ y₃ h₃ := by rw [← hR, neg_neg]
    by_cases hx₃ : x₃ = 0
    · subst hx₃
      rw [some_eq_isoT h₃] at hPQ
      have hTT : -isoT α β = isoT α β := neg_eq_of_add_eq_zero_right isoT_add_isoT
      rw [hTT] at hPQ
      have hQ' : Q = -P + isoT α β := by rw [← hPQ]; abel
      rw [hPQ, phiFun_isoT, hQ', phiFun_add_isoT, phiFun_neg, add_neg_cancel]
    · have hs : P + Q + Point.some x₃ y₃ h₃ = 0 := by rw [hPQ, neg_add_cancel]
      have := phiFun_sum_eq_zero h h₁ h₂ h₃ hx₁ hx₂ hx₃ hs
      rw [hPQ, phiFun_neg]
      exact (eq_neg_of_add_eq_zero_left this).symm

end Phi

noncomputable def phi {K : Type*} [Field K] [CharZero K] [DecidableEq K] (α β : K)
    (h : β * (α ^ 2 - 4 * β) ≠ 0) :
    (isoCurve α β).toAffine.Point →+ (isoCurve' α β).toAffine.Point :=
  haveI := isoCurve_isElliptic h
  { toFun := phiFun α β h
    map_zero' := rfl
    map_add' := phiFun_add h }

theorem phi_apply {K : Type*} [Field K] [CharZero K] [DecidableEq K] (α β : K)
    (h : β * (α ^ 2 - 4 * β) ≠ 0) (P : (isoCurve α β).toAffine.Point) :
    phi α β h P = phiFun α β h P := rfl

section Kernel

variable {K : Type*} [Field K] [CharZero K] [DecidableEq K] {α β : K}
  (h : β * (α ^ 2 - 4 * β) ≠ 0)

theorem phiFun_eq_zero_of_x {x y : K} (hxy : (isoCurve α β).toAffine.Nonsingular x y) (hx : x = 0) :
    phiFun α β h (.some x y hxy) = 0 := by
  subst hx; exact phiFun_some_zero h hxy

theorem phi_eq_zero_iff (P : (isoCurve α β).toAffine.Point) :
    haveI := isoCurve_isElliptic h
    phi α β h P = 0 ↔ P = 0 ∨ P = isoT α β := by
  haveI := isoCurve_isElliptic h
  rcases P with _ | ⟨x, y, hxy⟩
  · exact ⟨fun _ => Or.inl rfl, fun _ => rfl⟩
  · by_cases hx : x = 0
    · subst hx
      rw [phi_apply, phiFun_some_zero, some_eq_isoT hxy]
      exact ⟨fun _ => Or.inr rfl, fun _ => rfl⟩
    · rw [phi_apply, phiFun_some h _ hx]
      refine ⟨fun h0 => absurd h0 (Point.some_ne_zero _), fun h0 => ?_⟩
      rcases h0 with h0 | h0
      · exact absurd h0 (Point.some_ne_zero _)
      · unfold isoT at h0
        rw [Point.some.injEq] at h0
        exact absurd h0.1 hx

theorem exists_root_of_phi_eq {Y : K} (hQ : (isoCurve' α β).toAffine.Nonsingular 0 Y)
    {P : (isoCurve α β).toAffine.Point} (hP : phi α β h P = .some 0 Y hQ) :
    ∃ x : K, x ≠ 0 ∧ x ^ 2 + α * x + β = 0 := by
  rcases P with _ | ⟨x, y, hxy⟩
  · exact absurd hP.symm (Point.some_ne_zero _)
  · by_cases hx : x = 0
    · rw [phi_apply, phiFun_eq_zero_of_x h hxy hx] at hP
      exact absurd hP.symm (Point.some_ne_zero _)
    · rw [phi_apply, phiFun_some h _ hx, Point.some.injEq] at hP
      have hy : y = 0 := by
        have := hP.1
        rw [div_eq_zero_iff] at this
        rcases this with h1 | h1
        · exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp h1
        · exact absurd (pow_eq_zero_iff (n := 2) (by norm_num) |>.mp h1) hx
      have he := iso_equation_iff.mp hxy.1
      rw [hy] at he
      refine ⟨x, hx, ?_⟩
      have : x * (x ^ 2 + α * x + β) = 0 := by linear_combination -he
      exact (mul_eq_zero.mp this).resolve_left hx

end Kernel

section Hat

variable {K : Type*} [Field K] [CharZero K] [DecidableEq K]

noncomputable def isoScale {K : Type*} [Field K] [CharZero K] : VariableChange K :=
  ⟨Units.mk0 (1 / 2 : K) (one_div_ne_zero two_ne_zero), 0, 0, 0⟩

theorem isoScale_smul (α β : K) :
    (isoScale : VariableChange K) • isoCurve α β = isoCurve' (-2 * α) (α ^ 2 - 4 * β) := by
  ext <;> simp [isoScale, isoCurve, isoCurve', variableChange_a₁, variableChange_a₂,
    variableChange_a₃, variableChange_a₄, variableChange_a₆] <;> ring

noncomputable def phiHat (α β : K) (h : β * (α ^ 2 - 4 * β) ≠ 0) :
    (isoCurve' α β).toAffine.Point →+ (isoCurve α β).toAffine.Point :=
  haveI := isoCurve_isElliptic h
  (Point.mapVariableChange (isoCurve α β) isoScale).comp
    ((Point.equivOfEq (isoScale_smul α β).symm).toAddMonoidHom.comp
      (phi (-2 * α) (α ^ 2 - 4 * β) (iso_disc' h)))

variable {α β : K} (h : β * (α ^ 2 - 4 * β) ≠ 0)

theorem phiHat_apply (Q : (isoCurve' α β).toAffine.Point) :
    haveI := isoCurve_isElliptic h
    phiHat α β h Q = Point.mapVariableChange (isoCurve α β) isoScale
      (Point.equivOfEq (isoScale_smul α β).symm (phi (-2 * α) (α ^ 2 - 4 * β) (iso_disc' h) Q)) :=
  rfl

theorem phiHat_some {X Y x' y' : K} (hQ : (isoCurve' α β).toAffine.Nonsingular X Y) (hX : X ≠ 0)
    (hns : (isoCurve α β).toAffine.Nonsingular x' y')
    (hx' : x' = Y ^ 2 / (4 * X ^ 2)) (hy' : y' = Y * (α ^ 2 - 4 * β - X ^ 2) / (8 * X ^ 2)) :
    phiHat α β h (.some X Y hQ) = .some x' y' hns := by
  haveI := isoCurve_isElliptic h
  haveI : (isoCurve (-2 * α) (α ^ 2 - 4 * β)).IsElliptic := isoCurve_isElliptic (iso_disc' h)
  show Point.mapVariableChangeFun (isoCurve α β) isoScale (Point.equivOfEq (isoScale_smul α β).symm
    (phiFun (-2 * α) (α ^ 2 - 4 * β) (iso_disc' h)
      (Point.some X Y hQ : (isoCurve (-2 * α) (α ^ 2 - 4 * β)).toAffine.Point))) = _
  rw [phiFun_some (iso_disc' h) hQ hX, Point.equivOfEq_some, Point.mapVariableChangeFun_some]
  refine Point.some_eq_some _ ?_ ?_
  · rw [hx']; simp only [isoScale, Units.val_mk0]; field_simp; ring
  · rw [hy']; simp only [isoScale, Units.val_mk0]; field_simp; ring

theorem phiHat_eq_zero_iff (Q : (isoCurve' α β).toAffine.Point) :
    haveI : (isoCurve (-2 * α) (α ^ 2 - 4 * β)).IsElliptic := isoCurve_isElliptic (iso_disc' h)
    phiHat α β h Q = 0 ↔ Q = 0 ∨ Q = isoT (-2 * α) (α ^ 2 - 4 * β) := by
  haveI := isoCurve_isElliptic h
  haveI : (isoCurve (-2 * α) (α ^ 2 - 4 * β)).IsElliptic := isoCurve_isElliptic (iso_disc' h)
  refine Iff.trans ?_ (phi_eq_zero_iff (α := -2 * α) (β := α ^ 2 - 4 * β) (iso_disc' h) Q)
  rw [phiHat_apply]
  constructor
  · intro h0
    have h1 := Point.mapVariableChangeFun_injective (isoCurve α β) isoScale
      (h0.trans (Point.mapVariableChangeFun_zero (isoCurve α β) isoScale).symm)
    exact (Point.equivOfEq (isoScale_smul α β).symm).injective (h1.trans (map_zero _).symm)
  · intro h0
    rw [h0, map_zero, map_zero]

theorem phiHat_comp_phi : (phiHat α β h).comp (phi α β h) = 2 • AddMonoidHom.id _ := by
  haveI := isoCurve_isElliptic h
  haveI : (isoCurve (-2 * α) (α ^ 2 - 4 * β)).IsElliptic := isoCurve_isElliptic (iso_disc' h)
  have hB : β ≠ 0 := left_ne_zero_of_mul h
  refine AddMonoidHom.ext fun P => ?_
  show phiHat α β h (phi α β h P) = 2 • P
  rcases P with _ | ⟨x, y, hxy⟩
  · change phiHat α β h (phi α β h 0) = 2 • (0 : (isoCurve α β).toAffine.Point)
    simp
  by_cases hx : x = 0
  · subst hx
    rw [phi_apply, phiFun_some_zero, map_zero, some_eq_isoT hxy, two_nsmul, isoT_add_isoT]
  by_cases hy : y = 0
  · subst hy
    rw [phi_apply, phiFun_some h _ hx]
    have h0 : phiHat α β h (Point.some (0 ^ 2 / x ^ 2) (0 * (β - x ^ 2) / x ^ 2)
        (phi_nonsingular h hxy.1 hx)) = 0 := by
      rw [phiHat_eq_zero_iff]
      right
      unfold isoT
      exact Point.some_eq_some _ (by simp) (by simp)
    rw [h0, two_nsmul]
    exact (Point.add_of_Y_eq rfl (by rw [iso_negY, neg_zero])).symm

  have he := iso_equation_iff.mp hxy.1
  have hX : y ^ 2 / x ^ 2 ≠ 0 := div_ne_zero (pow_ne_zero 2 hy) (pow_ne_zero 2 hx)
  have hne : y ≠ (isoCurve α β).toAffine.negY x y := by
    rw [iso_negY]; intro h'; apply hy; linear_combination h' / 2
  rw [phi_apply, phiFun_some h _ hx, two_nsmul, Point.add_some (fun h' => hne h'.2)]
  refine phiHat_some h _ hX _ ?_ ?_
  · rw [slope_of_Y_ne rfl hne]
    obtain ⟨v, rfl⟩ : ∃ v, y = v * x := ⟨y / x, by field_simp⟩
    have hv : v ≠ 0 := by rintro rfl; exact hy (zero_mul x)
    have hβ : β = v ^ 2 * x - x ^ 2 - α * x :=
      mul_left_cancel₀ hx (by linear_combination -he)
    subst hβ
    simp only [iso_negY]
    simp only [addX, isoCurve]
    field_simp
    ring
  · rw [slope_of_Y_ne rfl hne]
    obtain ⟨v, rfl⟩ : ∃ v, y = v * x := ⟨y / x, by field_simp⟩
    have hv : v ≠ 0 := by rintro rfl; exact hy (zero_mul x)
    have hβ : β = v ^ 2 * x - x ^ 2 - α * x :=
      mul_left_cancel₀ hx (by linear_combination -he)
    subst hβ
    simp only [addY, iso_negY]
    simp only [addX, negAddY, isoCurve]
    field_simp
    ring

end Hat

section Kummer

variable {K : Type*} [Field K] [DecidableEq K] {A B : K} [(isoCurve A B).IsElliptic]

noncomputable def evalZero (A B : K) : (isoCurve A B).toAffine.A →+* K :=
  AdjoinRoot.lift (RingHom.id K) 0 (by simp [f, isoCurve])

theorem evalZero_mk (A B : K) (p : K[X]) :
    evalZero A B (AdjoinRoot.mk (isoCurve A B).toAffine.f p) = p.eval 0 := by
  rw [evalZero, AdjoinRoot.lift_mk]; rfl

noncomputable def kummer (A B : K) [(isoCurve A B).IsElliptic] :
    (isoCurve A B).toAffine.Point →+ Additive (Kˣ ⧸ (powMonoidHom 2 : Kˣ →* Kˣ).range) where
  toFun P := Additive.ofMul
    (Units.modPow.map (evalZero A B).toMonoidHom 2 (μ (W := (isoCurve A B).toAffine) (.ofAdd P)))
  map_zero' := by simp
  map_add' P Q := by simp [ofAdd_add, ofMul_mul]

theorem kummer_some {x y : K} (hxy : (isoCurve A B).toAffine.Nonsingular x y) (hx : x ≠ 0) :
    kummer A B (.some x y hxy) = Additive.ofMul (QuotientGroup.mk (Units.mk0 x hx)) := by
  simp only [kummer, AddMonoidHom.coe_mk, ZeroHom.coe_mk, μ_apply, μ₀_some]
  congr 1
  by_cases hf : (isoCurve A B).toAffine.f.eval x = 0
  · rw [μX_of_eval_f_eq_zero hf, Units.modPow.map_unit]
    congr 1
    ext
    simp only [IsUnit.unit_spec, Units.val_mk0, RingHom.toMonoidHom_eq_coe, MonoidHom.coe_coe]
    rw [evalZero_mk]
    rw [eval_f] at hf
    simp only [isoCurve] at hf
    have hq : x ^ 2 + A * x + B = 0 := by
      have : x * (x ^ 2 + A * x + B) = 0 := by linear_combination hf
      exact (mul_eq_zero.mp this).resolve_left hx
    simp [fCofactor, isoCurve]
    linear_combination hq
  · rw [μX_of_eval_f_ne_zero hf, Units.modPow.map_unit]
    congr 1
    ext
    simp only [IsUnit.unit_spec, Units.val_mk0, RingHom.toMonoidHom_eq_coe, MonoidHom.coe_coe]
    rw [evalZero_mk]
    simp

theorem kummer_some_zero {y : K} (hxy : (isoCurve A B).toAffine.Nonsingular 0 y) (hB : B ≠ 0) :
    kummer A B (.some 0 y hxy) = Additive.ofMul (QuotientGroup.mk (Units.mk0 B hB)) := by
  simp only [kummer, AddMonoidHom.coe_mk, ZeroHom.coe_mk, μ_apply, μ₀_some]
  congr 1
  have hf : (isoCurve A B).toAffine.f.eval 0 = 0 := by simp [f, isoCurve]
  rw [μX_of_eval_f_eq_zero hf, Units.modPow.map_unit]
  congr 1
  ext
  simp only [IsUnit.unit_spec, Units.val_mk0, RingHom.toMonoidHom_eq_coe, MonoidHom.coe_coe]
  rw [evalZero_mk]
  simp [fCofactor, isoCurve]

theorem ofMul_mk_eq_zero_iff {u : Kˣ} :
    (Additive.ofMul (QuotientGroup.mk u : Kˣ ⧸ (powMonoidHom 2 : Kˣ →* Kˣ).range) = 0) ↔
      IsSquare (u : K) := by
  rw [← ofMul_one, EmbeddingLike.apply_eq_iff_eq]
  exact Units.modPow.mk_eq_one_iff_isSquare

end Kummer

section Descent

variable {K : Type*} [Field K] [CharZero K] [DecidableEq K] {α β : K}

noncomputable def isoKummer (α β : K) (h : β * (α ^ 2 - 4 * β) ≠ 0) :
    (isoCurve' α β).toAffine.Point →+ Additive (Kˣ ⧸ (powMonoidHom 2 : Kˣ →* Kˣ).range) :=
  haveI := isoCurve_isElliptic (iso_disc' h)
  kummer (-2 * α) (α ^ 2 - 4 * β)

variable (h : β * (α ^ 2 - 4 * β) ≠ 0)

theorem ker_isoKummer : (isoKummer α β h).ker = (phi α β h).range := by
  haveI := isoCurve_isElliptic h
  haveI : (isoCurve (-2 * α) (α ^ 2 - 4 * β)).IsElliptic := isoCurve_isElliptic (iso_disc' h)
  have hB : β ≠ 0 := left_ne_zero_of_mul h
  have hB' : α ^ 2 - 4 * β ≠ 0 := right_ne_zero_of_mul h
  ext Q
  rw [AddMonoidHom.mem_ker, AddMonoidHom.mem_range]
  rcases Q with _ | ⟨X, Y, hQ⟩
  · exact ⟨fun _ => ⟨0, map_zero _⟩, fun _ => map_zero _⟩
  have he' := iso_equation_iff.mp
    (hQ.1 : (isoCurve (-2 * α) (α ^ 2 - 4 * β)).toAffine.Equation X Y)
  by_cases hX : X = 0
  · subst hX
    have hY : Y = 0 := by
      have : Y ^ 2 = 0 := by rw [he']; ring
      exact (pow_eq_zero_iff (n := 2) (by norm_num)).mp this
    show kummer (-2 * α) (α ^ 2 - 4 * β) (Point.some 0 Y hQ) = 0 ↔ _
    erw [kummer_some_zero (A := -2 * α) (B := α ^ 2 - 4 * β) (y := Y) hQ hB']
    rw [ofMul_mk_eq_zero_iff, Units.val_mk0]
    constructor
    · rintro ⟨s, hs⟩
      have hq : ((s - α) / 2) ^ 2 + α * ((s - α) / 2) + β = 0 := by
        have e : ((s - α) / 2) ^ 2 + α * ((s - α) / 2) + β = (s * s - (α ^ 2 - 4 * β)) / 4 := by
          ring
        rw [e, ← hs, sub_self, zero_div]
      have hx0 : (s - α) / 2 ≠ 0 := by
        intro h0
        rw [h0] at hq
        apply hB
        linear_combination hq
      have hns : (isoCurve α β).toAffine.Nonsingular ((s - α) / 2) 0 :=
        equation_iff_nonsingular.mp
          (iso_equation_iff.mpr (by linear_combination (-((s - α) / 2)) * hq))
      refine ⟨Point.some _ _ hns, ?_⟩
      rw [phi_apply, phiFun_some h _ hx0]
      exact Point.some_eq_some _ (by simp) (by simp [hY])
    · rintro ⟨P, hP⟩
      obtain ⟨x, -, hq⟩ := exists_root_of_phi_eq h hQ hP
      exact ⟨2 * x + α, by linear_combination (-4) * hq⟩
  · show kummer (-2 * α) (α ^ 2 - 4 * β) (Point.some X Y hQ) = 0 ↔ _
    erw [kummer_some (A := -2 * α) (B := α ^ 2 - 4 * β) hQ hX]
    rw [ofMul_mk_eq_zero_iff, Units.val_mk0]
    constructor
    · rintro ⟨u, rfl⟩
      have hu : u ≠ 0 := by rintro rfl; exact hX (mul_zero 0)
      obtain ⟨x, rfl⟩ : ∃ x, Y = u * (u ^ 2 - α - 2 * x) :=
        ⟨(u ^ 2 - α - Y / u) / 2, by field_simp; ring⟩
      have hβ : β = x * (u ^ 2 - α - x) :=
        mul_left_cancel₀ (mul_ne_zero (by norm_num : (4 : K) ≠ 0) (pow_ne_zero 2 hu))
          (by linear_combination he')
      subst hβ
      have hx : x ≠ 0 := left_ne_zero_of_mul hB
      have hns : (isoCurve α (x * (u ^ 2 - α - x))).toAffine.Nonsingular x (u * x) :=
        equation_iff_nonsingular.mp (iso_equation_iff.mpr (by ring))
      refine ⟨Point.some _ _ hns, ?_⟩
      rw [phi_apply, phiFun_some h _ hx]
      exact Point.some_eq_some _ (by field_simp) (by field_simp; ring)
    · rintro ⟨P, hP⟩
      rcases P with _ | ⟨x, y, hxy⟩
      · exact absurd (hP.symm.trans (map_zero _)) (Point.some_ne_zero _)
      by_cases hx : x = 0
      · rw [phi_apply, phiFun_eq_zero_of_x h hxy hx] at hP
        exact absurd hP.symm (Point.some_ne_zero _)
      rw [phi_apply, phiFun_some h _ hx, Point.some.injEq] at hP
      exact ⟨y / x, by rw [← hP.1]; ring⟩

theorem card_ker_two_of_noRoot [(isoCurve α β).IsElliptic]
    (hroot : ∀ x : K, x ^ 2 + α * x + β ≠ 0) :
    Nat.card (nsmulAddMonoidHom (α := (isoCurve α β).toAffine.Point) 2).ker = 2 := by
  rw [card_ker_nsmul_two (W := (isoCurve α β).toAffine)]
  have : Nat.card {x : K // (isoCurve α β).toAffine.f.eval x = 0} = 1 := by
    rw [Nat.card_eq_one_iff_exists]
    refine ⟨⟨0, by simp [f, isoCurve]⟩, fun ⟨x, hx⟩ => Subtype.ext ?_⟩
    rw [eval_f] at hx
    simp only [isoCurve] at hx
    by_contra hx0
    exact hroot x ((mul_eq_zero.mp
      (show x * (x ^ 2 + α * x + β) = 0 by linear_combination hx)).resolve_left hx0)
  rw [this]

theorem card_ker_phiHat :
    Nat.card (phiHat α β h).ker = 2 := by
  haveI := isoCurve_isElliptic h
  haveI : (isoCurve (-2 * α) (α ^ 2 - 4 * β)).IsElliptic := isoCurve_isElliptic (iso_disc' h)
  have hT : (isoT (-2 * α) (α ^ 2 - 4 * β) : (isoCurve' α β).toAffine.Point) ∈ (phiHat α β h).ker :=
    (phiHat_eq_zero_iff h _).mpr (Or.inr rfl)
  rw [Nat.card_eq_two_iff]
  refine ⟨⟨0, zero_mem _⟩, ⟨_, hT⟩, ?_, ?_⟩
  · intro h0
    have := congrArg Subtype.val h0
    unfold isoT at this
    exact Point.some_ne_zero _ this.symm
  · ext ⟨q, hq⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_univ, iff_true, Subtype.ext_iff]
    exact (phiHat_eq_zero_iff h q).mp hq

theorem isoT'_not_mem_range (hroot : ∀ x : K, x ^ 2 + α * x + β ≠ 0) :
    haveI : (isoCurve (-2 * α) (α ^ 2 - 4 * β)).IsElliptic := isoCurve_isElliptic (iso_disc' h)
    (isoT (-2 * α) (α ^ 2 - 4 * β) : (isoCurve' α β).toAffine.Point) ∉ (phi α β h).range := by
  haveI : (isoCurve (-2 * α) (α ^ 2 - 4 * β)).IsElliptic := isoCurve_isElliptic (iso_disc' h)
  rintro ⟨P, hP⟩
  unfold isoT at hP
  obtain ⟨x, -, hq⟩ := exists_root_of_phi_eq h _ hP
  exact hroot x hq

end Descent

theorem rank_add_two_eq {K : Type*} [Field K] [NumberField K] [DecidableEq K] {α β : K}
    (h : β * (α ^ 2 - 4 * β) ≠ 0) (hroot : ∀ x : K, x ^ 2 + α * x + β ≠ 0) :
    Module.finrank ℤ (isoCurve α β).toAffine.Point + 2 =
      Nat.log 2 (Nat.card ((isoCurve' α β).toAffine.Point ⧸ (phi α β h).range)) +
      Nat.log 2 (Nat.card ((isoCurve α β).toAffine.Point ⧸ (phiHat α β h).range)) := by
  haveI := isoCurve_isElliptic h
  haveI : (isoCurve (-2 * α) (α ^ 2 - 4 * β)).IsElliptic := isoCurve_isElliptic (iso_disc' h)
  haveI : AddGroup.FG (isoCurve α β).toAffine.Point :=
    fg_point_of_numberField (W := (isoCurve α β).toAffine)
  set r := Module.finrank ℤ (isoCurve α β).toAffine.Point
  set H := (phi α β h).range
  set Kψ := (phiHat α β h).ker
  have h2 : (nsmulAddMonoidHom (α := (isoCurve α β).toAffine.Point) 2).range.index = 2 ^ (r + 1) := by
    rw [AddSubgroup.index_range_nsmul_of_fg _ two_ne_zero, card_ker_two_of_noRoot hroot, pow_succ]
  have hmap : (nsmulAddMonoidHom (α := (isoCurve α β).toAffine.Point) 2).range =
      H.map (phiHat α β h) := by
    rw [AddMonoidHom.map_range, phiHat_comp_phi]
    congr 1
  have hidx : (H.map (phiHat α β h)).index = (H ⊔ Kψ).index * (phiHat α β h).range.index :=
    AddSubgroup.index_map _ _
  have hinf : H.addSubgroupOf Kψ = ⊥ := by
    rw [eq_bot_iff]
    rintro ⟨q, hq⟩ hqH
    rw [AddSubgroup.mem_addSubgroupOf] at hqH
    rw [AddSubgroup.mem_bot]
    rcases (phiHat_eq_zero_iff h q).mp hq with h0 | h0
    · exact Subtype.ext h0
    · exact absurd (h0 ▸ hqH) (isoT'_not_mem_range h hroot)
  have hrel : H.relIndex (Kψ ⊔ H) = 2 := by
    have e1 : Nat.card (Kψ ⧸ H.addSubgroupOf Kψ) = H.relIndex (Kψ ⊔ H) :=
      Nat.card_congr (QuotientAddGroup.quotientInfEquivSumNormalQuotient Kψ H).toEquiv
    rw [← e1, hinf, Nat.card_congr (QuotientAddGroup.quotientBot).toEquiv]
    exact card_ker_phiHat h
  have hH : H.index = 2 * (H ⊔ Kψ).index := by
    rw [← AddSubgroup.relIndex_mul_index (le_sup_right : H ≤ Kψ ⊔ H), hrel, sup_comm]
  have hprod : H.index * (phiHat α β h).range.index = 2 ^ (r + 2) := by
    rw [hH, mul_assoc, ← hidx, ← hmap, h2]
    ring
  change r + 2 = Nat.log 2 H.index + Nat.log 2 (phiHat α β h).range.index
  obtain ⟨i, -, hi⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 (Dvd.intro _ hprod)
  obtain ⟨j, -, hj⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 (Dvd.intro_left _ hprod)
  have hij : i + j = r + 2 :=
    Nat.pow_right_injective le_rfl (show 2 ^ (i + j) = 2 ^ (r + 2) by rw [pow_add, ← hi, ← hj, hprod])
  rw [hi, hj, Nat.log_pow one_lt_two, Nat.log_pow one_lt_two]
  omega

end ManinKP

end

-- DischargeCasselsSizeTau
section
section

namespace ManinKP.DischargeCassels

open IsDedekindDomain NumberField ManinKP.ZywinaPhiHat ManinKP.ZywinaSelmer
open ManinKP.ZywinaRegions ManinKP.ZywinaKill

section Abstract

variable {G : Type*} [CommGroup G] [Finite G]

theorem card_perp_mul_card (hG : ∀ g : G, g * g = 1)
    (P : G → G → ZMod 2) (hmul : ∀ a b c, P a (b * c) = P a b + P a c)
    (hsymm : ∀ a b, P a b = P b a) (hnd : ∀ a, (∀ b, P a b = 0) → a = 1)
    (L Lh : Subgroup G) (hLh : ∀ a, a ∈ Lh ↔ ∀ b ∈ L, P a b = 0) :
    Nat.card Lh * Nat.card L = Nat.card G := by
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  letI : Module (ZMod 2) (Additive G) := AddCommGroup.zmodModule (two_nsmul_additive hG)
  have hP1 : ∀ a, P a 1 = 0 := fun a => by
    have h := hmul a 1 1
    rw [mul_one] at h
    have : P a 1 + P a 1 = 0 := zmod2_add_self _
    rw [← h] at this
    exact this
  let inner : Additive G → (Additive G →ₗ[ZMod 2] ZMod 2) := fun a =>
    AddMonoidHom.toZModLinearMap 2
      { toFun := fun b => P (Additive.toMul a) (Additive.toMul b)
        map_zero' := hP1 _
        map_add' := fun b c => hmul _ _ _ }
  let B : LinearMap.BilinForm (ZMod 2) (Additive G) :=
    AddMonoidHom.toZModLinearMap 2
      { toFun := inner
        map_zero' := by
          ext b
          show P 1 _ = 0
          rw [hsymm]; exact hP1 _
        map_add' := fun a a' => by
          ext b
          show P (Additive.toMul a * Additive.toMul a') (Additive.toMul b) =
            P (Additive.toMul a) (Additive.toMul b) + P (Additive.toMul a') (Additive.toMul b)
          rw [hsymm, hmul, hsymm (Additive.toMul b), hsymm (Additive.toMul b)] }
  have hB : ∀ a b, B a b = P (Additive.toMul a) (Additive.toMul b) := fun _ _ => rfl
  have hBnd : B.Nondegenerate := by
    refine ⟨fun m hm => hnd (Additive.toMul m) fun b => hm (Additive.ofMul b),
      fun m hm => hnd (Additive.toMul m) fun b => by rw [hsymm]; exact hm (Additive.ofMul b)⟩
  let sub : Subgroup G → Submodule (ZMod 2) (Additive G) := fun H =>
    AddSubgroup.toZModSubmodule 2 (Subgroup.toAddSubgroup H)
  have hmem : ∀ (H : Subgroup G) (x : Additive G), x ∈ sub H ↔ Additive.toMul x ∈ H :=
    fun _ _ => Iff.rfl
  have hcard : ∀ H : Subgroup G, Nat.card H = Nat.card (sub H) := fun H =>
    Nat.card_congr (Equiv.subtypeEquiv Additive.ofMul fun _ => Iff.rfl)
  have : Finite (Additive G) := inferInstanceAs (Finite G)
  have : Module.Finite (ZMod 2) (Additive G) := Module.Finite.of_finite
  have hpow : ∀ N : Submodule (ZMod 2) (Additive G),
      Nat.card N = 2 ^ Module.finrank (ZMod 2) N := by
    intro N
    rw [Module.natCard_eq_pow_finrank (K := ZMod 2), Nat.card_zmod]
  have hpowV : Nat.card G = 2 ^ Module.finrank (ZMod 2) (Additive G) := by
    rw [show Nat.card G = Nat.card (Additive G) from rfl,
      Module.natCard_eq_pow_finrank (K := ZMod 2), Nat.card_zmod]
  have hLh' : sub Lh = B.orthogonal (sub L) := by
    ext x
    rw [hmem, hLh, LinearMap.BilinForm.mem_orthogonal_iff]
    constructor
    · intro h y hy; show B y x = 0; rw [hB, hsymm]; exact h _ hy
    · intro h b hb
      have := h (Additive.ofMul b) hb
      rw [hsymm]; exact this
  rw [hcard, hcard L, hLh', hpow, hpow, hpowV, ← pow_add,
    LinearMap.BilinForm.finrank_orthogonal hBnd]
  have := Submodule.finrank_le (R := ZMod 2) (sub L)
  congr 1
  omega

end Abstract

section Reduction

variable {F : Type*} [Field F]

def KummerPointOrthogonal (F : Type*) [Field F] : Prop :=
  ∀ α β : F, β * (α ^ 2 - 4 * β) ≠ 0 → ∀ x y X Y : F, x ≠ 0 → X ≠ 0 →
    y ^ 2 = x ^ 3 + α * x ^ 2 + β * x →
    Y ^ 2 = X ^ 3 + (-2 * α) * X ^ 2 + (α ^ 2 - 4 * β) * X → HilbertSolvable F x X

def KummerSizeLower (F : Type*) [Field F] : Prop :=
  ∀ α β : F, β * (α ^ 2 - 4 * β) ≠ 0 →
    Nat.card (SqCl F) ≤
      Nat.card (kummerImage α β) * Nat.card (kummerImage (-2 * α) (α ^ 2 - 4 * β))

theorem hs_beta_delta {α β : F} : HilbertSolvable F β (α ^ 2 - 4 * β) :=
  ⟨2, 1, α, Or.inr (Or.inl one_ne_zero), by ring⟩

theorem hs_beta_X (h2 : (2 : F) ≠ 0) {α β X Y : F} (hX : X ≠ 0)
    (hXY : Y ^ 2 = X ^ 3 + (-2 * α) * X ^ 2 + (α ^ 2 - 4 * β) * X) :
    HilbertSolvable F β X :=
  ⟨2 * X, Y, X * (X - α), Or.inl (mul_ne_zero h2 hX), by linear_combination X * hXY⟩

theorem hs_x_delta {α β x y : F} (hx : x ≠ 0) (hxy : y ^ 2 = x ^ 3 + α * x ^ 2 + β * x) :
    HilbertSolvable F x (α ^ 2 - 4 * β) :=
  ⟨2 * y, x, x * (2 * x + α), Or.inr (Or.inl hx), by linear_combination (4 * x) * hxy⟩

theorem hpair_kummerSet (h2 : (2 : F) ≠ 0) (hO : KummerPointOrthogonal F) {α β : F}
    (hne : β * (α ^ 2 - 4 * β) ≠ 0) :
    ∀ g ∈ kummerSet α β, ∀ g' ∈ kummerSet (-2 * α) (α ^ 2 - 4 * β), hpair g g' = 0 := by
  have hβ : β ≠ 0 := left_ne_zero_of_mul hne
  have hΔ : α ^ 2 - 4 * β ≠ 0 := right_ne_zero_of_mul hne
  rintro g (rfl | ⟨x, y, hx, hxy, rfl⟩) g' (rfl | ⟨X, Y, hX, hXY, rfl⟩)
  · exact (hpair_eq_zero_iff hβ hΔ).2 hs_beta_delta
  · exact (hpair_eq_zero_iff hβ hX).2 (hs_beta_X h2 hX hXY)
  · exact (hpair_eq_zero_iff hx hΔ).2 (hs_x_delta hx hxy)
  · exact (hpair_eq_zero_iff hx hX).2 (hO α β hne x y X Y hx hX hxy hXY)

noncomputable def perpSub (hF : HilbertPairingNondeg F) (B : Subgroup (SqCl F)) :
    Subgroup (SqCl F) where
  carrier := {x | ∀ y ∈ B, hpair x y = 0}
  one_mem' := fun y _ => by rw [hpair_symm, hpair_one]
  mul_mem' := fun {x z} hx hz y hy => by
    rw [hpair_symm, hpair_mul hF, hpair_symm, hpair_symm y, hx y hy, hz y hy, add_zero]
  inv_mem' := fun {x} hx => by
    rw [inv_eq_of_mul_eq_one_right (sqClass_mul_self x)]
    exact hx

set_option maxHeartbeats 1600000 in

theorem kummerDuality_of_orth_size (h2 : (2 : F) ≠ 0) (hF : HilbertPairingNondeg F)
    [Finite (SqCl F)] (hO : KummerPointOrthogonal F) (hS : KummerSizeLower F) :
    KummerDuality F := by
  intro α β hne a ha
  set A := kummerImage α β with hA_def
  set B := kummerImage (-2 * α) (α ^ 2 - 4 * β) with hB_def
  set Bp := perpSub hF B
  have hAB : A ≤ Bp := by
    rw [hA_def, kummerImage, Subgroup.closure_le]
    intro g hg y hy
    have hy' : y ∈ Subgroup.closure (kummerSet (-2 * α) (α ^ 2 - 4 * β)) := hy
    clear hy
    induction hy' using Subgroup.closure_induction with
    | mem y hy'' => exact hpair_kummerSet h2 hO hne g hg y hy''
    | one => exact hpair_one g
    | mul y z _ _ h1 h2 => rw [hpair_mul hF, h1, h2, add_zero]
    | inv y _ h => rw [inv_eq_of_mul_eq_one_right (sqClass_mul_self y)]; exact h
  have hcard : Nat.card Bp * Nat.card B = Nat.card (SqCl F) :=
    card_perp_mul_card sqClass_mul_self hpair (hpair_mul hF) hpair_symm (hpair_nondeg hF)
      B Bp (fun _ => Iff.rfl)
  have hBpos : 0 < Nat.card B := Nat.card_pos
  have hle : Nat.card Bp ≤ Nat.card A := by
    have := hS α β hne
    rw [← hcard] at this
    exact Nat.le_of_mul_le_mul_right this hBpos
  have hEq : A = Bp := Subgroup.eq_of_le_of_card_ge hAB hle
  rw [hEq]
  constructor
  · intro h b hb hbB
    exact (hpair_eq_zero_iff ha hb).1 (h _ hbB)
  · intro h y hy
    rw [← sqClass_hrep y] at hy ⊢
    exact (hpair_eq_zero_iff ha (hrep_ne y)).2 (h _ (hrep_ne y) hy)

end Reduction

section Real

theorem real_point_sign {α β x y X Y : ℝ} (hx : x < 0) (hX : X < 0)
    (hxy : y ^ 2 = x ^ 3 + α * x ^ 2 + β * x)
    (hXY : Y ^ 2 = X ^ 3 + (-2 * α) * X ^ 2 + (α ^ 2 - 4 * β) * X) : False := by
  have h1 : x ^ 2 + α * x + β ≤ 0 := by
    by_contra h
    push_neg at h
    have : x * (x ^ 2 + α * x + β) < 0 := mul_neg_of_neg_of_pos hx h
    nlinarith [sq_nonneg y]
  have h2 : X ^ 2 - 2 * α * X + (α ^ 2 - 4 * β) ≤ 0 := by
    by_contra h
    push_neg at h
    have : X * (X ^ 2 - 2 * α * X + (α ^ 2 - 4 * β)) < 0 := mul_neg_of_neg_of_pos hX h
    nlinarith [sq_nonneg Y]
  rcases le_or_gt 0 α with hα | hα
  ·
    have hd : 4 * β ≤ α ^ 2 := by nlinarith [sq_nonneg (2 * x + α)]
    nlinarith
  ·
    have hb : β < 0 := by nlinarith [mul_pos_of_neg_of_neg hx hα]
    nlinarith [sq_nonneg (X - α)]

theorem real_hs_of_pos {a : ℝ} (ha : 0 < a) (b : ℝ) : HilbertSolvable ℝ a b :=
  ⟨1, 0, Real.sqrt a, Or.inl one_ne_zero, by rw [Real.sq_sqrt ha.le]; ring⟩

variable {K : Type} [Field K] [NumberField K] (w : InfinitePlace K) (hw : w.IsReal)
include hw

theorem real_nonneg_of_isSquare {z : w.Completion} (h : IsSquare z) :
    0 ≤ InfinitePlace.Completion.ringEquivRealOfIsReal hw z := by
  obtain ⟨r, rfl⟩ := h
  rw [map_mul]
  exact mul_self_nonneg _

theorem kummerPointOrthogonal_real : KummerPointOrthogonal w.Completion := by
  intro α β _ x y X Y hx hX hxy hXY
  set e := InfinitePlace.Completion.ringEquivRealOfIsReal hw
  rw [DischargeReciprocity.hilbertSolvable_ringEquiv e]
  have hex : e x ≠ 0 := (map_ne_zero e).2 hx
  have heX : e X ≠ 0 := (map_ne_zero e).2 hX
  have h1 := congrArg e hxy
  have h2 := congrArg e hXY
  simp only [map_add, map_mul, map_pow, map_neg, map_sub, map_ofNat] at h1 h2
  rcases hex.lt_or_gt with hxn | hxp
  · rcases heX.lt_or_gt with hXn | hXp
    · exact (real_point_sign hxn hXn h1 h2).elim
    · exact hilbertSolvable_comm.1 (real_hs_of_pos hXp _)
  · exact real_hs_of_pos hxp _

theorem one_lt_card_of_neg {H : Subgroup (SqCl w.Completion)} [Finite (SqCl w.Completion)]
    {z : w.Completion} (hz : z ≠ 0)
    (hneg : InfinitePlace.Completion.ringEquivRealOfIsReal hw z < 0) (hmem : sqClass z ∈ H) :
    2 ≤ Nat.card H := by
  have hne : H ≠ ⊥ := by
    intro hb
    rw [hb, Subgroup.mem_bot, sqClass_eq_one_iff hz] at hmem
    exact absurd (real_nonneg_of_isSquare w hw hmem) (not_le.2 hneg)
  exact (Subgroup.one_lt_card_iff_ne_bot H).2 hne

theorem kummerSizeLower_real : KummerSizeLower w.Completion := by
  intro α β hne
  set e := InfinitePlace.Completion.ringEquivRealOfIsReal hw
  have hc := ZywinaCount.card_sqCl_infinitePlace w
  rw [if_pos hw] at hc
  have : Finite (SqCl w.Completion) := Nat.finite_of_card_ne_zero (by rw [hc]; norm_num)
  have h2 := DischargeReciprocity.two_ne_zero_of_algebra (K := K) (L := w.Completion)
  have hβ : β ≠ 0 := left_ne_zero_of_mul hne
  have hΔ : α ^ 2 - 4 * β ≠ 0 := right_ne_zero_of_mul hne
  have hA1 : 1 ≤ Nat.card (kummerImage α β) := Nat.card_pos
  have hB1 : 1 ≤ Nat.card (kummerImage (-2 * α) (α ^ 2 - 4 * β)) := Nat.card_pos
  rw [hc]

  suffices h : 2 ≤ Nat.card (kummerImage α β) ∨
      2 ≤ Nat.card (kummerImage (-2 * α) (α ^ 2 - 4 * β)) by
    rcases h with h | h <;> nlinarith
  have heβ : e β ≠ 0 := (map_ne_zero e).2 hβ
  have heΔ : e (α ^ 2 - 4 * β) = e α ^ 2 - 4 * e β := by
    simp only [map_sub, map_mul, map_pow, map_ofNat]
  rcases heβ.lt_or_gt with hbn | hbp
  · exact Or.inl (one_lt_card_of_neg w hw hβ hbn (Subgroup.subset_closure (Or.inl rfl)))
  have heΔ0 : e (α ^ 2 - 4 * β) ≠ 0 := (map_ne_zero e).2 hΔ
  rcases heΔ0.lt_or_gt with hdn | hdp
  · exact Or.inr (one_lt_card_of_neg w hw hΔ hdn (Subgroup.subset_closure (Or.inl rfl)))
  rw [heΔ] at hdp
  have hα0 : e α ≠ 0 := by
    intro h0
    rw [h0] at hdp
    nlinarith
  rcases hα0.lt_or_gt with han | hap
  ·
    have hval : 0 ≤ e (α ^ 3 + (-2 * α) * α ^ 2 + (α ^ 2 - 4 * β) * α) := by
      simp only [map_add, map_mul, map_pow, map_neg, map_sub, map_ofNat]
      nlinarith
    have hα : α ≠ 0 := fun h => hα0 (by rw [h, map_zero])
    refine Or.inr (one_lt_card_of_neg w hw hα han (Subgroup.subset_closure (Or.inr
      ⟨α, e.symm (Real.sqrt (e (α ^ 3 + (-2 * α) * α ^ 2 + (α ^ 2 - 4 * β) * α))), hα, ?_, rfl⟩)))
    apply e.injective
    rw [map_pow, e.apply_symm_apply, Real.sq_sqrt hval]
  ·
    set x : w.Completion := -α / 2 with hx_def
    have hex : e x = -(e α) / 2 := by
      rw [hx_def, map_div₀, map_neg, map_ofNat]
    have hx : x ≠ 0 := fun h => by
      have := hex; rw [h, map_zero] at this; linarith
    have hxn : e x < 0 := by rw [hex]; linarith
    have hval : 0 ≤ e (x ^ 3 + α * x ^ 2 + β * x) := by
      simp only [map_add, map_mul, map_pow]
      rw [hex]
      nlinarith [mul_pos hap hdp]
    refine Or.inl (one_lt_card_of_neg w hw hx hxn (Subgroup.subset_closure (Or.inr
      ⟨x, e.symm (Real.sqrt (e (x ^ 3 + α * x ^ 2 + β * x))), hx, ?_, rfl⟩)))
    apply e.injective
    rw [map_pow, e.apply_symm_apply, Real.sq_sqrt hval]

theorem kummerDuality_real : KummerDuality w.Completion := by
  have hc := ZywinaCount.card_sqCl_infinitePlace w
  rw [if_pos hw] at hc
  have : Finite (SqCl w.Completion) := Nat.finite_of_card_ne_zero (by rw [hc]; norm_num)
  exact kummerDuality_of_orth_size (DischargeReciprocity.two_ne_zero_of_algebra (K := K))
    (hilbertPairingNondeg_of_normIndex (quadraticNormIndex_real w hw))
    (kummerPointOrthogonal_real w hw) (kummerSizeLower_real w hw)

end Real

section Finite

def KummerOrthogonalFinite : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (v : HeightOneSpectrum (𝓞 K)),
    KummerPointOrthogonal (v.adicCompletion K)

def KummerSizeFinite : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (v : HeightOneSpectrum (𝓞 K)),
    KummerSizeLower (v.adicCompletion K)

theorem finite_sqCl_adic {K : Type} [Field K] [NumberField K] (v : HeightOneSpectrum (𝓞 K)) :
    Finite (SqCl (v.adicCompletion K)) := by
  apply Nat.finite_of_card_ne_zero
  rw [DischargeDyadic.card_sqCl_local]
  refine mul_ne_zero (by norm_num) ?_
  rw [Ne, Ideal.absNorm_eq_zero_iff]
  rw [HeightOneSpectrum.maxPowDividing]
  exact pow_ne_zero _ v.ne_bot

theorem kummerDualityFiniteReal_of (hDy : DyadicQuadraticNormIndex) (hO : KummerOrthogonalFinite)
    (hS : KummerSizeFinite) : KummerDualityFiniteReal := by
  intro K _ _
  refine ⟨fun v => ?_, fun w hw => kummerDuality_real w hw⟩
  have := finite_sqCl_adic v
  have hN : QuadraticNormIndex (v.adicCompletion K) := by
    by_cases h2 : (2 : 𝓞 K) ∈ v.asIdeal
    · exact hDy K v h2
    · exact quadraticNormIndex_odd v h2
  exact kummerDuality_of_orth_size (DischargeReciprocity.two_ne_zero_of_algebra (K := K))
    (hilbertPairingNondeg_of_normIndex hN) (hO K v) (hS K v)

theorem casselsSelmerRatio_of_local (hQR : QuadraticReciprocityK)
    (hMF : MultiquadraticFrobenius) (hDy : DyadicQuadraticNormIndex)
    (hO : KummerOrthogonalFinite) (hS : KummerSizeFinite) : CasselsSelmerRatio :=
  casselsSelmerRatio_of_reduced hQR hMF hDy (kummerDualityFiniteReal_of hDy hO hS)

end Finite

end ManinKP.DischargeCassels

end

section

namespace ManinKP.DischargeCassels

open IsDedekindDomain NumberField ManinKP.ZywinaPhiHat ManinKP.ZywinaSelmer

section Orth

variable {F : Type*} [Field F]

theorem key_identity {α β x y X Y : F} (hxy : y ^ 2 = x ^ 3 + α * x ^ 2 + β * x)
    (hXY : Y ^ 2 = X ^ 3 + (-2 * α) * X ^ 2 + (α ^ 2 - 4 * β) * X) :
    x * (Y ^ 2 - 4 * x * X ^ 2) = X * (x * (X - α - 2 * x) ^ 2 - 4 * y ^ 2) := by
  linear_combination x * hXY + 4 * X * hxy

theorem norm_witness {x X D U W : F} (hD : D ≠ 0) (h : U ^ 2 - x * W ^ 2 = X * D ^ 2) :
    HilbertSolvable F x X := by
  refine ⟨W / D, 1, U / D, Or.inr (Or.inl one_ne_zero), ?_⟩
  have hD2 : D ^ 2 ≠ 0 := pow_ne_zero 2 hD
  have : (U / D) ^ 2 - x * (W / D) ^ 2 = X := by
    rw [div_pow, div_pow, ← mul_div_assoc, div_sub_div_same, div_eq_iff hD2]
    exact h
  linear_combination (-1 : F) * this

theorem kummerPointOrthogonal_of_two_ne_zero (h2 : (2 : F) ≠ 0) : KummerPointOrthogonal F := by
  intro α β _ x y X Y hx hX hxy hXY
  have key := key_identity hxy hXY
  by_cases hD : x * (X - α - 2 * x) ^ 2 - 4 * y ^ 2 = 0
  ·
    have hY : Y ^ 2 = 4 * x * X ^ 2 := by
      rw [hD, mul_zero] at key
      have := (mul_eq_zero.1 key).resolve_left hx
      linear_combination this
    have h2X : 2 * X ≠ 0 := mul_ne_zero h2 hX
    refine ⟨1, 0, Y / (2 * X), Or.inl one_ne_zero, ?_⟩
    rw [div_pow, eq_div_iff (pow_ne_zero 2 h2X), hY]
    ring
  · exact norm_witness (U := x * (X - α - 2 * x) * Y + 4 * x * X * y)
      (W := 2 * y * Y + 2 * x * X * (X - α - 2 * x)) hD
      (by linear_combination (x * (X - α - 2 * x) ^ 2 - 4 * y ^ 2) * key)

theorem kummerOrthogonalFinite_proved : KummerOrthogonalFinite := fun K _ _ v =>
  kummerPointOrthogonal_of_two_ne_zero (DischargeReciprocity.two_ne_zero_of_algebra (K := K))

theorem casselsSelmerRatio_of_size (hQR : QuadraticReciprocityK)
    (hMF : MultiquadraticFrobenius) (hDy : DyadicQuadraticNormIndex)
    (hS : KummerSizeFinite) : CasselsSelmerRatio :=
  casselsSelmerRatio_of_local hQR hMF hDy kummerOrthogonalFinite_proved hS

end Orth

end ManinKP.DischargeCassels

end

section

namespace ManinKP.DischargeCassels

open IsDedekindDomain NumberField ManinKP.ZywinaPhiHat ManinKP.ZywinaSelmer
open ManinKP.ZywinaRegions ManinKP.ZywinaKill
open WeierstrassCurve WeierstrassCurve.Affine

section KummerRange

variable {F : Type*} [Field F] [CharZero F] [DecidableEq F] {A B : F} [(isoCurve A B).IsElliptic]

theorem mem_range_kummer_iff (hB : B ≠ 0) (z : Additive (SqCl F)) :
    z ∈ Set.range (kummer A B) ↔ Additive.toMul z ∈ kummerImage A B := by
  constructor
  · rintro ⟨P, rfl⟩
    show Additive.toMul (kummer A B P) ∈ Subgroup.closure (kummerSet A B)
    rcases P with _ | ⟨x, y, hxy⟩
    · have h0 : kummer A B Point.zero = 0 := map_zero (kummer A B)
      rw [h0]
      exact Subgroup.one_mem _
    · by_cases hx : x = 0
      · subst hx
        rw [kummer_some_zero hxy hB]
        exact Subgroup.subset_closure (Or.inl (sqClass_of_ne hB).symm)
      · rw [kummer_some hxy hx]
        exact Subgroup.subset_closure
          (Or.inr ⟨x, y, hx, iso_equation_iff.mp hxy.1, (sqClass_of_ne hx).symm⟩)
  · intro hz
    suffices H : ∀ c ∈ Subgroup.closure (kummerSet A B),
        Additive.ofMul c ∈ Set.range (kummer A B) from H (Additive.toMul z) hz
    intro c hc
    induction hc using Subgroup.closure_induction with
    | mem c hc =>
      rcases hc with rfl | ⟨x, y, hx, hxy, rfl⟩
      · refine ⟨isoT A B, ?_⟩
        rw [isoT, kummer_some_zero _ hB, sqClass_of_ne hB]
      · refine ⟨.some x y (equation_iff_nonsingular.mp (iso_equation_iff.mpr hxy)), ?_⟩
        rw [kummer_some _ hx, sqClass_of_ne hx]
    | one => exact ⟨0, by rw [map_zero]; rfl⟩
    | mul a b _ _ ha hb =>
      obtain ⟨P, hP⟩ := ha
      obtain ⟨Q, hQ⟩ := hb
      exact ⟨P + Q, by rw [map_add, hP, hQ]; rfl⟩
    | inv a _ ha =>
      obtain ⟨P, hP⟩ := ha
      exact ⟨-P, by rw [map_neg, hP]; rfl⟩

theorem card_range_kummer (hB : B ≠ 0) :
    Nat.card (Set.range (kummer A B)) = Nat.card (kummerImage A B) :=
  Nat.card_congr (Equiv.subtypeEquiv Additive.toMul (fun z => mem_range_kummer_iff hB z))

set_option maxHeartbeats 4000000 in
theorem index_ker_kummer (hB : B ≠ 0) :
    (kummer A B).ker.index = Nat.card (kummerImage A B) := by

  let f := AddMonoidHom.mk' (fun P : (isoCurve A B).toAffine.Point =>
    (kummer A B P : Additive (SqCl F))) (fun P Q => map_add (kummer A B) P Q)
  have hker : (kummer A B).ker = f.ker := by
    ext P
    exact Iff.rfl
  have hrange : (f.range : Set (Additive (SqCl F))) = Set.range (kummer A B) := by
    rw [AddMonoidHom.coe_range]
    rfl
  rw [hker, AddSubgroup.index_ker f]

  exact (congrArg (fun s : Set (Additive (SqCl F)) => Nat.card s) hrange).trans (card_range_kummer hB)

end KummerRange

section Index

theorem index_map_of_bijective {G G' : Type*} [AddGroup G] [AddGroup G'] (f : G →+ G')
    (hf : Function.Bijective f) (H : AddSubgroup G) : (H.map f).index = H.index := by
  rw [AddSubgroup.index_map, (AddMonoidHom.ker_eq_bot_iff f).2 hf.1, sup_bot_eq,
    AddMonoidHom.range_eq_top.2 hf.2, AddSubgroup.index_top, mul_one]

variable {F : Type*} [Field F] [CharZero F] [DecidableEq F] {α β : F}

theorem index_range_phi (h : β * (α ^ 2 - 4 * β) ≠ 0) :
    (phi α β h).range.index = Nat.card (kummerImage (-2 * α) (α ^ 2 - 4 * β)) := by
  haveI : (isoCurve (-2 * α) (α ^ 2 - 4 * β)).IsElliptic := isoCurve_isElliptic (iso_disc' h)
  rw [← ker_isoKummer h]
  exact index_ker_kummer (A := -2 * α) (B := α ^ 2 - 4 * β) (right_ne_zero_of_mul h)

theorem index_range_phiHat (h : β * (α ^ 2 - 4 * β) ≠ 0) :
    (phiHat α β h).range.index = Nat.card (kummerImage α β) := by
  haveI := isoCurve_isElliptic h
  have h1 := iso_disc' h
  haveI : (isoCurve (-2 * α) (α ^ 2 - 4 * β)).IsElliptic := isoCurve_isElliptic h1
  have hr : (phiHat α β h).range = ((phi (-2 * α) (α ^ 2 - 4 * β) h1).range.map
      (Point.equivOfEq (isoScale_smul α β).symm).toAddMonoidHom).map
        (Point.mapVariableChange (isoCurve α β) isoScale) := by
    change ((Point.mapVariableChange (isoCurve α β) isoScale).comp
      ((Point.equivOfEq (isoScale_smul α β).symm).toAddMonoidHom.comp
        (phi (-2 * α) (α ^ 2 - 4 * β) h1))).range = _
    rw [AddMonoidHom.range_comp, AddMonoidHom.range_comp]
  rw [hr, index_map_of_bijective (Point.mapVariableChange (isoCurve α β) isoScale)
      ⟨Point.mapVariableChangeFun_injective _ _,
        (Point.equivVariableChange (isoCurve α β) isoScale).surjective⟩,
    index_map_of_bijective (Point.equivOfEq (isoScale_smul α β).symm).toAddMonoidHom
      (Point.equivOfEq (isoScale_smul α β).symm).bijective,
    index_range_phi h1]
  have e1 : -2 * (-2 * α) = (2 : F) ^ 2 * α := by ring
  have e2 : (-2 * α) ^ 2 - 4 * (α ^ 2 - 4 * β) = (2 : F) ^ 4 * β := by ring
  rw [e1, e2, ZywinaDyadic.kummerImage_twist_sq two_ne_zero]

end Index

section Size

variable {F : Type*} [Field F] [CharZero F] [DecidableEq F]

def TwoDivisionCount (F : Type*) [Field F] [DecidableEq F] (W : WeierstrassCurve F)
    [W.IsElliptic] : Prop :=
  Finite (nsmulAddMonoidHom (α := W.toAffine.Point) 2).ker ∧
    4 * (nsmulAddMonoidHom (α := W.toAffine.Point) 2).range.index =
      Nat.card (nsmulAddMonoidHom (α := W.toAffine.Point) 2).ker * Nat.card (SqCl F)

theorem sizeLower_of_twoDivision {α β : F} (h : β * (α ^ 2 - 4 * β) ≠ 0)
    (hT : haveI := isoCurve_isElliptic h; TwoDivisionCount F (isoCurve α β)) :
    Nat.card (SqCl F) ≤
      Nat.card (kummerImage α β) * Nat.card (kummerImage (-2 * α) (α ^ 2 - 4 * β)) := by
  haveI := isoCurve_isElliptic h
  haveI : (isoCurve (-2 * α) (α ^ 2 - 4 * β)).IsElliptic := isoCurve_isElliptic (iso_disc' h)
  obtain ⟨hfin, hcount⟩ := hT
  rw [← index_range_phiHat h, ← index_range_phi h]
  set H := (phi α β h).range with hH_def
  set Kψ := (phiHat α β h).ker with hK_def
  set two := nsmulAddMonoidHom (α := (isoCurve α β).toAffine.Point) 2 with htwo
  have hmap : two.range = H.map (phiHat α β h) := by
    rw [AddMonoidHom.map_range, phiHat_comp_phi]
    congr 1
  have hidx : (H.map (phiHat α β h)).index = (H ⊔ Kψ).index * (phiHat α β h).range.index :=
    AddSubgroup.index_map _ _
  have hHi : H.index = H.relIndex (Kψ ⊔ H) * (H ⊔ Kψ).index := by
    rw [← AddSubgroup.relIndex_mul_index (le_sup_right : H ≤ Kψ ⊔ H), sup_comm]
  have hprod : H.index * (phiHat α β h).range.index = H.relIndex (Kψ ⊔ H) * two.range.index := by
    rw [hHi, hmap, hidx]; ring
  have e1 : Nat.card (Kψ ⧸ H.addSubgroupOf Kψ) = H.relIndex (Kψ ⊔ H) :=
    Nat.card_congr (QuotientAddGroup.quotientInfEquivSumNormalQuotient Kψ H).toEquiv
  haveI : Finite Kψ := Nat.finite_of_card_ne_zero (by rw [card_ker_phiHat h]; norm_num)

  have hT0 : isoT α β ≠ 0 := Point.some_ne_zero _
  have hTk : isoT α β ∈ two.ker := by
    rw [AddMonoidHom.mem_ker, htwo, nsmulAddMonoidHom_apply, two_nsmul, isoT_add_isoT]
  have key : 4 ≤ H.relIndex (Kψ ⊔ H) * Nat.card two.ker := by
    by_cases hT' : (isoT (-2 * α) (α ^ 2 - 4 * β) : (isoCurve' α β).toAffine.Point) ∈ H
    · obtain ⟨P, hP⟩ := hT'
      have hrel : 1 ≤ H.relIndex (Kψ ⊔ H) := by rw [← e1]; exact Nat.card_pos
      have hT'0 : (isoT (-2 * α) (α ^ 2 - 4 * β) : (isoCurve' α β).toAffine.Point) ≠ 0 :=
        Point.some_ne_zero _
      have hPk : P ∈ two.ker := by
        rw [AddMonoidHom.mem_ker, htwo, nsmulAddMonoidHom_apply]
        have := congrArg (fun f => f P) (phiHat_comp_phi h)
        simp only [AddMonoidHom.comp_apply, AddMonoidHom.smul_apply, AddMonoidHom.id_apply]
          at this
        rw [← this, hP]
        exact (phiHat_eq_zero_iff h _).2 (Or.inr rfl)
      have hP0 : P ≠ 0 := by
        rintro rfl
        rw [map_zero] at hP
        exact hT'0 hP.symm
      have hPT : P ≠ isoT α β := by
        rintro rfl
        rw [(phi_eq_zero_iff h _).2 (Or.inr rfl)] at hP
        exact hT'0 hP.symm
      have hnegT : -isoT α β = isoT α β := neg_eq_of_add_eq_zero_left isoT_add_isoT
      have hPT0 : P + isoT α β ≠ 0 := by
        intro e
        apply hPT
        rw [← hnegT]
        exact eq_neg_of_add_eq_zero_left e
      have hPTT : P + isoT α β ≠ isoT α β := fun e => hP0 (by simpa using e)
      have hPTP : P + isoT α β ≠ P := fun e => hT0 (by simpa using e)
      let g : Fin 4 → two.ker := fun i =>
        ⟨![0, isoT α β, P, P + isoT α β] i, by
          fin_cases i
          · exact zero_mem _
          · exact hTk
          · exact hPk
          · exact add_mem hPk hTk⟩
      have hg : Function.Injective g := by
        intro i j hij
        have hv := congrArg Subtype.val hij
        fin_cases i <;> fin_cases j <;>
          simp [g, hT0, hT0.symm, hP0, hP0.symm, hPT, hPT.symm, hPT0, hPT0.symm, hPTT,
            hPTT.symm, hPTP, hPTP.symm] at hv ⊢
      have h4 : 4 ≤ Nat.card two.ker := by
        simpa using Nat.card_le_card_of_injective g hg
      calc 4 = 1 * 4 := by ring
        _ ≤ _ := Nat.mul_le_mul hrel h4
    · have hinf : H.addSubgroupOf Kψ = ⊥ := by
        rw [eq_bot_iff]
        rintro ⟨q, hq⟩ hqH
        rw [AddSubgroup.mem_addSubgroupOf] at hqH
        rw [AddSubgroup.mem_bot]
        rcases (phiHat_eq_zero_iff h q).mp hq with h0 | h0
        · exact Subtype.ext h0
        · exact absurd (h0 ▸ hqH) hT'
      have hrel : H.relIndex (Kψ ⊔ H) = 2 := by
        rw [← e1, hinf, Nat.card_congr (QuotientAddGroup.quotientBot).toEquiv]
        exact card_ker_phiHat h
      have h2 : 1 < Nat.card two.ker := by
        rw [AddSubgroup.one_lt_card_iff_ne_bot]
        intro hb
        have := hTk
        rw [hb, AddSubgroup.mem_bot] at this
        exact hT0 this
      rw [hrel]
      omega
  have hc0 : 0 < Nat.card two.ker := Nat.card_pos
  have h1 : Nat.card two.ker * Nat.card (SqCl F) ≤
      Nat.card two.ker * (H.index * (phiHat α β h).range.index) := by
    rw [← hcount, hprod]
    calc 4 * two.range.index ≤ (H.relIndex (Kψ ⊔ H) * Nat.card two.ker) * two.range.index :=
          Nat.mul_le_mul_right _ key
      _ = Nat.card two.ker * (H.relIndex (Kψ ⊔ H) * two.range.index) := by ring
  have := Nat.le_of_mul_le_mul_left h1 hc0
  rwa [mul_comm] at this

theorem kummerSizeLower_of_twoDivision
    (hT : ∀ (W : WeierstrassCurve F) [W.IsElliptic], TwoDivisionCount F W) :
    KummerSizeLower F := fun α β h => by
  haveI := isoCurve_isElliptic h
  exact sizeLower_of_twoDivision h (hT _)

end Size

section Global

def TwoDivisionIndexFinite : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (v : HeightOneSpectrum (𝓞 K))
    [DecidableEq (v.adicCompletion K)] (W : WeierstrassCurve (v.adicCompletion K)) [W.IsElliptic],
    TwoDivisionCount (v.adicCompletion K) W

theorem kummerSizeFinite_of_twoDivision (hT : TwoDivisionIndexFinite) : KummerSizeFinite := by
  intro K _ _ v
  classical
  haveI : CharZero (v.adicCompletion K) :=
    (RingHom.charZero_iff (algebraMap K (v.adicCompletion K)).injective).1 inferInstance
  exact kummerSizeLower_of_twoDivision (hT K v)

theorem casselsSelmerRatio_of_twoDivision (hQR : QuadraticReciprocityK)
    (hMF : MultiquadraticFrobenius) (hDy : DyadicQuadraticNormIndex)
    (hT : TwoDivisionIndexFinite) : CasselsSelmerRatio :=
  casselsSelmerRatio_of_size hQR hMF hDy (kummerSizeFinite_of_twoDivision hT)

end Global

end ManinKP.DischargeCassels

end

section


end

-- ZywinaBalanceLocal
section
namespace ManinKP.ZywinaBalance

open ManinKP.ZywinaPhiHat ManinKP.ZywinaRegions ManinKP.ZywinaDyadic
open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField

section Tools

variable {F : Type*} [Field F]

theorem sqClass_zero : sqClass (0 : F) = 1 := by unfold sqClass; simp

theorem sqClass_sq (y : F) : sqClass (y ^ 2) = 1 := by
  rcases eq_or_ne y 0 with rfl | hy
  · rw [zero_pow two_ne_zero]; exact sqClass_zero
  · exact (sqClass_eq_one_iff (pow_ne_zero 2 hy)).2 ⟨y, sq y⟩

theorem eq_of_mul_eq_one_sqCl {g h : SqCl F} (H : g * h = 1) : h = g := by
  calc h = g * g * h := by rw [sqClass_mul_self, one_mul]
    _ = g := by rw [mul_assoc, H, mul_one]

theorem card_closure_eq_two {g : SqCl F} (hg : g ≠ 1) :
    Nat.card (Subgroup.closure ({g} : Set (SqCl F))) = 2 := by
  rw [← Subgroup.zpowers_eq_closure, Nat.card_zpowers]
  exact orderOf_eq_prime (by rw [sq]; exact sqClass_mul_self g) hg

end Tools

section Odd

variable {K : Type} [Field K] [NumberField K] (p : HeightOneSpectrum (𝓞 K))

theorem val_four (hp2 : (2 : 𝓞 K) ∉ p.asIdeal) : Valued.v (4 : p.adicCompletion K) = 1 := by
  rw [show (4 : p.adicCompletion K) = 2 * 2 by norm_num, map_mul,
    ManinKP.TauHilbert.adicCompletion_val_two p hp2, one_mul]

theorem dom (hp2 : (2 : 𝓞 K) ∉ p.asIdeal) {f M : p.adicCompletion K} (hM : M ≠ 0)
    (h : Valued.v (f - M) < Valued.v M) : sqClass f = sqClass M := by
  refine sqClass_eq_of_close (henselFour_adic p) hM ?_
  rw [val_four p hp2, one_mul]; exact h

theorem ne_zero_of_val_exp {z : p.adicCompletion K} {m : ℤ} (h : Valued.v z = WithZero.exp m) :
    z ≠ 0 := fun h0 => by rw [h0, map_zero] at h; exact WithZero.zero_ne_coe h

theorem exp_neg_lt_one {m : ℤ} (hm : 0 < m) : WithZero.exp (-m) < 1 := by
  rw [← WithZero.exp_zero, WithZero.exp_lt_exp]; omega

theorem val_sub_eq_one {u s : p.adicCompletion K} (hu : Valued.v u = 1) (hs : Valued.v s = 1)
    (h : ¬ Valued.v (u - s) < 1) : Valued.v (u - s) = 1 :=
  le_antisymm ((Valuation.map_sub _ _ _).trans (max_le hu.le hs.le)) (not_lt.1 h)

theorem classes_case010 (hp2 : (2 : 𝓞 K) ∉ p.asIdeal) {ϖ s x y : p.adicCompletion K}
    (hϖ : Valued.v ϖ = WithZero.exp (-1)) (hs : Valued.v s = 1) (hx : x ≠ 0)
    (hxy : y ^ 2 = x ^ 3 + -(s * ϖ) * x ^ 2 + s * ϖ ^ 3 * x) :
    sqClass x = 1 ∨ sqClass x = sqClass (s * ϖ) := by
  have hϖ0 := ne_zero_of_val_exp p hϖ
  have hs0 : s ≠ 0 := fun h => by rw [h, map_zero] at hs; exact zero_ne_one hs
  set f := x ^ 3 + -(s * ϖ) * x ^ 2 + s * ϖ ^ 3 * x with hfdef
  have hf1 : sqClass f = 1 := by rw [← hxy]; exact sqClass_sq y
  have hfsq : IsSquare f := ⟨y, by rw [← hxy, sq]⟩
  have hvx : Valued.v x ≠ 0 := (Valuation.ne_zero_iff _).2 hx
  set m := WithZero.log (Valued.v x)
  have hm : Valued.v x = WithZero.exp m := (WithZero.exp_log hvx).symm
  have hsϖ0 : s * ϖ ≠ 0 := mul_ne_zero hs0 hϖ0
  rcases (show 0 ≤ m ∨ m = -1 ∨ m = -2 ∨ m ≤ -3 by omega) with h | h | h | h
  ·
    left
    have hc := dom p hp2 (pow_ne_zero 3 hx) (f := f) (by
      rw [hfdef, show x ^ 3 + -(s * ϖ) * x ^ 2 + s * ϖ ^ 3 * x - x ^ 3 =
        -(s * ϖ) * x ^ 2 + s * ϖ ^ 3 * x by ring]
      refine Valuation.map_add_lt _ ?_ ?_
      · rw [map_mul, Valuation.map_neg, map_mul, map_pow, map_pow, hs, hϖ, hm]; ((simp only [one_mul, mul_one, ← WithZero.exp_nsmul, ← WithZero.exp_add, WithZero.exp_lt_exp, WithZero.exp_le_exp, WithZero.exp_inj, nsmul_eq_mul] <;> (try push_cast) <;> omega))
      · rw [map_mul, map_mul, map_pow, map_pow, hs, hϖ, hm]; ((simp only [one_mul, mul_one, ← WithZero.exp_nsmul, ← WithZero.exp_add, WithZero.exp_lt_exp, WithZero.exp_le_exp, WithZero.exp_inj, nsmul_eq_mul] <;> (try push_cast) <;> omega)))
    rw [hf1, show x ^ 3 = x * x ^ 2 by ring, sqClass_mul_sq hx hx] at hc
    exact hc.symm
  ·
    set u := x / ϖ with hu
    have hxu : x = ϖ * u := by rw [hu]; field_simp
    have hvu : Valued.v u = 1 := by
      rw [hu, map_div₀, hm, hϖ, h, div_self WithZero.exp_ne_zero]
    have hu0 : u ≠ 0 := fun h0 => by rw [h0, map_zero] at hvu; exact zero_ne_one hvu
    have hfe : f = ϖ ^ 3 * (u * (u * (u - s) + s * ϖ)) := by rw [hfdef, hxu]; ring
    by_cases hc : Valued.v (u - s) < 1
    · right
      have hus : sqClass u = sqClass s := dom p hp2 hs0 (by rw [hs]; exact hc)
      rw [hxu, sqClass_mul hϖ0 hu0, hus, sqClass_mul hs0 hϖ0, mul_comm]
    · exfalso
      have h1 := val_sub_eq_one p hvu hs hc
      have hsm : Valued.v (s * ϖ) < Valued.v (u * (u - s)) := by
        rw [map_mul, map_mul, hs, hϖ, hvu, h1, one_mul, one_mul]
        exact exp_neg_lt_one (by norm_num)
      have hv : Valued.v f = WithZero.exp (-3) := by
        rw [hfe, map_mul, map_mul, Valuation.map_add_eq_of_lt_left _ hsm, map_mul, map_pow, hϖ,
          hvu, h1]
        all_goals ((simp only [one_mul, mul_one, ← WithZero.exp_nsmul, ← WithZero.exp_add, WithZero.exp_lt_exp, WithZero.exp_le_exp, WithZero.exp_inj, nsmul_eq_mul] <;> (try push_cast) <;> omega))
      exact not_isSquare_of_val_exp (by decide) hv hfsq
  ·
    set u := x / ϖ ^ 2 with hu
    have hxu : x = ϖ ^ 2 * u := by rw [hu]; field_simp
    have hvu : Valued.v u = 1 := by
      rw [hu, map_div₀, map_pow, hm, hϖ, h, ← WithZero.exp_nsmul]
      norm_num
    have hu0 : u ≠ 0 := fun h0 => by rw [h0, map_zero] at hvu; exact zero_ne_one hvu
    have hfe : f = ϖ ^ 5 * (u * (ϖ * u ^ 2 + s * (1 - u))) := by rw [hfdef, hxu]; ring
    by_cases hc : Valued.v (u - 1) < 1
    · left
      have hus : sqClass u = sqClass (1 : p.adicCompletion K) :=
        dom p hp2 one_ne_zero (by rw [map_one]; exact hc)
      rw [hxu, mul_comm, sqClass_mul_sq hu0 hϖ0, hus, sqClass_one]
    · exfalso
      have h1 := val_sub_eq_one p hvu (map_one _) hc
      have h1' : Valued.v (1 - u) = 1 := by rw [← Valuation.map_neg, neg_sub]; exact h1
      have hsm : Valued.v (ϖ * u ^ 2) < Valued.v (s * (1 - u)) := by
        rw [map_mul, map_mul, map_pow, hs, hϖ, hvu, h1', one_pow, mul_one, mul_one]
        exact exp_neg_lt_one (by norm_num)
      have hv : Valued.v f = WithZero.exp (-5) := by
        rw [hfe, map_mul, map_mul, Valuation.map_add_eq_of_lt_right _ hsm, map_mul, map_pow, hϖ,
          hvu, hs, h1']
        all_goals ((simp only [one_mul, mul_one, ← WithZero.exp_nsmul, ← WithZero.exp_add, WithZero.exp_lt_exp, WithZero.exp_le_exp, WithZero.exp_inj, nsmul_eq_mul] <;> (try push_cast) <;> omega))
      exact not_isSquare_of_val_exp (by decide) hv hfsq
  ·
    right
    have hM : s * ϖ ^ 3 * x ≠ 0 := mul_ne_zero (mul_ne_zero hs0 (pow_ne_zero 3 hϖ0)) hx
    have hc := dom p hp2 hM (f := f) (by
      rw [hfdef, show x ^ 3 + -(s * ϖ) * x ^ 2 + s * ϖ ^ 3 * x - s * ϖ ^ 3 * x =
        x ^ 3 + -(s * ϖ) * x ^ 2 by ring]
      refine Valuation.map_add_lt _ ?_ ?_
      · rw [map_pow, map_mul, map_mul, map_pow, hs, hϖ, hm]; ((simp only [one_mul, mul_one, ← WithZero.exp_nsmul, ← WithZero.exp_add, WithZero.exp_lt_exp, WithZero.exp_le_exp, WithZero.exp_inj, nsmul_eq_mul] <;> (try push_cast) <;> omega))
      · rw [map_mul, Valuation.map_neg, map_mul, map_pow, map_mul, map_mul, map_pow, hs, hϖ, hm]
        ((simp only [one_mul, mul_one, ← WithZero.exp_nsmul, ← WithZero.exp_add, WithZero.exp_lt_exp, WithZero.exp_le_exp, WithZero.exp_inj, nsmul_eq_mul] <;> (try push_cast) <;> omega)))
    rw [hf1, show s * ϖ ^ 3 * x = s * ϖ * x * ϖ ^ 2 by ring,
      sqClass_mul_sq (mul_ne_zero hsϖ0 hx) hϖ0, sqClass_mul hsϖ0 hx] at hc
    exact eq_of_mul_eq_one_sqCl hc.symm

theorem val_eight (hp2 : (2 : 𝓞 K) ∉ p.asIdeal) : Valued.v (8 : p.adicCompletion K) = 1 := by
  rw [show (8 : p.adicCompletion K) = 2 ^ 3 by norm_num, map_pow,
    ManinKP.TauHilbert.adicCompletion_val_two p hp2, one_pow]

theorem finCard_eq_two_of_case010_one (hp2 : (2 : 𝓞 K) ∉ p.asIdeal) {a b : K}
    (ha : p.valuation K a = 1) (hab : p.valuation K (a + b) = WithZero.exp (-1)) :
    finCard (-2 * zA a b 1) (zA a b 1 ^ 2 - 4 * zB a b 1) p = 2 := by
  set ι := algebraMap K (p.adicCompletion K)
  set s := 8 * ι a with hsdef
  set ϖ := ι (a + b) with hϖdef
  have hs : Valued.v s = 1 := by rw [hsdef, map_mul, val_eight p hp2, val_algebraMap, ha, one_mul]
  have hϖ : Valued.v ϖ = WithZero.exp (-1) := by rw [hϖdef, val_algebraMap, hab]
  have hA : ι (-2 * zA a b 1) = -(s * ϖ) := by
    simp only [hsdef, hϖdef, zA, map_mul, map_neg, map_ofNat, map_add, map_one]; ring
  have hB : ι (zA a b 1 ^ 2 - 4 * zB a b 1) = s * ϖ ^ 3 := by
    simp only [hsdef, hϖdef, zA, zB, map_mul, map_sub, map_pow, map_ofNat, map_add, map_one]; ring
  unfold finCard
  rw [hA, hB]
  have hϖ0 := ne_zero_of_val_exp p hϖ
  have hs0 : s ≠ 0 := fun h => by rw [h, map_zero] at hs; exact zero_ne_one hs
  have hsϖ0 : s * ϖ ≠ 0 := mul_ne_zero hs0 hϖ0
  have hg : sqClass (s * ϖ) ≠ 1 := fun h =>
    not_isSquare_of_val_exp (m := -1) (by decide) (by rw [map_mul, hs, hϖ, one_mul])
      ((sqClass_eq_one_iff hsϖ0).1 h)
  have hBc : sqClass (s * ϖ ^ 3) = sqClass (s * ϖ) := by
    rw [show s * ϖ ^ 3 = s * ϖ * ϖ ^ 2 by ring]; exact sqClass_mul_sq hsϖ0 hϖ0
  have heq : kummerImage (-(s * ϖ)) (s * ϖ ^ 3) = Subgroup.closure {sqClass (s * ϖ)} := by
    refine le_antisymm ((Subgroup.closure_le _).2 ?_) ((Subgroup.closure_le _).2
      (Set.singleton_subset_iff.2 (Subgroup.subset_closure (Or.inl hBc.symm))))
    rintro _ (rfl | ⟨x, y, hx, hxy, rfl⟩)
    · rw [hBc]; exact Subgroup.subset_closure rfl
    · rcases classes_case010 p hp2 hϖ hs hx hxy with h | h
      · rw [h]; exact Subgroup.one_mem _
      · rw [h]; exact Subgroup.subset_closure rfl
  rw [heq]; exact card_closure_eq_two hg

theorem isSquare_of_sqClass_eq_one {z : p.adicCompletion K} (h : sqClass z = 1) : IsSquare z := by
  rcases eq_or_ne z 0 with rfl | hz
  · exact ⟨0, by ring⟩
  · exact (sqClass_eq_one_iff hz).1 h

theorem exists_unif : ∃ π : p.adicCompletion K, Valued.v π = WithZero.exp (-1) := by
  obtain ⟨π₀, hπ₀⟩ := p.valuation_exists_uniformizer K
  exact ⟨algebraMap K _ π₀, by rw [val_algebraMap, hπ₀]⟩

theorem finCard_eq_four_of_case020_sq (hp2 : (2 : 𝓞 K) ∉ p.asIdeal) {a b : K}
    (ha : p.valuation K a = 1) (hab : p.valuation K (a + b) = WithZero.exp (-2))
    (hsq : IsSquare (algebraMap K (p.adicCompletion K) (-2 * a * (a + b)))) :
    finCard (-2 * zA a b 1) (zA a b 1 ^ 2 - 4 * zB a b 1) p = 4 := by
  set ι := algebraMap K (p.adicCompletion K)
  set s := 8 * ι a with hsdef
  set w := ι (a + b) with hwdef
  have hs : Valued.v s = 1 := by rw [hsdef, map_mul, val_eight p hp2, val_algebraMap, ha, one_mul]
  have hw : Valued.v w = WithZero.exp (-2) := by rw [hwdef, val_algebraMap, hab]
  have hA : ι (-2 * zA a b 1) = -(s * w) := by
    simp only [hsdef, hwdef, zA, map_mul, map_neg, map_ofNat, map_add, map_one]; ring
  have hB : ι (zA a b 1 ^ 2 - 4 * zB a b 1) = s * w ^ 3 := by
    simp only [hsdef, hwdef, zA, zB, map_mul, map_sub, map_pow, map_ofNat, map_add, map_one]; ring
  unfold finCard
  rw [hA, hB]
  have hs0 : s ≠ 0 := fun h => by rw [h, map_zero] at hs; exact zero_ne_one hs
  have hw0 := ne_zero_of_val_exp p hw
  obtain ⟨r, hr⟩ := hsq
  have hAsq : sqClass (-(s * w)) = 1 := by
    rw [show -(s * w) = (2 * r) ^ 2 by
      rw [show (2 * r) ^ 2 = 4 * (r * r) by ring, ← hr, hsdef, hwdef]
      simp only [map_mul, map_neg, map_ofNat, map_add]; ring]
    exact sqClass_sq _
  obtain ⟨π, hπ⟩ := exists_unif p
  have hπ0 := ne_zero_of_val_exp p hπ

  have hpt : ∀ t : p.adicCompletion K, Valued.v t = 1 →
      sqClass (π ^ 3 * t) ∈ kummerImage (-(s * w)) (s * w ^ 3) := by
    intro t ht
    have ht0 : t ≠ 0 := fun h => by rw [h, map_zero] at ht; exact zero_ne_one ht
    set x := π ^ 3 * t with hxdef
    have hx0 : x ≠ 0 := mul_ne_zero (pow_ne_zero 3 hπ0) ht0
    have hvx : Valued.v x = WithZero.exp (-3) := by
      rw [hxdef, map_mul, map_pow, hπ, ht, mul_one, ← WithZero.exp_nsmul]; norm_num
    have hM0 : -(s * w) * x ^ 2 ≠ 0 := mul_ne_zero (neg_ne_zero.2 (mul_ne_zero hs0 hw0))
      (pow_ne_zero 2 hx0)
    have hc := dom p hp2 hM0 (f := x ^ 3 + -(s * w) * x ^ 2 + s * w ^ 3 * x) (by
      rw [show x ^ 3 + -(s * w) * x ^ 2 + s * w ^ 3 * x - -(s * w) * x ^ 2 =
        x ^ 3 + s * w ^ 3 * x by ring]
      refine Valuation.map_add_lt _ ?_ ?_
      · simp only [map_mul, Valuation.map_neg, map_pow, hs, hw, hvx]; ((simp only [one_mul, mul_one, ← WithZero.exp_nsmul, ← WithZero.exp_add, WithZero.exp_lt_exp, WithZero.exp_le_exp, WithZero.exp_inj, nsmul_eq_mul] <;> (try push_cast) <;> omega))
      · simp only [map_mul, Valuation.map_neg, map_pow, hs, hw, hvx]
        ((simp only [one_mul, mul_one, ← WithZero.exp_nsmul, ← WithZero.exp_add, WithZero.exp_lt_exp, WithZero.exp_le_exp, WithZero.exp_inj, nsmul_eq_mul] <;> (try push_cast) <;> omega)))
    rw [sqClass_mul_sq (neg_ne_zero.2 (mul_ne_zero hs0 hw0)) hx0, hAsq] at hc
    obtain ⟨y, hy⟩ := isSquare_of_sqClass_eq_one p hc
    exact Subgroup.subset_closure (Or.inr ⟨x, y, hx0, by rw [sq, ← hy], rfl⟩)
  obtain ⟨u, hu, hnsq⟩ := exists_nonsquare_unit p hp2
  set n := algebraMap (𝓞 K) (p.adicCompletion K) u
  have hvn : Valued.v n = 1 := (val_eq_one_iff_not_mem p u).2 hu
  have hn0 : n ≠ 0 := fun h => by rw [h, map_zero] at hvn; exact zero_ne_one hvn
  have hnns := not_isSquare_of_nonsquare p u hu hnsq
  have h1 := hpt 1 (map_one _)
  have h2 := hpt n hvn
  rw [mul_one] at h1
  have hπ3 : Valued.v (π ^ 3) = WithZero.exp (-3) := by
    rw [map_pow, hπ, ← WithZero.exp_nsmul]; norm_num
  have hπ3n : Valued.v (π ^ 3 * n) = WithZero.exp (-3) := by rw [map_mul, hπ3, hvn, mul_one]
  have hπ30 : π ^ 3 ≠ 0 := pow_ne_zero 3 hπ0
  have hg1 : sqClass (π ^ 3) ≠ 1 := fun h =>
    not_isSquare_of_val_exp (by decide) hπ3 ((sqClass_eq_one_iff hπ30).1 h)
  have hg2 : sqClass (π ^ 3 * n) ≠ 1 := fun h =>
    not_isSquare_of_val_exp (by decide) hπ3n ((sqClass_eq_one_iff (mul_ne_zero hπ30 hn0)).1 h)
  have hprod : sqClass (π ^ 3) * sqClass (π ^ 3 * n) = sqClass n := by
    rw [← sqClass_mul hπ30 (mul_ne_zero hπ30 hn0),
      show π ^ 3 * (π ^ 3 * n) = n * (π ^ 3) ^ 2 by ring, sqClass_mul_sq hn0 hπ30]
  have hgn : sqClass n ≠ 1 := fun h => hnns ((sqClass_eq_one_iff hn0).1 h)
  haveI := finite_sqCl p
  refine card_eq_four_of_two_gens (card_sqCl_odd p hp2) _ h1 h2 hg1 hg2 ?_ (by rw [hprod]; exact hgn)
    ?_ ?_
  · intro h; apply hgn; rw [← hprod, ← h, sqClass_mul_self]
  · intro h; exact hg2 (mul_eq_left.1 h)
  · intro h; exact hg1 (mul_eq_right.1 h)

theorem evenclass (hp2 : (2 : 𝓞 K) ∉ p.asIdeal) {u : 𝓞 K} (hu : u ∉ p.asIdeal)
    (hnsq : ¬ IsSquare (Ideal.Quotient.mk p.asIdeal u)) {z : p.adicCompletion K} (hz : z ≠ 0)
    {j : ℤ} (hj : Valued.v z = WithZero.exp (2 * j)) :
    sqClass z = 1 ∨ sqClass z = sqClass (algebraMap (𝓞 K) (p.adicCompletion K) u) := by
  obtain ⟨t, ht1, -, htz⟩ := exists_unit_of_even p hz hj
  rw [← htz]; exact unit_sqClass p hp2 hu hnsq ht1

theorem finCard_eq_two_of_case020_nonsq (hp2 : (2 : 𝓞 K) ∉ p.asIdeal) {a b d : K}
    (ha : p.valuation K a = 1) (hab : p.valuation K (a + b) = WithZero.exp (-2))
    (hd : p.valuation K d = 1)
    (hsq : IsSquare (algebraMap K (p.adicCompletion K) (-2 * a * (a + b))))
    (hnsq : ¬ IsSquare (algebraMap K (p.adicCompletion K) d)) :
    finCard (-2 * zA a b d) (zA a b d ^ 2 - 4 * zB a b d) p = 2 := by
  set ι := algebraMap K (p.adicCompletion K)
  set A := ι (-2 * zA a b d)
  set B := ι (zA a b d ^ 2 - 4 * zB a b d)
  set w := ι (a + b) with hwdef
  have v8 := val_eight p hp2
  have v4 := val_four p hp2
  have hA : A = -8 * ι a * w * ι d := by
    simp only [A, hwdef, zA, map_mul, map_neg, map_ofNat, map_add]; ring
  have hB : B = 8 * ι a * w ^ 3 * ι d ^ 2 := by
    simp only [B, hwdef, zA, zB, map_mul, map_sub, map_pow, map_ofNat, map_add]; ring
  have va : Valued.v (ι a) = 1 := by rw [val_algebraMap, ha]
  have vw : Valued.v w = WithZero.exp (-2) := by rw [hwdef, val_algebraMap, hab]
  have vd : Valued.v (ι d) = 1 := by rw [val_algebraMap, hd]
  have ha0 : ι a ≠ 0 := fun h => by rw [h, map_zero] at va; exact zero_ne_one va
  have hd0 : ι d ≠ 0 := fun h => by rw [h, map_zero] at vd; exact zero_ne_one vd
  have hw0 := ne_zero_of_val_exp p vw
  have hw1 : Valued.v w ≤ 1 := by rw [vw, ← WithZero.exp_zero, WithZero.exp_le_exp]; norm_num
  have h80 : (8 : p.adicCompletion K) ≠ 0 := fun h => by rw [h, map_zero] at v8; exact zero_ne_one v8
  have vA : Valued.v A = WithZero.exp (-2) := by
    rw [hA, map_mul, map_mul, map_mul, Valuation.map_neg, v8, va, vw, vd]; simp
  have vB : Valued.v B = WithZero.exp (-6) := by
    rw [hB, map_mul, map_mul, map_mul, map_pow, map_pow, v8, va, vw, vd, one_pow, mul_one, one_mul,
      one_mul, ← WithZero.exp_nsmul]; norm_num
  have hA0 := ne_zero_of_val_exp p vA
  have hB0 := ne_zero_of_val_exp p vB
  obtain ⟨u, hu, hnsqu⟩ := exists_nonsquare_unit p hp2
  set e2 := sqClass (algebraMap (𝓞 K) (p.adicCompletion K) u)
  have hBcl : sqClass B = 1 ∨ sqClass B = e2 :=
    evenclass p hp2 hu hnsqu hB0 (j := -3) (by rw [vB]; norm_num)

  obtain ⟨r, hr⟩ := hsq
  have hr0 : r ≠ 0 := by
    rintro rfl
    rw [mul_zero, map_eq_zero_iff _ ι.injective] at hr
    have ha' : a ≠ 0 := fun h => by rw [h, map_zero] at ha; exact zero_ne_one ha
    have hab' : a + b ≠ 0 := fun h => by rw [h, map_zero] at hab; exact WithZero.zero_ne_coe hab
    exact mul_ne_zero (mul_ne_zero (by norm_num) ha') hab' hr
  have hAcl : sqClass A = sqClass (ι d) := by
    rw [show A = ι d * (2 * r) ^ 2 by
      rw [hA, show (2 * r) ^ 2 = 4 * (r * r) by ring, ← hr]
      simp only [map_mul, map_neg, map_ofNat, map_add, hwdef]; ring]
    have h2ne : (2 : p.adicCompletion K) ≠ 0 := fun h => by
      have := ManinKP.TauHilbert.adicCompletion_val_two p hp2
      rw [h, map_zero] at this; exact zero_ne_one this
    exact sqClass_mul_sq hd0 (mul_ne_zero h2ne hr0)
  have hdns : sqClass (ι d) ≠ 1 := fun h => hnsq ((sqClass_eq_one_iff hd0).1 h)

  have hgen : ∀ c ∈ kummerSet A B, c = 1 ∨ c = e2 := by
    rintro c (rfl | ⟨x, y, hx, hxy, rfl⟩)
    · exact hBcl
    · have hf1 : sqClass (x ^ 3 + A * x ^ 2 + B * x) = 1 := by rw [← hxy]; exact sqClass_sq y
      have hvx : Valued.v x ≠ 0 := (Valuation.ne_zero_iff _).2 hx
      set m := WithZero.log (Valued.v x)
      have hm : Valued.v x = WithZero.exp m := (WithZero.exp_log hvx).symm
      obtain ⟨j, hj | hj⟩ := Int.even_or_odd' m
      · exact evenclass p hp2 hu hnsqu hx (by rw [hm, hj])
      rcases (show -1 ≤ m ∨ m = -3 ∨ m ≤ -5 by omega) with h | h | h
      · left
        have hc := dom p hp2 (pow_ne_zero 3 hx) (f := x ^ 3 + A * x ^ 2 + B * x) (by
          rw [show x ^ 3 + A * x ^ 2 + B * x - x ^ 3 = A * x ^ 2 + B * x by ring]
          refine Valuation.map_add_lt _ ?_ ?_
          · rw [map_mul, map_pow, map_pow, vA, hm]; ((simp only [one_mul, mul_one, ← WithZero.exp_nsmul, ← WithZero.exp_add, WithZero.exp_lt_exp, WithZero.exp_le_exp, WithZero.exp_inj, nsmul_eq_mul] <;> (try push_cast) <;> omega))
          · rw [map_mul, map_pow, vB, hm]; ((simp only [one_mul, mul_one, ← WithZero.exp_nsmul, ← WithZero.exp_add, WithZero.exp_lt_exp, WithZero.exp_le_exp, WithZero.exp_inj, nsmul_eq_mul] <;> (try push_cast) <;> omega)))
        rw [hf1, show x ^ 3 = x * x ^ 2 by ring, sqClass_mul_sq hx hx] at hc
        exact hc.symm
      · exfalso
        have hc := dom p hp2 (mul_ne_zero hA0 (pow_ne_zero 2 hx))
          (f := x ^ 3 + A * x ^ 2 + B * x) (by
          rw [show x ^ 3 + A * x ^ 2 + B * x - A * x ^ 2 = x ^ 3 + B * x by ring]
          refine Valuation.map_add_lt _ ?_ ?_
          · rw [map_pow, map_mul, map_pow, vA, hm, h]; ((simp only [one_mul, mul_one, ← WithZero.exp_nsmul, ← WithZero.exp_add, WithZero.exp_lt_exp, WithZero.exp_le_exp, WithZero.exp_inj, nsmul_eq_mul] <;> (try push_cast) <;> omega))
          · rw [map_mul, map_mul, map_pow, vA, vB, hm, h]; ((simp only [one_mul, mul_one, ← WithZero.exp_nsmul, ← WithZero.exp_add, WithZero.exp_lt_exp, WithZero.exp_le_exp, WithZero.exp_inj, nsmul_eq_mul] <;> (try push_cast) <;> omega)))
        rw [hf1, sqClass_mul_sq hA0 hx, hAcl] at hc
        exact hdns hc.symm
      · have hc := dom p hp2 (mul_ne_zero hB0 hx) (f := x ^ 3 + A * x ^ 2 + B * x) (by
          rw [show x ^ 3 + A * x ^ 2 + B * x - B * x = x ^ 3 + A * x ^ 2 by ring]
          refine Valuation.map_add_lt _ ?_ ?_
          · rw [map_pow, map_mul, vB, hm]; ((simp only [one_mul, mul_one, ← WithZero.exp_nsmul, ← WithZero.exp_add, WithZero.exp_lt_exp, WithZero.exp_le_exp, WithZero.exp_inj, nsmul_eq_mul] <;> (try push_cast) <;> omega))
          · rw [map_mul, map_mul, map_pow, vA, vB, hm]; ((simp only [one_mul, mul_one, ← WithZero.exp_nsmul, ← WithZero.exp_add, WithZero.exp_lt_exp, WithZero.exp_le_exp, WithZero.exp_inj, nsmul_eq_mul] <;> (try push_cast) <;> omega)))
        rw [hf1, sqClass_mul hB0 hx] at hc
        rw [eq_of_mul_eq_one_sqCl hc.symm]; exact hBcl

  obtain ⟨e, he⟩ : ∃ e : p.adicCompletion K, e = (ι d - 1) / (8 * ι a) := ⟨_, rfl⟩
  have he8 : 8 * ι a * e = ι d - 1 := by rw [he]; field_simp
  have ve : Valued.v e ≤ 1 := by
    rw [he, map_div₀, map_mul, v8, va, mul_one, div_one]
    exact (Valuation.map_sub _ _ _).trans (max_le vd.le (by simp))
  have vwe : Valued.v (w * e) < 1 := by
    rw [map_mul, vw]
    calc WithZero.exp (-2) * Valued.v e ≤ WithZero.exp (-2) * 1 := lmul_le ve _
      _ < 1 := by rw [mul_one]; exact exp_neg_lt_one (by norm_num)
  have hcl : Valued.v ((ι d + w * e) - ι d) < Valued.v (4 : p.adicCompletion K) * Valued.v (ι d) := by
    rw [v4, vd, one_mul, add_sub_cancel_left]; exact vwe
  have hc0 : ι d + w * e ≠ 0 := ne_zero_of_close hd0 hcl
  have hcd : sqClass (ι d + w * e) = sqClass (ι d) := sqClass_eq_of_close (henselFour_adic p) hd0 hcl
  set x := w ^ 2 * (ι d + w * e)
  have hx0 : x ≠ 0 := mul_ne_zero (pow_ne_zero 2 hw0) hc0
  set R := 2 * ι d ^ 2 * e + ι d * e + 3 * ι d * e ^ 2 * w + e ^ 3 * w ^ 2
  have hkey : x ^ 3 + A * x ^ 2 + B * x - (w ^ 3 * ι d) ^ 2 = w ^ 7 * R := by
    simp only [x, R]; rw [hA, hB]
    linear_combination (-(w ^ 6) * (ι d + w * e) * ι d) * he8
  have v3 : Valued.v (3 : p.adicCompletion K) ≤ 1 := by
    rw [show (3 : p.adicCompletion K) = 1 + 2 by norm_num]
    exact val_le_one_add (by simp) (ManinKP.TauHilbert.adicCompletion_val_two p hp2).le
  have vR : Valued.v R ≤ 1 := by
    simp only [R]
    refine val_le_one_add (val_le_one_add (val_le_one_add ?_ ?_) ?_) ?_
    · exact val_le_one_mul (val_le_one_mul
        (ManinKP.TauHilbert.adicCompletion_val_two p hp2).le (by rw [map_pow, vd, one_pow])) ve
    · exact val_le_one_mul vd.le ve
    · exact val_le_one_mul (val_le_one_mul (val_le_one_mul v3 vd.le)
        (by rw [map_pow]; exact pow_le_one₀ zero_le' ve)) hw1
    · exact val_le_one_mul (by rw [map_pow]; exact pow_le_one₀ zero_le' ve)
        (by rw [map_pow]; exact pow_le_one₀ zero_le' hw1)
  have hs0 : w ^ 3 * ι d ≠ 0 := mul_ne_zero (pow_ne_zero 3 hw0) hd0
  have hsqr : IsSquare (x ^ 3 + A * x ^ 2 + B * x) := by
    refine isSquare_of_close p hp2 hs0 ?_
    rw [hkey, map_mul, map_pow, map_pow, map_mul, map_pow, vw, vd, mul_one]
    calc WithZero.exp (-2) ^ 7 * Valued.v R ≤ WithZero.exp (-2) ^ 7 * 1 := lmul_le vR _
      _ < (WithZero.exp (-2) ^ 3) ^ 2 := by
        rw [mul_one, ← pow_mul, ← WithZero.exp_nsmul, ← WithZero.exp_nsmul, WithZero.exp_lt_exp]
        norm_num
  obtain ⟨y, hy⟩ := hsqr
  have hdmem : sqClass (ι d) ∈ kummerImage A B := by
    have hxm : sqClass x ∈ kummerImage A B :=
      Subgroup.subset_closure (Or.inr ⟨x, y, hx0, by rw [hy]; ring, rfl⟩)
    rwa [show x = (ι d + w * e) * w ^ 2 by simp only [x]; ring, sqClass_mul_sq hc0 hw0, hcd] at hxm
  have hde2 : sqClass (ι d) = e2 := by
    rcases unit_sqClass p hp2 hu hnsqu vd with h | h
    · exact absurd h hdns
    · exact h
  have heq : kummerImage A B = Subgroup.closure {e2} := by
    refine le_antisymm ((Subgroup.closure_le _).2 fun c hc => ?_) ((Subgroup.closure_le _).2
      (Set.singleton_subset_iff.2 (hde2 ▸ hdmem)))
    rcases hgen c hc with h | h
    · rw [h]; exact Subgroup.one_mem _
    · rw [h]; exact Subgroup.subset_closure rfl
  unfold finCard
  change Nat.card (kummerImage A B) = 2
  rw [heq]; exact card_closure_eq_two (hde2 ▸ hdns)

end Odd

end ManinKP.ZywinaBalance

end

-- ZywinaBalance
section
namespace ManinKP.ZywinaBalance

open Filter Topology ManinKP.ZywinaPhiHat ManinKP.ZywinaRegions ManinKP.ZywinaDyadic
  ManinKP.ZywinaCount ManinKP.ZywinaSelmer
open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField

section Pow

variable {F : Type*} [Field F]

theorem card_pow_two (H : Subgroup (SqCl F)) [Finite H] : ∃ k : ℕ, Nat.card H = 2 ^ k := by
  have hp : IsPGroup 2 H := fun g => ⟨1, by
    ext1; simp only [pow_one, Subgroup.coe_pow, OneMemClass.coe_one, sq]
    exact sqClass_mul_self (g : SqCl F)⟩
  exact hp.exists_card_eq

end Pow

section Primes

variable {K : Type} [Field K] [NumberField K]

theorem exists_nonsq_primes (hMF : MultiquadraticFrobenius) {D : K} (hDns : ¬ IsSquare D)
    (T : Finset (HeightOneSpectrum (𝓞 K))) (n : ℕ) :
    ∃ s : Finset (HeightOneSpectrum (𝓞 K)), s.card = n ∧ Disjoint T s ∧
      ∀ v ∈ s, ¬ IsLocSq v D := by
  classical
  have hD0 : D ≠ 0 := fun h => hDns ⟨0, by rw [h]; ring⟩
  induction n with
  | zero => exact ⟨∅, rfl, Finset.disjoint_empty_right _, by simp⟩
  | succ n ih =>
    obtain ⟨s, hs, hTs, hns⟩ := ih
    obtain ⟨p, hp, hpD⟩ := hMF K 1 (fun _ => D) (fun _ => 1) (fun _ => hD0) (by
      intro t ht
      rcases Finset.eq_empty_or_nonempty t with rfl | ⟨i, hi⟩
      · simp
      · exfalso
        have : t = {i} := Finset.eq_singleton_iff_unique_mem.2 ⟨hi, fun j _ => Subsingleton.elim _ _⟩
        rw [this, Finset.prod_singleton] at ht
        exact hDns ht) (T ∪ s)
    have hpD' : ¬ IsLocSq p D := fun h => by
      have := (hpD 0).1 h; exact absurd this (by decide)
    have hpT : p ∉ T := fun h => hp (Finset.mem_union_left _ h)
    have hps : p ∉ s := fun h => hp (Finset.mem_union_right _ h)
    refine ⟨insert p s, by rw [Finset.card_insert_of_notMem hps, hs], ?_, ?_⟩
    · rw [Finset.disjoint_insert_right]; exact ⟨hpT, hTs⟩
    · intro v hv
      rcases Finset.mem_insert.1 hv with rfl | hv
      · exact hpD'
      · exact hns v hv

end Primes

section Centres

variable {K : Type} [Field K] [NumberField K] (v : HeightOneSpectrum (𝓞 K))

noncomputable def piK : K := (v.valuation_exists_uniformizer K).choose

theorem val_piK : v.valuation K (piK v) = WithZero.exp (-1) :=
  (v.valuation_exists_uniformizer K).choose_spec

theorem piK_ne_zero : piK v ≠ 0 := fun h => by
  have := val_piK v; rw [h, map_zero] at this; exact WithZero.zero_ne_coe this

theorem valK_two (hv2 : (2 : 𝓞 K) ∉ v.asIdeal) : v.valuation K 2 = 1 := by
  rw [← val_algebraMap, map_ofNat]; exact ManinKP.TauHilbert.adicCompletion_val_two v hv2

noncomputable def cHalf : v.adicCompletion K × v.adicCompletion K :=
  (algebraMap K _ 1, algebraMap K _ (-1 - piK v))

noncomputable def cTwo : v.adicCompletion K × v.adicCompletion K :=
  (algebraMap K _ (-1 / 2), algebraMap K _ (1 / 2 + piK v ^ 2))

theorem nondeg_of_K {a b : K} (ha : a ≠ 0) (hab : a + b ≠ 0) (hamb : a - b ≠ 0) :
    algebraMap K (v.adicCompletion K) a ≠ 0 ∧
      algebraMap K (v.adicCompletion K) a + algebraMap K (v.adicCompletion K) b ≠ 0 ∧
      algebraMap K (v.adicCompletion K) a - algebraMap K (v.adicCompletion K) b ≠ 0 := by
  refine ⟨(map_ne_zero _).2 ha, ?_, ?_⟩
  · rw [← map_add]; exact (map_ne_zero _).2 hab
  · rw [← map_sub]; exact (map_ne_zero _).2 hamb

theorem ne_of_val {x y : K} (h : v.valuation K x ≠ v.valuation K y) : x ≠ y := fun e => h (by rw [e])

theorem cHalf_nondeg (hv2 : (2 : 𝓞 K) ∉ v.asIdeal) :
    (cHalf v).1 ≠ 0 ∧ (cHalf v).1 + (cHalf v).2 ≠ 0 ∧ (cHalf v).1 - (cHalf v).2 ≠ 0 := by
  refine nondeg_of_K v one_ne_zero ?_ ?_
  · rw [show (1 : K) + (-1 - piK v) = -piK v by ring]; exact neg_ne_zero.2 (piK_ne_zero v)
  · rw [show (1 : K) - (-1 - piK v) = 2 + piK v by ring]
    intro h
    have e : piK v = -2 := by linear_combination h
    have := val_piK v
    rw [e, Valuation.map_neg, valK_two v hv2] at this
    rw [← WithZero.exp_zero, WithZero.exp_inj] at this
    norm_num at this

theorem cTwo_nondeg :
    (cTwo v).1 ≠ 0 ∧ (cTwo v).1 + (cTwo v).2 ≠ 0 ∧ (cTwo v).1 - (cTwo v).2 ≠ 0 := by
  refine nondeg_of_K v (by norm_num) ?_ ?_
  · rw [show (-1 / 2 : K) + (1 / 2 + piK v ^ 2) = piK v ^ 2 by ring]
    exact pow_ne_zero 2 (piK_ne_zero v)
  · rw [show (-1 / 2 : K) - (1 / 2 + piK v ^ 2) = -(1 + piK v ^ 2) by ring]
    refine neg_ne_zero.2 fun h => ?_
    have e : piK v ^ 2 = -1 := by linear_combination h
    have := congrArg (v.valuation K) e
    rw [map_pow, val_piK, Valuation.map_neg, map_one, ← WithZero.exp_nsmul,
      ← WithZero.exp_zero, WithZero.exp_inj] at this
    norm_num at this

theorem card_phiCentre_alg (d a b : K) :
    Nat.card (phiCentre v d (algebraMap K (v.adicCompletion K) a)
        (algebraMap K (v.adicCompletion K) b)) =
      finCard (-2 * zA a b d) (zA a b d ^ 2 - 4 * zB a b d) v := by
  unfold phiCentre finCard; rw [phiCoeffs_algebraMap]

theorem cHalf_card_one (hv2 : (2 : 𝓞 K) ∉ v.asIdeal) :
    Nat.card (phiCentre v 1 (cHalf v).1 (cHalf v).2) = 2 := by
  rw [cHalf, card_phiCentre_alg]
  refine finCard_eq_two_of_case010_one v hv2 (map_one _) ?_
  rw [show (1 : K) + (-1 - piK v) = -piK v by ring, Valuation.map_neg, val_piK]

theorem cHalf_card_D (hv2 : (2 : 𝓞 K) ∉ v.asIdeal) {D : K} (hD : v.valuation K D = 1)
    (hns : ¬ IsLocSq v D) : Nat.card (phiCentre v D (cHalf v).1 (cHalf v).2) = 4 := by
  rw [cHalf, card_phiCentre_alg]
  refine finCard_eq_four_of_case010_nonsq v hv2 (map_one _) ?_ hD hns
  rw [show (1 : K) + (-1 - piK v) = -piK v by ring, Valuation.map_neg, val_piK]

theorem cTwo_vals (hv2 : (2 : 𝓞 K) ∉ v.asIdeal) :
    v.valuation K (-1 / 2) = 1 ∧ v.valuation K (-1 / 2 + (1 / 2 + piK v ^ 2)) = WithZero.exp (-2) ∧
      IsSquare (algebraMap K (v.adicCompletion K) (-2 * (-1 / 2) * (-1 / 2 + (1 / 2 + piK v ^ 2)))) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [show (-1 / 2 : K) = -(2⁻¹) by ring, Valuation.map_neg, map_inv₀, valK_two v hv2, inv_one]
  · rw [show (-1 / 2 : K) + (1 / 2 + piK v ^ 2) = piK v ^ 2 by ring, map_pow, val_piK,
      ← WithZero.exp_nsmul]; norm_num
  · rw [show (-2 * (-1 / 2) * (-1 / 2 + (1 / 2 + piK v ^ 2)) : K) = piK v ^ 2 by ring, map_pow]
    exact ⟨_, sq _⟩

theorem cTwo_card_one (hv2 : (2 : 𝓞 K) ∉ v.asIdeal) :
    Nat.card (phiCentre v 1 (cTwo v).1 (cTwo v).2) = 4 := by
  obtain ⟨h1, h2, h3⟩ := cTwo_vals v hv2
  rw [cTwo, card_phiCentre_alg]
  exact finCard_eq_four_of_case020_sq v hv2 h1 h2 h3

theorem cTwo_card_D (hv2 : (2 : 𝓞 K) ∉ v.asIdeal) {D : K} (hD : v.valuation K D = 1)
    (hns : ¬ IsLocSq v D) : Nat.card (phiCentre v D (cTwo v).1 (cTwo v).2) = 2 := by
  obtain ⟨h1, h2, h3⟩ := cTwo_vals v hv2
  rw [cTwo, card_phiCentre_alg]
  exact finCard_eq_two_of_case020_nonsq v hv2 h1 h2 hD h3 hns

theorem cHalf_val_add : Valued.v ((cHalf v).1 + (cHalf v).2) = WithZero.exp (-1) := by
  rw [cHalf, ← map_add, val_algebraMap, show (1 : K) + (-1 - piK v) = -piK v by ring,
    Valuation.map_neg, val_piK]

theorem cTwo_val_add (hv2 : (2 : 𝓞 K) ∉ v.asIdeal) :
    Valued.v ((cTwo v).1 + (cTwo v).2) = WithZero.exp (-2) := by
  rw [cTwo, ← map_add, val_algebraMap]; exact (cTwo_vals v hv2).2.1

end Centres

section Balance

variable {K : Type} [Field K] [NumberField K]

theorem zywina_hf0 [DecidableEq (HeightOneSpectrum (𝓞 K))] (hMF : MultiquadraticFrobenius)
    (S0 : Finset (HeightOneSpectrum (𝓞 K)))
    (hdy : ∀ v : HeightOneSpectrum (𝓞 K), (2 : 𝓞 K) ∈ v.asIdeal → v ∈ S0) {D : K}
    (hDns : ¬ IsSquare D) (hD : ∀ v ∉ S0, v.valuation K D = 1)
    (c0 : ∀ v : HeightOneSpectrum (𝓞 K), v.adicCompletion K × v.adicCompletion K) :
    ∃ (S1o J : Finset (HeightOneSpectrum (𝓞 K)))
      (c1 : ∀ v : HeightOneSpectrum (𝓞 K), v.adicCompletion K × v.adicCompletion K),
      Disjoint S0 S1o ∧ J ⊆ S1o ∧ (∀ v ∉ S1o, c1 v = c0 v) ∧
      (∀ v ∈ S1o, (c1 v).1 ≠ 0 ∧ (c1 v).1 + (c1 v).2 ≠ 0 ∧ (c1 v).1 - (c1 v).2 ≠ 0) ∧
      ∏ v ∈ S0 ∪ S1o, Nat.card (phiCentre v 1 (c1 v).1 (c1 v).2) =
        ∏ v ∈ S0 ∪ S1o, Nat.card (phiCentre v D (c1 v).1 (c1 v).2) ∧
      Odd J.card ∧
      (∀ v ∈ S1o, (2 : 𝓞 K) ∉ v.asIdeal ∧ v.valuation K D = 1 ∧ ¬ IsLocSq v D) ∧
      (∀ v ∈ J, Valued.v ((c1 v).1 + (c1 v).2) = WithZero.exp (-1)) ∧
      (∀ v ∈ S1o, v ∉ J → Valued.v ((c1 v).1 + (c1 v).2) = WithZero.exp (-2)) := by
  haveI : ∀ v : HeightOneSpectrum (𝓞 K), Finite (SqCl (v.adicCompletion K)) := finite_sqCl
  choose k1 hk1 using fun v : HeightOneSpectrum (𝓞 K) =>
    card_pow_two (phiCentre v 1 (c0 v).1 (c0 v).2)
  choose kD hkD using fun v : HeightOneSpectrum (𝓞 K) =>
    card_pow_two (phiCentre v D (c0 v).1 (c0 v).2)
  set i := ∑ v ∈ S0, k1 v
  set j := ∑ v ∈ S0, kD v
  obtain ⟨s, hs, hS0s, hns⟩ := exists_nonsq_primes hMF hDns S0 ((2 * i + 1) + (i + j + 1))
  obtain ⟨J, hJs, hJc⟩ := Finset.exists_subset_card_eq (show 2 * i + 1 ≤ s.card by omega)
  have hsJ : (s \ J).card + J.card = s.card := Finset.card_sdiff_add_card_eq_card hJs
  have hloc : ∀ v ∈ s, (2 : 𝓞 K) ∉ v.asIdeal ∧ v.valuation K D = 1 ∧ ¬ IsLocSq v D := by
    intro v hv
    have hv0 : v ∉ S0 := fun h => Finset.disjoint_left.1 hS0s h hv
    exact ⟨fun h => hv0 (hdy v h), hD v hv0, hns v hv⟩
  let c1 : ∀ v : HeightOneSpectrum (𝓞 K), v.adicCompletion K × v.adicCompletion K :=
    fun v => if v ∈ J then cHalf v else if v ∈ s then cTwo v else c0 v
  have hcJ : ∀ v ∈ J, c1 v = cHalf v := fun v hv => if_pos hv
  have hcT : ∀ v ∈ s, v ∉ J → c1 v = cTwo v := fun v hv hvJ => by
    simp only [c1, if_neg hvJ, if_pos hv]
  have hc0 : ∀ v ∉ s, c1 v = c0 v := fun v hv => by
    simp only [c1, if_neg (fun h => hv (hJs h)), if_neg hv]
  refine ⟨s, J, c1, hS0s, hJs, hc0, fun v hv => ?_, ?_, by rw [hJc]; exact odd_two_mul_add_one i,
    hloc, fun v hv => by rw [hcJ v hv]; exact cHalf_val_add v,
    fun v hv hvJ => by rw [hcT v hv hvJ]; exact cTwo_val_add v (hloc v hv).1⟩
  · by_cases hvJ : v ∈ J
    · rw [hcJ v hvJ]; exact cHalf_nondeg v (hloc v hv).1
    · rw [hcT v hv hvJ]; exact cTwo_nondeg v
  ·
    have hS0 : ∀ (d : K) (k : HeightOneSpectrum (𝓞 K) → ℕ),
        (∀ v, Nat.card (phiCentre v d (c0 v).1 (c0 v).2) = 2 ^ k v) →
        ∏ v ∈ S0, Nat.card (phiCentre v d (c1 v).1 (c1 v).2) = 2 ^ ∑ v ∈ S0, k v := by
      intro d k hk
      rw [← Finset.prod_pow_eq_pow_sum]
      refine Finset.prod_congr rfl fun v hv => ?_
      rw [hc0 v (Finset.disjoint_left.1 hS0s hv), hk v]
    have hsplit : ∀ d : K, ∏ v ∈ S0 ∪ s, Nat.card (phiCentre v d (c1 v).1 (c1 v).2) =
        (∏ v ∈ S0, Nat.card (phiCentre v d (c1 v).1 (c1 v).2)) *
          ((∏ v ∈ s \ J, Nat.card (phiCentre v d (c1 v).1 (c1 v).2)) *
            ∏ v ∈ J, Nat.card (phiCentre v d (c1 v).1 (c1 v).2)) := fun d => by
      rw [Finset.prod_union hS0s, Finset.prod_sdiff hJs]
    have hJ1 : ∏ v ∈ J, Nat.card (phiCentre v 1 (c1 v).1 (c1 v).2) = 2 ^ J.card := by
      rw [← Finset.prod_const]; refine Finset.prod_congr rfl fun v hv => ?_
      rw [hcJ v hv]; exact cHalf_card_one v (hloc v (hJs hv)).1
    have hJD : ∏ v ∈ J, Nat.card (phiCentre v D (c1 v).1 (c1 v).2) = 4 ^ J.card := by
      rw [← Finset.prod_const]; refine Finset.prod_congr rfl fun v hv => ?_
      obtain ⟨h2, h3, h4⟩ := hloc v (hJs hv)
      rw [hcJ v hv]; exact cHalf_card_D v h2 h3 h4
    have hT1 : ∏ v ∈ s \ J, Nat.card (phiCentre v 1 (c1 v).1 (c1 v).2) = 4 ^ (s \ J).card := by
      rw [← Finset.prod_const]; refine Finset.prod_congr rfl fun v hv => ?_
      obtain ⟨hvs, hvJ⟩ := Finset.mem_sdiff.1 hv
      rw [hcT v hvs hvJ]; exact cTwo_card_one v (hloc v hvs).1
    have hTD : ∏ v ∈ s \ J, Nat.card (phiCentre v D (c1 v).1 (c1 v).2) = 2 ^ (s \ J).card := by
      rw [← Finset.prod_const]; refine Finset.prod_congr rfl fun v hv => ?_
      obtain ⟨hvs, hvJ⟩ := Finset.mem_sdiff.1 hv
      obtain ⟨h2, h3, h4⟩ := hloc v hvs
      rw [hcT v hvs hvJ]; exact cTwo_card_D v h2 h3 h4
    rw [hsplit, hsplit, hS0 1 k1 hk1, hS0 D kD hkD, hJ1, hJD, hT1, hTD,
      show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add, ← pow_add,
      ← pow_add]
    congr 1
    omega

theorem zywina_lemma31 [DecidableEq (HeightOneSpectrum (𝓞 K))]
    (hW : WeakApproxSquareClasses) (hMF : MultiquadraticFrobenius)
    (S0 : Finset (HeightOneSpectrum (𝓞 K)))
    (hdy : ∀ v : HeightOneSpectrum (𝓞 K), (2 : 𝓞 K) ∈ v.asIdeal → v ∈ S0) {D : K}
    (hDns : ¬ IsSquare D) (hD : ∀ v ∉ S0, v.valuation K D = 1)
    (c0 : ∀ v : HeightOneSpectrum (𝓞 K), v.adicCompletion K × v.adicCompletion K)
    (hc0 : ∀ v ∈ S0, (c0 v).1 ≠ 0 ∧ (c0 v).1 + (c0 v).2 ≠ 0 ∧ (c0 v).1 - (c0 v).2 ≠ 0) :
    ∃ (S1 J : Finset (HeightOneSpectrum (𝓞 K)))
      (c : ∀ v : HeightOneSpectrum (𝓞 K), v.adicCompletion K × v.adicCompletion K),
      Disjoint S0 S1 ∧ J ⊆ S1 ∧ (∀ v ∈ S0, c v = c0 v) ∧
      (∀ v ∈ S0 ∪ S1, (c v).1 ≠ 0 ∧ (c v).1 + (c v).2 ≠ 0 ∧ (c v).1 - (c v).2 ≠ 0) ∧
      (∀ v ∈ S0 ∪ S1, regionU v 1 (c v).1 (c v).2 ∈ 𝓝 ((c v).1, (c v).2) ∧
        regionU v D (c v).1 (c v).2 ∈ 𝓝 ((c v).1, (c v).2)) ∧
      Lemma31g S0 S1 (fun v => phiCentre v 1 (c v).1 (c v).2) ∧
      Lemma31g S0 S1 (fun v => phiCentre v D (c v).1 (c v).2) ∧
      ∏ v ∈ S0 ∪ S1, Nat.card (phiCentre v 1 (c v).1 (c v).2) =
        ∏ v ∈ S0 ∪ S1, Nat.card (phiCentre v D (c v).1 (c v).2) ∧
      Odd J.card ∧
      (∀ v ∈ S1, (2 : 𝓞 K) ∉ v.asIdeal ∧ v.valuation K D = 1) ∧
      (∀ v ∈ J, ¬ IsLocSq v D ∧ Valued.v ((c v).1 + (c v).2) = WithZero.exp (-1)) ∧
      (∀ v ∈ S1, v ∉ J → ∃ m : ℤ, Even m ∧ Valued.v ((c v).1 + (c v).2) = WithZero.exp m) ∧
      ∀ a b : K, (∀ v ∈ S0 ∪ S1,
          (algebraMap K (v.adicCompletion K) a, algebraMap K (v.adicCompletion K) b) ∈
            regionU v 1 (c v).1 (c v).2 ∧
          (algebraMap K (v.adicCompletion K) a, algebraMap K (v.adicCompletion K) b) ∈
            regionU v D (c v).1 (c v).2) →
        (∀ v ∈ S0 ∪ S1,
          kummerImage (algebraMap K (v.adicCompletion K) (-2 * zA a b 1))
              (algebraMap K (v.adicCompletion K) (zA a b 1 ^ 2 - 4 * zB a b 1)) =
            phiCentre v 1 (c v).1 (c v).2 ∧
          kummerImage (algebraMap K (v.adicCompletion K) (-2 * zA a b D))
              (algebraMap K (v.adicCompletion K) (zA a b D ^ 2 - 4 * zB a b D)) =
            phiCentre v D (c v).1 (c v).2) ∧
        (∀ v ∈ J, (2 : 𝓞 K) ∉ v.asIdeal ∧ v.valuation K D = 1 ∧ ¬ IsLocSq v D ∧
          ∃ m : ℤ, Odd m ∧ v.valuation K (a + b) = WithZero.exp m) ∧
        (∀ v ∈ S1, v ∉ J → (2 : 𝓞 K) ∉ v.asIdeal ∧ v.valuation K D = 1 ∧
          ∃ m : ℤ, Even m ∧ v.valuation K (a + b) = WithZero.exp m) := by
  have hD0 : D ≠ 0 := fun h => hDns ⟨0, by rw [h]; ring⟩
  obtain ⟨S1o, J, c1, hS0o, hJo, hc1, hnd1, hf0, hJodd, hloc, hJval, hTval⟩ :=
    zywina_hf0 hMF S0 hdy hDns hD c0

  obtain ⟨S1', hdisj, hsurj⟩ := exists_surj_selmer hW (S0 ∪ S1o)
  have hS0' : ∀ v ∈ S1', v ∉ S0 := fun v hv h0 =>
    Finset.disjoint_left.1 hdisj (Finset.mem_union_left _ h0) hv
  have hS1o' : ∀ v ∈ S1', v ∉ S1o := fun v hv h0 =>
    Finset.disjoint_left.1 hdisj (Finset.mem_union_right _ h0) hv
  have h2' : ∀ v ∈ S1', (2 : 𝓞 K) ∉ v.asIdeal := fun v hv h => hS0' v hv (hdy v h)
  let c : ∀ v : HeightOneSpectrum (𝓞 K), v.adicCompletion K × v.adicCompletion K :=
    fun v => if v ∈ S1' then centre100 v else c1 v
  have hc' : ∀ v ∈ S1', c v = centre100 v := fun v hv => if_pos hv
  have hcn : ∀ v ∉ S1', c v = c1 v := fun v hv => if_neg hv
  have hodd : ∀ d : K, (∀ v ∈ S1', v.valuation K d = 1) → ∀ v ∈ S1',
      ∃ t : v.adicCompletion K, t ≠ 0 ∧ (∃ m : ℤ, Odd m ∧ Valued.v t = WithZero.exp m) ∧
        sqClass t ∈ phiCentre v d (c v).1 (c v).2 := by
    intro d hd v hv
    obtain ⟨hvβ, hΦ⟩ := phiCentre_centre100 v (h2' v hv) (hd v hv)
    refine ⟨_, fun h => by rw [h, map_zero] at hvβ; exact WithZero.zero_ne_coe hvβ,
      ⟨-1, by decide, hvβ⟩, ?_⟩
    rw [hc' v hv, hΦ]; exact Subgroup.subset_closure rfl
  have hg1 := lemma31g_of_surj S0 S1o S1' hdisj (fun v => phiCentre v 1 (c v).1 (c v).2) hsurj
    (hodd 1 fun v _ => by simp)
  have hgD := lemma31g_of_surj S0 S1o S1' hdisj (fun v => phiCentre v D (c v).1 (c v).2) hsurj
    (hodd D fun v hv => hD v (hS0' v hv))
  have heq : ∀ v ∈ S1', phiCentre v 1 (c v).1 (c v).2 = phiCentre v D (c v).1 (c v).2 :=
    fun v hv => by rw [hc' v hv]; exact phiCentre_centre100_indep v (h2' v hv) (hD v (hS0' v hv))
  have hf0' : ∏ v ∈ S0 ∪ S1o, Nat.card (phiCentre v 1 (c v).1 (c v).2) =
      ∏ v ∈ S0 ∪ S1o, Nat.card (phiCentre v D (c v).1 (c v).2) := by
    have hcc : ∀ v ∈ S0 ∪ S1o, c v = c1 v := fun v hv =>
      hcn v fun h => Finset.disjoint_left.1 hdisj hv h
    have e : ∀ d : K, ∏ v ∈ S0 ∪ S1o, Nat.card (phiCentre v d (c v).1 (c v).2) =
        ∏ v ∈ S0 ∪ S1o, Nat.card (phiCentre v d (c1 v).1 (c1 v).2) := fun d =>
      Finset.prod_congr rfl fun v hv => by rw [hcc v hv]
    rw [e, e]; exact hf0
  have hf := zywina_lemma31f S0 S1o S1' hdisj (fun v => phiCentre v 1 (c v).1 (c v).2)
    (fun v => phiCentre v D (c v).1 (c v).2) hf0' heq

  have hS0S1 : Disjoint S0 (S1o ∪ S1') :=
    Finset.disjoint_union_right.2 ⟨hS0o, Finset.disjoint_of_subset_left
      Finset.subset_union_left hdisj⟩
  have hcS0 : ∀ v ∈ S0, c v = c0 v := fun v hv => by
    rw [hcn v fun h => hS0' v h hv, hc1 v fun h => Finset.disjoint_left.1 hS0o hv h]
  have hnd : ∀ v ∈ S0 ∪ (S1o ∪ S1'),
      (c v).1 ≠ 0 ∧ (c v).1 + (c v).2 ≠ 0 ∧ (c v).1 - (c v).2 ≠ 0 := by
    intro v hv
    rcases Finset.mem_union.1 hv with h | h
    · rw [hcS0 v h]; exact hc0 v h
    rcases Finset.mem_union.1 h with h | h
    · rw [hcn v fun h' => hS1o' v h' h]; exact hnd1 v h
    · rw [hc' v h]; exact centre100_nondeg v
  have hJS1' : ∀ v ∈ J, v ∉ S1' := fun v hv h => hS1o' v h (hJo hv)
  have hloc' : ∀ v ∈ S1o ∪ S1', (2 : 𝓞 K) ∉ v.asIdeal ∧ v.valuation K D = 1 := by
    intro v hv
    rcases Finset.mem_union.1 hv with h | h
    · exact ⟨(hloc v h).1, (hloc v h).2.1⟩
    · exact ⟨h2' v h, hD v (hS0' v h)⟩
  have hJc : ∀ v ∈ J, Valued.v ((c v).1 + (c v).2) = WithZero.exp (-1) := fun v hv => by
    rw [hcn v (hJS1' v hv)]; exact hJval v hv
  have hev : ∀ v ∈ S1o ∪ S1', v ∉ J →
      ∃ m : ℤ, Even m ∧ Valued.v ((c v).1 + (c v).2) = WithZero.exp m := by
    intro v hv hvJ
    rcases Finset.mem_union.1 hv with h | h
    · rw [hcn v fun h' => hS1o' v h' h]; exact ⟨-2, by decide, hTval v h hvJ⟩
    · rw [hc' v h]; exact ⟨0, by decide, by rw [WithZero.exp_zero]; exact val_unif_add_one v⟩
  refine ⟨S1o ∪ S1', J, c, hS0S1, hJo.trans Finset.subset_union_left, hcS0, hnd,
    fun v hv => ⟨regionU_mem_nhds v 1 one_ne_zero (hnd v hv).1 (hnd v hv).2.1 (hnd v hv).2.2,
      regionU_mem_nhds v D hD0 (hnd v hv).1 (hnd v hv).2.1 (hnd v hv).2.2⟩,
    hg1, hgD, hf, hJodd, hloc', fun v hv => ⟨(hloc v (hJo hv)).2.2, hJc v hv⟩, hev, ?_⟩
  intro a b hU
  have hval : ∀ v ∈ S0 ∪ (S1o ∪ S1'), v.valuation K (a + b) = Valued.v ((c v).1 + (c v).2) :=
    fun v hv => (valuation_eq_of_mem_regionU v 1 (hU v hv).1).2.1
  have hmem : ∀ v ∈ S1o ∪ S1', v ∈ S0 ∪ (S1o ∪ S1') := fun v hv => Finset.mem_union_right _ hv
  refine ⟨fun v hv => ⟨kummerImage_eq_phiCentre v 1 (hU v hv).1,
    kummerImage_eq_phiCentre v D (hU v hv).2⟩, fun v hv => ?_, fun v hv hvJ => ?_⟩
  · have hv1 : v ∈ S1o ∪ S1' := Finset.mem_union_left _ (hJo hv)
    refine ⟨(hloc' v hv1).1, (hloc' v hv1).2, (hloc v (hJo hv)).2.2, -1, by decide, ?_⟩
    rw [hval v (hmem v hv1), hJc v hv]
  · obtain ⟨m, hm, hvm⟩ := hev v hv hvJ
    exact ⟨(hloc' v hv).1, (hloc' v hv).2, m, hm, by rw [hval v (hmem v hv), hvm]⟩

end Balance

end ManinKP.ZywinaBalance

end

-- ZywinaFinalLocal
section
namespace ManinKP.ZywinaFinal

open IsDedekindDomain NumberField ManinKP.ZywinaPhiHat ManinKP.ZywinaRegions

section Group

variable {G : Type*} [Group G]

theorem four_le_card_subgroup (H : Subgroup G) [Finite H] {a b : G} (ha : a ∈ H) (hb : b ∈ H)
    (h2 : ∀ c : G, c * c = 1) (ha1 : a ≠ 1) (hb1 : b ≠ 1) (hab : a * b ≠ 1) :
    4 ≤ Nat.card H := by
  classical
  have hne_ab : a ≠ b := by rintro rfl; exact hab (h2 a)
  have hne_b : b ≠ a * b := by
    intro e; apply ha1
    have : a * b = 1 * b := by rw [← e, one_mul]
    exact mul_right_cancel this
  have hne_a : a ≠ a * b := by
    intro e; apply hb1
    have : a * b = a * 1 := by rw [← e, mul_one]
    exact mul_left_cancel this
  let s : Finset G := {1, a, b, a * b}
  have hs : s.card = 4 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_pair hne_b]
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨hne_ab, hne_a⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨Ne.symm ha1, Ne.symm hb1, Ne.symm hab⟩
  have hsub : ∀ x ∈ s, x ∈ H := by
    intro x hx
    simp only [s, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact one_mem _
    · exact ha
    · exact hb
    · exact mul_mem ha hb
  have := Nat.card_le_card_of_injective (fun x : s => (⟨x.1, hsub x.1 x.2⟩ : H))
    (fun x y hxy => Subtype.ext (by have := congrArg Subtype.val hxy; exact this))
  rw [Nat.card_eq_fintype_card, Fintype.card_coe, hs] at this
  exact this

theorem two_le_card_subgroup (H : Subgroup G) [Finite H] {a : G} (ha : a ∈ H) (ha1 : a ≠ 1) :
    2 ≤ Nat.card H := by
  have : 1 < Nat.card H := by
    rw [Finite.one_lt_card_iff_nontrivial]
    exact ⟨⟨⟨a, ha⟩, 1, fun e => ha1 (congrArg Subtype.val e)⟩⟩
  omega

end Group

section Local

variable {K : Type*} [Field K] [NumberField K] (p : HeightOneSpectrum (𝓞 K))

theorem finite_sqCl_odd (hp2 : (2 : 𝓞 K) ∉ p.asIdeal) : Finite (SqCl (p.adicCompletion K)) :=
  Nat.finite_of_card_ne_zero (by rw [card_sqCl_odd p hp2]; norm_num)

theorem zywina_B' (a b d : K) : zA a b d ^ 2 - 4 * zB a b d = 8 * a * (a + b) ^ 3 * d ^ 2 := by
  simp only [zA, zB]; ring

theorem zywina_A' (a b d : K) : -2 * zA a b d = -8 * a * (a + b) * d := by
  simp only [zA]; ring

theorem two_le_finCard_of_odd (hp2 : (2 : 𝓞 K) ∉ p.asIdeal) {a b d : K} {m : ℤ} (hm : Odd m)
    (hB : p.valuation K (zA a b d ^ 2 - 4 * zB a b d) = WithZero.exp m) :
    2 ≤ finCard (-2 * zA a b d) (zA a b d ^ 2 - 4 * zB a b d) p := by
  haveI := finite_sqCl_odd p hp2
  set B := algebraMap K (p.adicCompletion K) (zA a b d ^ 2 - 4 * zB a b d)
  have hvB : Valued.v B = WithZero.exp m := by rw [val_algebraMap, hB]
  have hB0 : B ≠ 0 := fun h => by rw [h, map_zero] at hvB; exact WithZero.zero_ne_coe hvB
  unfold finCard
  refine two_le_card_subgroup _ (Subgroup.subset_closure (Or.inl rfl)) ?_
  rw [Ne, sqClass_eq_one_iff hB0]
  exact not_isSquare_of_val_exp hm hvB

theorem two_le_finCard_q₁ (hp2 : (2 : 𝓞 K) ∉ p.asIdeal) {a b d : K}
    (ha : p.valuation K a = WithZero.exp (-1)) (hab : p.valuation K (a + b) = 1)
    (hd : p.valuation K d = 1) :
    2 ≤ finCard (-2 * zA a b d) (zA a b d ^ 2 - 4 * zB a b d) p := by
  have h2 : p.valuation K (2 : K) = 1 := by
    rw [← val_algebraMap, map_ofNat]; exact TauHilbert.adicCompletion_val_two p hp2
  refine two_le_finCard_of_odd p hp2 (m := -1) ⟨-1, by norm_num⟩ ?_
  rw [zywina_B', show (8 : K) = 2 ^ 3 by norm_num]
  simp only [map_mul, map_pow, h2, ha, hab, hd, one_pow, one_mul, mul_one]

theorem two_le_finCard_q₂ (hp2 : (2 : 𝓞 K) ∉ p.asIdeal) {a b d : K}
    (ha : p.valuation K a = 1) (hab : p.valuation K (a + b) = WithZero.exp (-1))
    (hd : p.valuation K d = 1) :
    2 ≤ finCard (-2 * zA a b d) (zA a b d ^ 2 - 4 * zB a b d) p := by
  have h2 : p.valuation K (2 : K) = 1 := by
    rw [← val_algebraMap, map_ofNat]; exact TauHilbert.adicCompletion_val_two p hp2
  refine two_le_finCard_of_odd p hp2 (m := -3) ⟨-2, by norm_num⟩ ?_
  rw [zywina_B', show (8 : K) = 2 ^ 3 by norm_num]
  simp only [map_mul, map_pow, h2, ha, hab, hd, one_pow, one_mul, mul_one, ← WithZero.exp_nsmul]
  norm_num

theorem isSquare_of_isSquare_mul_sq' {F : Type*} [Field F] {x y : F} (hy : y ≠ 0)
    (h : IsSquare (x * y ^ 2)) : IsSquare x := by
  obtain ⟨c, hc⟩ := h
  exact ⟨c / y, by field_simp; linear_combination hc⟩

theorem four_le_finCard_q₂ (hp2 : (2 : 𝓞 K) ∉ p.asIdeal) {a b d : K}
    (ha : p.valuation K a = 1) (hab : p.valuation K (a + b) = WithZero.exp (-1))
    (hd : p.valuation K d = 1) (hdns : ¬ ZywinaSelmer.IsLocSq p d) :
    4 ≤ finCard (-2 * zA a b d) (zA a b d ^ 2 - 4 * zB a b d) p := by
  haveI := finite_sqCl_odd p hp2
  set ι := algebraMap K (p.adicCompletion K)
  have h2 : Valued.v (2 : p.adicCompletion K) = 1 := TauHilbert.adicCompletion_val_two p hp2
  have h8 : Valued.v (8 : p.adicCompletion K) = 1 := by
    rw [show (8 : p.adicCompletion K) = 2 ^ 3 by norm_num, map_pow, h2, one_pow]
  have h80 : (8 : p.adicCompletion K) ≠ 0 := fun h => by rw [h, map_zero] at h8; exact zero_ne_one h8
  set α := ι a
  set σ := ι (a + b)
  set δ := ι d
  have va : Valued.v α = 1 := by rw [val_algebraMap, ha]
  have vs : Valued.v σ = WithZero.exp (-1) := by rw [val_algebraMap, hab]
  have vd : Valued.v δ = 1 := by rw [val_algebraMap, hd]
  have hα0 : α ≠ 0 := fun h => by rw [h, map_zero] at va; exact zero_ne_one va
  have hσ0 : σ ≠ 0 := fun h => by rw [h, map_zero] at vs; exact WithZero.zero_ne_coe vs
  have hδ0 : δ ≠ 0 := fun h => by rw [h, map_zero] at vd; exact zero_ne_one vd
  set A := ι (-2 * zA a b d)
  set B := ι (zA a b d ^ 2 - 4 * zB a b d)
  have hA : A = -8 * α * σ * δ := by
    simp only [A, α, σ, δ, ι, zA, map_mul, map_neg, map_ofNat, map_add]; ring
  have hB : B = 8 * α * σ ^ 3 * δ ^ 2 := by
    simp only [B, α, σ, δ, ι, zA, zB, map_mul, map_sub, map_pow, map_ofNat, map_add]; ring
  have vσ1 : Valued.v σ < 1 := by rw [vs]; exact WithZero.exp_lt_exp.mpr (by norm_num)
  set c := (δ - 1) / (8 * α)
  have vc : Valued.v c ≤ 1 := by
    have h1 : Valued.v (δ - 1) ≤ 1 := by
      refine le_trans (Valuation.map_sub _ _ _) ?_
      rw [vd, map_one, max_self]
    rw [map_div₀, map_mul, h8, va, one_mul, div_one]; exact h1
  have vsc : Valued.v (σ * c) < 1 := by
    rw [map_mul]
    calc Valued.v σ * Valued.v c ≤ Valued.v σ * 1 := mul_le_mul' le_rfl vc
      _ = Valued.v σ := mul_one _
      _ < 1 := vσ1
  set t := 1 + σ * c
  have ht1 : Valued.v (t - 1) < 1 := by simp only [t, add_sub_cancel_left]; exact vsc
  have vt : Valued.v t = 1 := Valuation.map_one_add_of_lt _ vsc
  have ht0 : t ≠ 0 := fun h => by rw [h, map_zero] at vt; exact zero_ne_one vt
  have htsq : IsSquare t := TauHilbert.adicCompletion_isSquare_of_val_sub_one_lt p hp2 t ht1
  set x := 8 * α * σ * δ * t
  have hx0 : x ≠ 0 := by simp only [x]; exact mul_ne_zero (mul_ne_zero (mul_ne_zero
    (mul_ne_zero h80 hα0) hσ0) hδ0) ht0
  have vx : Valued.v x = WithZero.exp (-1) := by
    simp only [x, map_mul, h8, va, vs, vd, vt, one_mul, mul_one]

  set s₀ := 8 * α * σ ^ 2 * δ ^ 2
  have hs0 : s₀ ≠ 0 := by
    simp only [s₀]; exact mul_ne_zero (mul_ne_zero (mul_ne_zero h80 hα0) (pow_ne_zero 2 hσ0))
      (pow_ne_zero 2 hδ0)
  set W := 2 * δ - 1 + σ * c * (δ - 1)
  have vW : Valued.v W ≤ 1 := by
    have e1 : Valued.v (2 * δ - 1) ≤ 1 := by
      refine le_trans (Valuation.map_sub _ _ _) ?_
      rw [map_mul, h2, vd, one_mul, map_one, max_self]
    have e2 : Valued.v (σ * c * (δ - 1)) ≤ 1 := by
      rw [map_mul]
      have h1 : Valued.v (δ - 1) ≤ 1 := by
        refine le_trans (Valuation.map_sub _ _ _) ?_
        rw [vd, map_one, max_self]
      calc Valued.v (σ * c) * Valued.v (δ - 1) ≤ 1 * 1 := mul_le_mul' vsc.le h1
        _ = 1 := one_mul 1
    exact le_trans (Valuation.map_add _ _ _) (max_le e1 e2)
  set E := σ * c * W
  have vE : Valued.v E < 1 := by
    rw [map_mul]
    calc Valued.v (σ * c) * Valued.v W ≤ Valued.v (σ * c) * 1 := mul_le_mul' le_rfl vW
      _ = Valued.v (σ * c) := mul_one _
      _ < 1 := vsc
  have key : x ^ 3 + A * x ^ 2 + B * x - s₀ ^ 2 = 64 * α ^ 2 * σ ^ 4 * δ ^ 3 * E := by
    rw [hA, hB]; simp only [x, t, E, W, c, s₀]; field_simp; ring
  have vP : Valued.v (64 * α ^ 2 * σ ^ 4 * δ ^ 3) = Valued.v (s₀ ^ 2) := by
    have h64 : Valued.v (64 : p.adicCompletion K) = 1 := by
      rw [show (64 : p.adicCompletion K) = 2 ^ 6 by norm_num, map_pow, h2, one_pow]
    simp only [s₀, map_mul, map_pow, h64, h8, va, vd, one_pow, one_mul, mul_one]
    rw [← pow_mul]
  have hP0 : Valued.v (s₀ ^ 2) ≠ 0 := (Valuation.ne_zero_iff _).2 (pow_ne_zero 2 hs0)
  have hclose : Valued.v (x ^ 3 + A * x ^ 2 + B * x - s₀ ^ 2) < Valued.v (s₀ ^ 2) := by
    rw [key, map_mul, vP]
    calc Valued.v (s₀ ^ 2) * Valued.v E < Valued.v (s₀ ^ 2) * 1 :=
          mul_lt_mul_of_pos_left vE (zero_lt_iff.2 hP0)
      _ = Valued.v (s₀ ^ 2) := mul_one _
  obtain ⟨y, hy⟩ := isSquare_of_close p hp2 hs0 hclose
  have hmx : sqClass x ∈ kummerImage A B :=
    Subgroup.subset_closure (Or.inr ⟨x, y, hx0, by rw [hy, sq], rfl⟩)
  have hmB : sqClass B ∈ kummerImage A B := Subgroup.subset_closure (Or.inl rfl)
  have hB0 : B ≠ 0 := by
    rw [hB]; exact mul_ne_zero (mul_ne_zero (mul_ne_zero h80 hα0) (pow_ne_zero 3 hσ0))
      (pow_ne_zero 2 hδ0)
  have vB : Valued.v B = WithZero.exp (-3) := by
    rw [hB]; simp only [map_mul, map_pow, h8, va, vs, vd, one_pow, one_mul, mul_one,
      ← WithZero.exp_nsmul]; norm_num
  unfold finCard
  change 4 ≤ Nat.card (kummerImage A B)
  refine four_le_card_subgroup _ hmB hmx sqClass_mul_self ?_ ?_ ?_
  · rw [Ne, sqClass_eq_one_iff hB0]; exact not_isSquare_of_val_exp ⟨-2, by norm_num⟩ vB
  · rw [Ne, sqClass_eq_one_iff hx0]; exact not_isSquare_of_val_exp ⟨-1, by norm_num⟩ vx
  · rw [← sqClass_mul hB0 hx0, Ne, sqClass_eq_one_iff (mul_ne_zero hB0 hx0)]
    intro hsq
    have h1 : IsSquare (δ * t) := by
      refine isSquare_of_isSquare_mul_sq' (y := 8 * α * σ ^ 2 * δ)
        (mul_ne_zero (mul_ne_zero (mul_ne_zero h80 hα0) (pow_ne_zero 2 hσ0)) hδ0) ?_
      convert hsq using 1; rw [hB]; simp only [x]; ring
    apply hdns
    obtain ⟨r, hr⟩ := h1
    obtain ⟨u, hu⟩ := htsq
    have hu0 : u ≠ 0 := by rintro rfl; exact ht0 (by rw [hu, mul_zero])
    exact ⟨r / u, by field_simp; rw [sq r, ← hr, hu]; ring⟩

end Local

end ManinKP.ZywinaFinal

end

-- ZywinaPhiHatIneq
section
section

namespace ManinKP.ZywinaFinal

open WeierstrassCurve WeierstrassCurve.Affine IsDedekindDomain NumberField
open ManinKP ManinKP.ZywinaPhiHat ManinKP.ZywinaRegions

section Abstract

variable {G : Type*} [AddGroup G] {M : Type*} [CommGroup M]

theorem card_quot_eq_card_range (f : G →+ Additive M) (H : AddSubgroup G) (hker : f.ker = H) :
    Nat.card (G ⧸ H) = Nat.card f.range := by
  subst hker
  exact Nat.card_congr (QuotientAddGroup.quotientKerEquivRange f).toEquiv

noncomputable def rangeToSub (f : G →+ Additive M) (S : Subgroup M)
    (hS : ∀ g, Additive.toMul (f g) ∈ S) : f.range → S :=
  fun z => ⟨Additive.toMul z.1, by obtain ⟨g, hg⟩ := z.2; rw [← hg]; exact hS g⟩

theorem rangeToSub_injective (f : G →+ Additive M) (S : Subgroup M)
    (hS : ∀ g, Additive.toMul (f g) ∈ S) : Function.Injective (rangeToSub f S hS) := by
  intro a b hab
  apply Subtype.ext
  have := congrArg Subtype.val hab
  simpa [rangeToSub] using this

theorem finite_range_of_sub (f : G →+ Additive M) (S : Subgroup M) [Finite S]
    (hS : ∀ g, Additive.toMul (f g) ∈ S) : Finite f.range :=
  Finite.of_injective _ (rangeToSub_injective f S hS)

theorem card_range_le_of_sub (f : G →+ Additive M) (S : Subgroup M) [Finite S]
    (hS : ∀ g, Additive.toMul (f g) ∈ S) : Nat.card f.range ≤ Nat.card S :=
  Nat.card_le_card_of_injective _ (rangeToSub_injective f S hS)

theorem finite_of_card_eq {α : Type*} {n : ℕ} (hn : n ≠ 0) (h : Nat.card α = n) : Finite α :=
  Nat.finite_of_card_ne_zero (h ▸ hn)

theorem card_quot_le_of_sub (f : G →+ Additive M) (H : AddSubgroup G) (hker : f.ker = H)
    (S : Subgroup M) [Finite S] (hS : ∀ g, Additive.toMul (f g) ∈ S) :
    Nat.card (G ⧸ H) ≤ Nat.card S := by
  rw [card_quot_eq_card_range f H hker]; exact card_range_le_of_sub f S hS

theorem finite_quot_of_sub (f : G →+ Additive M) (H : AddSubgroup G) (hker : f.ker = H)
    (S : Subgroup M) [Finite S] (hS : ∀ g, Additive.toMul (f g) ∈ S) : Finite (G ⧸ H) := by
  subst hker
  haveI := finite_range_of_sub f S hS
  exact Finite.of_equiv _ (QuotientAddGroup.quotientKerEquivRange f).toEquiv.symm

theorem one_lt_card_quot {G : Type*} [AddCommGroup G] (H : AddSubgroup G) [Finite (G ⧸ H)]
    {g : G} (hg : g ∉ H) :
    1 < Nat.card (G ⧸ H) := by
  rw [Finite.one_lt_card_iff_nontrivial]
  refine ⟨⟨(g : G ⧸ H), 0, fun e => hg ?_⟩⟩
  exact (QuotientAddGroup.eq_zero_iff g).mp e

theorem four_le_card_of_mem (S : AddSubgroup (Additive M)) [Finite S] {a b : Additive M}
    (ha : a ∈ S) (hb : b ∈ S) (h2 : ∀ c : Additive M, c + c = 0) (ha0 : a ≠ 0) (hb0 : b ≠ 0)
    (hab : a + b ≠ 0) : 4 ≤ Nat.card S := by
  classical
  have hne_ab : a ≠ b := by rintro rfl; exact hab (h2 a)
  have hne_b : b ≠ a + b := by
    intro e; apply ha0
    have : a + b = 0 + b := by rw [← e, zero_add]
    exact add_right_cancel this
  have hne_a : a ≠ a + b := by
    intro e; apply hb0
    have : a + b = a + 0 := by rw [← e, add_zero]
    exact add_left_cancel this
  let s : Finset (Additive M) := {0, a, b, a + b}
  have hs : s.card = 4 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_pair hne_b]
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨hne_ab, hne_a⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨Ne.symm ha0, Ne.symm hb0, Ne.symm hab⟩
  have hsub : ∀ x ∈ s, x ∈ S := by
    intro x hx
    simp only [s, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact zero_mem _
    · exact ha
    · exact hb
    · exact add_mem ha hb
  have := Nat.card_le_card_of_injective (fun x : s => (⟨x.1, hsub x.1 x.2⟩ : S))
    (fun x y hxy => Subtype.ext (by have := congrArg Subtype.val hxy; exact this))
  rw [Nat.card_eq_fintype_card, Fintype.card_coe, hs] at this
  exact this

theorem four_le_card_quot (f : G →+ Additive M) (H : AddSubgroup G) (hker : f.ker = H)
    (S : Subgroup M) [Finite S] (hS : ∀ g, Additive.toMul (f g) ∈ S)
    (h2 : ∀ c : Additive M, c + c = 0) (g₁ g₂ : G) (h1 : f g₁ ≠ 0) (h2' : f g₂ ≠ 0)
    (h12 : f g₁ + f g₂ ≠ 0) : 4 ≤ Nat.card (G ⧸ H) := by
  rw [card_quot_eq_card_range f H hker]
  haveI := finite_range_of_sub f S hS
  exact four_le_card_of_mem _ ⟨g₁, rfl⟩ ⟨g₂, rfl⟩ h2 h1 h2' h12

end Abstract

section Glue

variable {K : Type*} [Field K] [NumberField K] [DecidableEq K]

theorem toMul_ofMul_mk_eq_sqClass {x : K} (hx : x ≠ 0) :
    Additive.toMul (Additive.ofMul (QuotientGroup.mk (Units.mk0 x hx) :
      Kˣ ⧸ (powMonoidHom 2 : Kˣ →* Kˣ).range)) = sqClass x := by
  rw [toMul_ofMul, sqClass_of_ne hx]

theorem isoKummer_mem_selPhi {α β : K} (h : β * (α ^ 2 - 4 * β) ≠ 0)
    (P : (isoCurve' α β).toAffine.Point) :
    Additive.toMul (isoKummer α β h P) ∈ selPhi α β := by
  haveI : (isoCurve (-2 * α) (α ^ 2 - 4 * β)).IsElliptic := isoCurve_isElliptic (iso_disc' h)
  have hB' : α ^ 2 - 4 * β ≠ 0 := right_ne_zero_of_mul h
  rcases P with _ | ⟨X, Y, hQ⟩
  · change Additive.toMul (isoKummer α β h 0) ∈ _
    rw [map_zero, toMul_zero]; exact one_mem _
  have he' := iso_equation_iff.mp
    (hQ.1 : (isoCurve (-2 * α) (α ^ 2 - 4 * β)).toAffine.Equation X Y)
  by_cases hX : X = 0
  · subst hX
    have e : isoKummer α β h (Point.some 0 Y hQ) =
        Additive.ofMul (QuotientGroup.mk (Units.mk0 _ hB')) :=
      kummer_some_zero (A := -2 * α) (B := α ^ 2 - 4 * β) (y := Y) hQ hB'
    rw [e, toMul_ofMul_mk_eq_sqClass]
    exact sqClass_const_mem_selPhiHat (-2 * α) (α ^ 2 - 4 * β)
  · have e : isoKummer α β h (Point.some X Y hQ) =
        Additive.ofMul (QuotientGroup.mk (Units.mk0 _ hX)) :=
      kummer_some (A := -2 * α) (B := α ^ 2 - 4 * β) hQ hX
    rw [e, toMul_ofMul_mk_eq_sqClass]
    exact sqClass_mem_selPhiHat (-2 * α) (α ^ 2 - 4 * β) X Y hX he'

theorem kummer_mem_selPhiHat {α β : K} [(isoCurve α β).IsElliptic] (hB : β ≠ 0)
    (P : (isoCurve α β).toAffine.Point) :
    Additive.toMul (kummer α β P) ∈ selPhiHat α β := by
  rcases P with _ | ⟨x, y, hxy⟩
  · change Additive.toMul (kummer α β 0) ∈ _
    rw [map_zero, toMul_zero]; exact one_mem _
  have he := iso_equation_iff.mp hxy.1
  by_cases hx : x = 0
  · subst hx
    rw [kummer_some_zero hxy hB, toMul_ofMul_mk_eq_sqClass]
    exact sqClass_const_mem_selPhiHat α β
  · rw [kummer_some hxy hx, toMul_ofMul_mk_eq_sqClass]
    exact sqClass_mem_selPhiHat α β x y hx he

end Glue

section DualKernel

variable {K : Type*} [Field K] [CharZero K] [DecidableEq K] {α β : K}

theorem phiHat_formula_nonsingular [(isoCurve α β).IsElliptic] {X Y : K} (hX : X ≠ 0)
    (he' : Y ^ 2 = X ^ 3 + -2 * α * X ^ 2 + (α ^ 2 - 4 * β) * X) :
    (isoCurve α β).toAffine.Nonsingular (Y ^ 2 / (4 * X ^ 2))
      (Y * (α ^ 2 - 4 * β - X ^ 2) / (8 * X ^ 2)) := by
  refine equation_iff_nonsingular.mp (iso_equation_iff.mpr ?_)
  rw [div_pow, mul_pow, div_pow, he']
  field_simp
  ring

theorem phiHat_some' (h : β * (α ^ 2 - 4 * β) ≠ 0) {X Y : K}
    (hQ : (isoCurve' α β).toAffine.Nonsingular X Y) (hX : X ≠ 0) :
    haveI := isoCurve_isElliptic h
    ∃ hns : (isoCurve α β).toAffine.Nonsingular (Y ^ 2 / (4 * X ^ 2))
        (Y * (α ^ 2 - 4 * β - X ^ 2) / (8 * X ^ 2)),
      phiHat α β h (.some X Y hQ) = .some _ _ hns := by
  haveI := isoCurve_isElliptic h
  have he' := iso_equation_iff.mp
    (hQ.1 : (isoCurve (-2 * α) (α ^ 2 - 4 * β)).toAffine.Equation X Y)
  exact ⟨phiHat_formula_nonsingular hX he', phiHat_some h hQ hX _ rfl rfl⟩

theorem ker_kummer_eq_range_phiHat (h : β * (α ^ 2 - 4 * β) ≠ 0) :
    haveI := isoCurve_isElliptic h
    (kummer α β).ker = (phiHat α β h).range := by
  haveI := isoCurve_isElliptic h
  haveI : (isoCurve (-2 * α) (α ^ 2 - 4 * β)).IsElliptic := isoCurve_isElliptic (iso_disc' h)
  haveI : (isoCurve' α β).IsElliptic := isoCurve'_isElliptic h
  have hB : β ≠ 0 := left_ne_zero_of_mul h
  have hB' : α ^ 2 - 4 * β ≠ 0 := right_ne_zero_of_mul h

  have hzero : ∀ (Y : K) (hQ : (isoCurve' α β).toAffine.Nonsingular 0 Y),
      phiHat α β h (Point.some 0 Y hQ) = 0 := by
    intro Y hQ
    have he' := iso_equation_iff.mp
      (hQ.1 : (isoCurve (-2 * α) (α ^ 2 - 4 * β)).toAffine.Equation 0 Y)
    have hY : Y = 0 := by
      have : Y ^ 2 = 0 := by rw [he']; ring
      exact (pow_eq_zero_iff (n := 2) (by norm_num)).mp this
    subst hY
    exact (phiHat_eq_zero_iff h _).mpr (Or.inr (Point.some_eq_some _ rfl rfl))
  ext Q
  rw [AddMonoidHom.mem_ker, AddMonoidHom.mem_range]
  rcases Q with _ | ⟨x, y, hxy⟩
  · exact ⟨fun _ => ⟨0, map_zero _⟩, fun _ => map_zero _⟩
  have he := iso_equation_iff.mp hxy.1
  by_cases hx : x = 0
  · subst hx
    have hy : y = 0 := by
      have : y ^ 2 = 0 := by rw [he]; ring
      exact (pow_eq_zero_iff (n := 2) (by norm_num)).mp this
    subst hy
    rw [kummer_some_zero hxy hB, ofMul_mk_eq_zero_iff, Units.val_mk0]
    constructor
    · rintro ⟨s, hs⟩
      have hX : α + 2 * s ≠ 0 := by
        intro h0
        apply hB'
        have : α = -(2 * s) := by linear_combination h0
        rw [this, hs]; ring
      have hQ : (isoCurve' α β).toAffine.Nonsingular (α + 2 * s) 0 :=
        equation_iff_nonsingular.mp ((iso_equation_iff (A := -2 * α) (B := α ^ 2 - 4 * β)).mpr
          (by rw [hs]; ring))
      exact ⟨Point.some _ _ hQ, phiHat_some h hQ hX hxy (by ring) (by ring)⟩
    · rintro ⟨P, hP⟩
      rcases P with _ | ⟨X, Y, hQ⟩
      · exact absurd (hP.symm.trans (map_zero _)) (Point.some_ne_zero _)
      have he' := iso_equation_iff.mp
        (hQ.1 : (isoCurve (-2 * α) (α ^ 2 - 4 * β)).toAffine.Equation X Y)
      by_cases hX : X = 0
      · subst hX
        exact absurd (hP.symm.trans (hzero Y hQ)) (Point.some_ne_zero _)
      obtain ⟨hns, hval⟩ := phiHat_some' h hQ hX
      rw [hval, Point.some.injEq] at hP
      have hY : Y = 0 := by
        have h1 := hP.1
        rw [div_eq_zero_iff] at h1
        rcases h1 with h1 | h1
        · exact (pow_eq_zero_iff (n := 2) (by norm_num)).mp h1
        · exact absurd h1 (mul_ne_zero (by norm_num) (pow_ne_zero 2 hX))
      subst hY
      have hq : X * ((X - α) ^ 2 - 4 * β) = 0 := by linear_combination -he'
      have hq' : (X - α) ^ 2 - 4 * β = 0 := (mul_eq_zero.mp hq).resolve_left hX
      exact ⟨(X - α) / 2, by linear_combination -hq' / 4⟩
  · rw [kummer_some hxy hx, ofMul_mk_eq_zero_iff, Units.val_mk0]
    constructor
    · rintro ⟨u, rfl⟩
      have hu : u ≠ 0 := by rintro rfl; exact hx (mul_zero 0)
      obtain ⟨w, rfl⟩ : ∃ w, y = u * w := ⟨y / u, by field_simp⟩
      have hβ : β = w ^ 2 - u ^ 4 - α * u ^ 2 := by
        have : u ^ 2 * (β - (w ^ 2 - u ^ 4 - α * u ^ 2)) = 0 := by linear_combination -he
        exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left (pow_ne_zero 2 hu))
      have hX : 2 * u ^ 2 + α - 2 * w ≠ 0 := by
        intro h0
        apply hB'
        have : α = 2 * w - 2 * u ^ 2 := by linear_combination h0
        rw [hβ, this]; ring
      have hQ : (isoCurve' α β).toAffine.Nonsingular (2 * u ^ 2 + α - 2 * w)
          (2 * u * (2 * u ^ 2 + α - 2 * w)) :=
        equation_iff_nonsingular.mp ((iso_equation_iff (A := -2 * α) (B := α ^ 2 - 4 * β)).mpr
          (by rw [hβ]; ring))
      refine ⟨Point.some _ _ hQ, phiHat_some h hQ hX hxy ?_ ?_⟩
      · rw [eq_div_iff (mul_ne_zero (by norm_num) (pow_ne_zero 2 hX))]; ring
      · rw [eq_div_iff (mul_ne_zero (by norm_num) (pow_ne_zero 2 hX)), hβ]; ring
    · rintro ⟨P, hP⟩
      rcases P with _ | ⟨X, Y, hQ⟩
      · exact absurd (hP.symm.trans (map_zero _)) (Point.some_ne_zero _)
      by_cases hX : X = 0
      · subst hX
        exact absurd (hP.symm.trans (hzero Y hQ)) (Point.some_ne_zero _)
      obtain ⟨hns, hval⟩ := phiHat_some' h hQ hX
      rw [hval, Point.some.injEq] at hP
      exact ⟨Y / (2 * X), by rw [← hP.1]; field_simp; ring⟩

end DualKernel

section Counts

variable {K : Type*} [Field K] [NumberField K] [DecidableEq K] {α β : K}

theorem add_self_sqCl (c : Additive (Kˣ ⧸ (powMonoidHom 2 : Kˣ →* Kˣ).range)) : c + c = 0 := by
  show Additive.ofMul (Additive.toMul c * Additive.toMul c) = 0
  rw [sqClass_mul_self]; rfl

set_option maxHeartbeats 1600000 in

theorem card_quot_phi_eq_two (h : β * (α ^ 2 - 4 * β) ≠ 0)
    (hroot : ∀ x : K, x ^ 2 + α * x + β ≠ 0) (hS : Nat.card (selPhi α β) = 2) :
    Nat.card ((isoCurve' α β).toAffine.Point ⧸ (phi α β h).range) = 2 := by
  haveI : (isoCurve (-2 * α) (α ^ 2 - 4 * β)).IsElliptic := isoCurve_isElliptic (iso_disc' h)
  haveI : Finite (selPhi α β) := finite_of_card_eq two_ne_zero hS
  have hle := card_quot_le_of_sub (G := (isoCurve' α β).toAffine.Point)
    (M := Kˣ ⧸ (powMonoidHom 2 : Kˣ →* Kˣ).range) (isoKummer α β h) (phi α β h).range
    (ker_isoKummer h) (selPhi α β) (isoKummer_mem_selPhi h)
  haveI := finite_quot_of_sub (G := (isoCurve' α β).toAffine.Point)
    (M := Kˣ ⧸ (powMonoidHom 2 : Kˣ →* Kˣ).range) (isoKummer α β h) (phi α β h).range
    (ker_isoKummer h) (selPhi α β) (isoKummer_mem_selPhi h)
  have h1 := one_lt_card_quot (phi α β h).range (isoT'_not_mem_range h hroot)
  rw [hS] at hle
  omega

set_option maxHeartbeats 1600000 in

theorem card_quot_phiHat_le (h : β * (α ^ 2 - 4 * β) ≠ 0) [Finite (selPhiHat α β)] :
    Nat.card ((isoCurve α β).toAffine.Point ⧸ (phiHat α β h).range) ≤
      Nat.card (selPhiHat α β) := by
  haveI := isoCurve_isElliptic h
  exact card_quot_le_of_sub (G := (isoCurve α β).toAffine.Point)
    (M := Kˣ ⧸ (powMonoidHom 2 : Kˣ →* Kˣ).range) (kummer α β) (phiHat α β h).range
    (ker_kummer_eq_range_phiHat h) (selPhiHat α β) (kummer_mem_selPhiHat (left_ne_zero_of_mul h))

theorem four_le_card_quot_phiHat (h : β * (α ^ 2 - 4 * β) ≠ 0) [Finite (selPhiHat α β)]
    {x₁ y₁ : K} (hx₁ : x₁ ≠ 0) (he₁ : y₁ ^ 2 = x₁ ^ 3 + α * x₁ ^ 2 + β * x₁)
    (hβ : ¬ IsSquare β) (hx : ¬ IsSquare x₁) (hβx : ¬ IsSquare (β * x₁)) :
    4 ≤ Nat.card ((isoCurve α β).toAffine.Point ⧸ (phiHat α β h).range) := by
  haveI := isoCurve_isElliptic h
  have hB : β ≠ 0 := left_ne_zero_of_mul h
  have hP : (isoCurve α β).toAffine.Nonsingular x₁ y₁ :=
    equation_iff_nonsingular.mp (iso_equation_iff.mpr he₁)
  have eT : kummer α β (isoT α β) = Additive.ofMul (sqClass β) := by
    rw [isoT, kummer_some_zero _ hB, sqClass_of_ne hB]
  have eP : kummer α β (Point.some x₁ y₁ hP) = Additive.ofMul (sqClass x₁) := by
    rw [kummer_some hP hx₁, sqClass_of_ne hx₁]
  refine four_le_card_quot (G := (isoCurve α β).toAffine.Point)
    (M := Kˣ ⧸ (powMonoidHom 2 : Kˣ →* Kˣ).range) (kummer α β) (phiHat α β h).range
    (ker_kummer_eq_range_phiHat h) (selPhiHat α β) (kummer_mem_selPhiHat hB) add_self_sqCl
    (isoT α β) (Point.some x₁ y₁ hP) ?_ ?_ ?_
  · rw [eT]; intro e
    exact hβ ((sqClass_eq_one_iff hB).mp (congrArg Additive.toMul e))
  · rw [eP]; intro e
    exact hx ((sqClass_eq_one_iff hx₁).mp (congrArg Additive.toMul e))
  · rw [eT, eP]; intro e
    apply hβx
    rw [← sqClass_eq_one_iff (mul_ne_zero hB hx₁), sqClass_mul hB hx₁]
    exact congrArg Additive.toMul e

theorem nat_log_two_two : Nat.log 2 2 = 1 := by
  simpa using Nat.log_pow (b := 2) one_lt_two 1

theorem nat_log_two_four : Nat.log 2 4 = 2 := by
  simpa using Nat.log_pow (b := 2) one_lt_two 2

theorem finrank_eq_one_of_selmer (h : β * (α ^ 2 - 4 * β) ≠ 0)
    (hroot : ∀ x : K, x ^ 2 + α * x + β ≠ 0) (hφ : Nat.card (selPhi α β) = 2)
    (hψ : Nat.card (selPhiHat α β) = 4)
    {x₁ y₁ : K} (hx₁ : x₁ ≠ 0) (he₁ : y₁ ^ 2 = x₁ ^ 3 + α * x₁ ^ 2 + β * x₁)
    (hβ : ¬ IsSquare β) (hx : ¬ IsSquare x₁) (hβx : ¬ IsSquare (β * x₁)) :
    Module.finrank ℤ (isoCurve α β).toAffine.Point = 1 := by
  haveI : Finite (selPhiHat α β) := finite_of_card_eq (by norm_num) hψ
  have e := rank_add_two_eq h hroot
  have h4 : Nat.card ((isoCurve α β).toAffine.Point ⧸ (phiHat α β h).range) = 4 :=
    le_antisymm (hψ ▸ card_quot_phiHat_le h) (four_le_card_quot_phiHat h hx₁ he₁ hβ hx hβx)
  rw [card_quot_phi_eq_two h hroot hφ, h4, nat_log_two_two, nat_log_two_four] at e
  omega

theorem finrank_eq_zero_of_selmer (h : β * (α ^ 2 - 4 * β) ≠ 0)
    (hroot : ∀ x : K, x ^ 2 + α * x + β ≠ 0) (hφ : Nat.card (selPhi α β) = 2)
    (hψ : Nat.card (selPhiHat α β) = 2) :
    Module.finrank ℤ (isoCurve α β).toAffine.Point = 0 := by
  haveI : Finite (selPhiHat α β) := finite_of_card_eq (by norm_num) hψ
  have e := rank_add_two_eq h hroot
  have hle : Nat.log 2 (Nat.card ((isoCurve α β).toAffine.Point ⧸ (phiHat α β h).range)) ≤ 1 :=
    nat_log_two_two ▸ Nat.log_mono_right (hψ ▸ card_quot_phiHat_le h)
  rw [card_quot_phi_eq_two h hroot hφ, nat_log_two_two] at e
  omega

end Counts

section Zywina

variable {K : Type} [Field K] [NumberField K] [DecidableEq K]

theorem zywina_noRoot {a b d : K} (hab : a * b * (a + b) * (a - b) ≠ 0) (hd : d ≠ 0)
    (hns : ¬ IsSquare (2 * a * (a + b))) :
    ∀ x : K, x ^ 2 + zA a b d * x + zB a b d ≠ 0 := by
  intro x hx
  have hp : a + b ≠ 0 := fun h => hab (by rw [h]; ring)
  apply hns
  refine isSquare_of_isSquare_mul_sq (y := 2 * (a + b) * d) (by simp [hp, hd]) ⟨2 * x + zA a b d, ?_⟩
  simp only [zA, zB] at hx ⊢
  linear_combination (-4) * hx

theorem zywina_index_of_selmer {a b D : K} (hab : a * b * (a + b) * (a - b) ≠ 0) (hD : D ≠ 0)
    (hnsP : ¬ IsSquare (2 * a * (a + b))) (hnsM : ¬ IsSquare (2 * a * (a - b)))
    (hnsn : ¬ IsSquare (-2 * a * (a + b)))
    (hnsp : ¬ IsSquare (2 * a * (a - b) * (-2 * a * (a + b))))
    (hφ1 : Nat.card (selPhi (zA a b 1) (zB a b 1)) = 2)
    (hφD : Nat.card (selPhi (zA a b D) (zB a b D)) = 2)
    (hψ1 : Nat.card (selPhiHat (zA a b 1) (zB a b 1)) = 4)
    (hψD : Nat.card (selPhiHat (zA a b D) (zB a b D)) = 2) :
    (nsmulAddMonoidHom (α := (zywinaCurve a b 1).toAffine.Point) 2).range.index = 4 ∧
      (nsmulAddMonoidHom (α := (zywinaCurve a b D).toAffine.Point) 2).range.index = 2 := by
  have ha : a ≠ 0 := fun h => hab (by rw [h]; ring)
  have hp : a + b ≠ 0 := fun h => hab (by rw [h]; ring)
  have hp2 : (a + b) ^ 2 ≠ 0 := pow_ne_zero 2 hp
  have r1 : Module.finrank ℤ (zywinaCurve a b 1).toAffine.Point = 1 := by
    refine finrank_eq_one_of_selmer (zywina_nondeg hab one_ne_zero)
      (zywina_noRoot hab one_ne_zero hnsP) hφ1 hψ1
      (x₁ := -2 * a * (a + b)) (y₁ := 2 * a * (a + b) ^ 2)
      (by have : (-2 : K) ≠ 0 := by norm_num
          exact mul_ne_zero (mul_ne_zero this ha) hp) (zywina_P1_on_curve a b) ?_ hnsn ?_
    · intro hsq; apply hnsM
      refine isSquare_of_isSquare_mul_sq (y := a + b) hp ?_
      convert hsq using 1; (try simp only [zB]); ring
    · intro hsq; apply hnsp
      refine isSquare_of_isSquare_mul_sq (y := a + b) hp ?_
      convert hsq using 1; (try simp only [zB]); ring
  have rD : Module.finrank ℤ (zywinaCurve a b D).toAffine.Point = 0 :=
    finrank_eq_zero_of_selmer (zywina_nondeg hab hD) (zywina_noRoot hab hD hnsP) hφD hψD
  haveI := zywinaCurve_isElliptic hab one_ne_zero
  haveI := zywinaCurve_isElliptic hab hD
  haveI : (zywinaCurve a b 1).toAffine.IsCharNeTwoNF := ⟨rfl, rfl⟩
  haveI : (zywinaCurve a b D).toAffine.IsCharNeTwoNF := ⟨rfl, rfl⟩
  constructor
  · rw [index_two_eq_of_card_ker_two _ (zywinaCurve_card_ker_two hab one_ne_zero hnsP), r1]
    norm_num
  · rw [index_two_eq_of_card_ker_two _ (zywinaCurve_card_ker_two hab hD hnsP), rD]
    norm_num

end Zywina

end ManinKP.ZywinaFinal

end

section

open WeierstrassCurve WeierstrassCurve.Affine IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
  NumberField

namespace ManinKP.ZywinaFinal

open ManinKP ManinKP.ZywinaPhiHat ManinKP.ZywinaRegions ManinKP.ZywinaCount ManinKP.ZywinaSelmer

def ZywinaSelmerCounts : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K] (D : K), ¬ IsSquare D →
    ∃ (S : Finset (HeightOneSpectrum (𝓞 K))) (a₀ b₀ : HeightOneSpectrum (𝓞 K) → K) (N : ℕ),
      IsUnit (2 : (S : Set (HeightOneSpectrum (𝓞 K))).integer K) ∧
      ∀ a b : (S : Set (HeightOneSpectrum (𝓞 K))).integer K,
        PrimeAP3Triple (S : Set (HeightOneSpectrum (𝓞 K))) a b →
        (∀ p ∈ S, InAdicBall p (a₀ p) (a : K) N ∧ InAdicBall p (b₀ p) (b : K) N) →
        (∀ (w : InfinitePlace K) (hw : w.IsReal),
          0 < InfinitePlace.embedding_of_isReal hw (a : K) ∧
            InfinitePlace.embedding_of_isReal hw (a : K) <
              InfinitePlace.embedding_of_isReal hw (b : K)) →
        Nat.card (selPhi (zA (a : K) (b : K) 1) (zB (a : K) (b : K) 1)) = 2 ∧
        Nat.card (selPhi (zA (a : K) (b : K) D) (zB (a : K) (b : K) D)) = 2 ∧
        Nat.card (selPhiHat (zA (a : K) (b : K) 1) (zB (a : K) (b : K) 1)) = 4 ∧
        Nat.card (selPhiHat (zA (a : K) (b : K) D) (zB (a : K) (b : K) D)) = 2

theorem twoDescentCounts_of_selmerCounts (h : ZywinaSelmerCounts) : ZywinaTwoDescentCounts := by
  intro K _ _ _ D hD
  obtain ⟨S, a₀, b₀, N, h2, hS⟩ := h K D hD
  refine ⟨S, a₀, b₀, N, h2, fun a b hP hball hreal => ?_⟩
  obtain ⟨c1, cD, d1, dD⟩ := hS a b hP hball hreal
  have hZ := hP.zywinaPrimeData h2
  have hD0 : D ≠ 0 := by rintro rfl; exact hD ⟨0, by ring⟩
  exact zywina_index_of_selmer hP.coe_ne_zero hD0 hZ.not_isSquare_two_a_plus
    hZ.not_isSquare_two_a_minus hZ.not_isSquare_neg_two_a_plus hZ.not_isSquare_prod c1 cD d1 dD

theorem zywina_lemma33_wired {K : Type} [Field K] [NumberField K]
    [DecidableEq (HeightOneSpectrum (𝓞 K))]
    (hR : RayClassPrimes) (hQR : QuadraticReciprocityK) (hDy : DyadicSquareClassCount)
    (S0 S1 : Finset (HeightOneSpectrum (𝓞 K))) (hdisj : Disjoint S0 S1) {D : K} (hD0 : D ≠ 0)
    (hdy : ∀ v : HeightOneSpectrum (𝓞 K), (2 : 𝓞 K) ∈ v.asIdeal → v ∈ S0)
    (hD : ∀ v ∉ S0, v.valuation K D = 1)
    (hPID : ∀ T : Finset (HeightOneSpectrum (𝓞 K)), S0 ⊆ T →
      Subsingleton (ClassGroup ((T : Set (HeightOneSpectrum (𝓞 K))).integer K)))
    (Φ₁ Φ_D : ∀ v : HeightOneSpectrum (𝓞 K), Subgroup (SqCl (v.adicCompletion K)))
    (hg₁ : Lemma31g S0 S1 Φ₁) (hg_D : Lemma31g S0 S1 Φ_D)
    (hf : ∏ v ∈ S0 ∪ S1, Nat.card (Φ₁ v) = ∏ v ∈ S0 ∪ S1, Nat.card (Φ_D v))
    (F : Finset (HeightOneSpectrum (𝓞 K))) :
    ∃ (S2 : Finset (HeightOneSpectrum (𝓞 K))) (π₁ : 𝓞 K) (p₁ : HeightOneSpectrum (𝓞 K)) (n : ℕ),
      Disjoint (S0 ∪ S1) S2 ∧ (∀ p ∈ S2, p ∉ F) ∧
      (∀ p ∈ S2, ∃ π : 𝓞 K, p.asIdeal = Ideal.span {π}) ∧ (∀ p ∈ S2, IsLocSq p D) ∧
      p₁ ∈ S2 ∧ p₁.asIdeal = Ideal.span {π₁} ∧ (∀ v ∈ S0 ∪ S1, IsLocSq v (π₁ : K)) ∧
      (∀ w : InfinitePlace K, IsInfSq w (π₁ : K)) ∧
      sqClass ((π₁ : 𝓞 K) : K) ≠ 1 ∧
      sqClass ((π₁ : 𝓞 K) : K) ∈ Vd (S0 ∪ S1 ∪ S2) (S0 ∪ S1) Φ₁ ∧
      sqClass ((π₁ : 𝓞 K) : K) ∈ Vd (S0 ∪ S1 ∪ S2) (S0 ∪ S1) Φ_D ∧
      ∀ (a b d : K) (Φ : ∀ v : HeightOneSpectrum (𝓞 K), Subgroup (SqCl (v.adicCompletion K))),
        (Φ = Φ₁ ∨ Φ = Φ_D) →
        (∀ v ∈ S0 ∪ S1, kummerImage (algebraMap K (v.adicCompletion K) (-2 * zA a b d))
          (algebraMap K (v.adicCompletion K) (zA a b d ^ 2 - 4 * zB a b d)) = Φ v) →
        (∀ (w : InfinitePlace K) (hw : w.IsReal),
          InfinitePlace.embedding_of_isReal hw (zB a b d) < 0) →
        ((∏ v ∈ S0 ∪ S1, finCard (-2 * zA a b d) (zA a b d ^ 2 - 4 * zB a b d) v) *
            (∏ w, infCard (-2 * zA a b d) (zA a b d ^ 2 - 4 * zB a b d) w) * 2 ^ S2.card =
          2 ^ ((S0 ∪ S1).card + Fintype.card (InfinitePlace K)) * 2 ^ (n + 1)) ∧
        ∀ τ ∈ selmerGroup (R := 𝓞 K) (K := K)
            (S := ((S0 ∪ S1 ∪ S2 : Finset _) : Set (HeightOneSpectrum (𝓞 K)))) (n := 2),
          τ ∈ selPhi (zA a b d) (zB a b d) → τ ∈ Vd (S0 ∪ S1 ∪ S2) (S0 ∪ S1) Φ := by
  obtain ⟨S2, π₁, p₁, n, hdisj2, hF, hprin, hsplit, hp₁S2, hp₁, hp₁loc, hp₁inf, -, -,
    h33₁, h33_D, hn₁, hn_D, hne, hmem₁, hmem_D⟩ :=
    zywina_lemma33 hR hQR hDy S0 S1 hdisj hD0 hdy hD hPID Φ₁ Φ_D hg₁ hg_D hf F
  refine ⟨S2, π₁, p₁, n, hdisj2, hF, hprin, hsplit, hp₁S2, hp₁, hp₁loc, hp₁inf, hne, hmem₁,
    hmem_D, fun a b d Φ hΦ hΦa hneg => ⟨?_, ?_⟩⟩
  · rcases hΦ with rfl | rfl
    · exact h33_of_lemma33 a b d (S0 ∪ S1) S2 _ Φ n h33₁ hn₁ hΦa hneg
    · exact h33_of_lemma33 a b d (S0 ∪ S1) S2 _ Φ n h33_D hn_D hΦa hneg
  · exact hSelV_of_regions a b d (S0 ∪ S1 ∪ S2) (S0 ∪ S1) Φ (fun v hv => (hΦa v hv).le) hneg

end ManinKP.ZywinaFinal

end

section

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField

namespace ManinKP.ZywinaPhiHatIneq

open ManinKP ManinKP.ZywinaPhiHat ManinKP.ZywinaRegions ManinKP.ZywinaSelmer ManinKP.ZywinaKill
  ManinKP.ZywinaFinal

theorem zywina_lemma38 (hQR : QuadraticReciprocityK) {K : Type} [Field K] [NumberField K]
    (D x : K) (hD : D ≠ 0) (hx : x ≠ 0) (q : HeightOneSpectrum (𝓞 K))
    (J : Finset (HeightOneSpectrum (𝓞 K))) (hqJ : q ∉ J) (hJodd : Odd J.card)
    (hinf : ∀ w : InfinitePlace K, IsInfSq w D ∨ IsInfSq w x)
    (hJ : ∀ v ∈ J, (2 : 𝓞 K) ∉ v.asIdeal ∧ v.valuation K D = 1 ∧ ¬ IsLocSq v D ∧
      ∃ m : ℤ, Odd m ∧ v.valuation K x = WithZero.exp m)
    (hgen : ∀ v, v ∉ J → v ≠ q → IsLocSq v D ∨ IsLocSq v x ∨ ((2 : 𝓞 K) ∉ v.asIdeal ∧
      v.valuation K D = 1 ∧ ∃ m : ℤ, Even m ∧ v.valuation K x = WithZero.exp m)) :
    ¬ IsLocSq q D := by
  intro hqsq
  obtain ⟨Sf, Si, hSf, hSi, hev⟩ := hQR K D x hD hx
  have hSi0 : Si = ∅ := Finset.eq_empty_of_forall_notMem fun w hw => (hSi w).1 hw (by
    rcases hinf w with h | h
    · exact hilbertSolvable_of_isSquare_left h
    · exact hilbertSolvable_comm.1 (hilbertSolvable_of_isSquare_left h))
  have hSfJ : Sf = J := by
    ext v
    rw [hSf]
    by_cases hvJ : v ∈ J
    · obtain ⟨h2, hD1, hns, m, hm, hxm⟩ := hJ v hvJ
      simp only [hvJ, iff_true]
      rw [adic_hilbertSolvable_unit_odd_iff v h2 (by rw [adic_val_coe, hD1])
        (adic_not_evenVal_of_exp_odd v _ m hm (by rw [adic_val_coe, hxm]))]
      exact hns
    · simp only [hvJ, iff_false, not_not]
      by_cases hvq : v = q
      · subst hvq; exact hilbertSolvable_of_isSquare_left hqsq
      rcases hgen v hvJ hvq with h | h | ⟨h2, hD1, m, hm, hxm⟩
      · exact hilbertSolvable_of_isSquare_left h
      · exact hilbertSolvable_comm.1 (hilbertSolvable_of_isSquare_left h)
      · exact adic_hilbertSolvable_unit_even v h2 (by rw [adic_val_coe, hD1])
          ((_root_.map_ne_zero _).2 hx) (adic_evenVal_of_exp v x m hm hxm)
  rw [hSi0, hSfJ, Finset.card_empty, add_zero] at hev
  exact (Nat.not_even_iff_odd.2 hJodd) hev

section Count

variable {K : Type} [Field K] [NumberField K]

open scoped Classical

theorem prod_local_count_le (c : HeightOneSpectrum (𝓞 K) → ℕ) (ci : InfinitePlace K → ℕ)
    (A S2 S3 : Finset (HeightOneSpectrum (𝓞 K))) (q1 q2 q3 : HeightOneSpectrum (𝓞 K)) (n : ℕ)
    (h1 : Disjoint A S2) (h2 : Disjoint (A ∪ S2) S3) (h3 : Disjoint (A ∪ S2 ∪ S3) {q1, q2, q3})
    (h12 : q1 ≠ q2) (h13 : q1 ≠ q3) (h23 : q2 ≠ q3)
    (h33 : (∏ v ∈ A, c v) * (∏ w, ci w) * 2 ^ S2.card =
      2 ^ (A.card + Fintype.card (InfinitePlace K)) * 2 ^ (n + 1))
    (hS2 : ∀ v ∈ S2, c v = 4) (hS3 : ∀ v ∈ S3, 1 ≤ c v) (hS3c : S3.card = n + 1)
    (hq1 : 2 ≤ c q1) (hq3 : 1 ≤ c q3) :
    2 ^ ((A ∪ S2 ∪ S3 ∪ {q1, q2, q3}).card + Fintype.card (InfinitePlace K)) * c q2 ≤
      (∏ v ∈ A ∪ S2 ∪ S3 ∪ {q1, q2, q3}, c v) * (∏ w, ci w) * 4 := by
  classical
  set c' : HeightOneSpectrum (𝓞 K) → ℕ := fun v =>
    if v ∈ S3 then 1 else if v = q1 then 2 else if v = q3 then 1 else c v with hc'
  have hq : ∀ v ∈ A ∪ S2 ∪ S3, v ≠ q1 ∧ v ≠ q2 ∧ v ≠ q3 := by
    intro v hv
    have := Finset.disjoint_left.1 h3 hv
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at this
    exact this
  have hnS3 : ∀ v ∈ A ∪ S2, v ∉ S3 := fun v hv => Finset.disjoint_left.1 h2 hv
  have hA : ∀ v ∈ A, c' v = c v := by
    intro v hv
    have hv' : v ∈ A ∪ S2 := Finset.mem_union_left _ hv
    have hv'' : v ∈ A ∪ S2 ∪ S3 := Finset.mem_union_left _ hv'
    simp only [c', if_neg (hnS3 v hv'), if_neg (hq v hv'').1, if_neg (hq v hv'').2.2]
  have hS2' : ∀ v ∈ S2, c' v = 4 := by
    intro v hv
    have hv' : v ∈ A ∪ S2 := Finset.mem_union_right _ hv
    have hv'' : v ∈ A ∪ S2 ∪ S3 := Finset.mem_union_left _ hv'
    simp only [c', if_neg (hnS3 v hv'), if_neg (hq v hv'').1, if_neg (hq v hv'').2.2]
    exact hS2 v hv
  have hq2S3 : q2 ∉ S3 := fun h =>
    (hq q2 (Finset.mem_union_right _ h)).2.1 rfl
  have hq1S3 : q1 ∉ S3 := fun h =>
    (hq q1 (Finset.mem_union_right _ h)).1 rfl
  have hq3S3 : q3 ∉ S3 := fun h =>
    (hq q3 (Finset.mem_union_right _ h)).2.2 rfl
  have hq2' : c' q2 = c q2 := by
    simp only [c', if_neg hq2S3, if_neg (Ne.symm h12), if_neg h23]
  have key := prod_local_count c' ci A S2 S3 q1 q2 q3 n h1 h2 h3 h12 h13 h23
    (by rw [Finset.prod_congr rfl hA]; exact h33) hS2' (fun v hv => if_pos hv) hS3c
    (by simp [c', hq1S3])
    (by simp [c', hq3S3, Ne.symm h13])
  rw [hq2'] at key
  rw [← key]
  refine Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ ?_)
  refine Finset.prod_le_prod (fun _ _ => Nat.zero_le _) fun v _ => ?_
  simp only [c']
  split_ifs with hv1 hv2 hv3
  · exact hS3 v hv1
  · subst hv2; exact hq1
  · subst hv3; exact hq3
  · exact le_rfl

theorem card_selPhiHat_le_of_cassels (hC : CasselsSelmerRatio) (α β : K)
    (hne : β * (α ^ 2 - 4 * β) ≠ 0) (T : Finset (HeightOneSpectrum (𝓞 K)))
    (hout : ∀ v ∉ T, finCard (-2 * α) (α ^ 2 - 4 * β) v = 2) (k : ℕ)
    (hprod : 2 ^ (T.card + Fintype.card (InfinitePlace K)) ≤
      (∏ v ∈ T, finCard (-2 * α) (α ^ 2 - 4 * β) v) *
        (∏ w, infCard (-2 * α) (α ^ 2 - 4 * β) w) * 2 ^ k) :
    Finite (selPhiHat α β) ∧ Nat.card (selPhiHat α β) ≤ Nat.card (selPhi α β) * 2 ^ k := by
  obtain ⟨-, hfin, -, hT⟩ := hC K α β hne
  refine ⟨hfin, ?_⟩
  have h := hT T hout
  have hX : 0 < 2 ^ (T.card + Fintype.card (InfinitePlace K)) := by positivity
  generalize (∏ v ∈ T, finCard (-2 * α) (α ^ 2 - 4 * β) v) *
      ∏ w, infCard (-2 * α) (α ^ 2 - 4 * β) w = P at h hprod
  generalize 2 ^ (T.card + Fintype.card (InfinitePlace K)) = X at h hprod hX
  have key : Nat.card (selPhiHat α β) * X ≤ Nat.card (selPhi α β) * 2 ^ k * X :=
    calc Nat.card (selPhiHat α β) * X ≤ Nat.card (selPhiHat α β) * (P * 2 ^ k) :=
          Nat.mul_le_mul_left _ hprod
      _ = Nat.card (selPhiHat α β) * P * 2 ^ k := by ring
      _ = Nat.card (selPhi α β) * X * 2 ^ k := by rw [← h]
      _ = Nat.card (selPhi α β) * 2 ^ k * X := by ring
  exact Nat.le_of_mul_le_mul_right key hX

end Count

end ManinKP.ZywinaPhiHatIneq

namespace ManinKP.ZywinaPhiHatIneq

open ManinKP ManinKP.ZywinaPhiHat ManinKP.ZywinaRegions ManinKP.ZywinaSelmer ManinKP.ZywinaKill
  ManinKP.ZywinaFinal

section Lemma39

variable {K : Type} [Field K] [NumberField K]

open scoped Classical

theorem zywina_lemma39_le (hC : CasselsSelmerRatio) {a b D : K}
    (hab : a * b * (a + b) * (a - b) ≠ 0) (hD : D ≠ 0)
    (A S2 S3 : Finset (HeightOneSpectrum (𝓞 K))) (q1 q2 q3 : HeightOneSpectrum (𝓞 K)) (n : ℕ)
    (h1 : Disjoint A S2) (h2 : Disjoint (A ∪ S2) S3) (h3 : Disjoint (A ∪ S2 ∪ S3) {q1, q2, q3})
    (h12 : q1 ≠ q2) (h13 : q1 ≠ q3) (h23 : q2 ≠ q3) (hS3c : S3.card = n + 1)
    (hout : ∀ d ∈ ({1, D} : Set K), ∀ v ∉ A ∪ S2 ∪ S3 ∪ {q1, q2, q3},
      finCard (-2 * zA a b d) (zA a b d ^ 2 - 4 * zB a b d) v = 2)
    (h33 : ∀ d ∈ ({1, D} : Set K),
      (∏ v ∈ A, finCard (-2 * zA a b d) (zA a b d ^ 2 - 4 * zB a b d) v) *
        (∏ w, infCard (-2 * zA a b d) (zA a b d ^ 2 - 4 * zB a b d) w) * 2 ^ S2.card =
      2 ^ (A.card + Fintype.card (InfinitePlace K)) * 2 ^ (n + 1))
    (hS2 : ∀ d ∈ ({1, D} : Set K), ∀ v ∈ S2,
      finCard (-2 * zA a b d) (zA a b d ^ 2 - 4 * zB a b d) v = 4)
    (hS3 : ∀ d ∈ ({1, D} : Set K), ∀ v ∈ S3,
      1 ≤ finCard (-2 * zA a b d) (zA a b d ^ 2 - 4 * zB a b d) v)
    (hq1 : ∀ d ∈ ({1, D} : Set K), 2 ≤ finCard (-2 * zA a b d) (zA a b d ^ 2 - 4 * zB a b d) q1)
    (hq3 : ∀ d ∈ ({1, D} : Set K), 1 ≤ finCard (-2 * zA a b d) (zA a b d ^ 2 - 4 * zB a b d) q3)
    (hq2₁ : 2 ≤ finCard (-2 * zA a b 1) (zA a b 1 ^ 2 - 4 * zB a b 1) q2)
    (hq2D : 4 ≤ finCard (-2 * zA a b D) (zA a b D ^ 2 - 4 * zB a b D) q2) :
    (Finite (selPhiHat (zA a b 1) (zB a b 1)) ∧
      Nat.card (selPhiHat (zA a b 1) (zB a b 1)) ≤ Nat.card (selPhi (zA a b 1) (zB a b 1)) * 2) ∧
    (Finite (selPhiHat (zA a b D) (zB a b D)) ∧
      Nat.card (selPhiHat (zA a b D) (zB a b D)) ≤ Nat.card (selPhi (zA a b D) (zB a b D))) := by
  have key : ∀ d ∈ ({1, D} : Set K),
      2 ^ ((A ∪ S2 ∪ S3 ∪ {q1, q2, q3}).card + Fintype.card (InfinitePlace K)) *
          finCard (-2 * zA a b d) (zA a b d ^ 2 - 4 * zB a b d) q2 ≤
        (∏ v ∈ A ∪ S2 ∪ S3 ∪ {q1, q2, q3},
          finCard (-2 * zA a b d) (zA a b d ^ 2 - 4 * zB a b d) v) *
        (∏ w, infCard (-2 * zA a b d) (zA a b d ^ 2 - 4 * zB a b d) w) * 4 := fun d hd =>
    prod_local_count_le _ _ A S2 S3 q1 q2 q3 n h1 h2 h3 h12 h13 h23 (h33 d hd) (hS2 d hd)
      (hS3 d hd) hS3c (hq1 d hd) (hq3 d hd)
  have h1m : (1 : K) ∈ ({1, D} : Set K) := Or.inl rfl
  have hDm : D ∈ ({1, D} : Set K) := Or.inr rfl
  constructor
  · have k1 := le_trans (Nat.mul_le_mul_left _ hq2₁) (key 1 h1m)
    have := card_selPhiHat_le_of_cassels hC (zA a b 1) (zB a b 1)
      (zywina_nondeg hab one_ne_zero) _ (hout 1 h1m) 1
      (Nat.le_of_mul_le_mul_right (k1.trans (le_of_eq (by ring))) two_pos)
    simpa using this
  · have kD := le_trans (Nat.mul_le_mul_left _ hq2D) (key D hDm)
    have := card_selPhiHat_le_of_cassels hC (zA a b D) (zB a b D)
      (zywina_nondeg hab hD) _ (hout D hDm) 0
      (Nat.le_of_mul_le_mul_right (kD.trans (le_of_eq (by ring))) four_pos)
    simpa using this

theorem one_le_finCard (α β : K) (v : HeightOneSpectrum (𝓞 K)) : 1 ≤ finCard α β v := by
  haveI := ManinKP.ZywinaDyadic.finite_sqCl v
  unfold finCard
  exact Nat.card_pos

theorem zywina_selPhiHat_le (hC : CasselsSelmerRatio) {a b D : K}
    (hab : a * b * (a + b) * (a - b) ≠ 0) (hD : D ≠ 0)
    (A S2 S3 : Finset (HeightOneSpectrum (𝓞 K))) (q1 q2 q3 : HeightOneSpectrum (𝓞 K)) (n : ℕ)
    (h1 : Disjoint A S2) (h2 : Disjoint (A ∪ S2) S3) (h3 : Disjoint (A ∪ S2 ∪ S3) {q1, q2, q3})
    (h12 : q1 ≠ q2) (h13 : q1 ≠ q3) (h23 : q2 ≠ q3) (hS3c : S3.card = n + 1)
    (hgood : ∀ v ∉ A ∪ S2 ∪ S3 ∪ {q1, q2, q3}, (2 : 𝓞 K) ∉ v.asIdeal ∧
      v.valuation K a = 1 ∧ v.valuation K (a + b) = 1 ∧ v.valuation K (a - b) = 1 ∧
      v.valuation K D = 1)
    (h33 : ∀ d ∈ ({1, D} : Set K),
      (∏ v ∈ A, finCard (-2 * zA a b d) (zA a b d ^ 2 - 4 * zB a b d) v) *
        (∏ w, infCard (-2 * zA a b d) (zA a b d ^ 2 - 4 * zB a b d) w) * 2 ^ S2.card =
      2 ^ (A.card + Fintype.card (InfinitePlace K)) * 2 ^ (n + 1))
    (hS2 : ∀ v ∈ S2, (2 : 𝓞 K) ∉ v.asIdeal ∧ v.valuation K a = WithZero.exp 1 ∧
      v.valuation K (a + b) = WithZero.exp (-1) ∧ v.valuation K D = 1 ∧
      IsLocSq v (-2 * a * (a + b)) ∧ IsLocSq v D)
    (hq1 : (2 : 𝓞 K) ∉ q1.asIdeal ∧ q1.valuation K a = WithZero.exp (-1) ∧
      q1.valuation K (a + b) = 1 ∧ q1.valuation K D = 1)
    (hq2 : (2 : 𝓞 K) ∉ q2.asIdeal ∧ q2.valuation K a = 1 ∧
      q2.valuation K (a + b) = WithZero.exp (-1) ∧ q2.valuation K D = 1)
    (hq2ns : ¬ IsLocSq q2 D)
    (h310₁ : Nat.card (selPhi (zA a b 1) (zB a b 1)) = 2)
    (h310D : Nat.card (selPhi (zA a b D) (zB a b D)) = 2) :
    (Finite (selPhiHat (zA a b 1) (zB a b 1)) ∧
      Nat.card (selPhiHat (zA a b 1) (zB a b 1)) ≤ 4) ∧
    (Finite (selPhiHat (zA a b D) (zB a b D)) ∧
      Nat.card (selPhiHat (zA a b D) (zB a b D)) ≤ 2) := by
  have hval : ∀ d ∈ ({1, D} : Set K), ∀ v : HeightOneSpectrum (𝓞 K),
      v.valuation K D = 1 → v.valuation K d = 1 := by
    rintro d (rfl | rfl) v hv
    · exact map_one _
    · exact hv
  obtain ⟨⟨f1, l1⟩, ⟨fD, lD⟩⟩ := zywina_lemma39_le hC hab hD A S2 S3 q1 q2 q3 n h1 h2 h3
    h12 h13 h23 hS3c
    (fun d hd v hv => by
      obtain ⟨hp2, ha, hapb, hamb, hDv⟩ := hgood v hv
      exact finCard_eq_two_of_good v hp2 ha hapb hamb (hval d hd v hDv))
    h33
    (fun d hd v hv => by
      obtain ⟨hp2, ha, hapb, hDv, hsq, hDsq⟩ := hS2 v hv
      refine finCard_eq_four_of_caseS2 v hp2 ha hapb (hval d hd v hDv) ?_
      rcases hd with rfl | rfl
      · rw [mul_one]; exact hsq
      · rw [map_mul]; exact hsq.mul hDsq)
    (fun d _ v _ => one_le_finCard _ _ v)
    (fun d hd => two_le_finCard_q₁ q1 hq1.1 hq1.2.1 hq1.2.2.1 (hval d hd q1 hq1.2.2.2))
    (fun d _ => one_le_finCard _ _ q3)
    (two_le_finCard_q₂ q2 hq2.1 hq2.2.1 hq2.2.2.1 (map_one _))
    (four_le_finCard_q₂ q2 hq2.1 hq2.2.1 hq2.2.2.1 hq2.2.2.2 hq2ns)
  exact ⟨⟨f1, by rw [h310₁] at l1; exact l1⟩, ⟨fD, by rw [h310D] at lD; exact lD⟩⟩

end Lemma39

section Exact

variable {K : Type} [Field K] [NumberField K] [DecidableEq K]

theorem card_selPhiHat_one_eq_four {a b : K} (hab : a * b * (a + b) * (a - b) ≠ 0)
    (hnsM : ¬ IsSquare (2 * a * (a - b))) (hnsn : ¬ IsSquare (-2 * a * (a + b)))
    (hnsp : ¬ IsSquare (2 * a * (a - b) * (-2 * a * (a + b))))
    [Finite (selPhiHat (zA a b 1) (zB a b 1))]
    (hle : Nat.card (selPhiHat (zA a b 1) (zB a b 1)) ≤ 4) :
    Nat.card (selPhiHat (zA a b 1) (zB a b 1)) = 4 := by
  have ha : a ≠ 0 := fun h => hab (by rw [h]; ring)
  have hp : a + b ≠ 0 := fun h => hab (by rw [h]; ring)
  have hne := zywina_nondeg hab (one_ne_zero (α := K))
  refine le_antisymm hle (le_trans ?_ (card_quot_phiHat_le hne))
  refine four_le_card_quot_phiHat hne (x₁ := -2 * a * (a + b)) (y₁ := 2 * a * (a + b) ^ 2)
    (by have : (-2 : K) ≠ 0 := by norm_num
        exact mul_ne_zero (mul_ne_zero this ha) hp) (zywina_P1_on_curve a b) ?_ hnsn ?_
  · intro hsq; apply hnsM
    refine isSquare_of_isSquare_mul_sq (y := a + b) hp ?_
    convert hsq using 1; (try simp only [zB]); ring
  · intro hsq; apply hnsp
    refine isSquare_of_isSquare_mul_sq (y := a + b) hp ?_
    convert hsq using 1; (try simp only [zB]); ring

theorem card_selPhiHat_D_eq_two {a b D : K} (hab : a * b * (a + b) * (a - b) ≠ 0) (hD : D ≠ 0)
    (hnsM : ¬ IsSquare (2 * a * (a - b))) [Finite (selPhiHat (zA a b D) (zB a b D))]
    (hle : Nat.card (selPhiHat (zA a b D) (zB a b D)) ≤ 2) :
    Nat.card (selPhiHat (zA a b D) (zB a b D)) = 2 := by
  have hp : a + b ≠ 0 := fun h => hab (by rw [h]; ring)
  have hB0 : zB a b D ≠ 0 := left_ne_zero_of_mul (zywina_nondeg hab hD)
  refine le_antisymm hle (two_le_card_subgroup _ (sqClass_const_mem_selPhiHat _ _) ?_)
  rw [Ne, sqClass_eq_one_iff hB0]
  intro hsq; apply hnsM
  refine isSquare_of_isSquare_mul_sq (y := (a + b) * D) (mul_ne_zero hp hD) ?_
  convert hsq using 1; simp only [zB]; ring

end Exact

def ZywinaSelmerBounds : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K] (D : K), ¬ IsSquare D →
    ∃ (S : Finset (HeightOneSpectrum (𝓞 K))) (a₀ b₀ : HeightOneSpectrum (𝓞 K) → K) (N : ℕ),
      IsUnit (2 : (S : Set (HeightOneSpectrum (𝓞 K))).integer K) ∧
      ∀ a b : (S : Set (HeightOneSpectrum (𝓞 K))).integer K,
        PrimeAP3Triple (S : Set (HeightOneSpectrum (𝓞 K))) a b →
        (∀ p ∈ S, InAdicBall p (a₀ p) (a : K) N ∧ InAdicBall p (b₀ p) (b : K) N) →
        (∀ (w : InfinitePlace K) (hw : w.IsReal),
          0 < InfinitePlace.embedding_of_isReal hw (a : K) ∧
            InfinitePlace.embedding_of_isReal hw (a : K) <
              InfinitePlace.embedding_of_isReal hw (b : K)) →
        Nat.card (selPhi (zA (a : K) (b : K) 1) (zB (a : K) (b : K) 1)) = 2 ∧
        Nat.card (selPhi (zA (a : K) (b : K) D) (zB (a : K) (b : K) D)) = 2 ∧
        (Finite (selPhiHat (zA (a : K) (b : K) 1) (zB (a : K) (b : K) 1)) ∧
          Nat.card (selPhiHat (zA (a : K) (b : K) 1) (zB (a : K) (b : K) 1)) ≤ 4) ∧
        (Finite (selPhiHat (zA (a : K) (b : K) D) (zB (a : K) (b : K) D)) ∧
          Nat.card (selPhiHat (zA (a : K) (b : K) D) (zB (a : K) (b : K) D)) ≤ 2)

theorem selmerCounts_of_bounds (h : ZywinaSelmerBounds) : ZywinaSelmerCounts := by
  intro K _ _ _ D hD
  obtain ⟨S, a₀, b₀, N, h2, hS⟩ := h K D hD
  refine ⟨S, a₀, b₀, N, h2, fun a b hP hball hreal => ?_⟩
  obtain ⟨c1, cD, ⟨f1, l1⟩, ⟨fD, lD⟩⟩ := hS a b hP hball hreal
  have hZ := hP.zywinaPrimeData h2
  have hD0 : D ≠ 0 := by rintro rfl; exact hD ⟨0, by ring⟩
  exact ⟨c1, cD, card_selPhiHat_one_eq_four hP.coe_ne_zero hZ.not_isSquare_two_a_minus
    hZ.not_isSquare_neg_two_a_plus hZ.not_isSquare_prod l1,
    card_selPhiHat_D_eq_two hP.coe_ne_zero hD0 hZ.not_isSquare_two_a_minus lD⟩

end ManinKP.ZywinaPhiHatIneq

namespace ManinKP.ZywinaPhiHatIneq

open ManinKP ManinKP.ZywinaPhiHat ManinKP.ZywinaRegions ManinKP.ZywinaSelmer ManinKP.ZywinaKill
  ManinKP.ZywinaFinal

section Region

variable {K : Type} [Field K] [NumberField K]

open NumberField.InfinitePlace NumberField.InfinitePlace.Completion in

theorem isInfSq_of_pos (x : K) (hpos : ∀ (w : InfinitePlace K) (hw : w.IsReal),
    0 < embedding_of_isReal hw x) (w : InfinitePlace K) : IsInfSq w x := by
  by_cases hw : w.IsReal
  · set e := ringEquivRealOfIsReal hw
    refine ⟨e.symm (Real.sqrt (embedding_of_isReal hw x)), ?_⟩
    apply e.injective
    rw [map_mul, RingEquiv.apply_symm_apply, Real.mul_self_sqrt (hpos w hw).le]
    exact extensionEmbeddingOfIsReal_coe hw _
  · have hc : w.IsComplex := InfinitePlace.not_isReal_iff_isComplex.1 hw
    set e := ringEquivComplexOfIsComplex hc
    obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq (e (algebraMap K w.Completion x))
      (by norm_num : 0 < 2)
    refine ⟨e.symm r, ?_⟩
    apply e.injective
    rw [map_mul, RingEquiv.apply_symm_apply, ← sq, hr]

open scoped Classical

structure PhiHatLocal (a b D : K) where
  A : Finset (HeightOneSpectrum (𝓞 K))
  S2 : Finset (HeightOneSpectrum (𝓞 K))
  S3 : Finset (HeightOneSpectrum (𝓞 K))
  q1 : HeightOneSpectrum (𝓞 K)
  q2 : HeightOneSpectrum (𝓞 K)
  q3 : HeightOneSpectrum (𝓞 K)
  n : ℕ
  J : Finset (HeightOneSpectrum (𝓞 K))
  h1 : Disjoint A S2
  h2 : Disjoint (A ∪ S2) S3
  h3 : Disjoint (A ∪ S2 ∪ S3) {q1, q2, q3}
  h12 : q1 ≠ q2
  h13 : q1 ≠ q3
  h23 : q2 ≠ q3
  hS3c : S3.card = n + 1
  hgood : ∀ v ∉ A ∪ S2 ∪ S3 ∪ {q1, q2, q3}, (2 : 𝓞 K) ∉ v.asIdeal ∧
    v.valuation K a = 1 ∧ v.valuation K (a + b) = 1 ∧ v.valuation K (a - b) = 1 ∧
    v.valuation K D = 1
  h33 : ∀ d ∈ ({1, D} : Set K),
    (∏ v ∈ A, finCard (-2 * zA a b d) (zA a b d ^ 2 - 4 * zB a b d) v) *
      (∏ w, infCard (-2 * zA a b d) (zA a b d ^ 2 - 4 * zB a b d) w) * 2 ^ S2.card =
    2 ^ (A.card + Fintype.card (InfinitePlace K)) * 2 ^ (n + 1)
  hS2 : ∀ v ∈ S2, (2 : 𝓞 K) ∉ v.asIdeal ∧ v.valuation K a = WithZero.exp 1 ∧
    v.valuation K (a + b) = WithZero.exp (-1) ∧ v.valuation K D = 1 ∧
    IsLocSq v (-2 * a * (a + b)) ∧ IsLocSq v D
  hq1 : (2 : 𝓞 K) ∉ q1.asIdeal ∧ q1.valuation K a = WithZero.exp (-1) ∧
    q1.valuation K (a + b) = 1 ∧ q1.valuation K D = 1
  hq2 : (2 : 𝓞 K) ∉ q2.asIdeal ∧ q2.valuation K a = 1 ∧
    q2.valuation K (a + b) = WithZero.exp (-1) ∧ q2.valuation K D = 1
  hJA : J ⊆ A
  hJodd : Odd J.card
  hJ : ∀ v ∈ J, (2 : 𝓞 K) ∉ v.asIdeal ∧ v.valuation K D = 1 ∧ ¬ IsLocSq v D ∧
    ∃ m : ℤ, Odd m ∧ v.valuation K (a + b) = WithZero.exp m
  hsym : ∀ v ∈ A ∪ S3 ∪ {q3}, v ∉ J → IsLocSq v D ∨ IsLocSq v (a + b) ∨
    ((2 : 𝓞 K) ∉ v.asIdeal ∧ v.valuation K D = 1 ∧
      ∃ m : ℤ, Even m ∧ v.valuation K (a + b) = WithZero.exp m)

theorem PhiHatLocal.not_isLocSq_q2 (hQR : QuadraticReciprocityK) {a b D : K}
    (hab : a * b * (a + b) * (a - b) ≠ 0) (hD : D ≠ 0)
    (hpos : ∀ (w : InfinitePlace K) (hw : w.IsReal), 0 < InfinitePlace.embedding_of_isReal hw (a + b))
    (L : PhiHatLocal a b D) : ¬ IsLocSq L.q2 D := by
  have hx : a + b ≠ 0 := fun h => hab (by rw [h]; ring)
  have hqA : ∀ v ∈ L.A ∪ L.S2 ∪ L.S3, v ≠ L.q1 ∧ v ≠ L.q2 ∧ v ≠ L.q3 := by
    intro v hv
    have := Finset.disjoint_left.1 L.h3 hv
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at this
    exact this
  refine zywina_lemma38 hQR D (a + b) hD hx L.q2 L.J
    (fun h => (hqA _ (Finset.mem_union_left _ (Finset.mem_union_left _ (L.hJA h)))).2.1 rfl)
    L.hJodd (fun w => Or.inr (isInfSq_of_pos _ hpos w)) L.hJ ?_
  intro v hvJ hvq
  by_cases hT : v ∈ L.A ∪ L.S3 ∪ {L.q3}
  · exact L.hsym v hT hvJ
  by_cases hS2 : v ∈ L.S2
  · exact Or.inl (L.hS2 v hS2).2.2.2.2.2
  by_cases hq1 : v = L.q1
  · subst hq1
    obtain ⟨h2, -, hx1, hD1⟩ := L.hq1
    exact Or.inr (Or.inr ⟨h2, hD1, 0, Even.zero, by rw [WithZero.exp_zero]; exact hx1⟩)
  have hout : v ∉ L.A ∪ L.S2 ∪ L.S3 ∪ {L.q1, L.q2, L.q3} := by
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, not_or] at hT ⊢
    exact ⟨⟨⟨hT.1.1, hS2⟩, hT.1.2⟩, hq1, hvq, hT.2⟩
  obtain ⟨h2, -, hx1, -, hD1⟩ := L.hgood v hout
  exact Or.inr (Or.inr ⟨h2, hD1, 0, Even.zero, by rw [WithZero.exp_zero]; exact hx1⟩)

theorem PhiHatLocal.selPhiHat_le (hC : CasselsSelmerRatio) (hQR : QuadraticReciprocityK)
    {a b D : K} (hab : a * b * (a + b) * (a - b) ≠ 0) (hD : D ≠ 0)
    (hpos : ∀ (w : InfinitePlace K) (hw : w.IsReal), 0 < InfinitePlace.embedding_of_isReal hw (a + b))
    (L : PhiHatLocal a b D)
    (h310₁ : Nat.card (selPhi (zA a b 1) (zB a b 1)) = 2)
    (h310D : Nat.card (selPhi (zA a b D) (zB a b D)) = 2) :
    (Finite (selPhiHat (zA a b 1) (zB a b 1)) ∧
      Nat.card (selPhiHat (zA a b 1) (zB a b 1)) ≤ 4) ∧
    (Finite (selPhiHat (zA a b D) (zB a b D)) ∧
      Nat.card (selPhiHat (zA a b D) (zB a b D)) ≤ 2) :=
  zywina_selPhiHat_le hC hab hD L.A L.S2 L.S3 L.q1 L.q2 L.q3 L.n L.h1 L.h2 L.h3 L.h12 L.h13
    L.h23 L.hS3c L.hgood L.h33 L.hS2 L.hq1 L.hq2 (L.not_isLocSq_q2 hQR hab hD hpos) h310₁ h310D

end Region

def ZywinaRegionData : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K] (D : K), ¬ IsSquare D →
    ∃ (S : Finset (HeightOneSpectrum (𝓞 K))) (a₀ b₀ : HeightOneSpectrum (𝓞 K) → K) (N : ℕ),
      IsUnit (2 : (S : Set (HeightOneSpectrum (𝓞 K))).integer K) ∧
      ∀ a b : (S : Set (HeightOneSpectrum (𝓞 K))).integer K,
        PrimeAP3Triple (S : Set (HeightOneSpectrum (𝓞 K))) a b →
        (∀ p ∈ S, InAdicBall p (a₀ p) (a : K) N ∧ InAdicBall p (b₀ p) (b : K) N) →
        (∀ (w : InfinitePlace K) (hw : w.IsReal),
          0 < InfinitePlace.embedding_of_isReal hw (a : K) ∧
            InfinitePlace.embedding_of_isReal hw (a : K) <
              InfinitePlace.embedding_of_isReal hw (b : K)) →
        Nat.card (selPhi (zA (a : K) (b : K) 1) (zB (a : K) (b : K) 1)) = 2 ∧
        Nat.card (selPhi (zA (a : K) (b : K) D) (zB (a : K) (b : K) D)) = 2 ∧
        Nonempty (PhiHatLocal (a : K) (b : K) D)

theorem selmerBounds_of_regionData (hC : CasselsSelmerRatio) (hQR : QuadraticReciprocityK)
    (h : ZywinaRegionData) : ZywinaSelmerBounds := by
  intro K _ _ _ D hD
  obtain ⟨S, a₀, b₀, N, h2, hS⟩ := h K D hD
  refine ⟨S, a₀, b₀, N, h2, fun a b hP hball hreal => ?_⟩
  obtain ⟨c1, cD, ⟨L⟩⟩ := hS a b hP hball hreal
  have hD0 : D ≠ 0 := by rintro rfl; exact hD ⟨0, by ring⟩
  have hpos : ∀ (w : InfinitePlace K) (hw : w.IsReal),
      0 < InfinitePlace.embedding_of_isReal hw ((a : K) + (b : K)) := by
    intro w hw
    obtain ⟨h0, hlt⟩ := hreal w hw
    rw [map_add]; linarith
  exact ⟨c1, cD, L.selPhiHat_le hC hQR hP.coe_ne_zero hD0 hpos c1 cD⟩

theorem selmerCounts_of_regionData (hC : CasselsSelmerRatio) (hQR : QuadraticReciprocityK)
    (h : ZywinaRegionData) : ZywinaSelmerCounts :=
  selmerCounts_of_bounds (selmerBounds_of_regionData hC hQR h)

end ManinKP.ZywinaPhiHatIneq

namespace ManinKP.ZywinaPhiHatIneq

open ManinKP ManinKP.ZywinaPhiHat ManinKP.ZywinaFinal

theorem zywina_index_of_selmer_le {K : Type} [Field K] [NumberField K] [DecidableEq K]
    {a b D : K} (hab : a * b * (a + b) * (a - b) ≠ 0) (hD : D ≠ 0)
    (hnsP : ¬ IsSquare (2 * a * (a + b))) (hnsM : ¬ IsSquare (2 * a * (a - b)))
    (hnsn : ¬ IsSquare (-2 * a * (a + b)))
    (hnsp : ¬ IsSquare (2 * a * (a - b) * (-2 * a * (a + b))))
    (hφ1 : Nat.card (selPhi (zA a b 1) (zB a b 1)) = 2)
    (hφD : Nat.card (selPhi (zA a b D) (zB a b D)) = 2)
    (hψ1 : Finite (selPhiHat (zA a b 1) (zB a b 1)) ∧
      Nat.card (selPhiHat (zA a b 1) (zB a b 1)) ≤ 4)
    (hψD : Finite (selPhiHat (zA a b D) (zB a b D)) ∧
      Nat.card (selPhiHat (zA a b D) (zB a b D)) ≤ 2) :
    (nsmulAddMonoidHom (α := (zywinaCurve a b 1).toAffine.Point) 2).range.index = 4 ∧
      (nsmulAddMonoidHom (α := (zywinaCurve a b D).toAffine.Point) 2).range.index = 2 := by
  obtain ⟨f1, l1⟩ := hψ1
  obtain ⟨fD, lD⟩ := hψD
  exact zywina_index_of_selmer hab hD hnsP hnsM hnsn hnsp hφ1 hφD
    (card_selPhiHat_one_eq_four hab hnsM hnsn hnsp l1) (card_selPhiHat_D_eq_two hab hD hnsM lD)

end ManinKP.ZywinaPhiHatIneq

end

end

-- ZywinaRegionPhi
section
section

namespace ManinKP.ZywinaFinal

open IsDedekindDomain NumberField

variable {K : Type*} [Field K] [NumberField K] {S : Set (HeightOneSpectrum (𝓞 K))}

noncomputable def primeOfPrime {a : S.integer K} (ha : Prime a) :
    HeightOneSpectrum (S.integer K) where
  asIdeal := Ideal.span {a}
  isPrime := (Ideal.span_singleton_prime ha.ne_zero).mpr ha
  ne_bot := by rw [Ne, Ideal.span_singleton_eq_bot]; exact ha.ne_zero

noncomputable def qOf {a : S.integer K} (ha : Prime a) : HeightOneSpectrum (𝓞 K) :=
  SInteger.primeBelow K S (primeOfPrime ha)

theorem qOf_notMem {a : S.integer K} (ha : Prime a) : qOf ha ∉ S :=
  SInteger.primeBelow_notMem K S _

theorem equiv_qOf {a : S.integer K} (ha : Prime a) :
    SInteger.heightOneSpectrumEquiv K S ⟨qOf ha, qOf_notMem ha⟩ = primeOfPrime ha := by
  have : (⟨qOf ha, qOf_notMem ha⟩ : {v // v ∉ S}) =
      (SInteger.heightOneSpectrumEquiv K S).symm (primeOfPrime ha) := Subtype.ext rfl
  rw [this, Equiv.apply_symm_apply]

theorem valuation_coe_eq_intValuation (P : HeightOneSpectrum (S.integer K)) (x : S.integer K) :
    P.valuation K (x : K) = P.intValuation x :=
  HeightOneSpectrum.valuation_of_algebraMap P x

theorem valuation_qOf {a : S.integer K} (ha : Prime a) :
    (qOf ha).valuation K (a : K) = WithZero.exp (-1 : ℤ) := by
  rw [← SInteger.valuation_heightOneSpectrumEquiv K S ⟨qOf ha, qOf_notMem ha⟩, equiv_qOf,
    valuation_coe_eq_intValuation]
  exact HeightOneSpectrum.intValuation_singleton _ ha.ne_zero rfl

theorem valuation_eq_one_of_ne_qOf {a : S.integer K} (ha : Prime a) {v : HeightOneSpectrum (𝓞 K)}
    (hv : v ∉ S) (hvq : v ≠ qOf ha) : v.valuation K (a : K) = 1 := by
  rw [← SInteger.valuation_heightOneSpectrumEquiv K S ⟨v, hv⟩, valuation_coe_eq_intValuation,
    HeightOneSpectrum.intValuation_eq_one_iff]
  set P := SInteger.heightOneSpectrumEquiv K S ⟨v, hv⟩
  intro hmem
  have hle : (primeOfPrime ha).asIdeal ≤ P.asIdeal := by
    show Ideal.span {a} ≤ P.asIdeal
    rw [Ideal.span_le, Set.singleton_subset_iff]; exact hmem
  have heq : (primeOfPrime ha).asIdeal = P.asIdeal :=
    ((primeOfPrime ha).isPrime.isMaximal (primeOfPrime ha).ne_bot).eq_of_le P.isPrime.ne_top hle
  have hP : primeOfPrime ha = P := HeightOneSpectrum.ext heq
  apply hvq
  have := congrArg (fun Q => ((SInteger.heightOneSpectrumEquiv K S).symm Q : HeightOneSpectrum (𝓞 K))) hP
  simp only [P, Equiv.symm_apply_apply] at this
  exact this.symm

theorem qOf_ne_of_not_associated {a b : S.integer K} (ha : Prime a) (hb : Prime b)
    (hab : ¬ Associated a b) : qOf ha ≠ qOf hb := by
  intro h
  apply hab
  have h1 : primeOfPrime ha = primeOfPrime hb := by
    rw [← equiv_qOf ha, ← equiv_qOf hb]
    congr 1
    exact Subtype.ext h
  have h2 : Ideal.span {a} = Ideal.span {b} := congrArg HeightOneSpectrum.asIdeal h1
  exact (associated_iff_span_eq a b).mpr h2

end ManinKP.ZywinaFinal

end

section

open IsDedekindDomain NumberField Topology Filter
namespace ManinKP.ZywinaRegion
variable {K : Type} [Field K] [NumberField K] (v : HeightOneSpectrum (𝓞 K))

set_option synthInstance.maxHeartbeats 400000 in
instance contSubAdic : ContinuousSub (v.adicCompletion K) := inferInstance

theorem exists_ball_subset {x : v.adicCompletion K} {t : Set (v.adicCompletion K)} (ht : t ∈ 𝓝 x) :
    ∃ N : ℕ, ∀ y, Valued.v (y - x) ≤ WithZero.exp (-(N : ℤ)) → y ∈ t := by
  obtain ⟨γ, hγ⟩ := Valued.mem_nhds.1 ht
  obtain ⟨c, hc⟩ := MonoidWithZeroHom.ValueGroup₀.restrict₀_surjective _ γ.1
  have hc0 : Valued.v c ≠ 0 := by
    intro h
    have : γ.1 = 0 := by rw [← hc]; exact (MonoidWithZeroHom.ValueGroup₀.restrict₀_eq_zero_iff).2 h
    exact γ.ne_zero this
  obtain ⟨g, hg⟩ := WithZero.ne_zero_iff_exists.mp hc0
  refine ⟨(1 - Multiplicative.toAdd g).toNat, fun y hy => hγ ?_⟩
  show Valued.v.restrict (y - x) < γ.1
  rw [← hc]
  have : Valued.v (y - x) < Valued.v c := by
    refine lt_of_le_of_lt hy ?_
    rw [← hg, show (g : WithZero (Multiplicative ℤ)) = WithZero.exp (Multiplicative.toAdd g) from rfl,
      WithZero.exp_lt_exp]
    omega
  exact (Valuation.restrict_lt_iff (y := c) _).2 this

theorem exists_close_global (x : v.adicCompletion K) (N : ℕ) :
    ∃ a₀ : K, Valued.v (algebraMap K (v.adicCompletion K) a₀ - x) ≤ WithZero.exp (-(N : ℤ)) := by
  have hc : (ManinKP.ZywinaDyadic.unif v) ^ N ≠ 0 := pow_ne_zero _ (ManinKP.ZywinaDyadic.unif_ne_zero v)
  obtain ⟨_, hy, ⟨a₀, rfl⟩⟩ := mem_closure_iff_nhds.1
    ((HeightOneSpectrum.denseRange_algebraMap K v) x) _
    (ManinKP.ZywinaDyadic.ball_mem_nhds x _ hc)
  refine ⟨a₀, le_of_lt ?_⟩
  have hy' : Valued.v (algebraMap K (v.adicCompletion K) a₀ - x) <
      Valued.v ((ManinKP.ZywinaDyadic.unif v) ^ N) := hy
  rwa [map_pow, ManinKP.ZywinaDyadic.val_unif, ← WithZero.exp_nsmul, smul_neg, nsmul_eq_mul,
    mul_one] at hy'

theorem mem_of_inAdicBall {x : v.adicCompletion K} {t : Set (v.adicCompletion K)} {N : ℕ}
    (ht : ∀ y, Valued.v (y - x) ≤ WithZero.exp (-(N : ℤ)) → y ∈ t) {a₀ : K}
    (ha₀ : Valued.v (algebraMap K (v.adicCompletion K) a₀ - x) ≤ WithZero.exp (-(N : ℤ)))
    {M : ℕ} (hM : N ≤ M) {a : K} (ha : InAdicBall v a₀ a M) :
    algebraMap K (v.adicCompletion K) a ∈ t := by
  apply ht
  have h1 : Valued.v (algebraMap K (v.adicCompletion K) a - algebraMap K _ a₀) ≤
      WithZero.exp (-(N : ℤ)) := by
    rw [← map_sub, ManinKP.ZywinaRegions.val_algebraMap]
    exact ha.trans (WithZero.exp_le_exp.2 (by omega))
  have : algebraMap K (v.adicCompletion K) a - x =
      (algebraMap K (v.adicCompletion K) a - algebraMap K _ a₀) +
        (algebraMap K (v.adicCompletion K) a₀ - x) := by ring
  rw [this]
  exact (Valuation.map_add _ _ _).trans (max_le h1 ha₀)

theorem exists_global_ball {U : Set (v.adicCompletion K × v.adicCompletion K)}
    {x : v.adicCompletion K × v.adicCompletion K} (hU : U ∈ 𝓝 x) :
    ∃ (a₀ b₀ : K) (N : ℕ), ∀ M : ℕ, N ≤ M → ∀ a b : K, InAdicBall v a₀ a M →
      InAdicBall v b₀ b M →
        (algebraMap K (v.adicCompletion K) a, algebraMap K (v.adicCompletion K) b) ∈ U := by
  rw [← Prod.mk.eta (p := x), nhds_prod_eq] at hU
  obtain ⟨t₁, ht₁, t₂, ht₂, hsub⟩ := Filter.mem_prod_iff.1 hU
  obtain ⟨N₁, hN₁⟩ := exists_ball_subset v ht₁
  obtain ⟨N₂, hN₂⟩ := exists_ball_subset v ht₂
  obtain ⟨a₀, ha₀⟩ := exists_close_global v x.1 N₁
  obtain ⟨b₀, hb₀⟩ := exists_close_global v x.2 N₂
  refine ⟨a₀, b₀, max N₁ N₂, fun M hM a b ha hb => hsub ⟨?_, ?_⟩⟩
  · exact mem_of_inAdicBall v hN₁ ha₀ ((le_max_left _ _).trans hM) ha
  · exact mem_of_inAdicBall v hN₂ hb₀ ((le_max_right _ _).trans hM) hb

section Sets

open ManinKP.ZywinaPhiHat ManinKP.ZywinaRegions ManinKP.ZywinaDyadic

theorem eventually_val_eq {X : Type*} [TopologicalSpace X] {f : X → v.adicCompletion K}
    (hf : Continuous f) {c : X} (h : f c ≠ 0) :
    ∀ᶠ q in 𝓝 c, Valued.v (f q) = Valued.v (f c) :=
  (hf.tendsto c).eventually (Valued.locally_const ((Valuation.ne_zero_iff _).2 h))

theorem eventually_isSquare_iff {X : Type*} [TopologicalSpace X] {f : X → v.adicCompletion K}
    (hf : Continuous f) {c : X} (h : f c ≠ 0) :
    ∀ᶠ q in 𝓝 c, (IsSquare (f q) ↔ IsSquare (f c)) := by
  have h1 := (hf.tendsto c).eventually
    (sqClass_eventually_eq (henselFour_adic v) (four_ne_zero_adic v) h)
  have h2 := (hf.tendsto c).eventually (isOpen_ne.mem_nhds h)
  filter_upwards [h1, h2] with q hq hq0
  rw [← sqClass_eq_one_iff hq0, ← sqClass_eq_one_iff h, hq]

theorem two_ne_zero_adic : (2 : v.adicCompletion K) ≠ 0 := by
  intro h; apply four_ne_zero_adic v
  rw [show (4 : v.adicCompletion K) = 2 * 2 by norm_num, h, zero_mul]

def setS2 : Set (v.adicCompletion K × v.adicCompletion K) :=
  {q | Valued.v q.1 = WithZero.exp 1 ∧ Valued.v (q.1 + q.2) = WithZero.exp (-1) ∧
    Valued.v (q.1 - q.2) = WithZero.exp 1 ∧ IsSquare (-2 * q.1 * (q.1 + q.2))}

def setEta (π : v.adicCompletion K) (η : Prop) : Set (v.adicCompletion K × v.adicCompletion K) :=
  {q | IsSquare ((q.1 - q.2) * π) ↔ η}

def setS3 : Set (v.adicCompletion K × v.adicCompletion K) :=
  {q | Valued.v q.1 = 1 ∧ Valued.v (q.1 + q.2) = 1 ∧ Valued.v (q.1 - q.2) = WithZero.exp (-1)}

def setNsq : Set (v.adicCompletion K × v.adicCompletion K) := {q | ¬ IsSquare q.1}

theorem exp_ne_zero' (m : ℤ) : (WithZero.exp m : WithZero (Multiplicative ℤ)) ≠ 0 :=
  WithZero.coe_ne_zero

theorem ne_zero_of_val_eq_exp {x : v.adicCompletion K} {m : ℤ} (h : Valued.v x = WithZero.exp m) :
    x ≠ 0 := by
  rintro rfl; rw [map_zero] at h; exact exp_ne_zero' m h.symm

theorem ne_zero_of_val_eq_one {x : v.adicCompletion K} (h : Valued.v x = 1) : x ≠ 0 := by
  rintro rfl; rw [map_zero] at h; exact zero_ne_one h

theorem setS2_mem_nhds {c : v.adicCompletion K × v.adicCompletion K} (hc : c ∈ setS2 v) :
    setS2 v ∈ 𝓝 c := by
  obtain ⟨h1, h2, h3, h4⟩ := hc
  have hne : -2 * c.1 * (c.1 + c.2) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (neg_ne_zero.2 (two_ne_zero_adic v)) (ne_zero_of_val_eq_exp v h1))
      (ne_zero_of_val_eq_exp v h2)
  have hf : Continuous fun q : v.adicCompletion K × v.adicCompletion K => -2 * q.1 * (q.1 + q.2) :=
    (continuous_const.mul continuous_fst).mul (continuous_fst.add continuous_snd)
  filter_upwards [eventually_val_eq v continuous_fst (ne_zero_of_val_eq_exp v h1),
    eventually_val_eq v (continuous_fst.add continuous_snd) (ne_zero_of_val_eq_exp v h2),
    eventually_val_eq v (continuous_fst.sub continuous_snd) (ne_zero_of_val_eq_exp v h3),
    eventually_isSquare_iff v hf hne] with q e1 e2 e3 e4
  exact ⟨e1.trans h1, e2.trans h2, e3.trans h3, e4.2 h4⟩

theorem setEta_mem_nhds {π : v.adicCompletion K} (hπ : π ≠ 0) {η : Prop}
    {c : v.adicCompletion K × v.adicCompletion K} (hc : c ∈ setEta v π η) (hne : c.1 - c.2 ≠ 0) :
    setEta v π η ∈ 𝓝 c := by
  filter_upwards [eventually_isSquare_iff v ((continuous_fst.sub continuous_snd).mul continuous_const)
    (mul_ne_zero hne hπ)] with q hq
  exact hq.trans hc

theorem setS3_mem_nhds {c : v.adicCompletion K × v.adicCompletion K} (hc : c ∈ setS3 v) :
    setS3 v ∈ 𝓝 c := by
  obtain ⟨h1, h2, h3⟩ := hc
  filter_upwards [eventually_val_eq v continuous_fst (ne_zero_of_val_eq_one v h1),
    eventually_val_eq v (continuous_fst.add continuous_snd) (ne_zero_of_val_eq_one v h2),
    eventually_val_eq v (continuous_fst.sub continuous_snd) (ne_zero_of_val_eq_exp v h3)]
    with q e1 e2 e3
  exact ⟨e1.trans h1, e2.trans h2, e3.trans h3⟩

theorem setNsq_mem_nhds {c : v.adicCompletion K × v.adicCompletion K} (hc : c ∈ setNsq v)
    (h0 : c.1 ≠ 0) : setNsq v ∈ 𝓝 c := by
  filter_upwards [eventually_isSquare_iff v continuous_fst h0] with q hq
  exact fun h => hc (hq.1 h)

theorem val_add_of_lt {x y : v.adicCompletion K} (h : Valued.v y < Valued.v x) :
    Valued.v (x + y) = Valued.v x :=
  Valuation.map_add_eq_of_lt_left _ h

theorem centreS2_spec (hv2 : (2 : 𝓞 K) ∉ v.asIdeal) {u ϖ : v.adicCompletion K}
    (hu : Valued.v u = 1) (hϖ : Valued.v ϖ = WithZero.exp (-1)) :
    (u * ϖ⁻¹, -2 * u⁻¹ * ϖ - u * ϖ⁻¹) ∈ setS2 v ∧
      (IsSquare ((u * ϖ⁻¹ - (-2 * u⁻¹ * ϖ - u * ϖ⁻¹)) * ϖ) ↔ IsSquare (2 * u)) := by
  have h2 := ManinKP.TauHilbert.adicCompletion_val_two v hv2
  have hu0 := ne_zero_of_val_eq_one v hu
  have hϖ0 := ne_zero_of_val_eq_exp v hϖ
  have h20 := two_ne_zero_adic v
  have hϖi : Valued.v ϖ⁻¹ = WithZero.exp 1 := by
    rw [map_inv₀, hϖ, ← WithZero.exp_neg, neg_neg]
  have hui : Valued.v u⁻¹ = 1 := by rw [map_inv₀, hu, inv_one]
  have hm2 : Valued.v (-2 : v.adicCompletion K) = 1 := by rw [Valuation.map_neg, h2]
  have e1 : Valued.v (u * ϖ⁻¹) = WithZero.exp 1 := by rw [map_mul, hu, hϖi, one_mul]
  have e2 : u * ϖ⁻¹ + (-2 * u⁻¹ * ϖ - u * ϖ⁻¹) = -2 * u⁻¹ * ϖ := by ring
  have e3 : u * ϖ⁻¹ - (-2 * u⁻¹ * ϖ - u * ϖ⁻¹) = 2 * u * ϖ⁻¹ + 2 * u⁻¹ * ϖ := by ring
  have v3a : Valued.v (2 * u * ϖ⁻¹) = WithZero.exp 1 := by rw [map_mul, map_mul, h2, hu, hϖi]; simp
  have v3b : Valued.v (2 * u⁻¹ * ϖ) = WithZero.exp (-1) := by
    rw [map_mul, map_mul, h2, hui, hϖ]; simp
  refine ⟨⟨e1, ?_, ?_, ?_⟩, ?_⟩
  · show Valued.v (u * ϖ⁻¹ + (-2 * u⁻¹ * ϖ - u * ϖ⁻¹)) = _
    rw [e2, map_mul, map_mul, hm2, hui, hϖ]; simp
  · show Valued.v (u * ϖ⁻¹ - (-2 * u⁻¹ * ϖ - u * ϖ⁻¹)) = _
    rw [e3, val_add_of_lt v (by rw [v3a, v3b]; exact WithZero.exp_lt_exp.2 (by norm_num)), v3a]
  · show IsSquare (-2 * (u * ϖ⁻¹) * (u * ϖ⁻¹ + (-2 * u⁻¹ * ϖ - u * ϖ⁻¹)))
    rw [e2, show -2 * (u * ϖ⁻¹) * (-2 * u⁻¹ * ϖ) = (2 : v.adicCompletion K) * 2 by
      field_simp]
    exact ⟨2, rfl⟩
  · set t : v.adicCompletion K := 1 + u⁻¹ ^ 2 * ϖ ^ 2 with ht
    have hvt : Valued.v (t - 1) < 1 := by
      rw [ht, add_sub_cancel_left, map_mul, map_pow, map_pow, hui, hϖ]
      simp only [one_pow, one_mul]
      rw [← WithZero.exp_nsmul, ← WithZero.exp_zero, WithZero.exp_lt_exp]; norm_num
    have htsq := ManinKP.TauHilbert.adicCompletion_isSquare_of_val_sub_one_lt v hv2 t hvt
    have ht0 : t ≠ 0 := by
      intro h0; rw [h0, zero_sub, Valuation.map_neg, map_one] at hvt; exact lt_irrefl _ hvt
    have e5 : (u * ϖ⁻¹ - (-2 * u⁻¹ * ϖ - u * ϖ⁻¹)) * ϖ = 2 * u * t := by
      rw [ht]; field_simp; ring
    have h2u : 2 * u ≠ 0 := mul_ne_zero h20 hu0
    rw [e5, ← sqClass_eq_one_iff (mul_ne_zero h2u ht0), ← sqClass_eq_one_iff h2u,
      sqClass_mul h2u ht0, (sqClass_eq_one_iff ht0).2 htsq, mul_one]

theorem exists_nonsq_unit (hv2 : (2 : 𝓞 K) ∉ v.asIdeal) :
    ∃ w : v.adicCompletion K, Valued.v w = 1 ∧ ¬ IsSquare w := by
  obtain ⟨u, hu, hns⟩ := exists_nonsquare_unit v hv2
  exact ⟨_, (val_eq_one_iff_not_mem v u).2 hu, not_isSquare_of_nonsquare v u hu hns⟩

theorem exists_centreS2 (hv2 : (2 : 𝓞 K) ∉ v.asIdeal) {ϖ : v.adicCompletion K}
    (hϖ : Valued.v ϖ = WithZero.exp (-1)) (η : Prop) :
    ∃ c, c ∈ setS2 v ∧ c ∈ setEta v ϖ η := by
  have h2 := ManinKP.TauHilbert.adicCompletion_val_two v hv2
  by_cases hη : η
  · obtain ⟨hS, hE⟩ := centreS2_spec v hv2 h2 hϖ
    exact ⟨_, hS, show (_ ↔ η) by rw [hE]; exact ⟨fun _ => hη, fun _ => ⟨2, rfl⟩⟩⟩
  · obtain ⟨w, hw, hns⟩ := exists_nonsq_unit v hv2
    have hu : Valued.v (2 * w) = 1 := by rw [map_mul, h2, hw, one_mul]
    obtain ⟨hS, hE⟩ := centreS2_spec v hv2 hu hϖ
    have hw0 := ne_zero_of_val_eq_one v hw
    have key : IsSquare (2 * (2 * w)) → IsSquare w := by
      intro h
      rw [← sqClass_eq_one_iff hw0, ← sqClass_mul_sq hw0 (two_ne_zero_adic v)]
      rw [← sqClass_eq_one_iff (mul_ne_zero (two_ne_zero_adic v)
        (mul_ne_zero (two_ne_zero_adic v) hw0))] at h
      rw [← h]; congr 1; ring
    exact ⟨_, hS, show (_ ↔ η) by
      rw [hE]; exact ⟨fun h => absurd (key h) hns, fun h => absurd h hη⟩⟩

theorem exists_centreS3 (hv2 : (2 : 𝓞 K) ∉ v.asIdeal) :
    ∃ c, c ∈ setS3 v ∧ c ∈ setNsq v ∧ c.1 ≠ 0 := by
  have h2 := ManinKP.TauHilbert.adicCompletion_val_two v hv2
  obtain ⟨t, ht, hns⟩ := exists_nonsq_unit v hv2
  have hϖ := val_unif v
  refine ⟨(t, t - unif v), ⟨ht, ?_, ?_⟩, hns, ne_zero_of_val_eq_one v ht⟩
  · show Valued.v (t + (t - unif v)) = 1
    rw [show t + (t - unif v) = 2 * t + -unif v by ring, val_add_of_lt v, map_mul, h2, ht, one_mul]
    rw [Valuation.map_neg, hϖ, map_mul, h2, ht, one_mul, ← WithZero.exp_zero, WithZero.exp_lt_exp]
    norm_num
  · show Valued.v (t - (t - unif v)) = _
    rw [show t - (t - unif v) = unif v by ring, hϖ]

def setSq : Set (v.adicCompletion K × v.adicCompletion K) := {q | IsSquare (q.1 + q.2)}

theorem setSq_mem_nhds {c : v.adicCompletion K × v.adicCompletion K} (hc : c ∈ setSq v)
    (h0 : c.1 + c.2 ≠ 0) : setSq v ∈ 𝓝 c := by
  filter_upwards [eventually_isSquare_iff v (continuous_fst.add continuous_snd) h0] with q hq
  exact hq.2 hc

theorem centre13_spec :
    ((1, 3) : v.adicCompletion K × v.adicCompletion K) ∈ setSq v ∧
      (1 : v.adicCompletion K) ≠ 0 ∧ (1 : v.adicCompletion K) + 3 ≠ 0 ∧
      (1 : v.adicCompletion K) - 3 ≠ 0 := by
  have h2 := two_ne_zero_adic v
  have h4 := four_ne_zero_adic v
  refine ⟨⟨2, by show (1 : v.adicCompletion K) + 3 = 2 * 2; norm_num⟩, one_ne_zero, ?_, ?_⟩
  · rw [show (1 : v.adicCompletion K) + 3 = 4 by norm_num]; exact h4
  · rw [show (1 : v.adicCompletion K) - 3 = -2 by norm_num]; exact neg_ne_zero.2 h2

end Sets

section Global

theorem vmod_eq_one {x : K} (hx : x ≠ 0) (h : v.valuation K x = 1) :
    v.valuationOfNeZeroMod 2 (ManinKP.ZywinaPhiHat.sqClass x) = 1 := by
  rw [ManinKP.ZywinaRegions.sqClass_of_ne hx, HeightOneSpectrum.valuationOfNeZeroMod_mk_eq_one_iff]
  have : v.valuationOfNeZero (Units.mk0 x hx) = 1 := by
    apply WithZero.coe_inj.1
    rw [HeightOneSpectrum.valuationOfNeZero_eq]; exact h
  rw [this]; exact dvd_zero _

theorem vmod_eq_ofAdd_one {x : K} (hx : x ≠ 0) {m : ℤ} (hm : Odd m)
    (h : v.valuation K x = WithZero.exp m) :
    v.valuationOfNeZeroMod 2 (ManinKP.ZywinaPhiHat.sqClass x) = Multiplicative.ofAdd 1 := by
  rcases ManinKP.ZywinaSelmer.zmod2_cases (v.valuationOfNeZeroMod 2
    (ManinKP.ZywinaPhiHat.sqClass x)) with h1 | h1
  · exfalso
    rw [ManinKP.ZywinaRegions.sqClass_of_ne hx,
      HeightOneSpectrum.valuationOfNeZeroMod_mk_eq_one_iff] at h1
    have : v.valuationOfNeZero (Units.mk0 x hx) = Multiplicative.ofAdd m := by
      apply WithZero.coe_inj.1
      rw [HeightOneSpectrum.valuationOfNeZero_eq]; exact h
    rw [this, toAdd_ofAdd] at h1
    obtain ⟨k, hk⟩ := hm
    omega
  · exact h1

theorem val_two_K (hv2 : (2 : 𝓞 K) ∉ v.asIdeal) : v.valuation K (2 : K) = 1 := by
  rw [← ManinKP.ZywinaRegions.val_algebraMap, map_ofNat]
  exact ManinKP.TauHilbert.adicCompletion_val_two v hv2

theorem val_generator {π : 𝓞 K} (hp : v.asIdeal = Ideal.span {π}) :
    v.valuation K (π : K) = WithZero.exp (-1) := by
  have hπ : π ≠ 0 := by
    rintro rfl; apply v.ne_bot; rw [hp, Ideal.span_singleton_eq_bot]
  rw [HeightOneSpectrum.valuation_of_algebraMap]
  exact HeightOneSpectrum.intValuation_singleton _ hπ hp

theorem val_generator_ne {p : HeightOneSpectrum (𝓞 K)} {π : 𝓞 K} (hp : p.asIdeal = Ideal.span {π})
    (hvp : v ≠ p) : v.valuation K (π : K) = 1 := by
  rw [HeightOneSpectrum.valuation_of_algebraMap, HeightOneSpectrum.intValuation_eq_one_iff]
  intro hmem
  apply hvp
  have hle : p.asIdeal ≤ v.asIdeal := by
    rw [hp, Ideal.span_le, Set.singleton_subset_iff]; exact hmem
  exact (HeightOneSpectrum.ext ((p.isPrime.isMaximal p.ne_bot).eq_of_le v.isPrime.ne_top hle)).symm

theorem isUnit_two_integer {S : Set (HeightOneSpectrum (𝓞 K))}
    (hS : ∀ v : HeightOneSpectrum (𝓞 K), (2 : 𝓞 K) ∈ v.asIdeal → v ∈ S) :
    IsUnit (2 : S.integer K) := by
  have h2 : ∀ v ∉ S, v.valuation K (2 : K) = 1 := fun v hv =>
    val_two_K v (fun h => hv (hS v h))
  refine isUnit_iff_exists_inv.2
    ⟨⟨(2 : K)⁻¹, fun v hv => by rw [map_inv₀, h2 v hv, inv_one]⟩, Subtype.ext ?_⟩
  show (2 : K) * (2 : K)⁻¹ = 1
  exact mul_inv_cancel₀ two_ne_zero

end Global

end ManinKP.ZywinaRegion

end

section

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField Topology Filter

namespace ManinKP.ZywinaRegion

section PerPair

open ManinKP.ZywinaPhiHat ManinKP.ZywinaSelmer ManinKP.ZywinaKill ManinKP.ZywinaLocal
open scoped Classical

theorem odd_neg_one' : Odd (-1 : ℤ) := ⟨-1, by norm_num⟩

theorem card_selPhi_of_local (hQR : QuadraticReciprocityK) {K : Type} [Field K] [NumberField K]
    (a b d : K) (S0 S1 S2 S3 : Finset (HeightOneSpectrum (𝓞 K)))
    (p₀ p₁ q₁ q₂ q₃ : HeightOneSpectrum (𝓞 K)) (π₁ : 𝓞 K) (V : Subgroup (Units.modPow K 2))
    (ha0 : a ≠ 0)
    (hdy : ∀ v : HeightOneSpectrum (𝓞 K), (2 : 𝓞 K) ∈ v.asIdeal → v ∈ S0)
    (hd : ∀ v ∉ S0, v.valuation K d = 1)
    (hS2A : ∀ p ∈ S2, p ∉ S0 ∪ S1)
    (hS3T : ∀ p ∈ S3, p ∉ S0 ∪ S1 ∪ S2)
    (hq₁S : q₁ ∉ S0 ∪ S1 ∪ S2 ∪ S3) (hq₂S : q₂ ∉ S0 ∪ S1 ∪ S2 ∪ S3)
    (hq₃S : q₃ ∉ S0 ∪ S1 ∪ S2 ∪ S3)
    (hout : ∀ v ∉ S0 ∪ S1 ∪ S2 ∪ S3, v ≠ q₁ → v ≠ q₂ → v ≠ q₃ →
      v.valuation K a = 1 ∧ v.valuation K (a + b) = 1 ∧ v.valuation K (a - b) = 1)
    (hq₁ : q₁.valuation K a = WithZero.exp (-1) ∧ q₁.valuation K (a + b) = 1 ∧
      q₁.valuation K (a - b) = 1)
    (hq₂ : q₂.valuation K a = 1 ∧ q₂.valuation K (a + b) = WithZero.exp (-1) ∧
      q₂.valuation K (a - b) = 1)
    (hq₃ : q₃.valuation K a = 1 ∧ q₃.valuation K (a + b) = 1 ∧
      q₃.valuation K (a - b) = WithZero.exp (-1))
    (hS3 : ∀ p ∈ S3, p.valuation K a = 1 ∧ p.valuation K (a + b) = 1 ∧
      p.valuation K (a - b) = WithZero.exp (-1))
    (hp₀ : p₀ ∈ S3) (hp₀a : ¬ IsLocSq p₀ a)
    (hS2 : ∀ p ∈ S2, p.valuation K (a - b) = WithZero.exp 1)
    (hp₁ : p₁ ∈ S2) (hp₁π : p₁.asIdeal = Ideal.span {π₁})
    (hloc : ∀ v ∈ S0 ∪ S1, IsLocSq v (π₁ : K)) (hinf : ∀ w : InfinitePlace K, IsInfSq w (π₁ : K))
    (hη : IsLocSq p₁ ((a - b) * (π₁ : K)) ↔
      Odd (((S2.erase p₁) ∪ S3).filter (fun v => ¬ IsLocSq v (π₁ : K))).card)
    (hT₀ : ∀ τ ∈ selmerGroup (R := 𝓞 K) (K := K)
      (S := ((S0 ∪ S1 ∪ S2 : Finset _) : Set (HeightOneSpectrum (𝓞 K)))) (n := 2),
        locRes p₀ τ = 1)
    (hπ0 : (π₁ : K) ≠ 0)
    (hV : ∀ τ ∈ V, (∀ p ∈ S3, locRes p τ = 1) →
      τ = 1 ∨ τ = QuotientGroup.mk (Units.mk0 (π₁ : K) hπ0))
    (hSelV : ∀ τ ∈ selmerGroup (R := 𝓞 K) (K := K)
      (S := ((S0 ∪ S1 ∪ S2 : Finset _) : Set (HeightOneSpectrum (𝓞 K)))) (n := 2),
        τ ∈ selPhi (zA a b d) (zB a b d) → τ ∈ V) :
    Nat.card (selPhi (zA a b d) (zB a b d)) = 2 := by
  have h2 : ∀ v ∉ S0, (2 : 𝓞 K) ∉ v.asIdeal := fun v hv h => hv (hdy v h)
  have hS3S0 : ∀ p ∈ S3, p ∉ S0 := fun p hp h => hS3T p hp (by simp [h])
  have hS3S2 : ∀ p ∈ S3, p ∉ S2 := fun p hp h => hS3T p hp (by simp [h])
  have hS2S0 : ∀ p ∈ S2, p ∉ S0 := fun p hp h => hS2A p hp (by simp [h])
  have hq₁0 : q₁ ∉ S0 := fun h => hq₁S (by simp [h])
  have hq₂0 : q₂ ∉ S0 := fun h => hq₂S (by simp [h])
  have hq₃0 : q₃ ∉ S0 := fun h => hq₃S (by simp [h])
  have hq₁T : q₁ ∉ ((S0 ∪ S1 ∪ S2 : Finset _) : Set (HeightOneSpectrum (𝓞 K))) :=
    fun h => hq₁S (by simp only [Finset.coe_union, Set.mem_union, Finset.mem_coe] at h; simp; tauto)
  have hq₂T : q₂ ∉ ((S0 ∪ S1 ∪ S2 : Finset _) : Set (HeightOneSpectrum (𝓞 K))) :=
    fun h => hq₂S (by simp only [Finset.coe_union, Set.mem_union, Finset.mem_coe] at h; simp; tauto)
  have hgood : ∀ v ∉ ((S0 ∪ S1 ∪ S2 : Finset _) : Set (HeightOneSpectrum (𝓞 K))) ∪ {q₁, q₂},
      (2 : 𝓞 K) ∉ v.asIdeal ∧ v.valuation K a = 1 ∧ v.valuation K (a + b) = 1 ∧
        v.valuation K d = 1 := by
    intro v hv
    simp only [Finset.coe_union, Set.mem_union, Finset.mem_coe, Set.mem_insert_iff,
      Set.mem_singleton_iff, not_or] at hv
    obtain ⟨⟨⟨hv0, hv1⟩, hv2⟩, hvq₁, hvq₂⟩ := hv
    refine ⟨h2 v hv0, ?_, ?_, hd v hv0⟩
    · by_cases h3 : v ∈ S3
      · exact (hS3 v h3).1
      by_cases hq : v = q₃
      · rw [hq]; exact hq₃.1
      exact (hout v (by simp [hv0, hv1, hv2, h3]) hvq₁ hvq₂ hq).1
    · by_cases h3 : v ∈ S3
      · exact (hS3 v h3).2.1
      by_cases hq : v = q₃
      · rw [hq]; exact hq₃.2.1
      exact (hout v (by simp [hv0, hv1, hv2, h3]) hvq₁ hvq₂ hq).2.1
  have hSel := selPhi_le_selmerGroup a b d _ hgood
  have hA : sqClass a ∈ selmerGroup (R := 𝓞 K) (K := K)
      (S := ((S0 ∪ S1 ∪ S2 : Finset _) : Set (HeightOneSpectrum (𝓞 K))) ∪ {q₁, q₂}) (n := 2) :=
    fun v hv => vmod_eq_one v ha0 (hgood v hv).2.1
  have hA₁ := vmod_eq_ofAdd_one q₁ ha0 odd_neg_one' hq₁.1
  have hA₂ := vmod_eq_one q₂ ha0 hq₂.1
  have hge : zA a b d ^ 2 - 4 * zB a b d = 2 ^ 3 * a * (a + b) ^ 3 * d ^ 2 := by
    simp only [zA, zB]; ring
  have hgv : q₂.valuation K (zA a b d ^ 2 - 4 * zB a b d) = WithZero.exp (-3) := by
    rw [hge, map_mul, map_mul, map_mul, map_pow, map_pow, map_pow, hq₂.1, hq₂.2.1, hd q₂ hq₂0,
      val_two_K q₂ (h2 q₂ hq₂0)]
    simp only [one_pow, one_mul, mul_one, ← WithZero.exp_nsmul]
    norm_num
  have hg0 : zA a b d ^ 2 - 4 * zB a b d ≠ 0 := by
    intro h; rw [h, map_zero] at hgv; exact exp_ne_zero' _ hgv.symm
  have hg : sqClass (zA a b d ^ 2 - 4 * zB a b d) ∈ selPhi (zA a b d) (zB a b d) :=
    sqClass_const_mem_selPhiHat _ _
  have hg₂ := vmod_eq_ofAdd_one q₂ hg0 ⟨-2, by norm_num⟩ hgv
  have hA₀ : locRes p₀ (sqClass a) ≠ 1 := by
    rw [ManinKP.ZywinaRegions.sqClass_of_ne ha0, Ne, locRes_mk_eq_one_iff]; exact hp₀a
  have hloc3 : ∀ p ∈ S3, ∀ σ ∈ selPhi (zA a b d) (zB a b d), locRes p σ = 1 := fun p hp =>
    selPhi_locRes_eq_one a b d p (h2 p (hS3S0 p hp)) (hS3 p hp).1 (hS3 p hp).2.1
      (hd p (hS3S0 p hp)) (hS3 p hp).2.2
  have hSel₀ := hloc3 p₀ hp₀
  have hSel₃ : ∀ σ ∈ selPhi (zA a b d) (zB a b d), ∀ p ∈ S3, locRes p σ = 1 :=
    fun σ hσ p hp => hloc3 p hp σ hσ
  have hSelq₃ := selPhi_locRes_eq_one a b d q₃ (h2 q₃ hq₃0) hq₃.1 hq₃.2.1 (hd q₃ hq₃0) hq₃.2.2

  have hp₁3 : p₁ ∉ S3 := fun h => hS3S2 p₁ h hp₁
  have hq₃2 : q₃ ∉ S2 := fun h => hq₃S (by simp [h])
  have hq₃3 : q₃ ∉ S3 := fun h => hq₃S (by simp [h])
  have hpq : p₁ ≠ q₃ := fun h => hq₃2 (h ▸ hp₁)
  have hamb0 : a - b ≠ 0 := by
    intro h; have := hq₃.2.2; rw [h, map_zero] at this; exact exp_ne_zero' _ this.symm
  have hx : (a - b) * (π₁ : K) ≠ 0 := mul_ne_zero hamb0 hπ0
  have hqπ : q₃.valuation K (π₁ : K) = 1 := val_generator_ne q₃ hp₁π hpq.symm
  have h37 : ¬ IsLocSq q₃ (π₁ : K) := by
    refine zywina_lemma37 hQR (π₁ : K) ((a - b) * π₁) hπ0 hx p₁ q₃ hpq ((S2.erase p₁) ∪ S3)
      (by simp [hp₁3]) (by simp [hq₃2, hq₃3]) hinf (h2 p₁ (hS2S0 p₁ hp₁))
      ⟨-1, odd_neg_one', val_generator p₁ hp₁π⟩ ?_ (h2 q₃ hq₃0) hqπ
      ⟨-1, odd_neg_one', by rw [map_mul, hq₃.2.2, hqπ, mul_one]⟩ ?_ ?_ hη
    · rw [map_mul, hS2 p₁ hp₁, val_generator p₁ hp₁π, ← WithZero.exp_add]; simp
    · intro v hv
      right
      rcases Finset.mem_union.1 hv with hv | hv
      · obtain ⟨hvp, hv2⟩ := Finset.mem_erase.1 hv
        have hπv := val_generator_ne v hp₁π hvp
        exact ⟨h2 v (hS2S0 v hv2), hπv, 1, odd_one, by rw [map_mul, hS2 v hv2, hπv, mul_one]⟩
      · have hπv := val_generator_ne v hp₁π (fun h => hp₁3 (h ▸ hv))
        exact ⟨h2 v (hS3S0 v hv), hπv, -1, odd_neg_one', by
          rw [map_mul, (hS3 v hv).2.2, hπv, mul_one]⟩
    · intro v hvE hvp hvq
      by_cases hA : v ∈ S0 ∪ S1
      · exact Or.inl (hloc v hA)
      right
      have hv2 : v ∉ S2 := fun h => hvE (by simp [h, hvp])
      have hv3 : v ∉ S3 := fun h => hvE (by simp [h])
      have hvS : v ∉ S0 ∪ S1 ∪ S2 ∪ S3 := by
        simp only [Finset.mem_union, not_or] at hA ⊢; exact ⟨⟨hA, hv2⟩, hv3⟩
      have hv0 : v ∉ S0 := fun h => hA (by simp [h])
      have hπv := val_generator_ne v hp₁π hvp
      have hab1 : v.valuation K (a - b) = 1 := by
        by_cases h1 : v = q₁
        · rw [h1]; exact hq₁.2.2
        by_cases h2' : v = q₂
        · rw [h2']; exact hq₂.2.2
        exact (hout v hvS h1 h2' hvq).2.2
      exact ⟨h2 v hv0, hπv, 0, Even.zero, by rw [map_mul, hab1, hπv, mul_one, WithZero.exp_zero]⟩
  have hg1 : sqClass (zA a b d ^ 2 - 4 * zB a b d) ≠ 1 := by
    intro h; rw [h, map_one] at hg₂; exact absurd hg₂ (by decide)
  exact card_selPhi_eq_two_zywina a b d _ q₁ q₂ q₃ p₀ hq₁T hq₂T (sqClass a) _
    (Units.mk0 (π₁ : K) hπ0) S3 V hSel hA hA₁ hA₂ hg hg₂ hT₀ hA₀ hSel₀ hV hSelV hSel₃ hSelq₃
    h37 hg1

end PerPair

section Main

open ManinKP.ZywinaPhiHat ManinKP.ZywinaSelmer ManinKP.ZywinaKill ManinKP.ZywinaLocal
  ManinKP.ZywinaDyadic ManinKP.ZywinaRegions ManinKP.ZywinaCount ManinKP.ZywinaFinal
  ManinKP.ZywinaPhiHatIneq
open scoped Classical

theorem zB_neg_of_real {K : Type} [Field K] [NumberField K] {a b d : K} (hd : d ≠ 0)
    (hreal : ∀ (w : InfinitePlace K) (hw : w.IsReal),
      0 < InfinitePlace.embedding_of_isReal hw a ∧
        InfinitePlace.embedding_of_isReal hw a < InfinitePlace.embedding_of_isReal hw b) :
    ∀ (w : InfinitePlace K) (hw : w.IsReal), InfinitePlace.embedding_of_isReal hw (zB a b d) < 0 := by
  intro w hw
  obtain ⟨h0, hlt⟩ := hreal w hw
  set e := InfinitePlace.embedding_of_isReal hw
  have hed : e d ≠ 0 := (map_ne_zero e).2 hd
  have hd2 : 0 < e d ^ 2 := lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 hed))
  have hab : 0 < e a + e b := by linarith
  rw [show zB a b d = (2 * a * (a + b) ^ 2 * d ^ 2) * (a - b) by simp only [zB]; ring, map_mul]
  apply mul_neg_of_pos_of_neg
  · simp only [map_mul, map_pow, map_add, map_ofNat]
    exact mul_pos (mul_pos (mul_pos two_pos h0) (pow_pos hab 2)) hd2
  · rw [map_sub]; linarith

set_option maxHeartbeats 1600000 in

theorem zywinaRegionData (hR : RayClassPrimes) (hQR : QuadraticReciprocityK)
    (hDy : DyadicSquareClassCount) (hW : WeakApproxSquareClasses)
    (hF : MultiquadraticFrobenius) : ZywinaRegionData := by
  intro K _ _ _ D hD
  have hD0 : D ≠ 0 := by rintro rfl; exact hD ⟨0, by ring⟩

  obtain ⟨Scg, hScg⟩ := exists_classGroup_trivial (K := K)
  set S0 : Finset (HeightOneSpectrum (𝓞 K)) := Scg ∪
    (finite_setOf_valuation_ne_one (K := K) (two_ne_zero : (2 : K) ≠ 0)).toFinset ∪
    (finite_setOf_valuation_ne_one (K := K) hD0).toFinset with hS0def
  have hdy : ∀ v : HeightOneSpectrum (𝓞 K), (2 : 𝓞 K) ∈ v.asIdeal → v ∈ S0 := by
    intro v hv
    refine Finset.mem_union_left _ (Finset.mem_union_right _ ?_)
    rw [Set.Finite.mem_toFinset]
    intro h
    rw [show (2 : K) = algebraMap (𝓞 K) K 2 from (map_ofNat _ 2).symm, valuation_of_algebraMap,
      intValuation_eq_one_iff] at h
    exact h hv
  have hDv : ∀ v ∉ S0, v.valuation K D = 1 := by
    intro v hv
    by_contra h
    exact hv (Finset.mem_union_right _ ((Set.Finite.mem_toFinset _).2 h))
  have hPID : ∀ T : Finset (HeightOneSpectrum (𝓞 K)), S0 ⊆ T →
      Subsingleton (ClassGroup ((T : Set (HeightOneSpectrum (𝓞 K))).integer K)) :=
    fun T hT => hScg T (fun v hv => hT (Finset.mem_union_left _ (Finset.mem_union_left _ hv)))
  have h2S0 : ∀ v ∉ S0, (2 : 𝓞 K) ∉ v.asIdeal := fun v hv h => hv (hdy v h)

  obtain ⟨S1, J, c, hdisj01, hJS1, hcS0, hnd, hnhds, hg₁, hg_D, hf, hJodd, hS1loc, -, -, hab31⟩ :=
    ManinKP.ZywinaBalance.zywina_lemma31 hW hF S0 hdy hD hDv (fun _ => (1, 3))
      (fun v _ => (centre13_spec v).2)

  obtain ⟨S2, π₁, p₁, n, hdisj2, -, -, hsplit, hp₁S2, hp₁, hp₁loc, hp₁inf, -, -, h33₁, h33_D,
      hn₁, hn_D, hne, hmem₁, hmem_D⟩ :=
    zywina_lemma33 hR hQR hDy S0 S1 hdisj01 hD0 hdy hDv hPID
      (fun v => phiCentre v 1 (c v).1 (c v).2) (fun v => phiCentre v D (c v).1 (c v).2)
      hg₁ hg_D hf ∅
  have hπ0 : ((π₁ : 𝓞 K) : K) ≠ 0 := by
    intro h; apply hne; rw [h]; simp [sqClass]

  obtain ⟨p₀, S3, hp₀, hS3c, hS3F, hT₀, -, hV₁, hV_D⟩ :=
    zywina_lemma34 hF (S0 ∪ S1 ∪ S2)
      (Vd (S0 ∪ S1 ∪ S2) (S0 ∪ S1) (fun v => phiCentre v 1 (c v).1 (c v).2))
      (Vd (S0 ∪ S1 ∪ S2) (S0 ∪ S1) (fun v => phiCentre v D (c v).1 (c v).2))
      (sqClass ((π₁ : 𝓞 K) : K)) hne hmem₁ hmem_D n hn₁.le hn_D.le (S0 ∪ S1 ∪ S2)
  rw [sqClass_of_ne hπ0] at hV₁ hV_D

  have hA2 : ∀ p ∈ S0 ∪ S1, p ∉ S2 := fun p hp => Finset.disjoint_left.1 hdisj2 hp
  have hS2A : ∀ p ∈ S2, p ∉ S0 ∪ S1 := fun p hp h => hA2 p h hp
  have hS3T : ∀ p ∈ S3, p ∉ S0 ∪ S1 ∪ S2 := hS3F
  have hp₁A : p₁ ∉ S0 ∪ S1 := hS2A p₁ hp₁S2
  have hp₁0 : p₁ ∉ S0 := fun h => hp₁A (Finset.mem_union_left _ h)

  set η : Prop := Odd (((S2.erase p₁) ∪ S3).filter
    (fun v => ¬ IsLocSq v ((π₁ : 𝓞 K) : K))).card with hηdef

  let Q : ∀ p : HeightOneSpectrum (𝓞 K), Set (p.adicCompletion K × p.adicCompletion K) := fun p =>
    {q | (p ∈ S0 ∪ S1 → q ∈ regionU p 1 (c p).1 (c p).2 ∧ q ∈ regionU p D (c p).1 (c p).2) ∧
      (p ∈ S0 → q ∈ setSq p) ∧ (p ∈ S2 → q ∈ setS2 p) ∧
      (p = p₁ → q ∈ setEta p (algebraMap K (p.adicCompletion K) ((π₁ : 𝓞 K) : K)) η) ∧
      (p ∈ S3 → q ∈ setS3 p ∧ q ∈ setNsq p)}
  have hQ : ∀ p ∈ S0 ∪ S1 ∪ S2 ∪ S3, ∃ x, Q p ∈ 𝓝 x := by
    intro p hp
    rcases Finset.mem_union.1 hp with hp | hp3
    · rcases Finset.mem_union.1 hp with hpA | hp2
      · have hp2 : p ∉ S2 := hA2 p hpA
        have hp3 : p ∉ S3 := fun h => hS3T p h (Finset.mem_union_left _ hpA)
        have hpp : p ≠ p₁ := fun h => hp2 (h ▸ hp₁S2)
        refine ⟨((c p).1, (c p).2), ?_⟩
        have hU := hnhds p hpA
        by_cases h0 : p ∈ S0
        · have hsq : ((c p).1, (c p).2) ∈ setSq p := by
            rw [Prod.mk.eta, hcS0 p h0]; exact (centre13_spec p).1
          filter_upwards [hU.1, hU.2, setSq_mem_nhds p hsq (hnd p hpA).2.1] with q h1 h2 h3
          exact ⟨fun _ => ⟨h1, h2⟩, fun _ => h3, fun h => absurd h hp2, fun h => absurd h hpp,
            fun h => absurd h hp3⟩
        · filter_upwards [hU.1, hU.2] with q h1 h2
          exact ⟨fun _ => ⟨h1, h2⟩, fun h => absurd h h0, fun h => absurd h hp2,
            fun h => absurd h hpp, fun h => absurd h hp3⟩
      · have hpA : p ∉ S0 ∪ S1 := hS2A p hp2
        have hp0 : p ∉ S0 := fun h => hpA (Finset.mem_union_left _ h)
        have hp3 : p ∉ S3 := fun h => hS3T p h (Finset.mem_union_right _ hp2)
        by_cases hpp : p = p₁
        · subst hpp
          have hϖ : Valued.v (algebraMap K (p.adicCompletion K) ((π₁ : 𝓞 K) : K)) =
              WithZero.exp (-1) := by
            rw [val_algebraMap]; exact val_generator p hp₁
          obtain ⟨x, hx2, hxη⟩ := exists_centreS2 p (h2S0 p hp0) hϖ η
          refine ⟨x, ?_⟩
          filter_upwards [setS2_mem_nhds p hx2, setEta_mem_nhds p (ne_zero_of_val_eq_exp p hϖ) hxη
            (ne_zero_of_val_eq_exp p hx2.2.2.1)] with q h1 h2
          exact ⟨fun h => absurd h hpA, fun h => absurd h hp0, fun _ => h1, fun _ => h2,
            fun h => absurd h hp3⟩
        · obtain ⟨x, hx2, -⟩ := exists_centreS2 p (h2S0 p hp0) (val_unif p) True
          refine ⟨x, ?_⟩
          filter_upwards [setS2_mem_nhds p hx2] with q h1
          exact ⟨fun h => absurd h hpA, fun h => absurd h hp0, fun _ => h1, fun h => absurd h hpp,
            fun h => absurd h hp3⟩
    · have hpT := hS3T p hp3
      have hp0 : p ∉ S0 := fun h => hpT (by simp [h])
      have hpA : p ∉ S0 ∪ S1 := fun h => hpT (Finset.mem_union_left _ h)
      have hp2 : p ∉ S2 := fun h => hpT (Finset.mem_union_right _ h)
      have hpp : p ≠ p₁ := fun h => hp2 (h ▸ hp₁S2)
      obtain ⟨x, hx3, hxn, hx0⟩ := exists_centreS3 p (h2S0 p hp0)
      refine ⟨x, ?_⟩
      filter_upwards [setS3_mem_nhds p hx3, setNsq_mem_nhds p hxn hx0] with q h1 h2
      exact ⟨fun h => absurd h hpA, fun h => absurd h hp0, fun h => absurd h hp2,
        fun h => absurd h hpp, fun _ => ⟨h1, h2⟩⟩
  choose xc hxc using hQ
  have hball : ∀ p ∈ S0 ∪ S1 ∪ S2 ∪ S3, ∃ (a₀ b₀ : K) (N : ℕ), ∀ M : ℕ, N ≤ M → ∀ a b : K,
      InAdicBall p a₀ a M → InAdicBall p b₀ b M →
        (algebraMap K (p.adicCompletion K) a, algebraMap K (p.adicCompletion K) b) ∈ Q p :=
    fun p hp => exists_global_ball p (hxc p hp)
  choose! a₀ b₀ Nf hab using hball
  refine ⟨S0 ∪ S1 ∪ S2 ∪ S3, a₀, b₀, (S0 ∪ S1 ∪ S2 ∪ S3).sup Nf,
    isUnit_two_integer (fun v hv => Finset.mem_coe.2 (by simp [hdy v hv])), ?_⟩
  intro a b hP hin hreal
  have hloc : ∀ p ∈ S0 ∪ S1 ∪ S2 ∪ S3,
      (algebraMap K (p.adicCompletion K) (a : K), algebraMap K (p.adicCompletion K) (b : K)) ∈ Q p :=
    fun p hp => hab p hp _ (Finset.le_sup hp) _ _ (hin p hp).1 (hin p hp).2
  set A' : K := (a : K)
  set B' : K := (b : K)
  have hcab : (((a + b : ((S0 ∪ S1 ∪ S2 ∪ S3 : Finset _) : Set (HeightOneSpectrum (𝓞 K))).integer K)) : K) = A' + B' := rfl
  have hcamb : (((a - b : ((S0 ∪ S1 ∪ S2 ∪ S3 : Finset _) : Set (HeightOneSpectrum (𝓞 K))).integer K)) : K) = A' - B' := rfl

  set q₁ := qOf hP.1
  set q₂ := qOf hP.2.1
  set q₃ := qOf hP.2.2.1
  have h12 : q₁ ≠ q₂ := qOf_ne_of_not_associated hP.1 hP.2.1 hP.2.2.2.1
  have h13 : q₁ ≠ q₃ := qOf_ne_of_not_associated hP.1 hP.2.2.1 hP.2.2.2.2.1
  have h23 : q₂ ≠ q₃ := qOf_ne_of_not_associated hP.2.1 hP.2.2.1 hP.2.2.2.2.2
  have hq₁S : q₁ ∉ S0 ∪ S1 ∪ S2 ∪ S3 := fun h => qOf_notMem hP.1 (Finset.mem_coe.2 h)
  have hq₂S : q₂ ∉ S0 ∪ S1 ∪ S2 ∪ S3 := fun h => qOf_notMem hP.2.1 (Finset.mem_coe.2 h)
  have hq₃S : q₃ ∉ S0 ∪ S1 ∪ S2 ∪ S3 := fun h => qOf_notMem hP.2.2.1 (Finset.mem_coe.2 h)
  have hnS : ∀ {v}, v ∉ S0 ∪ S1 ∪ S2 ∪ S3 →
      v ∉ ((S0 ∪ S1 ∪ S2 ∪ S3 : Finset _) : Set (HeightOneSpectrum (𝓞 K))) :=
    fun hv h => hv (Finset.mem_coe.1 h)
  have hq₁ : q₁.valuation K A' = WithZero.exp (-1) ∧ q₁.valuation K (A' + B') = 1 ∧
      q₁.valuation K (A' - B') = 1 :=
    ⟨valuation_qOf hP.1, by rw [← hcab]; exact valuation_eq_one_of_ne_qOf hP.2.1 (hnS hq₁S) h12,
      by rw [← hcamb]; exact valuation_eq_one_of_ne_qOf hP.2.2.1 (hnS hq₁S) h13⟩
  have hq₂ : q₂.valuation K A' = 1 ∧ q₂.valuation K (A' + B') = WithZero.exp (-1) ∧
      q₂.valuation K (A' - B') = 1 :=
    ⟨valuation_eq_one_of_ne_qOf hP.1 (hnS hq₂S) h12.symm, by rw [← hcab]; exact valuation_qOf hP.2.1,
      by rw [← hcamb]; exact valuation_eq_one_of_ne_qOf hP.2.2.1 (hnS hq₂S) h23⟩
  have hq₃ : q₃.valuation K A' = 1 ∧ q₃.valuation K (A' + B') = 1 ∧
      q₃.valuation K (A' - B') = WithZero.exp (-1) :=
    ⟨valuation_eq_one_of_ne_qOf hP.1 (hnS hq₃S) h13.symm,
      by rw [← hcab]; exact valuation_eq_one_of_ne_qOf hP.2.1 (hnS hq₃S) h23.symm,
      by rw [← hcamb]; exact valuation_qOf hP.2.2.1⟩
  have hout : ∀ v ∉ S0 ∪ S1 ∪ S2 ∪ S3, v ≠ q₁ → v ≠ q₂ → v ≠ q₃ →
      v.valuation K A' = 1 ∧ v.valuation K (A' + B') = 1 ∧ v.valuation K (A' - B') = 1 :=
    fun v hv h1 h2 h3 => ⟨valuation_eq_one_of_ne_qOf hP.1 (hnS hv) h1,
      by rw [← hcab]; exact valuation_eq_one_of_ne_qOf hP.2.1 (hnS hv) h2,
      by rw [← hcamb]; exact valuation_eq_one_of_ne_qOf hP.2.2.1 (hnS hv) h3⟩
  have ha0 : A' ≠ 0 := by
    intro h; have := hq₁.1; rw [h, map_zero] at this; exact exp_ne_zero' _ this.symm

  have hmemS : ∀ {p}, p ∈ S0 ∪ S1 → p ∈ S0 ∪ S1 ∪ S2 ∪ S3 := fun h => by simp at h ⊢; tauto
  have hmem2 : ∀ {p}, p ∈ S2 → p ∈ S0 ∪ S1 ∪ S2 ∪ S3 := fun h => by simp [h]
  have hmem3 : ∀ {p}, p ∈ S3 → p ∈ S0 ∪ S1 ∪ S2 ∪ S3 := fun h => by simp [h]
  have hS3loc : ∀ p ∈ S3, p.valuation K A' = 1 ∧ p.valuation K (A' + B') = 1 ∧
      p.valuation K (A' - B') = WithZero.exp (-1) := by
    intro p hp
    obtain ⟨⟨h1, h2, h3⟩, -⟩ := (hloc p (hmem3 hp)).2.2.2.2 hp
    refine ⟨?_, ?_, ?_⟩
    · rw [← val_algebraMap]; exact h1
    · rw [← val_algebraMap, map_add]; exact h2
    · rw [← val_algebraMap, map_sub]; exact h3
  have hp₀a : ¬ IsLocSq p₀ A' := ((hloc p₀ (hmem3 hp₀)).2.2.2.2 hp₀).2
  have hS2loc : ∀ p ∈ S2, p.valuation K A' = WithZero.exp 1 ∧
      p.valuation K (A' + B') = WithZero.exp (-1) ∧ p.valuation K (A' - B') = WithZero.exp 1 ∧
      IsLocSq p (-2 * A' * (A' + B')) := by
    intro p hp
    obtain ⟨h1, h2, h3, h4⟩ := (hloc p (hmem2 hp)).2.2.1 hp
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [← val_algebraMap]; exact h1
    · rw [← val_algebraMap, map_add]; exact h2
    · rw [← val_algebraMap, map_sub]; exact h3
    · show IsSquare (algebraMap K (p.adicCompletion K) (-2 * A' * (A' + B')))
      simp only [map_mul, map_add, map_neg, map_ofNat]; exact h4
  have hη : IsLocSq p₁ ((A' - B') * ((π₁ : 𝓞 K) : K)) ↔ η := by
    have := (hloc p₁ (hmem2 hp₁S2)).2.2.2.1 rfl
    show IsSquare (algebraMap K (p₁.adicCompletion K) ((A' - B') * ((π₁ : 𝓞 K) : K))) ↔ η
    rw [map_mul, map_sub]; exact this
  have hUd : ∀ v ∈ S0 ∪ S1,
      (algebraMap K (v.adicCompletion K) A', algebraMap K (v.adicCompletion K) B') ∈
        regionU v 1 (c v).1 (c v).2 ∧
      (algebraMap K (v.adicCompletion K) A', algebraMap K (v.adicCompletion K) B') ∈
        regionU v D (c v).1 (c v).2 :=
    fun v hv => (hloc v (hmemS hv)).1 hv
  have hneg : ∀ d : K, d ≠ 0 → ∀ (w : InfinitePlace K) (hw : w.IsReal),
      InfinitePlace.embedding_of_isReal hw (zB A' B' d) < 0 :=
    fun d hd => zB_neg_of_real hd hreal
  obtain ⟨-, hJ', hgen'⟩ := hab31 A' B' hUd

  have hcard : ∀ d : K, d = 1 ∨ d = D → Nat.card (selPhi (zA A' B' d) (zB A' B' d)) = 2 := by
    intro d hd
    rcases hd with rfl | hdD
    · have hdv : ∀ v ∉ S0, v.valuation K (1 : K) = 1 := fun v _ => map_one _
      have hd0 : (1 : K) ≠ 0 := one_ne_zero
      exact card_selPhi_of_local hQR A' B' 1 S0 S1 S2 S3 p₀ p₁ q₁ q₂ q₃ π₁ _ ha0 hdy hdv hS2A
        hS3T hq₁S hq₂S hq₃S hout hq₁ hq₂ hq₃ hS3loc hp₀ hp₀a (fun p hp => (hS2loc p hp).2.2.1)
        hp₁S2 hp₁ hp₁loc hp₁inf hη hT₀ hπ0 hV₁
        (hSelV_of_lemma31 A' B' 1 (S0 ∪ S1 ∪ S2) (S0 ∪ S1) c (fun v hv => (hUd v hv).1)
          (hneg 1 hd0))
    · subst d
      exact card_selPhi_of_local hQR A' B' D S0 S1 S2 S3 p₀ p₁ q₁ q₂ q₃ π₁ _ ha0 hdy hDv hS2A
        hS3T hq₁S hq₂S hq₃S hout hq₁ hq₂ hq₃ hS3loc hp₀ hp₀a (fun p hp => (hS2loc p hp).2.2.1)
        hp₁S2 hp₁ hp₁loc hp₁inf hη hT₀ hπ0 hV_D
        (hSelV_of_lemma31 A' B' D (S0 ∪ S1 ∪ S2) (S0 ∪ S1) c (fun v hv => (hUd v hv).2)
          (hneg D hD0))
  refine ⟨hcard 1 (Or.inl rfl), hcard D (Or.inr rfl), ⟨?_⟩⟩

  have hq0 : ∀ {q}, q ∉ S0 ∪ S1 ∪ S2 ∪ S3 → q ∉ S0 := fun h h0 => h (by simp [h0])
  exact
    { A := S0 ∪ S1
      S2 := S2
      S3 := S3
      q1 := q₁
      q2 := q₂
      q3 := q₃
      n := n
      J := J
      h1 := hdisj2
      h2 := Finset.disjoint_left.2 fun x hx h3 => hS3T x h3 hx
      h3 := Finset.disjoint_left.2 fun x hx hq => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hq
        rcases hq with rfl | rfl | rfl
        · exact hq₁S hx
        · exact hq₂S hx
        · exact hq₃S hx
      h12 := h12
      h13 := h13
      h23 := h23
      hS3c := hS3c
      hgood := fun v hv => by
        simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, not_or] at hv
        obtain ⟨⟨hvT, hv3⟩, hv1, hv2, hv3'⟩ := hv
        have hvS : v ∉ S0 ∪ S1 ∪ S2 ∪ S3 := by
          simp only [Finset.mem_union, not_or]; exact ⟨hvT, hv3⟩
        obtain ⟨e1, e2, e3⟩ := hout v hvS hv1 hv2 hv3'
        exact ⟨h2S0 v (hq0 hvS), e1, e2, e3, hDv v (hq0 hvS)⟩
      h33 := fun d hd => by
        rcases hd with rfl | hd
        · exact h33_of_lemma31 A' B' 1 (S0 ∪ S1) S2 c _ n h33₁ hn₁ (fun v hv => (hUd v hv).1)
            (hneg 1 one_ne_zero)
        · rw [Set.mem_singleton_iff] at hd; subst d
          exact h33_of_lemma31 A' B' D (S0 ∪ S1) S2 c _ n h33_D hn_D (fun v hv => (hUd v hv).2)
            (hneg D hD0)
      hS2 := fun v hv => by
        have hvA := hS2A v hv
        have hv0 : v ∉ S0 := fun h => hvA (Finset.mem_union_left _ h)
        obtain ⟨e1, e2, -, e4⟩ := hS2loc v hv
        exact ⟨h2S0 v hv0, e1, e2, hDv v hv0, e4, hsplit v hv⟩
      hq1 := ⟨h2S0 _ (hq0 hq₁S), hq₁.1, hq₁.2.1, hDv _ (hq0 hq₁S)⟩
      hq2 := ⟨h2S0 _ (hq0 hq₂S), hq₂.1, hq₂.2.1, hDv _ (hq0 hq₂S)⟩
      hJA := fun x hx => Finset.mem_union_right _ (hJS1 hx)
      hJodd := hJodd
      hJ := hJ'
      hsym := fun v hv hvJ => by
        rcases Finset.mem_union.1 hv with hv | hv
        · rcases Finset.mem_union.1 hv with hvA | hv3
          · by_cases h0 : v ∈ S0
            · right; left
              have := (hloc v (hmemS hvA)).2.1 h0
              show IsSquare (algebraMap K (v.adicCompletion K) (A' + B'))
              rw [map_add]; exact this
            · have h1 : v ∈ S1 := by
                rcases Finset.mem_union.1 hvA with h | h
                · exact absurd h h0
                · exact h
              exact Or.inr (Or.inr (hgen' v h1 hvJ))
          · have hv0 : v ∉ S0 := fun h => hS3T v hv3 (by simp [h])
            exact Or.inr (Or.inr ⟨h2S0 v hv0, hDv v hv0, 0, Even.zero,
              by rw [WithZero.exp_zero]; exact (hS3loc v hv3).2.1⟩)
        · rw [Finset.mem_singleton] at hv; subst hv
          exact Or.inr (Or.inr ⟨h2S0 _ (hq0 hq₃S), hDv _ (hq0 hq₃S), 0, Even.zero,
            by rw [WithZero.exp_zero]; exact hq₃.2.1⟩) }

end Main

end ManinKP.ZywinaRegion

end

end

section
namespace ManinKP.DischargeWeakApprox

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField Topology Filter
open ManinKP.ZywinaPhiHat ManinKP.ZywinaRegions ManinKP.ZywinaDyadic
open scoped NNReal

variable {K : Type} [Field K] [NumberField K]

lemma hb2 : (1 : ℝ≥0) < 2 := by norm_num

noncomputable abbrev pAbv (p : HeightOneSpectrum (𝓞 K)) : AbsoluteValue K ℝ := p.adicAbv hb2

lemma pAbv_lt_iff (p : HeightOneSpectrum (𝓞 K)) {x y : K} :
    pAbv p x < pAbv p y ↔ p.valuation K x < p.valuation K y := by
  show ((WithZeroMulInt.toNNReal (ne_zero_of_lt hb2) (p.valuation K x) : ℝ≥0) : ℝ) <
    ((WithZeroMulInt.toNNReal (ne_zero_of_lt hb2) (p.valuation K y) : ℝ≥0) : ℝ) ↔ _
  rw [NNReal.coe_lt_coe]
  exact (WithZeroMulInt.toNNReal_strictMono hb2).lt_iff_lt

lemma pAbv_nontrivial (p : HeightOneSpectrum (𝓞 K)) : (pAbv p).IsNontrivial := by
  obtain ⟨π, hπ⟩ := p.intValuation_exists_uniformizer
  refine ⟨algebraMap (𝓞 K) K π, ?_, ?_⟩
  · intro h
    rw [(IsFractionRing.injective (𝓞 K) K).eq_iff' (map_zero _)] at h
    rw [h, map_zero] at hπ
    exact WithZero.zero_ne_coe hπ
  · intro h
    have h1 : pAbv p (algebraMap (𝓞 K) K π) < 1 := by
      rw [adicAbv_coe_lt_one_iff]
      rw [← intValuation_lt_one_iff_mem, hπ]
      exact WithZero.coe_lt_one.2 (by decide)
    rw [h] at h1; exact lt_irrefl _ h1

lemma not_isEquiv_pp {p q : HeightOneSpectrum (𝓞 K)} (hpq : p ≠ q) :
    ¬ (pAbv p).IsEquiv (pAbv q) := by
  intro h
  have : ¬ p.asIdeal ≤ q.asIdeal := by
    intro hle
    exact hpq (HeightOneSpectrum.ext (p.isMaximal.eq_of_le q.isPrime.ne_top hle))
  obtain ⟨x, hxp, hxq⟩ := Set.not_subset.1 this
  have h1 : pAbv p (algebraMap (𝓞 K) K x) < 1 := (adicAbv_coe_lt_one_iff _ _ _).2 hxp
  have h2 : pAbv q (algebraMap (𝓞 K) K x) = 1 := (adicAbv_coe_eq_one_iff _ _ _).2 hxq
  rw [h.lt_one_iff] at h1
  rw [h2] at h1; exact lt_irrefl _ h1

lemma infPlace_two (w : InfinitePlace K) : w (2 : K) = 2 := by
  rw [← InfinitePlace.norm_embedding_eq, map_ofNat]; simp

lemma not_isEquiv_pw (p : HeightOneSpectrum (𝓞 K)) (w : InfinitePlace K) :
    ¬ (pAbv p).IsEquiv w.1 := by
  intro h
  have h1 : pAbv p (2 : K) ≤ 1 := by
    have := adicAbv_coe_le_one (K := K) p hb2 (2 : 𝓞 K)
    rwa [map_ofNat] at this
  rw [h.le_one_iff] at h1
  have : w.1 (2 : K) = 2 := infPlace_two w
  rw [this] at h1; norm_num at h1

noncomputable def abvFam (T : Finset (HeightOneSpectrum (𝓞 K))) :
    (T ⊕ InfinitePlace K) → AbsoluteValue K ℝ
  | .inl p => pAbv p.1
  | .inr w => w.1

lemma abvFam_nontrivial (T : Finset (HeightOneSpectrum (𝓞 K))) (i : T ⊕ InfinitePlace K) :
    (abvFam T i).IsNontrivial := by
  rcases i with p | w
  · exact pAbv_nontrivial p.1
  · exact w.isNontrivial

lemma abvFam_pairwise (T : Finset (HeightOneSpectrum (𝓞 K))) :
    Pairwise fun i j => ¬ (abvFam T i).IsEquiv (abvFam T j) := by
  rintro (p | w) (q | u) hne
  · exact not_isEquiv_pp (fun h => hne (congrArg Sum.inl (Subtype.ext h)))
  · exact not_isEquiv_pw p.1 u
  · exact fun h => not_isEquiv_pw q.1 w h.symm
  · exact fun h => hne (congrArg Sum.inr ((InfinitePlace.eq_iff_isEquiv).2 h))

theorem exists_close (T : Finset (HeightOneSpectrum (𝓞 K))) (k : T ⊕ InfinitePlace K → K)
    (ε : T ⊕ InfinitePlace K → ℝ) (hε : ∀ i, 0 < ε i) :
    ∃ x : K, ∀ i, abvFam T i (x - k i) < ε i := by
  have hd := AbsoluteValue.denseRange_algebraMap_pi (abvFam_nontrivial T) (abvFam_pairwise T)
  set U : Set ((i : T ⊕ InfinitePlace K) → WithAbs (abvFam T i)) :=
    ⋂ i, (fun f => f i) ⁻¹' Metric.ball (WithAbs.toAbs (abvFam T i) (k i)) (ε i)
  have hU : IsOpen U := isOpen_iInter_of_finite fun i =>
    Metric.isOpen_ball.preimage (continuous_apply i)
  have hne : (U).Nonempty := ⟨fun i => WithAbs.toAbs (abvFam T i) (k i), by
    simp only [U, Set.mem_iInter, Set.mem_preimage]
    intro i; exact Metric.mem_ball_self (hε i)⟩
  obtain ⟨x, hx⟩ := hd.exists_mem_open hU hne
  refine ⟨x, fun i => ?_⟩
  have := Set.mem_iInter.1 hx i
  simp only [Set.mem_preimage, Metric.mem_ball] at this
  rw [dist_eq_norm] at this
  exact this

end ManinKP.DischargeWeakApprox
namespace ManinKP.DischargeWeakApprox

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField Topology Filter
open ManinKP.ZywinaPhiHat ManinKP.ZywinaRegions ManinKP.ZywinaDyadic
open scoped NNReal

variable {K : Type} [Field K] [NumberField K]

lemma ringEquivReal_algebraMap (w : InfinitePlace K) (hw : w.IsReal) (x : K) :
    InfinitePlace.Completion.ringEquivRealOfIsReal hw (algebraMap K w.Completion x) =
      InfinitePlace.embedding_of_isReal hw x := by
  rw [InfinitePlace.Completion.ringEquivRealOfIsReal_apply, InfinitePlace.Completion.algebraMap_apply]
  exact InfinitePlace.Completion.extensionEmbeddingOfIsReal_coe hw _

lemma isSquare_real_iff (w : InfinitePlace K) (hw : w.IsReal) (u : w.Completion) :
    IsSquare u ↔ 0 ≤ InfinitePlace.Completion.ringEquivRealOfIsReal hw u := by
  set e := InfinitePlace.Completion.ringEquivRealOfIsReal hw
  constructor
  · rintro ⟨r, rfl⟩; rw [map_mul]; exact mul_self_nonneg _
  · intro hu
    refine ⟨e.symm (Real.sqrt (e u)), ?_⟩
    apply e.injective
    rw [map_mul, RingEquiv.apply_symm_apply, Real.mul_self_sqrt hu]

lemma isSquare_complex (w : InfinitePlace K) (hw : w.IsComplex) (u : w.Completion) :
    IsSquare u := by
  set e := InfinitePlace.Completion.ringEquivComplexOfIsComplex hw
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq (e u) (by norm_num : 0 < 2)
  refine ⟨e.symm r, ?_⟩
  apply e.injective
  rw [map_mul, RingEquiv.apply_symm_apply, ← sq, hr]

lemma isSquare_mul_inv_of {F : Type*} [Field F] {y t : F} (h : IsSquare (y * t)) :
    IsSquare (y * t⁻¹) := by
  obtain ⟨r, hr⟩ := h
  by_cases ht : t = 0
  · subst ht; simp
  · refine ⟨r * t⁻¹, ?_⟩
    calc y * t⁻¹ = (y * t) * t⁻¹ * t⁻¹ := by field_simp
      _ = _ := by rw [hr]; ring

open Classical in

theorem approx_with_valuation :
  ∀ (K : Type) [Field K] [NumberField K] (T : Finset (HeightOneSpectrum (𝓞 K)))
    (t : ∀ p : HeightOneSpectrum (𝓞 K), (p.adicCompletion K)ˣ)
    (s : ∀ w : InfinitePlace K, (w.Completion)ˣ),
    ∃ x : K, x ≠ 0 ∧
      (∀ p ∈ T, p.valuation K x = Valued.v (t p : p.adicCompletion K) ∧ IsSquare (algebraMap K (p.adicCompletion K) x * ((t p : p.adicCompletion K))⁻¹)) ∧
      ∀ w : InfinitePlace K, IsSquare (algebraMap K w.Completion x * ((s w : w.Completion))⁻¹) := by
  intro K _ _ T t s

  have hfin : ∀ p : HeightOneSpectrum (𝓞 K), ∃ k : K, k ≠ 0 ∧
      Valued.v (algebraMap K (p.adicCompletion K) k - (t p : p.adicCompletion K)) <
        Valued.v (4 : p.adicCompletion K) * Valued.v ((t p : p.adicCompletion K)) := by
    intro p
    have ht0 : (t p : p.adicCompletion K) ≠ 0 := (t p).ne_zero
    have hcl : (t p : p.adicCompletion K) ∈
        closure (Set.range (algebraMap K (p.adicCompletion K))) := by
      rw [(denseRange_algebraMap K p).closure_range]; trivial
    obtain ⟨_, hk, ⟨k, rfl⟩⟩ := mem_closure_iff_nhds.1 hcl _
      (ball_mem_nhds (t p : p.adicCompletion K) (4 * (t p : p.adicCompletion K))
        (mul_ne_zero (four_ne_zero_adic p) ht0))
    simp only [Set.mem_setOf_eq, map_mul] at hk
    exact ⟨k, fun hk0 => ne_zero_of_close ht0 hk (by rw [hk0, map_zero]), hk⟩
  choose kf hkf0 hkf using hfin
  let kw : InfinitePlace K → K := fun w => if IsSquare (s w : w.Completion) then 1 else -1
  let k : T ⊕ InfinitePlace K → K := fun i => match i with
    | .inl p => kf p.1
    | .inr w => kw w
  let ε : T ⊕ InfinitePlace K → ℝ := fun i => match i with
    | .inl p => pAbv p.1 (4 * kf p.1)
    | .inr _ => 1
  have hε : ∀ i, 0 < ε i := by
    rintro (p | w)
    · exact (pAbv p.1).pos (mul_ne_zero (by norm_num) (hkf0 p.1))
    · exact one_pos
  obtain ⟨x, hx⟩ := exists_close T k ε hε
  have hxw : ∀ w : InfinitePlace K, w (x - kw w) < 1 := fun w => hx (.inr w)
  have hx0 : x ≠ 0 := by
    intro h0
    obtain ⟨w⟩ := (inferInstance : Nonempty (InfinitePlace K))
    have := hxw w
    rw [h0, zero_sub, ← InfinitePlace.norm_embedding_eq] at this
    simp only [kw] at this
    split_ifs at this <;> simp at this
  refine ⟨x, hx0, fun p hp => ?_, fun w => ?_⟩
  ·
    have h1 : pAbv p (x - kf p) < pAbv p (4 * kf p) := hx (.inl ⟨p, hp⟩)
    rw [pAbv_lt_iff] at h1
    set F := p.adicCompletion K
    have hk0 : algebraMap K F (kf p) ≠ 0 := (map_ne_zero _).2 (hkf0 p)
    have hclose : Valued.v (algebraMap K F x - algebraMap K F (kf p)) <
        Valued.v (4 : F) * Valued.v (algebraMap K F (kf p)) := by
      have e4 : (4 : F) * algebraMap K F (kf p) = algebraMap K F (4 * kf p) := by
        rw [map_mul, map_ofNat]
      rw [← map_mul, e4, ← map_sub]
      exact (val_algebraMap p (x - kf p)).trans_lt (h1.trans_eq (val_algebraMap p _).symm)
    have hy0 : algebraMap K F x ≠ 0 := (map_ne_zero _).2 hx0
    have ht0 : (t p : F) ≠ 0 := (t p).ne_zero
    have e1 := sqClass_eq_of_close (henselFour_adic p) hk0 hclose
    have e2 := sqClass_eq_of_close (henselFour_adic p) ht0 (hkf p)
    have ceq {u v : F} (h : Valued.v (u - v) < Valued.v (4 : F) * Valued.v v) :
        Valued.v u = Valued.v v := by
      apply Valuation.map_eq_of_sub_lt
      exact lt_of_lt_of_le h ((mul_le_mul_left val_four_le_one _).trans_eq (one_mul _))
    refine ⟨(val_algebraMap p x).symm.trans ((ceq hclose).trans (ceq (hkf p))), ?_⟩
    exact isSquare_mul_inv_of ((sqClass_eq_iff hy0 ht0).1 (e1.trans e2))
  ·
    rcases w.isReal_or_isComplex with hw | hw
    · set e := InfinitePlace.Completion.ringEquivRealOfIsReal hw
      have hs0 : (s w : w.Completion) ≠ 0 := (s w).ne_zero
      have hd := hxw w
      rw [← InfinitePlace.norm_embedding_of_isReal hw, map_sub, Real.norm_eq_abs, abs_lt] at hd
      rw [isSquare_real_iff w hw, map_mul, map_inv₀, ringEquivReal_algebraMap]
      by_cases hs : IsSquare (s w : w.Completion)
      · have hpos := (isSquare_real_iff w hw _).1 hs
        simp only [kw, hs, if_true, map_one] at hd
        exact mul_nonneg (by linarith) (inv_nonneg.2 hpos)
      · have hneg : e (s w : w.Completion) < 0 := by
          by_contra hc; exact hs ((isSquare_real_iff w hw _).2 (not_lt.1 hc))
        simp only [kw, hs, if_false, map_neg, map_one] at hd
        exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (inv_nonpos.2 hneg.le)
    · exact isSquare_complex w hw _

theorem weakApproxSquareClasses_proved : ZywinaSelmer.WeakApproxSquareClasses := by
  intro K _ _ T t s
  obtain ⟨x, hx, hf, hw⟩ := approx_with_valuation K T t s
  exact ⟨x, hx, fun p hp => (hf p hp).2, hw⟩

open NumberField.InfinitePlace
open scoped WithZero nonZeroDivisors

theorem exists_N_isSquare (q : HeightOneSpectrum (𝓞 K)) :
    ∃ N : ℕ, ∀ x : K, q.valuation K (x - 1) ≤ WithZero.exp (-(N : ℤ)) →
      IsSquare (algebraMap K (q.adicCompletion K) x) := by
  let v := Valued.v (4 : q.adicCompletion K)
  have hv : v ≠ 0 := (Valuation.ne_zero_iff _).mpr (four_ne_zero_adic q)
  refine ⟨(WithZero.log v).natAbs + 1, fun x hx => henselFour_adic q _ ?_⟩
  rw [← map_one (algebraMap K (q.adicCompletion K)), ← map_sub, val_algebraMap]
  refine lt_of_le_of_lt hx ?_
  change _ < v
  conv_rhs => rw [← WithZero.exp_log hv]
  exact WithZero.exp_lt_exp.mpr (by omega)

theorem exists_valuation_eq_one_off (k : K) (hk : k ≠ 0) :
    ∃ D : Finset (HeightOneSpectrum (𝓞 K)), ∀ v ∉ D, v.valuation K k = 1 := by
  classical
  obtain ⟨n, d, hd, rfl⟩ := IsFractionRing.div_surjective (A := 𝓞 K) k
  have hd0 : d ≠ 0 := nonZeroDivisors.ne_zero hd
  have hn0 : n ≠ 0 := by
    rintro rfl
    exact hk (by simp)
  have hI : Ideal.span {n * d} ≠ 0 := by
    rw [Ne, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot]
    exact mul_ne_zero hn0 hd0
  refine ⟨(Ideal.finite_factors hI).toFinset, fun v hv => ?_⟩
  rw [Set.Finite.mem_toFinset, Set.mem_setOf_eq] at hv
  have h1 : ∀ r : 𝓞 K, r ∣ n * d → v.intValuation r = 1 := fun r hr =>
    le_antisymm (v.intValuation_le_one r) (not_lt.mp fun h =>
      hv (((v.intValuation_lt_one_iff_dvd r).mp h).trans
        (Ideal.dvd_iff_le.mpr (Ideal.span_singleton_le_span_singleton.mpr hr))))
  rw [map_div₀, v.valuation_of_algebraMap, v.valuation_of_algebraMap,
    h1 n (dvd_mul_right n d), h1 d (dvd_mul_left d n), div_one]

theorem rayClassPrimes_core (hAP : ManinKP.PrimeAP3NumberField) : ZywinaCount.RayClassPrimes := by
  intro K _ _ A t s ht F
  classical
  obtain ⟨x, hx, hf, hw⟩ := approx_with_valuation K A t s
  let β : Kˣ := Units.mk0 x hx
  have hβval : ∀ q ∈ A, q.valuation K (β : K) = 1 :=
    fun q hq => (hf q hq).1.trans (ht q hq)
  obtain ⟨D, hD⟩ := exists_valuation_eq_one_off (β : K) β.ne_zero
  have hβv0 : ∀ q : HeightOneSpectrum (𝓞 K), q.valuation K (β : K) ≠ 0 := fun q => by
    rw [Ne, map_eq_zero]
    exact β.ne_zero

  choose N hN using fun q : HeightOneSpectrum (𝓞 K) => exists_N_isSquare q
  let S : Finset (HeightOneSpectrum (𝓞 K)) := A ∪ F ∪ D
  let L : HeightOneSpectrum (𝓞 K) → ℤ := fun q => WithZero.log (q.valuation K (β : K))
  let M : ℕ := S.sup fun q => N q + (L q).natAbs + 1
  have hM : ∀ q ∈ S, N q + (L q).natAbs + 1 ≤ M := fun q hq =>
    Finset.le_sup (f := fun q => N q + (L q).natAbs + 1) hq
  let a₀ : HeightOneSpectrum (𝓞 K) → K := fun q => if q ∈ A then 1 else (β : K)⁻¹
  obtain ⟨a, b', ha0, -, hball, hreal, hpa, -⟩ :=
    hAP K S a₀ a₀ M (1 / 2) (by norm_num)
  have haK0 : (a : K) ≠ 0 := fun h => ha0 (Subtype.ext h)
  have hSA : ∀ q ∈ A, q ∈ S := fun q hq =>
    Finset.mem_union_left _ (Finset.mem_union_left _ hq)
  have hSF : ∀ q ∈ F, q ∈ S := fun q hq =>
    Finset.mem_union_left _ (Finset.mem_union_right _ hq)
  have hSD : ∀ q ∉ S, q ∉ D := fun q hq h => hq (Finset.mem_union_right _ h)

  have hballA : ∀ q ∈ A, q.valuation K ((a : K) - 1) ≤ WithZero.exp (-(M : ℤ)) := by
    intro q hq
    have h := (hball q (hSA q hq)).1
    simp only [InAdicBall, a₀, if_pos hq] at h
    exact h

  have hvS : ∀ q ∈ S, q.valuation K ((β : K) * (a : K)) = 1 := by
    intro q hqS
    have hMq := hM q hqS
    by_cases hqA : q ∈ A
    · have hlt : q.valuation K ((a : K) - 1) < q.valuation K (1 : K) := by
        rw [map_one]
        refine lt_of_le_of_lt (hballA q hqA) ?_
        rw [← WithZero.exp_zero]
        exact WithZero.exp_lt_exp.mpr (by omega)
      rw [map_mul, hβval q hqA, Valuation.map_eq_of_sub_lt _ hlt, map_one, one_mul]
    · have h := (hball q hqS).1
      simp only [InAdicBall, a₀, if_neg hqA] at h
      have hexp : q.valuation K (β : K) = WithZero.exp (L q) := (WithZero.exp_log (hβv0 q)).symm
      have hinv : q.valuation K ((β : K)⁻¹) = WithZero.exp (-L q) := by
        rw [map_inv₀, hexp, WithZero.exp_neg]
      have hlt : q.valuation K ((a : K) - (β : K)⁻¹) < q.valuation K ((β : K)⁻¹) := by
        rw [hinv]
        refine lt_of_le_of_lt h (WithZero.exp_lt_exp.mpr ?_)
        have := Int.le_natAbs (a := L q)
        omega
      rw [map_mul, Valuation.map_eq_of_sub_lt _ hlt, ← map_mul, mul_inv_cancel₀ β.ne_zero, map_one]

  have hint : ∀ v : HeightOneSpectrum (𝓞 K), v.valuation K ((β : K) * (a : K)) ≤ 1 := by
    intro v
    by_cases hv : v ∈ S
    · exact (hvS v hv).le
    · rw [map_mul, hD v (hSD v hv), one_mul]
      exact a.2 v (by simpa using hv)
  obtain ⟨π, hπ⟩ := HeightOneSpectrum.mem_integers_of_valuation_le_one K _ hint
  have hπK : (π : K) = (β : K) * (a : K) := hπ
  have hπ0 : π ≠ 0 := by
    rintro rfl
    have : ((0 : 𝓞 K) : K) = (β : K) * (a : K) := hπK
    have h0 : ((0 : 𝓞 K) : K) = 0 := by simp
    rw [h0] at this
    exact mul_ne_zero β.ne_zero haK0 this.symm
  have hinj : Function.Injective (algebraMap (𝓞 K) K) := IsFractionRing.injective (𝓞 K) K

  let ι : 𝓞 K → (S : Set (HeightOneSpectrum (𝓞 K))).integer K := fun x =>
    ⟨algebraMap (𝓞 K) K x, fun v _ => v.valuation_le_one x⟩
  have hdiv : ∀ x : 𝓞 K, a ∣ ι x → π ∣ x := by
    rintro x ⟨c, hc⟩
    have hc' : algebraMap (𝓞 K) K x = (a : K) * (c : K) := congrArg Subtype.val hc
    have hz : ∀ v : HeightOneSpectrum (𝓞 K),
        v.valuation K (algebraMap (𝓞 K) K x / (π : K)) ≤ 1 := by
      intro v
      by_cases hv : v ∈ S
      · rw [map_div₀, show ((π : 𝓞 K) : K) = algebraMap (𝓞 K) K π from rfl, hπ, hvS v hv,
          div_one]
        exact v.valuation_le_one x
      · have e : algebraMap (𝓞 K) K x / (π : K) = (c : K) / (β : K) := by
          rw [hc', hπK]
          field_simp
        rw [e, map_div₀, hD v (hSD v hv), div_one]
        exact c.2 v (by simpa using hv)
    obtain ⟨w, hw⟩ := HeightOneSpectrum.mem_integers_of_valuation_le_one K _ hz
    refine ⟨w, hinj ?_⟩
    have hπK0 : (π : K) ≠ 0 := by rw [hπK]; exact mul_ne_zero β.ne_zero haK0
    rw [map_mul, hw, show algebraMap (𝓞 K) K π = (π : K) from rfl]
    field_simp
  have hmul : ∀ x : 𝓞 K, π ∣ x → a ∣ ι x := by
    rintro x ⟨d, rfl⟩
    refine ⟨⟨(β : K) * algebraMap (𝓞 K) K d, fun v hv => ?_⟩, Subtype.ext ?_⟩
    · rw [map_mul, hD v (hSD v (by simpa using hv)), one_mul]
      exact v.valuation_le_one d
    · show algebraMap (𝓞 K) K (π * d) = (a : K) * ((β : K) * algebraMap (𝓞 K) K d)
      rw [map_mul, show algebraMap (𝓞 K) K π = (π : K) from rfl, hπK]
      ring
  have hιmul : ∀ x y : 𝓞 K, ι (x * y) = ι x * ι y := fun x y => Subtype.ext (map_mul _ x y)
  have hπprime : Prime π := by
    refine ⟨hπ0, fun hu => hpa.not_unit ?_, fun x y hxy => ?_⟩
    · obtain ⟨u, hu⟩ := isUnit_iff_dvd_one.mp hu
      refine IsUnit.of_mul_eq_one (a := a) ⟨(β : K) * algebraMap (𝓞 K) K u, fun v hv => ?_⟩ ?_
      · rw [map_mul, hD v (hSD v (by simpa using hv)), one_mul]
        exact v.valuation_le_one u
      · apply Subtype.ext
        have h1 := congrArg (algebraMap (𝓞 K) K) hu
        rw [map_one, map_mul, show algebraMap (𝓞 K) K π = (π : K) from rfl, hπK] at h1
        show (a : K) * ((β : K) * algebraMap (𝓞 K) K u) = 1
        linear_combination -h1
    · have h := hmul _ hxy
      rw [hιmul] at h
      rcases hpa.2.2 _ _ h with h' | h'
      · exact Or.inl (hdiv x h')
      · exact Or.inr (hdiv y h')
  let p : HeightOneSpectrum (𝓞 K) :=
    ⟨Ideal.span {π}, (Ideal.span_singleton_prime hπ0).mpr hπprime, by
      rw [Ne, Ideal.span_singleton_eq_bot]; exact hπ0⟩
  have hpF : p ∉ F := by
    intro hp
    have h1 := hvS p (hSF p hp)
    rw [← hπK] at h1
    have h2 : p.valuation K (algebraMap (𝓞 K) K π) < 1 :=
      (p.valuation_lt_one_iff_mem π).mpr (Ideal.mem_span_singleton_self π)
    rw [show algebraMap (𝓞 K) K π = (π : K) from rfl, h1] at h2
    exact lt_irrefl _ h2
  refine ⟨π, p, hpF, rfl, ?_, ?_⟩
  · intro q hq
    have hxsq : IsSquare (algebraMap K (q.adicCompletion K) (a : K)) :=
      hN q (a : K) (le_trans (hballA q hq)
        (WithZero.exp_le_exp.mpr (by have := hM q (hSA q hq); omega)))
    rw [hπK, map_mul, mul_right_comm]
    exact (hf q hq).2.mul hxsq
  · intro w
    rw [hπK, map_mul, mul_right_comm]
    apply (hw w).mul
    rcases w.isReal_or_isComplex with hr | hc
    · rw [isSquare_real_iff w hr, ringEquivReal_algebraMap]
      exact (ManinKP.real_order_of_ratio_near_half (hreal w hr).1 (hreal w hr).2).1.le
    · exact isSquare_complex w hc _

end ManinKP.DischargeWeakApprox
end


namespace ManinKP.DischargeCassels

section
variable {G U : Type*} [CommGroup G] [CommGroup U]

theorem three_characters (p q r : G → ZMod 2)
    (hp : ∀ x y, p (x*y) = p x+p y) (hq : ∀ x y, q (x*y) = q x+q y)
    (hr : ∀ x y, r (x*y) = r x+r y)
    (np : ∃ x, p x ≠ 0) (nq : ∃ x, q x ≠ 0) (nr : ∃ x, r x ≠ 0)
    (hn : ∀ x, p x ≠ 0 → q x ≠ 0 → r x = 0) :
    ∀ x, r x = p x + q x := by
  obtain ⟨a, ha⟩ := np
  obtain ⟨b, hb⟩ := nq
  obtain ⟨c, hc⟩ := nr
  obtain ⟨d, hd, he⟩ : ∃ d, p d ≠ 0 ∧ q d ≠ 0 := by
    by_cases h : q a = 0
    · by_cases k : p b = 0
      · exact ⟨a*b, by rwa [hp,k,add_zero], by rwa [hq,h,zero_add]⟩
      · exact ⟨b,k,hb⟩
    · exact ⟨a,ha,h⟩
  have hzero : ∀ x, p x + q x = 0 → r x = 0 := by
    intro x hx
    by_cases h : p x = 0
    · rw [h,zero_add] at hx
      have e := hn (x*d) (by rwa [hp,h,zero_add]) (by rwa [hq,hx,zero_add])
      rwa [hr,hn d hd he,add_zero] at e
    · exact hn x h (fun f => h (by simpa [f] using hx))
  have hf : ∀ u v : ZMod 2, u ≠ 0 → v ≠ 0 → u = v := by decide
  have hg : p c + q c ≠ 0 := fun h => hc (hzero c h)
  intro x
  by_cases h : p x + q x = 0
  · exact (hzero x h).trans h.symm
  apply hf _ _ _ h
  intro f
  apply hc
  have e := hzero (x*c) (by rw [hp,hq,add_add_add_comm,hf _ _ h hg,zmod2_add_self])
  rwa [hr,f,zero_add] at e

theorem reciprocity_of_characters [Finite G] [Finite U]
    (hG : ∀ g : G, g * g = 1) (hU : ∀ g : U, g * g = 1)
    (hcard : Nat.card G = Nat.card U * Nat.card U)
    (P : G → G → ZMod 2) (hmul : ∀ a b c, P a (b*c) = P a b + P a c)
    (hsymm : ∀ a b, P a b = P b a) (hnd : ∀ a, (∀ b, P a b = 0) → a = 1)
    (d m : U → G) (hm : ∀ a, m a = 1 ↔ a = 1)
    (ho : ∀ a b, P (m a) (d b) = 0)
    (hr : ∀ a b x, P (m a) x ≠ 0 → P (m b) x ≠ 0 → P (m (a*b)) x = 0)
    (he : ∀ a b, m (a*b) = m a*m b → P (m a) (m b) = P (m a) (d b)) :
    ∀ a b, P (d a) (d b) = 0 := by
  have hml : ∀ a b c, P (a*b) c = P a c + P b c := by
    intro a b c
    rw [hsymm,hmul,hsymm c,hsymm c]
  have h1 : m 1 = 1 := (hm _).mpr rfl
  have hn : ∀ a, a ≠ 1 → ∃ x, P (m a) x ≠ 0 := by
    intro a ha
    by_contra! h
    exact ha ((hm a).mp (hnd _ h))
  have hadd : ∀ a b, m (a*b) = m a*m b := by
    intro a b
    by_cases ha : a = 1
    · rw [ha,one_mul,h1,one_mul]
    by_cases hb : b = 1
    · rw [hb,mul_one,h1,mul_one]
    by_cases hab : a*b = 1
    · have h : a = b := mul_right_cancel (hab.trans (hU b).symm)
      rw [hab,h1,h,hG]
    have e := three_characters _ _ _ (hmul (m a)) (hmul (m b)) (hmul (m (a*b)))
      (hn a ha) (hn b hb) (hn _ hab) (hr a b)
    have f : m (a*b) * (m a*m b) = 1 := by
      apply hnd
      intro x
      rw [hml,hml,e,zmod2_add_self]
    exact mul_right_cancel (f.trans (hG _).symm)
  let φ : U →* G := ⟨⟨m,h1⟩,hadd⟩
  have hi : Function.Injective φ := by
    intro x y h
    change m x = m y at h
    exact mul_right_cancel (((hm (x*y)).mp (by rw [hadd,h,hG])).trans (hU y).symm)
  let T : Subgroup G := {
    carrier := {x | ∀ a, P x (m a) = 0}
    one_mem' := by
      intro a
      have f := hml 1 1 (m a)
      rwa [one_mul,zmod2_add_self] at f
    mul_mem' := by
      intro x y hx hy a
      rw [hml,hx a,hy a,add_zero]
    inv_mem' := by
      intro x hx
      rw [inv_eq_of_mul_eq_one_right (hG x)]
      exact hx }
  have ht : ∀ x, x ∈ T ↔ ∀ y ∈ φ.range, P x y = 0 := by
    intro x
    refine ⟨fun h y hy => ?_, fun h a => h _ ⟨a,rfl⟩⟩
    obtain ⟨a,rfl⟩ := hy
    exact h a
  have hle : φ.range ≤ T := by
    rintro _ ⟨a,rfl⟩ b
    exact (he a b (hadd a b)).trans (ho a b)
  have hc : Nat.card φ.range = Nat.card U :=
    (Nat.card_congr (Equiv.ofInjective φ hi)).symm
  have htcard := card_perp_mul_card hG P hmul hsymm hnd φ.range T ht
  rw [hcard,hc] at htcard
  have ht' : T = φ.range := by
    symm
    apply Subgroup.eq_of_le_of_card_ge hle
    exact le_of_eq ((Nat.eq_of_mul_eq_mul_right Nat.card_pos htcard).trans hc.symm)
  have hf : ∀ a, d a ∈ φ.range := by
    intro a
    rw [← ht']
    intro b
    rw [hsymm,ho]
  intro a b
  obtain ⟨x,hx⟩ := hf a
  rw [← hx]
  exact ho x b
end

end ManinKP.DischargeCassels


section
namespace ManinKP.DischargeWeakApprox
open IsDedekindDomain NumberField NumberField.InfinitePlace
open ZywinaFinal DischargeCassels ZywinaPhiHat ZywinaRegions
open scoped WithZero nonZeroDivisors
variable {K : Type} [Field K] [NumberField K]

theorem one_prime_approx (hAP : ManinKP.PrimeAP3NumberField)
    (A : Finset (HeightOneSpectrum (𝓞 K))) (y : GS K A) :
    ∃ (p : HeightOneSpectrum (𝓞 K)) (b : K), p ∉ A ∧ b ≠ 0 ∧
      (∀ v ∉ A, v ≠ p → v.valuation K b = 1) ∧ resG A (sqClass b) = y := by
  classical
  let t (q : HeightOneSpectrum (𝓞 K)) : (q.adicCompletion K)ˣ :=
    if h : q ∈ A then Units.mk0 (hrep (y.1 ⟨q,h⟩)) (hrep_ne _) else 1
  let s (w : InfinitePlace K) : w.Completionˣ := Units.mk0 (hrep (y.2 w)) (hrep_ne _)
  obtain ⟨x, hx, hf, hw⟩ := approx_with_valuation K A t s
  let β : Kˣ := Units.mk0 x hx
  obtain ⟨D, hD⟩ := exists_valuation_eq_one_off (β : K) β.ne_zero
  have hβv0 : ∀ q : HeightOneSpectrum (𝓞 K), q.valuation K (β : K) ≠ 0 := fun q => by
    rw [Ne, map_eq_zero]
    exact β.ne_zero

  choose N hN using fun q : HeightOneSpectrum (𝓞 K) => exists_N_isSquare q
  let S : Finset (HeightOneSpectrum (𝓞 K)) := A ∪ D
  let L : HeightOneSpectrum (𝓞 K) → ℤ := fun q => WithZero.log (q.valuation K (β : K))
  let M : ℕ := S.sup fun q => N q + (L q).natAbs + 1
  have hM : ∀ q ∈ S, N q + (L q).natAbs + 1 ≤ M := fun q hq =>
    Finset.le_sup (f := fun q => N q + (L q).natAbs + 1) hq
  let a₀ : HeightOneSpectrum (𝓞 K) → K := fun q => if q ∈ A then 1 else (β : K)⁻¹
  obtain ⟨a, b', ha0, -, hball, hreal, hpa, -⟩ :=
    hAP K S a₀ a₀ M (1 / 2) (by norm_num)
  have haK0 : (a : K) ≠ 0 := fun h => ha0 (Subtype.ext h)
  have hSA : ∀ q ∈ A, q ∈ S := fun q hq =>
    Finset.mem_union_left _ hq
  have hSD : ∀ q ∉ S, q ∉ D := fun q hq h => hq (Finset.mem_union_right _ h)

  have hballA : ∀ q ∈ A, q.valuation K ((a : K) - 1) ≤ WithZero.exp (-(M : ℤ)) := by
    intro q hq
    have h := (hball q (hSA q hq)).1
    simp only [InAdicBall, a₀, if_pos hq] at h
    exact h

  have hvS : ∀ q ∈ S, q ∉ A → q.valuation K ((β : K) * (a : K)) = 1 := by
    intro q hqS hqA
    have hMq := hM q hqS
    have h := (hball q hqS).1
    simp only [InAdicBall, a₀, if_neg hqA] at h
    have hexp : q.valuation K (β : K) = WithZero.exp (L q) := (WithZero.exp_log (hβv0 q)).symm
    have hinv : q.valuation K ((β : K)⁻¹) = WithZero.exp (-L q) := by
      rw [map_inv₀, hexp, WithZero.exp_neg]
    have hlt : q.valuation K ((a : K) - (β : K)⁻¹) < q.valuation K ((β : K)⁻¹) := by
      rw [hinv]
      refine lt_of_le_of_lt h (WithZero.exp_lt_exp.mpr ?_)
      have := Int.le_natAbs (a := L q)
      omega
    rw [map_mul, Valuation.map_eq_of_sub_lt _ hlt, ← map_mul, mul_inv_cancel₀ β.ne_zero, map_one]


  have hπK0 := mul_ne_zero β.ne_zero haK0
  refine ⟨qOf hpa, (β : K) * (a : K), fun hp => qOf_notMem hpa (hSA _ hp), hπK0, ?_, ?_⟩
  · intro v hv hvp
    by_cases hvS' : v ∈ S
    · exact hvS v hvS' hv
    · rw [map_mul, hD v (hSD v hvS'), valuation_eq_one_of_ne_qOf hpa hvS' hvp, one_mul]
  apply Prod.ext
  · funext q
    change resSq (q.val.adicCompletion K) _ = _
    rw [resSq_sqClass, ← sqClass_hrep (y.1 q), sqClass_eq_iff ((map_ne_zero _).2 hπK0) (hrep_ne _)]
    have hxsq : IsSquare (algebraMap K (q.val.adicCompletion K) (a : K)) :=
      hN q.val (a : K) (le_trans (hballA q.val q.property)
        (WithZero.exp_le_exp.mpr (by have := hM _ (hSA _ q.property); omega)))
    rw [map_mul, mul_right_comm]
    apply IsSquare.mul _ hxsq
    have he : (t q.val : q.val.adicCompletion K) = hrep (y.1 q) := by
      dsimp only [t]; rw [dif_pos q.property]; rfl
    have hh := isSquare_mul_inv_of (hf q.val q.property).2
    rw [inv_inv,he] at hh
    exact hh
  · funext w
    change resSq w.Completion _ = _
    rw [resSq_sqClass, ← sqClass_hrep (y.2 w), sqClass_eq_iff ((map_ne_zero _).2 hπK0) (hrep_ne _),
      map_mul, mul_right_comm]
    have hh := isSquare_mul_inv_of (hw w)
    rw [inv_inv] at hh
    apply IsSquare.mul hh
    rcases w.isReal_or_isComplex with hr | hc
    · rw [isSquare_real_iff w hr, ringEquivReal_algebraMap]
      exact (ManinKP.real_order_of_ratio_near_half (hreal w hr).1 (hreal w hr).2).1.le
    · exact isSquare_complex w hc _

end ManinKP.DischargeWeakApprox
end


section
namespace ManinKP.DischargeCassels
open IsDedekindDomain NumberField ZywinaRegions ZywinaPhiHat
open ZywinaSelmer ZywinaKill TwistSelmer
variable {K : Type} [Field K] [NumberField K]

abbrev Places (K : Type) [Field K] [NumberField K] := HeightOneSpectrum (𝓞 K)
abbrev KSel (S : Finset (Places K)) :=
  selmerGroup (R := 𝓞 K) (K := K) (S := (S : Set (Places K))) (n := 2)

def IsPart {S : Finset (Places K)} (a b : GS K S) : Prop :=
  (∀ q, a.1 q = b.1 q ∨ a.1 q = 1) ∧ (∀ w, a.2 w = b.2 w ∨ a.2 w = 1)

lemma hpair_part {L : Type*} [Field L] {a b c d : SqCl L}
    (ha : a = c ∨ a = 1) (hb : b = d ∨ b = 1)
    (hc : a * b = c * d ∨ a * b = 1) : hpair a b = hpair a d := by
  rcases hb with h|h
  · rw [h]
  rw [h,mul_one] at hc
  rcases ha with rfl|hf
  · rcases hc with e|e
    · have hd : d = 1 := mul_left_cancel (e.symm.trans (mul_one _).symm)
      rw [h,hd]
    · rw [e,hpair_symm,hpair_one,hpair_symm,hpair_one]
  · rw [hf,hpair_symm,hpair_one,hpair_symm,hpair_one]

lemma gpair_part {S : Finset (Places K)} {a b c d : GS K S}
    (ha : IsPart a c) (hb : IsPart b d) (hc : IsPart (a*b) (c*d)) :
    gpair S a b = gpair S a d := by
  unfold gpair
  rw [Finset.sum_congr rfl fun v _ => hpair_part (ha.1 v) (hb.1 v) (hc.1 v),
    Finset.sum_congr rfl fun w _ => hpair_part (ha.2 w) (hb.2 w) (hc.2 w)]

theorem card_GS (S : Finset (Places K))
    (hodd : ∀ v ∉ S, (2 : 𝓞 K) ∉ v.asIdeal) :
    Nat.card (GS K S) = 2 ^ (Fintype.card (InfinitePlace K) + S.card) *
      2 ^ (Fintype.card (InfinitePlace K) + S.card) := by
  have hdy : ∀ v : HeightOneSpectrum (𝓞 K), (2 : 𝓞 K) ∈ v.asIdeal → v ∈ S := fun v h2 => by
    by_contra hv; exact hodd v hv h2
  rw [Nat.card_prod, Nat.card_pi, Nat.card_pi,
    Finset.prod_coe_sort S (fun v => Nat.card (SqCl (v.adicCompletion K))),
    ZywinaCount.prod_card_sqCl_finite DischargeDyadic.dyadicSquareClassCount_proved S hdy,
    ZywinaCount.prod_card_sqCl_infinitePlace,
    ← InfinitePlace.card_add_two_mul_card_eq_rank,
    InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces]
  rw [← pow_add, show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul, ← pow_add, ← pow_add]
  congr 1
  ring

def CharacterWitness (S : Finset (Places K)) (a : SqCl K) (m : GS K S) : Prop :=
  (m = 1 ↔ a = 1) ∧ IsPart m (resG S a) ∧
  (∀ b ∈ KSel S, gpair S m (resG S b) = 0) ∧
  ∀ (v : Places K) (b : K), v ∉ S → b ≠ 0 → (∀ w ∉ S, w ≠ v → w.valuation K b = 1) →
    gpair S m (resG S (sqClass b)) ≠ 0 →
    hpair (resSq (v.adicCompletion K) a) (resSq (v.adicCompletion K) (sqClass b)) ≠ 0

set_option maxHeartbeats 1400000 in
theorem reciprocity_on_selmer (hAP : PrimeAP3NumberField) (hNdAll : LocalHilbertNondeg)
    (S : Finset (Places K))
    [Subsingleton (ClassGroup ((S : Set (Places K)).integer K))]
    (hodd : ∀ v ∉ S, (2 : 𝓞 K) ∉ v.asIdeal)
    (hchar : ∀ a ∈ KSel S, ∃ m, CharacterWitness S a m)
    (a b : SqCl K) (ha : a ∈ KSel S) (hb : b ∈ KSel S) :
    gpair S (resG S a) (resG S b) = 0 := by
  classical
  obtain ⟨hNd,hNdI⟩ := hNdAll K
  have hcardK : Nat.card (KSel S) = 2 ^ (Fintype.card (InfinitePlace K) + S.card) := by
    rw [KSel, ZywinaCount.card_selmerGroup_two _ (Finset.finite_toSet S), Set.ncard_coe_finset]
  have hcardG := card_GS S hodd
  have : Finite (GS K S) := Nat.finite_of_card_ne_zero (by rw [hcardG]; positivity)
  have : Finite (KSel S) := Nat.finite_of_card_ne_zero (by rw [hcardK]; positivity)
  choose m hm using fun x : KSel S => hchar x x.property
  let d (x : KSel S) := resG S x.val
  have hlin : ∀ x y : KSel S, d (x*y) = d x*d y := fun x y => map_mul _ x.val y.val
  refine reciprocity_of_characters (G := GS K S) (U := KSel S)
    (fun g => Prod.ext (funext fun v => sqClass_mul_self _) (funext fun w => sqClass_mul_self _))
    (fun x => Subtype.ext (sqClass_mul_self x.val)) (by rw [hcardK,hcardG])
    (gpair S)
    (fun g h k => by
      unfold gpair
      simp only [Prod.fst_mul, Prod.snd_mul, Pi.mul_apply]
      have e1 : ∀ v : S, hpair (g.1 v) (h.1 v * k.1 v) = hpair (g.1 v) (h.1 v) +
          hpair (g.1 v) (k.1 v) := fun v => hpair_mul (hNd (v : HeightOneSpectrum (𝓞 K))) _ _ _
      have e2 : ∀ w : InfinitePlace K, hpair (g.2 w) (h.2 w * k.2 w) = hpair (g.2 w) (h.2 w) +
          hpair (g.2 w) (k.2 w) := fun w => hpair_mul (hNdI w) _ _ _
      simp only [e1, e2, Finset.sum_add_distrib]
      ring)
    (fun g h => by
      unfold gpair
      rw [Finset.sum_congr rfl fun v _ => hpair_symm (g.1 v) (h.1 v),
        Finset.sum_congr rfl fun w _ => hpair_symm (g.2 w) (h.2 w)])
    (fun g hg => Prod.ext (funext fun (v : S) =>
        hpair_nondeg (hNd (v : HeightOneSpectrum (𝓞 K))) _ fun y => by
        rw [← gpair_single_fin S g v y]; exact hg _)
      (funext fun w => hpair_nondeg (hNdI w) _ fun y => by
        rw [← gpair_single_inf S g w y]; exact hg _))
    d m (fun x => (hm x).1.trans ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩)
    (fun x y => (hm x).2.2.1 y y.property) ?_ ?_ ⟨a,ha⟩ ⟨b,hb⟩
  · intro x y t hx hy
    obtain ⟨v,w,hv,hw,hs,rfl⟩ := DischargeWeakApprox.one_prime_approx hAP S t
    have fx := (hm x).2.2.2 v w hv hw hs hx
    have fy := (hm y).2.2.2 v w hv hw hs hy
    by_contra h
    have f := (hm (x*y)).2.2.2 v w hv hw hs h
    change hpair (resSq _ (x.val * y.val)) _ ≠ 0 at f
    rw [map_mul,hpair_symm,hpair_mul (hNd v),hpair_symm,hpair_symm _ (resSq _ y.val)] at f
    exact (show ∀ u v : ZMod 2, u ≠ 0 → v ≠ 0 → u+v ≠ 0 → False from by decide) _ _ fx fy f
  · intro x y e
    have h : IsPart (m (x*y)) (d (x*y)) := (hm _).2.1
    rw [e,hlin] at h
    exact gpair_part (hm x).2.1 (hm y).2.1 h

end ManinKP.DischargeCassels
end


namespace ManinKP.DischargeCassels

section
variable {G U V : Type*} [CommGroup G] [CommGroup U] [CommGroup V]

def paritySign (x : ZMod 2) : ℂˣ := if x = 0 then 1 else -1

lemma paritySign_add (x y : ZMod 2) :
    paritySign (x + y) = paritySign x * paritySign y := by
  have e : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
  rcases e x with rfl|rfl <;> rcases e y with rfl|rfl <;>
    simp [paritySign,show (1:ZMod 2)+1 = 0 by decide]

lemma paritySign_inj : Function.Injective paritySign := by
  intro x y h
  by_cases hx : x = 0 <;> by_cases hy : y = 0
  · exact hx.trans hy.symm
  · have e := congrArg Units.val h
    simp [paritySign,hx,hy] at e
    norm_num at e
  · have e := congrArg Units.val h
    simp [paritySign,hx,hy] at e
    norm_num at e
  · exact (show ∀ a b : ZMod 2, a ≠ 0 → b ≠ 0 → a = b from by decide) x y hx hy

theorem exists_vanishing [Finite G] [Finite U]
    (P : G → U → ZMod 2) (hx : ∀ x y t, P (x*y) t = P x t+P y t)
    (hy : ∀ x y t, P x (y*t) = P x y+P x t)
    (D : Set G) (hg : ∀ x ∈ D, ∀ y ∈ D, x*y ∈ D) (hgg : ∀ x : G, x*x = 1)
    (H : Subgroup U) (hn : ∀ x ∈ D, ∀ y ∈ H, P x y = 0)
    (hc : Nat.card U < Nat.card D * Nat.card H) :
    ∃ x ∈ D, x ≠ 1 ∧ ∀ y, P x y = 0 := by
  classical
  let f (x : D) : U →* ℂˣ :=
    { toFun := fun y => paritySign (P x.val y)
      map_one' := by rw [hn _ x.property _ H.one_mem]; simp [paritySign]
      map_mul' := by intro a b; rw [hy,paritySign_add] }
  let φ (x : D) : (U ⧸ H) →* ℂˣ :=
    QuotientGroup.lift H (f x) (fun y hy => by
      change paritySign (P x.val y) = 1
      rw [hn _ x.property _ hy]; simp [paritySign])
  haveI : NeZero ((Monoid.exponent (U ⧸ H) : ℕ) : ℂ) :=
    ⟨Nat.cast_ne_zero.mpr Monoid.exponent_ne_zero_of_finite⟩
  have hcd := CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity (U ⧸ H) ℂ
  haveI : Finite ((U ⧸ H) →* ℂˣ) := Nat.finite_of_card_ne_zero (by rw [hcd]; exact Nat.card_pos.ne')
  have hne : ¬Function.Injective φ := by
    intro hi
    have hh := Nat.card_le_card_of_injective φ hi
    rw [hcd] at hh
    rw [Subgroup.card_eq_card_quotient_mul_card_subgroup H] at hc
    exact hc.not_ge (Nat.mul_le_mul_right _ hh)
  unfold Function.Injective at hne
  push_neg at hne
  obtain ⟨x,y,e,hne⟩ := hne
  refine ⟨x.val*y.val,hg _ x.property _ y.property,?_,fun t => ?_⟩
  · intro h
    exact hne (Subtype.ext (mul_right_cancel (h.trans (hgg _).symm)))
  · have he : paritySign (P x.val t) = paritySign (P y.val t) :=
      DFunLike.congr_fun e (QuotientGroup.mk t)
    rw [hx,paritySign_inj he,zmod2_add_self]

theorem norm_card_lower [Finite V] [Finite U] (D : Set G)
    (N : V →* U) (j : U →* V) (hj : ∃ x : U, x ≠ 1 ∧ j x = 1)
    (hn : N.ker ≤ j.range) (h : Nat.card U * Nat.card U ≤ Nat.card D * Nat.card V) :
    Nat.card U < Nat.card D * Nat.card N.range := by
  have hlt : Nat.card j.range < Nat.card U := by
    obtain ⟨x,hx,e⟩ := hj
    have h1 : 1 < Nat.card j.ker := by
      have : Nontrivial j.ker := ⟨⟨⟨x,e⟩,1,fun h => hx (congrArg Subtype.val h)⟩⟩
      exact Finite.one_lt_card
    calc
      _ = 1 * Nat.card j.range := (one_mul _).symm
      _ < Nat.card j.ker * Nat.card j.range := Nat.mul_lt_mul_of_pos_right h1 Nat.card_pos
      _ = _ := j.card_ker_mul_card_range
  have hker := lt_of_le_of_lt (Subgroup.card_le_of_le hn) hlt
  have hd : 0 < Nat.card D := Nat.pos_of_ne_zero (by
    intro hz
    rw [hz,zero_mul] at h
    exact (Nat.mul_pos Nat.card_pos Nat.card_pos).not_ge h)
  apply lt_of_mul_lt_mul_right _ (Nat.zero_le (Nat.card U))
  calc
    _ ≤ Nat.card D * Nat.card V := h
    _ = Nat.card D * Nat.card N.range * Nat.card N.ker := by
      rw [mul_assoc, mul_comm (Nat.card N.range), N.card_ker_mul_card_range]
    _ < _ := Nat.mul_lt_mul_of_pos_left hker (Nat.mul_pos hd Nat.card_pos)

end
end ManinKP.DischargeCassels


section
namespace ManinKP.DischargeCassels
open IsDedekindDomain NumberField ZywinaRegions ZywinaPhiHat
open ZywinaSelmer ZywinaKill TwistSelmer ZywinaCount
variable {K : Type} [Field K] [NumberField K]
variable {S T : Finset (Places K)}

def SomeRelation (a : SqCl K) (T : Finset (Places K)) : Prop :=
  ∃ m : GS K T, m ≠ 1 ∧ IsPart m (resG T a) ∧ ∀ b ∈ KSel T, gpair T m (resG T b) = 0

def restrictG (h : S ⊆ T) (m : GS K T) : GS K S :=
  (fun q => m.1 ⟨q.val,h q.property⟩,m.2)

theorem gpair_sub (h : S ⊆ T) (m : GS K T) (b : SqCl K)
    (he : ∀ q : T, q.val ∉ S → hpair (m.1 q) (resSq (q.val.adicCompletion K) b) = 0) :
    gpair S (restrictG h m) (resG S b) = gpair T m (resG T b) := by
  classical
  let f (v : Places K) : ZMod 2 :=
    if hv : v ∈ T then hpair (m.1 ⟨v,hv⟩) (resSq (v.adicCompletion K) b) else 0
  have aux : ∀ (U : Finset (Places K)) (hU : U ⊆ T),
      (∑ v : U, hpair (m.1 ⟨v.val,hU v.property⟩) (resSq (v.val.adicCompletion K) b)) =
      ∑ v ∈ U, f v := by
    intro U hU
    rw [← Finset.sum_coe_sort U f]
    refine Finset.sum_congr rfl fun q _ => ?_
    dsimp only [f]; rw [dif_pos (hU q.property)]
  unfold gpair
  apply congrArg (· + ∑ w, hpair (m.2 w) (resSq w.Completion b))
  exact (aux S h).trans ((Finset.sum_subset h (fun v hv hv' => by
    dsimp only [f]; rw [dif_pos hv]; exact he ⟨v,hv⟩ hv')).trans (aux T (by exact fun _ h => h)).symm)

lemma hpair_part_zero {L : Type*} [Field L] {x y z : SqCl L} (hx : x = y ∨ x = 1)
    (hy : hpair y z = 0) : hpair x z = 0 := by
  rcases hx with rfl|rfl
  · exact hy
  · rw [hpair_symm,hpair_one]

lemma hpair_unit_off (hodd : ∀ v ∉ S, (2 : 𝓞 K) ∉ v.asIdeal) {a : SqCl K} (ha : a ∈ KSel S)
    {v : Places K} (hv : v ∉ S) {b : K} (hb : b ≠ 0) (hu : v.valuation K b = 1) :
    hpair (resSq (v.adicCompletion K) a) (resSq (v.adicCompletion K) (sqClass b)) = 0 := by
  apply hpair_even v (hodd v hv) _ _ (resSq_mem_even_of_mem _ ha hv)
  apply resSq_mem_even_of_mem ({v}ᶜ : Set (Places K)) _ (by simp)
  refine sqClass_mem_selmer _ hb ?_
  intro u hu'
  have : u = v := by simpa using hu'
  rwa [this]

lemma hpair_unif_off (hodd : ∀ v ∉ S, (2 : 𝓞 K) ∉ v.asIdeal) {a : SqCl K} (ha : a ∈ KSel S)
    {v : Places K} (hv : v ∉ S) {b : K} (hb : b ≠ 0)
    (hu : v.valuation K b = WithZero.exp (-1)) (h : resSq (v.adicCompletion K) a ≠ 1) :
    hpair (resSq (v.adicCompletion K) a) (resSq (v.adicCompletion K) (sqClass b)) ≠ 0 := by
  obtain ⟨x,hx,hv',he⟩ := exists_unit_of_mem_even _ (resSq_mem_even_of_mem _ ha hv)
  rw [Ne,he,resSq_sqClass,hpair_eq_zero_iff hx ((map_ne_zero (algebraMap K (v.adicCompletion K))).2 hb),
    adic_hilbertSolvable_unit_odd_iff v (hodd v hv) hv'
      (adic_not_evenVal_of_exp_odd v _ (-1) (by decide) (by rw [adic_val_coe]; exact hu))]
  rw [Ne,he,sqClass_eq_one_iff hx] at h
  exact h

set_option maxHeartbeats 1100000 in
theorem character_of_relation [Subsingleton (ClassGroup ((S : Set (Places K)).integer K))]
    (hodd : ∀ v ∉ S, (2 : 𝓞 K) ∉ v.asIdeal) {a : SqCl K} (ha : a ∈ KSel S)
    (hrel : a ≠ 1 → ∀ U : Finset (Places K), ∃ T, U ⊆ T ∧ SomeRelation a T) :
    ∃ m, CharacterWitness S a m := by
  classical
  by_cases ha1 : a = 1
  · subst a
    have e : ∀ b, gpair S (1 : GS K S) b = 0 := by
      intro b
      have t : ∀ {L : Type} [Field L] (x : SqCl L), hpair 1 x = 0 := by
        intro L _ x; rw [hpair_symm,hpair_one]
      simp [gpair,t]
    exact ⟨1, by simp, ⟨fun _ => Or.inr rfl,fun _ => Or.inr rfl⟩,
      fun _ _ => e _,fun _ _ _ _ _ h => (h (e _)).elim⟩
  let C (m : GS K S) := m ≠ 1 ∧ IsPart m (resG S a) ∧ ∀ b ∈ KSel S, gpair S m (resG S b) = 0
  by_contra h
  have bad : ∀ m : {m : GS K S // C m}, ∃ (v : Places K) (b : K), v ∉ S ∧ b ≠ 0 ∧
      (∀ w ∉ S, w ≠ v → w.valuation K b = 1) ∧ gpair S m.val (resG S (sqClass b)) ≠ 0 ∧
      hpair (resSq (v.adicCompletion K) a) (resSq (v.adicCompletion K) (sqClass b)) = 0 := by
    intro m
    by_contra hh
    apply h
    refine ⟨m.val, iff_of_false m.property.1 ha1, m.property.2.1,m.property.2.2,?_⟩
    exact fun v b hv hb hu hg he => hh ⟨v,b,hv,hb,hu,hg,he⟩
  choose v b hv using bad
  have : Finite (GS K S) := Nat.finite_of_card_ne_zero (by rw [card_GS S hodd]; positivity)
  letI := Fintype.ofFinite {m : GS K S // C m}
  obtain ⟨T,hT,m,hm,hm',ho⟩ := hrel ha1 (S ∪ Finset.univ.image v)
  have hST : S ⊆ T := fun _ hu => hT (Finset.mem_union_left _ hu)
  have he : ∀ q : T, q.val ∉ S → ∀ (b : K), b ≠ 0 → q.val.valuation K b = 1 →
      hpair (m.1 q) (resSq (q.val.adicCompletion K) (sqClass b)) = 0 :=
    fun q hq b' hb hu => hpair_part_zero (hm'.1 q) (hpair_unit_off hodd ha hq hb hu)
  have hc : C (restrictG hST m) := by
    refine ⟨?_, ⟨fun v => hm'.1 ⟨_,hST v.property⟩,hm'.2⟩, ?_⟩
    · intro hg
      apply hm
      have hg₂ := congrArg Prod.snd hg
      refine Prod.ext (funext fun q => ?_) hg₂
      by_cases hq : q.val ∈ S
      · exact congrFun (congrArg Prod.fst hg) ⟨q.val,hq⟩
      change m.1 q = 1
      by_contra hn
      have hx := (hm'.1 q).resolve_right hn
      obtain ⟨π,hπ,hvπ,hπ'⟩ := exists_sGenerator (S : Set (Places K)) q.val hq
      have ho' := ho (sqClass π) (sqClass_mem_selmer _ hπ fun u hu =>
        hπ' u (fun h => hu (hST h)) (by rintro rfl; exact hu q.property))
      have hi : m.2 = 1 := hg₂
      unfold gpair at ho'
      rw [hi,Finset.sum_eq_single q] at ho'
      · have hh : ∀ w : InfinitePlace K, hpair ((1 : ∀ w : InfinitePlace K, SqCl w.Completion) w)
            ((resG T (sqClass π)).2 w) = 0 := by
          intro w; rw [hpair_symm]; exact hpair_one _
        rw [Finset.sum_eq_zero fun w _ => hh w,add_zero,hx] at ho'
        rw [hx] at hn
        exact hpair_unif_off hodd ha hq hπ hvπ hn ho'
      · intro w _ hw
        by_cases hws : w.val ∈ S
        · have h1 : m.1 w = 1 := congrFun (congrArg Prod.fst hg) ⟨_,hws⟩
          rw [h1,hpair_symm,hpair_one]
        exact he w hws π hπ (hπ' w.val hws fun he => hw (Subtype.ext he))
      · simp
    · intro x hx
      rw [gpair_sub hST m x]
      · exact ho x (fun u hu => hx u (fun h => hu (hST h)))
      · exact fun q hq => hpair_part_zero (hm'.1 q) (hpair_even _ (hodd q.val hq) _ _
          (resSq_mem_even_of_mem _ ha hq) (resSq_mem_even_of_mem _ hx hq))
  let c : {m : GS K S // C m} := ⟨_,hc⟩
  obtain ⟨hvS,hb,hu,hg,he'⟩ := hv c
  have hvT : v c ∈ T := hT (Finset.mem_union_right _ (Finset.mem_image_of_mem v (Finset.mem_univ c)))
  apply hg
  change gpair S (restrictG hST m) _ = _
  rw [gpair_sub hST m]
  · exact ho _ (sqClass_mem_selmer _ hb fun u h => hu u (fun e => h (hST e)) (by rintro rfl; exact h hvT))
  · intro q hq
    by_cases h : q.val = v c
    · apply hpair_part_zero (hm'.1 q)
      change hpair (resSq (q.val.adicCompletion K) a) _ = 0
      rw [h]
      exact he'
    exact he q hq _ hb (hu _ hq h)
end ManinKP.DischargeCassels
end


-- QModel


section
namespace ManinKP.DischargeCassels
open NumberField Polynomial
variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]

structure QData (d : K) (L : Type) [Field L] [NumberField L] [Algebra K L] where
  r : L
  τ : L ≃ₐ[K] L
  deg : Module.finrank K L = 2
  ntr : τ ≠ 1
  sq : r*r = algebraMap K L d
  neg : τ r = -r
  gen : ∀ z : L, ∃ x y : K, z = algebraMap K L x + algebraMap K L y * r

theorem exists_qdata {D : K} (hns : ¬ IsSquare D) :
    ∃ (F : Type) (_ : Field F) (_ : NumberField F) (_ : Algebra K F) (_ : IsGalois K F),
      Nonempty (QData D F) := by
  have hD0 : D ≠ 0 := fun h => hns ⟨0, by rw [h, mul_zero]⟩
  set g : K[X] := X ^ 2 - C D with hg
  have hmon : g.Monic := monic_X_pow_sub_C D two_ne_zero
  have hirr : Irreducible g := X_pow_sub_C_irreducible_of_prime Nat.prime_two
    (fun b hb => hns ⟨b, by rw [← hb]; ring⟩)
  haveI : Fact (Irreducible g) := ⟨hirr⟩
  let F := AdjoinRoot g
  let pb := AdjoinRoot.powerBasis' hmon
  haveI : Module.Finite K F := pb.finite
  haveI : NumberField F := NumberField.of_module_finite K F
  have hdeg : Module.finrank K F = 2 := by
    rw [pb.finrank]
    show g.natDegree = 2
    exact natDegree_X_pow_sub_C (R := K)
  set r : F := AdjoinRoot.root g with hr
  have hr2 : r * r = algebraMap K F D := by
    have h := AdjoinRoot.eval₂_root g
    rw [hg, eval₂_sub, eval₂_X_pow, eval₂_C, sub_eq_zero] at h
    rw [← pow_two]; exact h
  have hroot : aeval (-r) (X ^ 2 - C D : K[X]) = 0 := by
    rw [map_sub, map_pow, aeval_X, aeval_C, neg_sq, pow_two, hr2, sub_self]
  let σ : F →ₐ[K] F := AdjoinRoot.liftAlgHom g (Algebra.ofId K F) (-r) (by
    rw [← hroot, aeval_def]; rfl)
  have hσr : σ r = -r := AdjoinRoot.liftAlgHom_root _ _ _ _
  have hσσ : σ.comp σ = AlgHom.id K F := by
    apply AdjoinRoot.algHom_ext
    show σ (σ (AdjoinRoot.root g)) = AdjoinRoot.root g
    rw [← hr, hσr, map_neg, hσr, neg_neg]
  let τ : F ≃ₐ[K] F := AlgEquiv.ofAlgHom σ σ hσσ hσσ
  have hτr : τ r = -r := hσr
  have hr0 : r ≠ 0 := by
    intro h; apply hD0
    have := hr2; rw [h, zero_mul] at this
    exact (FaithfulSMul.algebraMap_injective K F) (by rw [← this, map_zero])
  have hτ1 : τ ≠ 1 := by
    intro h
    have : τ r = r := by rw [h]; rfl
    rw [hτr] at this
    exact hr0 (by linear_combination -this / 2)
  haveI : IsGalois K F := by
    apply IsGalois.of_card_aut_eq_finrank
    rw [hdeg]
    apply le_antisymm
    · rw [← hdeg, Nat.card_eq_fintype_card]; exact AlgEquiv.card_le
    · exact Nat.succ_le_of_lt (Finite.one_lt_card_iff_nontrivial.mpr ⟨⟨τ, 1, hτ1⟩⟩)

  refine ⟨F,inferInstance,inferInstance,inferInstance,inferInstance,⟨r,τ,hdeg,hτ1,hr2,hτr,?_⟩⟩
  intro z
  obtain ⟨p,rfl⟩ := AdjoinRoot.mk_surjective z
  rw [← AdjoinRoot.aeval_eq]
  change ∃ x y : K, aeval r p = algebraMap K F x + algebraMap K F y * r
  induction p using Polynomial.induction_on with
  | C a => exact ⟨a,0,by simp⟩
  | add p q ih jh =>
    obtain ⟨x,y,h⟩ := ih
    obtain ⟨u,v,h'⟩ := jh
    exact ⟨x+u,y+v,by rw [map_add,h,h',map_add,map_add]; ring⟩
  | monomial n a ih =>
    obtain ⟨x,y,h⟩ := ih
    refine ⟨y*D,x,?_⟩
    rw [pow_succ,← mul_assoc,map_mul,h,aeval_X,map_mul,← hr2]
    ring

namespace QData
variable {d : K} (A : QData d L)
include A

lemma norm_mul_tau [IsGalois K L] (z : L) :
    algebraMap K L (Algebra.norm K z) = z * A.τ z := by
  classical
  have h : (Finset.univ : Finset (L ≃ₐ[K] L)) = {1,A.τ} := by
    symm
    apply Finset.eq_univ_of_card
    rw [Finset.card_pair A.ntr.symm,← Nat.card_eq_fintype_card,IsGalois.card_aut_eq_finrank,A.deg]
  rw [Algebra.norm_eq_prod_automorphisms, h, Finset.prod_pair A.ntr.symm]
  rfl

lemma norm_expr [IsGalois K L] (x y : K) :
    Algebra.norm K (algebraMap K L x + algebraMap K L y * A.r) = x^2 - d*y^2 := by
  apply FaithfulSMul.algebraMap_injective K L
  rw [A.norm_mul_tau,map_add,map_mul,A.τ.commutes,A.τ.commutes,A.neg,
    map_sub,map_pow,map_mul,map_pow,← A.sq]
  ring

lemma norm_ker_reduce [IsGalois K L] {z : L} (hz : z ≠ 0)
    {k : K} (hk : Algebra.norm K z = k^2) :
    ∃ x y t : K, z = algebraMap K L x + algebraMap K L y * A.r ∧
      t^2 = k^2 ∧ x+t ≠ 0 ∧ ZywinaPhiHat.sqClass z =
        ZywinaPhiHat.resSq L (ZywinaPhiHat.sqClass (2*(x+t))) := by
  have hk0 : k ≠ 0 := by
    intro h
    rw [h,zero_pow (by decide : 2 ≠ 0)] at hk
    exact hz ((Algebra.norm_eq_zero_iff).mp hk)
  obtain ⟨x,y,e⟩ := A.gen z
  obtain ⟨t,et,ht⟩ : ∃ t : K, t^2 = k^2 ∧ x+t ≠ 0 := by
    by_cases h : x+k = 0
    · exact ⟨-k,neg_sq _,fun f => hk0 (by linear_combination (h-f)/2)⟩
    exact ⟨k,rfl,h⟩
  refine ⟨x,y,t,e,et,ht,?_⟩
  rw [ZywinaPhiHat.resSq_sqClass,ZywinaRegions.sqClass_eq_iff hz
    ((_root_.map_ne_zero _).2 (mul_ne_zero two_ne_zero ht))]
  refine ⟨z + algebraMap K L t,?_⟩
  have h1 : z + A.τ z = 2 * algebraMap K L x := by
    rw [e,map_add,map_mul,A.τ.commutes,A.τ.commutes,A.neg]
    ring
  have h2 := A.norm_mul_tau z
  rw [hk,← et,map_pow] at h2
  rw [map_mul,map_add,map_ofNat]
  linear_combination -z*h1 - h2

end QData
end ManinKP.DischargeCassels
end

-- QSplt


section
namespace ManinKP.DischargeCassels
open IsDedekindDomain NumberField HeightOneSpectrum ZywinaRegions
open scoped Pointwise
variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]

lemma valuation_eq_of_aut (τ : L ≃ₐ[K] L) (P Q : HeightOneSpectrum (𝓞 L))
    (e : τ • P.asIdeal = Q.asIdeal) (x : L) :
    Q.valuation L (τ x) = P.valuation L x := by
  have hi (x : 𝓞 L) : Q.intValuation (τ • x) = P.intValuation x := by
    by_cases h : x = 0
    · simp [h]
    have h' : τ • x ≠ 0 := by intro hx; exact h (by simpa using congrArg (fun y : 𝓞 L => τ⁻¹ • y) hx)
    have he (n : ℕ) : Q.intValuation (τ • x) ≤ WithZero.exp (-(n:ℤ)) ↔
        P.intValuation x ≤ WithZero.exp (-(n:ℤ)) := by
      rw [intValuation_le_pow_iff_mem,intValuation_le_pow_iff_mem,← e,← smul_pow',
        Ideal.smul_mem_pointwise_smul_iff]
    apply le_antisymm
    · rw [intValuation_eq_exp_neg_multiplicity P h,he]
      rw [intValuation_eq_exp_neg_multiplicity P h]
    · rw [intValuation_eq_exp_neg_multiplicity Q h',← he]
      rw [intValuation_eq_exp_neg_multiplicity Q h']
  obtain ⟨x,y,hy,rfl⟩ := IsFractionRing.div_surjective (A := 𝓞 L) x
  rw [map_div₀,map_div₀,map_div₀]
  change Q.valuation L (algebraMap (𝓞 L) L (τ • x)) /
    Q.valuation L (algebraMap (𝓞 L) L (τ • y)) = _
  rw [valuation_of_algebraMap,valuation_of_algebraMap,valuation_of_algebraMap,
    valuation_of_algebraMap,hi,hi]

theorem exists_close_sqrt (p : HeightOneSpectrum (𝓞 K)) {d : K} (hd : d ≠ 0)
    (hs : IsSquare (algebraMap K (p.adicCompletion K) d)) :
    ∃ b : K, p.valuation K (b*b-d) < p.valuation K (4*d) := by
  let ι := algebraMap K (p.adicCompletion K)
  obtain ⟨x,hx⟩ := hs
  have hx0 : x ≠ 0 := by
    intro h
    exact (map_ne_zero ι).2 hd (by rw [hx,h,zero_mul])
  have h2 : x+x ≠ 0 := by rw [← two_mul]; exact mul_ne_zero (ZywinaRegion.two_ne_zero_adic p) hx0
  obtain ⟨_, hy, ⟨b,rfl⟩⟩ := mem_closure_iff_nhds.1
    ((HeightOneSpectrum.denseRange_algebraMap K p) x) _
    (ZywinaDyadic.ball_mem_nhds x _ h2)
  change Valued.v (ι b - x) < Valued.v (x+x) at hy
  have e : Valued.v (ι b + x) = Valued.v (x+x) := by
    apply Valuation.map_eq_of_sub_lt
    rwa [show ι b + x - (x+x) = ι b - x by ring]
  refine ⟨b, ?_⟩
  rw [← val_algebraMap,← val_algebraMap,map_sub,map_mul,map_mul,map_ofNat,hx]
  change Valued.v (ι b * ι b - x*x) < Valued.v (4*(x*x))
  rw [show ι b*ι b-x*x = (ι b-x)*(ι b+x) by ring,show 4*(x*x) = (x+x)*(x+x) by ring,
    map_mul,map_mul,e]
  exact mul_lt_mul_of_pos_right hy (lt_of_le_of_lt zero_le hy)

theorem smul_ne_of_loc_square (τ : L ≃ₐ[K] L) {r : L} {d : K} (hd : d ≠ 0)
    (hr : r*r = algebraMap K L d) (ht : τ r = -r)
    (p : HeightOneSpectrum (𝓞 K)) (P : HeightOneSpectrum (𝓞 L))
    [P.asIdeal.LiesOver p.asIdeal]
    (hs : IsSquare (algebraMap K (p.adicCompletion K) d)) :
    τ • P.asIdeal ≠ P.asIdeal := by
  intro e
  obtain ⟨b,hb⟩ := exists_close_sqrt p hd hs
  have he := Ideal.IsDedekindDomain.ramificationIdx'_ne_zero_of_liesOver P.asIdeal p.ne_bot
  have h := pow_lt_pow_left₀ hb (by exact zero_le) he
  rw [valuation_liesOver L p P,valuation_liesOver L p P,map_sub,map_mul,map_mul,map_ofNat,← hr] at h
  let y := algebraMap K L b
  have hv := valuation_eq_of_aut τ P P e (y-r)
  rw [map_sub,ht,sub_neg_eq_add,show τ y = y from τ.commutes b] at hv
  have hv2 : P.valuation L (r+r) ≤ P.valuation L (y-r) := by
    rw [show r+r = (y+r)-(y-r) by ring]
    exact (Valuation.map_sub _ _ _).trans (by rw [hv,max_self])
  change P.valuation L (y*y-r*r) < P.valuation L (4*(r*r)) at h
  rw [show y*y-r*r = (y-r)*(y+r) by ring,show 4*(r*r) = (r+r)*(r+r) by ring,
    map_mul,map_mul,hv] at h
  exact h.not_ge (mul_le_mul' hv2 hv2)

end ManinKP.DischargeCassels
end

-- QArch

section
namespace ManinKP.DischargeCassels
open NumberField InfinitePlace ZywinaPhiHat ZywinaRegions
open scoped ComplexConjugate
variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
variable {d : K} (A : QData d L)
include A

theorem unramified_of_loc_square (w : InfinitePlace L)
    (h : IsSquare (algebraMap K (w.comap (algebraMap K L)).Completion d)) :
    ¬ w.IsRamified K := by
  intro hr
  have hv := hr.isReal
  rw [DischargeWeakApprox.isSquare_real_iff _ hv,DischargeWeakApprox.ringEquivReal_algebraMap] at h
  let t := Real.sqrt (embedding_of_isReal hv d)
  have ht : (t:ℂ)^2 = w.embedding (algebraMap K L d) := by
    rw [← Complex.ofReal_pow,Real.sq_sqrt h,embedding_of_isReal_apply,hr.comap_embedding]
    rfl
  have hs : w.embedding A.r ^ 2 = (t:ℂ)^2 := by rw [ht,sq,← map_mul,A.sq]
  have he : w.embedding A.r = ComplexEmbedding.conjugate w.embedding A.r := by
    change w.embedding A.r = conj (w.embedding A.r)
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hs with e|e <;> simp [e]
  have he' : ∀ b : K, w.embedding (algebraMap K L b) =
      ComplexEmbedding.conjugate w.embedding (algebraMap K L b) :=
    fun b => DFunLike.congr_fun (hr.comap_embedding.symm.trans hr.comap_embedding_conjugate) b
  apply hr.ne_conjugate (w₁ := w)
  ext z
  obtain ⟨x,y,rfl⟩ := A.gen z
  rw [map_add,map_mul,map_add,map_mul,he' x,he' y,he]

theorem infinite_fiber_two (v : InfinitePlace K) (h : IsSquare (algebraMap K v.Completion d)) :
    2 ≤ Nat.card { w : InfinitePlace L // w.comap (algebraMap K L) = v } := by
  classical
  have hh : ramifiedPlacesOver L v = ∅ := by
    ext w
    refine iff_of_false (fun hw => ?_) (by simp)
    have : w.LiesOver v := hw.1
    exact unramified_of_loc_square A w (by rw [InfinitePlace.LiesOver.comap_eq w v]; exact h) hw.2
  have e := unramifedPlacesOver_ncard_add_eq_finrank L v
  rw [hh,Set.ncard_empty,mul_zero,add_zero,A.deg] at e
  change 2 ≤ {w : InfinitePlace L | w.comap (algebraMap K L) = v}.ncard
  exact e.ge.trans (Set.ncard_le_ncard (fun w hw => by
    have : w.LiesOver v := hw.1
    exact InfinitePlace.LiesOver.comap_eq w v))

omit A in
theorem part_count_min {G : Type*} [Group G] (g : G) {t : ℕ} (ht : 1 ≤ t)
    (hs : g = 1 → 2 ≤ t) :
    4 ≤ Nat.card {x : G // x = g ∨ x = 1} * 2 ^ t := by
  classical
  have e : {x : G | x = g ∨ x = 1} = ({g,1} : Set G) := by ext; simp
  change 4 ≤ Nat.card ↥{x : G | x = g ∨ x = 1} * _
  rw [e,Nat.card_coe_set_eq]
  by_cases h : g = 1
  · rw [h,Set.pair_eq_singleton,Set.ncard_singleton,one_mul]
    exact Nat.pow_le_pow_right (by decide : 0 < 2) (hs h)
  rw [Set.ncard_pair h]
  exact Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right (by decide : 0 < 2) ht)

end ManinKP.DischargeCassels
end

-- QPlaces




section
namespace ManinKP.DischargeCassels
open IsDedekindDomain NumberField InfinitePlace ZywinaPhiHat ZywinaRegions
open scoped Pointwise
variable {K F : Type} [Field K] [NumberField K] [Field F] [NumberField F] [Algebra K F]

instance smulCommClassOK : SMulCommClass (F ≃ₐ[K] F) (𝓞 K) (𝓞 F) where
  smul_comm g r x := by
    ext
    simp only [Algebra.smul_def, map_mul, algebraMap.smul', smul_mul',
      ← IsScalarTower.algebraMap_apply (𝓞 K) (𝓞 F) F, IsScalarTower.algebraMap_apply (𝓞 K) K F,
      smul_algebraMap]

def underEquivPrimesOver (p : HeightOneSpectrum (𝓞 K)) :
    {P : HeightOneSpectrum (𝓞 F) // P.under (𝓞 K) = p} ≃ p.asIdeal.primesOver (𝓞 F) where
  toFun P := ⟨P.1.asIdeal, P.1.isPrime, ⟨by have h := congrArg HeightOneSpectrum.asIdeal P.2; exact h.symm⟩⟩
  invFun Q := ⟨⟨Q.1, Q.2.1, fun h => p.ne_bot (by
      have := Q.2.2.over; rw [this, h]; exact Ideal.comap_bot_of_injective _
        (FaithfulSMul.algebraMap_injective _ _))⟩, by
      ext1; exact Q.2.2.over.symm⟩
  left_inv P := rfl
  right_inv Q := rfl


lemma card_fiber_fin (p : HeightOneSpectrum (𝓞 K)) :
    0 < Nat.card {P : HeightOneSpectrum (𝓞 F) // P.under (𝓞 K) = p} := by
  rw [Nat.card_congr (underEquivPrimesOver (F := F) p)]
  have : Finite ↥(p.asIdeal.primesOver (𝓞 F)) := (IsDedekindDomain.primesOver_finite p.asIdeal (𝓞 F)).to_subtype
  have : Nonempty ↥(p.asIdeal.primesOver (𝓞 F)) := Ideal.nonempty_primesOver (S := 𝓞 F) p.asIdeal
  exact Nat.card_pos

lemma card_fiber_two {d : K} (A : QData d F) (hd : d ≠ 0) (p : HeightOneSpectrum (𝓞 K))
    (hs : IsSquare (algebraMap K (p.adicCompletion K) d)) :
    2 ≤ Nat.card {P : HeightOneSpectrum (𝓞 F) // P.under (𝓞 K) = p} := by
  rw [Nat.card_congr (underEquivPrimesOver (F := F) p),Nat.card_coe_set_eq]
  obtain ⟨⟨Q,hQ⟩⟩ := Ideal.nonempty_primesOver (S := 𝓞 F) p.asIdeal
  haveI : Q.IsPrime := hQ.1
  haveI : Q.LiesOver p.asIdeal := hQ.2
  have hQu : Q.under (𝓞 K) = p.asIdeal := hQ.2.over.symm
  have hne0 : Q ≠ ⊥ := fun e => p.ne_bot (by
    rw [← hQu,e]; exact Ideal.comap_bot_of_injective _ (FaithfulSMul.algebraMap_injective _ _))
  have hne : A.τ • Q ≠ Q :=
    smul_ne_of_loc_square A.τ hd A.sq A.neg p ⟨Q,hQ.1,hne0⟩ hs
  have hτQ : A.τ • Q ∈ p.asIdeal.primesOver (𝓞 F) :=
    ⟨Ideal.IsPrime.smul A.τ, ⟨by rw [Ideal.under_smul,hQu]⟩⟩
  rw [← Set.ncard_pair hne]
  exact Set.ncard_le_ncard (by
    intro x hx
    rcases hx with rfl | rfl
    · exact hτQ
    · exact hQ) (IsDedekindDomain.primesOver_finite p.asIdeal (𝓞 F))

variable {ι α : Type*}

def fiberEquivOn (f : α → ι) (s : Set ι) :
    (Σ v : s, {w // f w = v.val}) ≃ ↥(f ⁻¹' s) where
  toFun z := ⟨z.2.val, by change f z.2.val ∈ s; rw [z.2.property]; exact z.1.property⟩
  invFun x := ⟨⟨f x.val,x.property⟩,⟨x.val,rfl⟩⟩
  left_inv := by rintro ⟨⟨v,hv⟩,⟨w,he⟩⟩; change f w = v at he; subst v; rfl
  right_inv _ := rfl

lemma fiber_card_sum (f : α → ι) (s : Finset ι)
    (hn : ∀ v, 0 < Nat.card {w // f w = v}) :
    Nat.card ↥(f ⁻¹' (s : Set ι)) = ∑ v : s, Nat.card {w // f w = v.val} := by
  classical
  haveI : ∀ v : s, Finite {w // f w = v.val} := fun v => Nat.finite_of_card_ne_zero (hn v.val).ne'
  letI : ∀ v : s, Fintype {w // f w = v.val} := fun v => Fintype.ofFinite _
  rw [← Nat.card_congr (fiberEquivOn f (s : Set ι)),Nat.card_eq_fintype_card,Fintype.card_sigma]
  simp only [Nat.card_eq_fintype_card]
  try rfl

theorem primes_over_set (F : Type) [Field F] [NumberField F] [Algebra K F]
    (S : Finset (Places K)) :
    ∃ T : Finset (Places F), (∀ w, w ∈ T ↔ w.under (𝓞 K) ∈ S) ∧
      T.card = ∑ v : S, Nat.card {w : Places F // w.under (𝓞 K) = v.val} := by
  classical
  let f (w : Places F) := w.under (𝓞 K)
  have hn : ∀ v, 0 < Nat.card {w // f w = v} := fun v => card_fiber_fin v
  haveI : ∀ v : S, Finite {w // f w = v.val} := fun v => Nat.finite_of_card_ne_zero (hn v.val).ne'
  have h : (f ⁻¹' (S : Set (Places K))).Finite :=
    Set.finite_coe_iff.mp (Finite.of_equiv _ (fiberEquivOn f (S : Set (Places K))))
  exact ⟨h.toFinset, fun w => h.mem_toFinset, by
    rw [← Set.ncard_eq_toFinset_card _ h, ← Nat.card_coe_set_eq,fiber_card_sum f S hn]⟩

theorem card_arch_sum (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] :
    Fintype.card (InfinitePlace L) = ∑ v : InfinitePlace K, Nat.card {w : InfinitePlace L //
      w.comap (algebraMap K L) = v} := by
  classical
  rw [← Nat.card_eq_fintype_card,
    ← Nat.card_congr (Equiv.sigmaFiberEquiv (fun w : InfinitePlace L => w.comap (algebraMap K L))),
    Nat.card_eq_fintype_card,Fintype.card_sigma]
  simp only [Nat.card_eq_fintype_card]
  try rfl

end ManinKP.DischargeCassels
end

-- QCount

section
namespace ManinKP.DischargeCassels
open IsDedekindDomain NumberField InfinitePlace ZywinaPhiHat ZywinaRegions ZywinaCount
variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
variable {S : Finset (Places K)}

def partsEquiv (x : GS K S) :
    ↥{y | IsPart y x} ≃
    ((∀ v : S, {a // a = x.1 v ∨ a = 1}) ×
      (∀ w : InfinitePlace K, {a // a = x.2 w ∨ a = 1})) where
  toFun y := (fun v => ⟨y.1.1 v,y.2.1 v⟩,fun w => ⟨y.1.2 w,y.2.2 w⟩)
  invFun z := ⟨(fun v => (z.1 v).val,fun w => (z.2 w).val),
    fun v => (z.1 v).property,fun w => (z.2 w).property⟩
  left_inv _ := rfl
  right_inv _ := rfl

lemma part_count_general {ι : Type} [Fintype ι] {G : ι → Type} [∀ i, Group (G i)]
    (b : ∀ i, G i) (n : ι → ℕ) (hp : ∀ i, 1 ≤ n i) (he : ∀ i, b i = 1 → 2 ≤ n i) :
    2 ^ Fintype.card ι * 2 ^ Fintype.card ι ≤
      Nat.card (∀ i, {a // a = b i ∨ a = 1}) * 2 ^ (∑ i, n i) := by
  classical
  rw [Nat.card_pi, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib,
    ← mul_pow, show (2:ℕ)*2 = 4 by rfl, ← Finset.card_univ, ← Finset.prod_const]
  exact Finset.prod_le_prod (fun i _ => Nat.zero_le _) (fun i _ => part_count_min (b i) (hp i) (he i))

set_option maxHeartbeats 1400000 in
lemma part_count {d : K} (T : Finset (Places L)) (A : QData d L) (hd : d ≠ 0)
    (hT : T.card = ∑ v : S, Nat.card {w : Places L // w.under (𝓞 K) = v.val})
    [Subsingleton (ClassGroup ((S : Set (Places K)).integer K))]
    [Subsingleton (ClassGroup ((T : Set (Places L)).integer L))] :
    Nat.card (KSel S) * Nat.card (KSel S) ≤
    Nat.card {m | IsPart m (resG S (sqClass d))} * Nat.card (KSel T) := by
  let x := resG S (sqClass d)
  let n (v : S) := Nat.card {w : Places L // w.under (𝓞 K) = v.val}
  let m (v : InfinitePlace K) := Nat.card {w : InfinitePlace L // w.comap (algebraMap K L) = v}
  have h1 := part_count_general x.1 n (fun v => card_fiber_fin v.val) (fun v e => by
    apply card_fiber_two A hd
    change resSq _ (sqClass d) = 1 at e
    rw [resSq_sqClass,sqClass_eq_one_iff ((map_ne_zero _).2 hd)] at e
    exact e)
  have h2 := part_count_general x.2 m (fun v => by
    obtain ⟨w,hw⟩ := (comap_surjective (k := K) (K := L)) v
    have : Nonempty {w : InfinitePlace L // w.comap (algebraMap K L) = v} := ⟨⟨w,hw⟩⟩
    exact Nat.card_pos) (fun v e => by
      apply infinite_fiber_two A
      change resSq _ (sqClass d) = 1 at e
      rw [resSq_sqClass,sqClass_eq_one_iff ((map_ne_zero _).2 hd)] at e
      exact e)
  rw [Fintype.card_coe] at h1
  rw [KSel,KSel,card_selmerGroup_two _ (Finset.finite_toSet S),
    card_selmerGroup_two _ (Finset.finite_toSet T),Set.ncard_coe_finset,Set.ncard_coe_finset,
    Nat.card_congr (partsEquiv x),Nat.card_prod,pow_add,pow_add]
  have h3 : ∑ v, n v = T.card := hT.symm
  have h4 : ∑ v, m v = Fintype.card (InfinitePlace L) := (card_arch_sum K L).symm
  rw [h3] at h1
  rw [h4] at h2
  convert Nat.mul_le_mul h2 h1 using 1 <;> ring

end ManinKP.DischargeCassels
end

-- QSel

section
namespace ManinKP.DischargeCassels
open IsDedekindDomain NumberField HeightOneSpectrum ZywinaPhiHat ZywinaRegions ZywinaCount
open scoped Pointwise
variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
variable {S : Finset (Places K)} {T : Finset (Places L)} {d : K}

def unitOff (S : Finset (Places K)) (x : K) := ∀ v ∉ S, v.valuation K x = 1

lemma exists_uoff_rep [Subsingleton (ClassGroup ((S : Set (Places K)).integer K))]
    {a : SqCl K} (ha : a ∈ KSel S) :
    ∃ x : K, x ≠ 0 ∧ unitOff S x ∧ sqClass x = a := by
  obtain ⟨x,hx⟩ := sUnitToSelmer_surjective K (S : Set (Places K)) 2 ⟨a,ha⟩
  refine ⟨(x.val:K),x.val.ne_zero,x.property,?_⟩
  rw [sqClass_of_ne x.val.ne_zero]
  rw [show Units.mk0 (x.val:K) x.val.ne_zero = x.val from Units.ext rfl]
  exact congrArg Subtype.val hx

lemma sel_mono {S S' : Finset (Places K)} (h : S ⊆ S') :
    KSel S ≤ KSel S' := fun _ hx v hv => hx v (fun h' => hv (h h'))

lemma all_above (L : Type) [Field L] [NumberField L] [Algebra K L] (p : Places K) :
    ∃ P : Places L, P.under (𝓞 K) = p := by
  have h := card_fiber_fin (F := L) p
  obtain ⟨⟨w,e⟩⟩ := Nat.card_pos_iff.mp h |>.1
  exact ⟨w,e⟩

lemma unitOff.aut (hT : ∀ w ∈ T, w.under (𝓞 K) ∈ S)
    (hT' : ∀ w : Places L, w.under (𝓞 K) ∈ S → w ∈ T)
    (τ : L ≃ₐ[K] L) {x : L} (hx : unitOff T x) : unitOff T (τ x) := by
  intro P hP
  haveI : P.asIdeal.IsPrime := P.isPrime
  let Q : Places L := ⟨τ⁻¹ • P.asIdeal,Ideal.IsPrime.smul _,
    fun e => P.ne_bot (by simpa using congrArg (fun I : Ideal (𝓞 L) => τ • I) e)⟩
  have e : τ • Q.asIdeal = P.asIdeal := smul_inv_smul _ _
  have hu : Q.under (𝓞 K) = P.under (𝓞 K) := by
    ext1
    exact Ideal.under_smul _ _ _
  rw [valuation_eq_of_aut τ Q P e]
  exact hx Q (fun h => hP (hT' P (hu ▸ hT Q h)))

theorem unitOff.lift (hT : ∀ w : Places L, w.under (𝓞 K) ∈ S → w ∈ T)
    {x : K} (hx : unitOff S x) : unitOff T (algebraMap K L x) := by
  intro P hP
  let p := P.under (𝓞 K)
  have : P.asIdeal.LiesOver p.asIdeal := ⟨rfl⟩
  rw [← valuation_liesOver L p P, hx p (fun h => hP (hT _ h)), one_pow]

lemma valuation_one_down (v : Places K) (w : Places L) (hw : w.under (𝓞 K) = v)
    {x : K} (h : w.valuation L (algebraMap K L x) = 1) :
    v.valuation K x = 1 := by
  have : w.asIdeal.LiesOver v.asIdeal := ⟨(congrArg HeightOneSpectrum.asIdeal hw).symm⟩
  have ne := Ideal.IsDedekindDomain.ramificationIdx'_ne_zero_of_liesOver w.asIdeal v.ne_bot
  rw [← valuation_liesOver L v w] at h
  rcases lt_trichotomy (v.valuation K x) 1 with e|e|e
  · have := pow_lt_pow_left₀ e (by exact zero_le) ne
    rw [h,one_pow] at this; exact (lt_irrefl _ this).elim
  · exact e
  · have := pow_lt_pow_left₀ e (by exact zero_le) ne
    rw [h,one_pow] at this; exact (lt_irrefl _ this).elim

variable [IsGalois K L] (A : QData d L)

include A in
lemma unitOff.norm (hT : ∀ w, w ∈ T ↔ w.under (𝓞 K) ∈ S) {x : L} (hx : unitOff T x) :
    unitOff S (Algebra.norm K x) := by
  intro v hv
  obtain ⟨w,hw⟩ := all_above L v
  have hm : w ∉ T := fun h => hv (hw ▸ (hT w).mp h)
  apply valuation_one_down v w hw
  rw [A.norm_mul_tau,map_mul,hx w hm,unitOff.aut (fun w => (hT w).mp) (fun w => (hT w).mpr) A.τ hx w hm,
    mul_one]

lemma valuation_sq_of_one {x : K} (v : Places K) (h : v.valuation K (x^2) = 1) :
    v.valuation K x = 1 := by
  exact ZywinaCount.val_eq_one_of_sq h

include A in
lemma unitOff.trace_right (hT : ∀ w, w ∈ T ↔ w.under (𝓞 K) ∈ S)
    {x y : K} (hz : unitOff T (algebraMap K L x + algebraMap K L y*A.r))
    (v : Places K) (hv : v ∉ S) (h2 : v.valuation K 2 = 1) :
    v.valuation K x ≤ 1 := by
  obtain ⟨w,hw⟩ := all_above L v
  have hm : w ∉ T := fun h => hv (hw ▸ (hT w).mp h)
  let z := algebraMap K L x + algebraMap K L y*A.r
  have hτ : w.valuation L (A.τ z) = 1 :=
    hz.aut (fun w => (hT w).mp) (fun w => (hT w).mpr) A.τ w hm
  have he : z + A.τ z = algebraMap K L (2*x) := by
    dsimp only [z]
    rw [map_add,map_mul,A.τ.commutes,A.τ.commutes,A.neg,map_mul,map_ofNat]
    ring
  have h := Valuation.map_add (w.valuation L) z (A.τ z)
  have hwz : w.valuation L z = 1 := hz w hm
  have : w.asIdeal.LiesOver v.asIdeal := ⟨(congrArg HeightOneSpectrum.asIdeal hw).symm⟩
  rw [hwz,hτ,max_self,he,← valuation_liesOver L v w,map_mul,h2,one_mul] at h
  by_contra! hh
  have ne := Ideal.IsDedekindDomain.ramificationIdx'_ne_zero_of_liesOver w.asIdeal v.ne_bot
  have he' := pow_lt_pow_left₀ hh (by exact zero_le) ne
  rw [one_pow] at he'
  exact h.not_gt he'

end ManinKP.DischargeCassels
end

-- QKernel

section
namespace ManinKP.DischargeCassels
open IsDedekindDomain NumberField HeightOneSpectrum ZywinaPhiHat ZywinaRegions ZywinaCount
variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
variable {S : Finset (Places K)} {T : Finset (Places L)} {d : K}

lemma unit_condition {v : Places K} {x : K} (hx : x ≠ 0) (hv : v.valuation K x = 1) :
    v.valuationOfNeZeroMod 2 (sqClass x) = 1 :=
  sqClass_mem_selmer ({v}ᶜ : Set (Places K)) hx (by
    intro u hu
    have he : u = v := by simpa using hu
    rwa [he]) v (by simp)

lemma sel_trace_two (h2 : unitOff S 2) (hd : d ≠ 0) (hd' : unitOff S d)
    {x y t : K} (hx : ∀ v ∉ S, v.valuation K x ≤ 1) (ht : unitOff S t)
    (hxt : x+t ≠ 0) (he : x^2 - d*y^2 = t^2) :
    sqClass (2*(x+t)) ∈ KSel S := by
  rw [sqClass_mul two_ne_zero hxt]
  refine (KSel S).mul_mem (sqClass_mem_selmer _ two_ne_zero h2) ?_
  intro v hv
  by_cases h : v.valuation K (x+t) = 1
  · exact unit_condition hxt h
  have hle := (Valuation.map_add (v.valuation K) x t).trans (max_le (hx v hv) (ht v hv).le)
  have hlt := lt_of_le_of_ne hle h
  have h1 : v.valuation K (x-t) = 1 := by
    have ht2 : v.valuation K (-(2*t)) = 1 := by rw [Valuation.map_neg,map_mul,h2 v hv,ht v hv,mul_one]
    have hs : v.valuation K ((x-t) - -(2*t)) < v.valuation K (-(2*t)) := by
      rw [ht2,show (x-t)- -(2*t) = x+t by ring]; exact hlt
    exact (Valuation.map_eq_of_sub_lt _ hs).trans ht2
  have hne : x-t ≠ 0 := fun hz => zero_ne_one (by simpa only [hz,map_zero] using h1)
  have hm : (x+t)*(x-t) = d*y^2 := by linear_combination he
  have hy : y ≠ 0 := by
    intro h0
    exact mul_ne_zero hxt hne (by rw [hm,h0]; simp)
  have hc : sqClass (x+t) * sqClass (x-t) = sqClass d := by
    rw [← sqClass_mul hxt hne,hm,sqClass_mul_sq hd hy]
  have hh := congrArg (v.valuationOfNeZeroMod 2) hc
  rw [map_mul,unit_condition hne h1,unit_condition hd (hd' v hv),mul_one] at hh
  exact hh

noncomputable def normSq (K : Type) [Field K] [NumberField K] (L : Type)
    [Field L] [NumberField L] [Algebra K L] : SqCl L →* SqCl K :=
  Units.modPow.map (Algebra.norm K) 2

lemma normSq_sqClass (K : Type) [Field K] [NumberField K] [Algebra K L] {z : L} (hz : z ≠ 0) :
    normSq K L (sqClass z) = sqClass (Algebra.norm K z) := by
  have hn : Algebra.norm K z ≠ 0 := mt Algebra.norm_eq_zero_iff.mp hz
  rw [sqClass_of_ne hz,sqClass_of_ne hn,normSq,Units.modPow.map_mk]
  congr 1; ext; rfl

variable [IsGalois K L] (A : QData d L)
    (hT : ∀ w, w ∈ T ↔ w.under (𝓞 K) ∈ S)
    [Subsingleton (ClassGroup ((S : Set (Places K)).integer K))]
    [Subsingleton (ClassGroup ((T : Set (Places L)).integer L))]

include hT in
theorem res_mem_sel {x : SqCl K} (hx : x ∈ KSel S) : resSq L x ∈ KSel T := by
  obtain ⟨x,hx0,hx',rfl⟩ := exists_uoff_rep hx
  rw [resSq_sqClass]
  exact sqClass_mem_selmer _ ((map_ne_zero _).2 hx0) (unitOff.lift (fun w => (hT w).mpr) hx')

include A hT in
theorem norm_mem_sel {x : SqCl L} (hx : x ∈ KSel T) : normSq K L x ∈ KSel S := by
  obtain ⟨x,hx0,hx',rfl⟩ := exists_uoff_rep hx
  rw [normSq_sqClass K hx0]
  exact sqClass_mem_selmer _ (mt Algebra.norm_eq_zero_iff.mp hx0) (unitOff.norm A hT hx')

include A hT in
theorem norm_ker_sel (h2 : unitOff S 2) (hd : d ≠ 0) (hd' : unitOff S d) {x : SqCl L}
    (hx : x ∈ KSel T) (hn : normSq K L x = 1) :
    ∃ y ∈ KSel S, resSq L y = x := by
  obtain ⟨z,hz,hz',rfl⟩ := exists_uoff_rep hx
  rw [normSq_sqClass K hz,sqClass_eq_one_iff (mt Algebra.norm_eq_zero_iff.mp hz)] at hn
  obtain ⟨k,hk⟩ := hn
  rw [← sq] at hk
  obtain ⟨x,y,t,e,ht,hxt,he⟩ := A.norm_ker_reduce hz hk
  have ht' : unitOff S t := fun v hv => val_eq_one_of_sq (by
    rw [ht,← hk]; exact unitOff.norm A hT hz' v hv)
  refine ⟨_,sel_trace_two h2 hd hd' (y := y) ?_ ht' hxt ?_,he.symm⟩
  · exact fun v hv => unitOff.trace_right A hT (e ▸ hz') v hv (h2 v hv)
  · rw [ht,← hk,e,A.norm_expr]

end ManinKP.DischargeCassels
end

-- QRelation





section
namespace ManinKP.DischargeCassels
open IsDedekindDomain NumberField ZywinaPhiHat ZywinaRegions ZywinaCount
variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
variable {S : Finset (Places K)} {T : Finset (Places L)} {d : K}

lemma part_pair_norm {F : Type} [Field F] [Algebra K F] (hd : d ≠ 0) (x y : K)
    (hz : x^2-d*y^2 ≠ 0) :
    hpair (resSq F (sqClass d)) (resSq F (sqClass (x^2-d*y^2))) = 0 := by
  rw [resSq_sqClass,resSq_sqClass,hpair_eq_zero_iff ((map_ne_zero _).2 hd) ((map_ne_zero _).2 hz)]
  exact ⟨algebraMap K F y,1,algebraMap K F x,Or.inr (Or.inl one_ne_zero),by
    rw [map_sub,map_mul,map_pow,map_pow]; ring⟩

lemma part_mul {G : Type*} [Group G] {x y z : G} (hx : x = z ∨ x = 1)
    (hy : y = z ∨ y = 1) (hz : z*z = 1) :
    x*y = z ∨ x*y = 1 := by
  rcases hx with h|h <;> rcases hy with k|k <;> simp [h,k,hz]

lemma gpair_bilin (h : LocalHilbertNondeg) (g a b : GS K S) :
    gpair S g (a*b) = gpair S g a + gpair S g b := by
  obtain ⟨hf,hi⟩ := h K
  unfold gpair
  simp only [Prod.fst_mul, Prod.snd_mul, Pi.mul_apply]
  have e1 : ∀ v : S, hpair (g.1 v) (a.1 v * b.1 v) = hpair (g.1 v) (a.1 v) +
      hpair (g.1 v) (b.1 v) := fun v => hpair_mul (hf v.val) _ _ _
  have e2 : ∀ w : InfinitePlace K, hpair (g.2 w) (a.2 w * b.2 w) = hpair (g.2 w) (a.2 w) +
      hpair (g.2 w) (b.2 w) := fun w => hpair_mul (hi w) _ _ _
  simp only [e1,e2,Finset.sum_add_distrib]
  ring

lemma gpair_comm (g h : GS K S) : gpair S g h = gpair S h g := by
  unfold gpair
  rw [Finset.sum_congr rfl fun v _ => hpair_symm (g.1 v) (h.1 v),
    Finset.sum_congr rfl fun w _ => hpair_symm (g.2 w) (h.2 w)]

lemma hpair_norm_all [IsGalois K L] (A : QData d L) (hd : d ≠ 0) (m : GS K S)
    (hm : IsPart m (resG S (sqClass d))) (x : SqCl L) :
    gpair S m (resG S (normSq K L x)) = 0 := by
  obtain ⟨z,hz,rfl⟩ := sqClass_surjective x
  rw [normSq_sqClass K hz]
  have he : Algebra.norm K z ≠ 0 := mt Algebra.norm_eq_zero_iff.mp hz
  obtain ⟨u,v,rfl⟩ := A.gen z
  rw [A.norm_expr] at he ⊢
  unfold gpair
  refine add_eq_zero_iff_eq_neg.mpr ?_
  refine Eq.trans (Finset.sum_eq_zero ?_) ?_
  · intro q _
    exact hpair_part_zero (hm.1 q)
      (part_pair_norm (F := q.val.adicCompletion K) hd u v he)
  · symm
    apply neg_eq_zero.mpr
    apply Finset.sum_eq_zero
    intro w _
    exact hpair_part_zero (hm.2 w)
      (part_pair_norm (F := w.Completion) hd u v he)

lemma finite_ksel (S : Finset (Places K))
    [Subsingleton (ClassGroup ((S : Set (Places K)).integer K))] : Finite (KSel S) := by
  apply Nat.finite_of_card_ne_zero
  rw [KSel,card_selmerGroup_two _ (Finset.finite_toSet S)]
  positivity

set_option maxHeartbeats 2800000 in
theorem some_relation [IsGalois K L] (A : QData d L) (hd : d ≠ 0) (hns : ¬IsSquare d)
    [Subsingleton (ClassGroup ((S : Set (Places K)).integer K))]
    [Subsingleton (ClassGroup ((T : Set (Places L)).integer L))]
    (hT : ∀ w, w ∈ T ↔ w.under (𝓞 K) ∈ S)
    (hcard : T.card = ∑ v : S, Nat.card {w : Places L // w.under (𝓞 K) = v.val})
    (hodd : ∀ v ∉ S, (2 : 𝓞 K) ∉ v.asIdeal) (h2 : unitOff S 2) (hd' : unitOff S d)
    (hnd : LocalHilbertNondeg) : SomeRelation (sqClass d) S := by
  let U : Subgroup (SqCl K) := KSel S
  let V : Subgroup (SqCl L) := KSel T
  have : Finite U := finite_ksel S
  have : Finite V := finite_ksel T
  have : Finite (GS K S) := Nat.finite_of_card_ne_zero (by rw [card_GS S hodd]; positivity)
  let j : U →* V := ((resSq L).comp U.subtype).codRestrict V
    (fun x => res_mem_sel hT x.property)
  let N : V →* U := ((normSq K L).comp V.subtype).codRestrict U
    (fun x => norm_mem_sel A hT x.property)
  have hj : ∃ x : U, x ≠ 1 ∧ j x = 1 := by as_aux_lemma =>
    refine ⟨⟨sqClass d,sqClass_mem_selmer _ hd hd'⟩,?_,Subtype.ext ?_⟩
    · exact fun e => hns ((sqClass_eq_one_iff hd).mp (congrArg Subtype.val e))
    · change resSq L (sqClass d) = 1
      rw [resSq_sqClass,sqClass_eq_one_iff ((map_ne_zero _).2 hd)]
      exact ⟨A.r,A.sq.symm⟩
  have hn : N.ker ≤ j.range := by as_aux_lemma =>
    intro x hx
    have he : normSq K L x.val = 1 := congrArg Subtype.val (show N x = 1 from hx)
    obtain ⟨y,hy,e⟩ := norm_ker_sel A hT h2 hd hd' x.property he
    exact ⟨⟨y,hy⟩,Subtype.ext e⟩
  let D : Set (GS K S) := {m | IsPart m (resG S (sqClass d))}
  have hc : Nat.card U < Nat.card D * Nat.card N.range :=
    norm_card_lower D N j hj hn (part_count T A hd hcard)
  obtain ⟨m,hm,h1,he⟩ := exists_vanishing
    (fun (m : GS K S) (x : U) => gpair S m (resG S x.val))
    (fun x y t => by
      rw [gpair_comm (x*y),gpair_bilin hnd,gpair_comm x,gpair_comm y])
    (fun m x y => by rw [Subgroup.coe_mul,map_mul,gpair_bilin hnd]) D
    (fun x hx y hy => ⟨fun v => part_mul (hx.1 v) (hy.1 v) (sqClass_mul_self _),
      fun w => part_mul (hx.2 w) (hy.2 w) (sqClass_mul_self _)⟩)
    (fun x => Prod.ext (funext fun _ => sqClass_mul_self _) (funext fun _ => sqClass_mul_self _))
    N.range (fun m hm x hx => by
      obtain ⟨u,rfl⟩ := hx
      exact hpair_norm_all A hd m hm u.val) hc
  exact ⟨m,h1,hm,fun b hb => he ⟨b,hb⟩⟩

end ManinKP.DischargeCassels
end

-- QFinal



namespace ManinKP.DischargeCassels
open IsDedekindDomain NumberField ZywinaSelmer ZywinaPhiHat
theorem hilbertSolvable_iff_exists {F : Type*} [Field F] (h2 : (2 : F) ≠ 0) {a b : F}
    (ha : a ≠ 0) :
    ZywinaSelmer.HilbertSolvable F a b ↔ ∃ x y : F, b = x ^ 2 - a * y ^ 2 := by
  constructor
  · rintro ⟨X, Y, Z, hne, h⟩
    by_cases hY : Y = 0
    · subst hY
      have hX : X ≠ 0 := by
        rintro rfl
        have hZ : Z = 0 := by
          have : Z ^ 2 = 0 := by rw [← h]; ring
          exact pow_eq_zero_iff (two_ne_zero) |>.mp this
        rcases hne with h1 | h1 | h1
        · exact h1 rfl
        · exact h1 rfl
        · exact h1 hZ
      have has : a = (Z / X) ^ 2 := by
        field_simp
        linear_combination h
      set s := Z / X with hs
      have hs0 : s ≠ 0 := by
        rintro h0
        rw [h0] at has
        exact ha (by simpa using has)
      refine ⟨(b + 1) / 2, (b - 1) / (2 * s), ?_⟩
      rw [has]
      field_simp
      ring
    · refine ⟨Z / Y, X / Y, ?_⟩
      field_simp
      linear_combination h
  · rintro ⟨x, y, h⟩
    refine ⟨y, 1, x, Or.inr (Or.inl one_ne_zero), ?_⟩
    rw [h]; ring

theorem sqClass_units {F : Type*} [Field F] (b : Fˣ) :
    sqClass (b : F) = (QuotientGroup.mk b : SqCl F) := by
  unfold sqClass
  rw [dif_neg b.ne_zero, Units.mk0_val]

theorem dyadic_of_norm_subgroups (h : ∀ (K : Type) [Field K] [NumberField K] (p : HeightOneSpectrum (𝓞 K)), (2 : 𝓞 K) ∈ p.asIdeal →
  let F := p.adicCompletion K;
  ∀ a : F, a ≠ 0 → ¬IsSquare a → ∃ H : Subgroup Fˣ, H.index = 2 ∧
    ∀ b : Fˣ, b ∈ H ↔ ∃ x y : F, (b : F) = x^2-a*y^2) : DyadicQuadraticNormIndex := by
  intro K _ _ p hp
  let F := p.adicCompletion K
  have h2 : (2 : F) ≠ 0 := by
    have h0 : algebraMap K F (2 : K) ≠ 0 := (map_ne_zero _).2 (by norm_num)
    simpa only [map_ofNat] using h0
  refine ⟨h2, fun a ha hn => ?_⟩
  obtain ⟨H,hI,hH⟩ := h K p hp a ha hn
  have he : (normSub h2 a ha).comap (QuotientGroup.mk' _) = H := by
    ext b
    rw [Subgroup.mem_comap, QuotientGroup.mk'_apply, ← sqClass_units,
      mem_normSub h2 ha b.ne_zero, hH]
    exact hilbertSolvable_iff_exists h2 ha
  rw [← Subgroup.index_comap_of_surjective _ (QuotientGroup.mk'_surjective _), he, hI]
end ManinKP.DischargeCassels


section
namespace ManinKP.DischargeCassels
open IsDedekindDomain NumberField ZywinaPhiHat ZywinaRegions ZywinaCount
open ZywinaKill ZywinaSelmer DischargeWeakApprox
variable {K : Type} [Field K] [NumberField K]

set_option maxHeartbeats 1300000 in
lemma many_relations (hn : LocalHilbertNondeg) (a : SqCl K) (hne : a ≠ 1)
    (U : Finset (Places K)) : ∃ S, U ⊆ S ∧ SomeRelation a S := by
  classical
  let d := hrep a
  have hd : d ≠ 0 := hrep_ne a
  have he : sqClass d = a := sqClass_hrep a
  have hs : ¬ IsSquare d := fun e => hne (he.symm.trans ((sqClass_eq_one_iff hd).mpr e))
  obtain ⟨L,_,_,_,_,⟨A⟩⟩ := exists_qdata hs
  obtain ⟨C,hC⟩ := exists_classGroup_trivial (K := K)
  obtain ⟨D,hD⟩ := exists_classGroup_trivial (K := L)
  obtain ⟨F,hF⟩ := exists_valuation_eq_one_off d hd
  obtain ⟨B,hB⟩ := exists_valuation_eq_one_off (2:K) two_ne_zero
  let S := U ∪ C ∪ F ∪ B ∪ D.image (fun w => w.under (𝓞 K))
  have hU : U ⊆ S := by intro x hx; simp [S,hx]
  have hC' : C ⊆ S := by intro x hx; simp [S,hx]
  have hF' : F ⊆ S := by intro x hx; simp [S,hx]
  have hB' : B ⊆ S := by intro x hx; simp [S,hx]
  have h2 : unitOff S 2 := fun v hv => hB _ (fun e => hv (hB' e))
  have hodd : ∀ v ∉ S, (2 : 𝓞 K) ∉ v.asIdeal := by
    intro v hv h
    have h1 := (v.intValuation_lt_one_iff_mem (2 : 𝓞 K)).mpr h
    have hval : v.intValuation (2 : 𝓞 K) = 1 :=
      (v.valuation_of_algebraMap (K := K) (2 : 𝓞 K)).symm.trans
        ((congrArg (v.valuation K) (map_ofNat (algebraMap (𝓞 K) K) 2)).trans (h2 v hv))
    exact h1.ne hval
  obtain ⟨T,hT,ht⟩ := primes_over_set L S
  have hD' : D ⊆ T := fun w hw => (hT w).mpr
    (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hw))
  have := hC S hC'
  have := hD T hD'
  refine ⟨S,hU,?_⟩
  rw [← he]
  exact some_relation A hd hs hT ht hodd h2 (fun v hv => hF v fun e => hv (hF' e)) hn

set_option maxHeartbeats 1600000 in
theorem reciprocity_of_norms (hAP : PrimeAP3NumberField) (hDy : DyadicQuadraticNormIndex) :
    QuadraticReciprocityK := by
  classical
  intro K _ _ a b ha hb
  have hnd := localHilbertNondeg_of_dyadic hDy
  obtain ⟨C,hC⟩ := exists_classGroup_trivial (K := K)
  obtain ⟨A,hA⟩ := exists_valuation_eq_one_off a ha
  obtain ⟨B,hB⟩ := exists_valuation_eq_one_off b hb
  obtain ⟨D,hD⟩ := exists_valuation_eq_one_off (2:K) two_ne_zero
  let S := C ∪ A ∪ B ∪ D
  have hc : C ⊆ S := by intro x hx; simp [S,hx]
  have hA' : A ⊆ S := by intro x hx; simp [S,hx]
  have hB' : B ⊆ S := by intro x hx; simp [S,hx]
  have hD' : D ⊆ S := by intro x hx; simp [S,hx]
  have := hC S hc
  have hodd : ∀ v ∉ S, (2 : 𝓞 K) ∉ v.asIdeal := by
    intro v hv h
    have h1 := (v.intValuation_lt_one_iff_mem (2 : 𝓞 K)).mpr h
    have hval : v.intValuation (2 : 𝓞 K) = 1 :=
      (v.valuation_of_algebraMap (K := K) (2 : 𝓞 K)).symm.trans
        ((congrArg (v.valuation K) (map_ofNat (algebraMap (𝓞 K) K) 2)).trans (hD v (fun h => hv (hD' h))))
    exact h1.ne hval
  have hsa : sqClass a ∈ KSel S := sqClass_mem_selmer _ ha fun v hv =>
    hA _ fun h => hv (hA' h)
  have hsb : sqClass b ∈ KSel S := sqClass_mem_selmer _ hb fun v hv =>
    hB _ fun h => hv (hB' h)
  have hgood : ∀ v ∉ S, HilbertSolvable (v.adicCompletion K) (algebraMap K _ a) (algebraMap K _ b) :=
    fun v hv => hilbertSolvable_of_even (S := (S : Set _)) hodd hv ha hb
      (by rw [← resSq_sqClass]; exact resSq_mem_even_of_mem _ hsa hv) (by rw [← resSq_sqClass]; exact resSq_mem_even_of_mem _ hsb hv)
  have hout := reciprocity_on_selmer hAP hnd S hodd
    (fun x hx => character_of_relation hodd hx (many_relations hnd x)) _ _ hsa hsb
  let Sf := S.filter fun v => ¬ HilbertSolvable (v.adicCompletion K) (algebraMap K _ a) (algebraMap K _ b)
  let Si := Finset.univ.filter fun w : InfinitePlace K =>
    ¬ HilbertSolvable w.Completion (algebraMap K _ a) (algebraMap K _ b)
  have hSf : ∀ v, v ∈ Sf ↔ ¬ HilbertSolvable (v.adicCompletion K)
      (algebraMap K _ a) (algebraMap K _ b) := by
    intro v
    unfold Sf; rw [Finset.mem_filter]
    exact ⟨And.right, fun h => ⟨by by_contra hv; exact h (hgood v hv),h⟩⟩
  have hSi : ∀ w, w ∈ Si ↔ ¬ HilbertSolvable w.Completion
      (algebraMap K _ a) (algebraMap K _ b) := by
    intro w
    exact Finset.mem_filter.trans (and_iff_right (Finset.mem_univ w))
  refine ⟨Sf,Si,hSf,hSi,?_⟩
  have e1 : ∑ v : S, hpair ((resG S (sqClass a)).1 v) ((resG S (sqClass b)).1 v) =
      (Sf.card : ZMod 2) := by
    have : ∀ v : S, hpair ((resG S (sqClass a)).1 v) ((resG S (sqClass b)).1 v) =
        if HilbertSolvable ((v : HeightOneSpectrum (𝓞 K)).adicCompletion K)
          (algebraMap K _ a) (algebraMap K _ b) then 0 else 1 := fun v => by
      show hpair (resSq _ (sqClass a)) (resSq _ (sqClass b)) = _
      rw [resSq_sqClass, resSq_sqClass, hpair_sqClass ((map_ne_zero _).2 ha) ((map_ne_zero _).2 hb)]
    rw [Finset.sum_congr rfl fun v _ => this v,
      Finset.sum_coe_sort S (fun v => if HilbertSolvable (v.adicCompletion K)
        (algebraMap K _ a) (algebraMap K _ b) then (0 : ZMod 2) else 1), sum_ite_card]
  have e2 : ∑ w, hpair ((resG S (sqClass a)).2 w) ((resG S (sqClass b)).2 w) =
      (Si.card : ZMod 2) := by
    have : ∀ w, hpair ((resG S (sqClass a)).2 w) ((resG S (sqClass b)).2 w) =
        if HilbertSolvable w.Completion (algebraMap K _ a) (algebraMap K _ b) then 0 else 1 :=
      fun w => by
        show hpair (resSq _ (sqClass a)) (resSq _ (sqClass b)) = _
        rw [resSq_sqClass, resSq_sqClass,
          hpair_sqClass ((map_ne_zero _).2 ha) ((map_ne_zero _).2 hb)]
    rw [Finset.sum_congr rfl fun w _ => this w, sum_ite_card]
  unfold gpair at hout
  rwa [e1,e2,← Nat.cast_add,ZMod.natCast_eq_zero_iff_even] at hout

end ManinKP.DischargeCassels
end

open ManinKP.DischargeCassels in
theorem OMA.solution : OMA.R_wp_for_which_number_fields_does_hilbert_s_tenth_problem_hold_R2_H4_R1.H2 :=
  fun hap hdy => reciprocity_of_norms hap (dyadic_of_norm_subgroups hdy)
