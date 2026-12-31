import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H3_R4_H2_R1_H3_R1_H1_R1_H2_R1
import Mathlib.Algebra.Algebra.Rat
import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.AddSubMap
import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
import Mathlib.AlgebraicGeometry.EllipticCurve.NormalForms
import Mathlib.FieldTheory.Galois.Basic
import Mathlib.FieldTheory.Galois.Infinite
import Mathlib.FieldTheory.SplittingField.Construction
import Mathlib.NumberTheory.Height.EllipticCurve
import Mathlib.NumberTheory.Height.NumberField
import Mathlib.NumberTheory.NumberField.ClassNumber
import Mathlib.NumberTheory.NumberField.Units.DirichletTheorem
import Mathlib.RepresentationTheory.Homological.ContCohomology.LowDegree
import Mathlib.RingTheory.Noetherian.Basic

/-
Quadratic descent of finiteness of the Tate-Shafarevich group `Ш(E/ℚ)` for elliptic
curves over `ℚ`: E.Δ ≤ 0 (WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R1.H3.R4.H2.R1.H3.R1.H1.R1.H2.R1.H2).

Combines:
1. The Mordell-Weil theorem `Module.Finite ℤ (E.baseChange K).toAffine.Point` over any
   number field `K` (`MordellWeilSub2.mordell_weil_numberField`).
2. Continuous Galois cohomology `H¹` cocycle/coboundary calculus, inner conjugation
   invariance, local-to-global place completion maps, and the quadratic
   inflation-restriction descent (`ShaQuadraticDescentSub2`).

Author: Xavier Butler (with AI research assistance).
-/

namespace MordellWeilSub2

open WeierstrassCurve NumberField Height
open scoped Classical Polynomial nonZeroDivisors

section HeightDescent

variable {K : Type*} [Field K] [NumberField K]

/-- Naive logarithmic height of a point on an affine Weierstrass curve over a number field. -/
private noncomputable def naiveHeight {E : WeierstrassCurve.Affine K} (P : E.Point) : ℝ :=
  Height.logHeight P.xRep

private lemma naiveHeight_zero (E : WeierstrassCurve.Affine K) :
    naiveHeight (0 : E.Point) = 0 := by
  simp [naiveHeight]

private lemma naiveHeight_some {E : WeierstrassCurve.Affine K} {x y : K}
    (h : E.Nonsingular x y) :
    naiveHeight (WeierstrassCurve.Affine.Point.some x y h) = Height.logHeight₁ x := by
  simp [naiveHeight, Height.logHeight₁_eq_logHeight]

private lemma naiveHeight_nonneg {E : WeierstrassCurve.Affine K} (P : E.Point) :
    0 ≤ naiveHeight P :=
  Height.logHeight_nonneg P.xRep

private lemma naiveHeight_neg {E : WeierstrassCurve.Affine K} (P : E.Point) :
    naiveHeight (-P) = naiveHeight P := by
  simp [naiveHeight]

/-- Algebraic identity for `addSubMap` when `x₁ ≠ x₂`. -/
private lemma addSubMap_eval_ne {F : Type*} [Field F] [CharZero F] (E : WeierstrassCurve.Affine F)
    {x₁ y₁ x₂ y₂ : F} (h₁ : E.Equation x₁ y₁) (h₂ : E.Equation x₂ y₂) (hx : x₁ ≠ x₂) :
    let ℓ₁ := E.slope x₁ x₂ y₁ y₂
    let ℓ₂ := E.slope x₁ x₂ y₁ (E.negY x₂ y₂)
    let x₃ := E.addX x₁ x₂ ℓ₁
    let x₄ := E.addX x₁ x₂ ℓ₂
    (fun i : Fin 3 => (E.addSubMap i).eval ![x₁ * x₂, x₁ + x₂, 1]) =
      ((x₁ - x₂) ^ 2) • ![x₃ * x₄, x₃ + x₄, 1] := by
  intro ℓ₁ ℓ₂ x₃ x₄
  have hdx : x₁ - x₂ ≠ 0 := sub_ne_zero.mpr hx
  have h1 : y₁ ^ 2 + E.a₁ * x₁ * y₁ + E.a₃ * y₁ =
      x₁ ^ 3 + E.a₂ * x₁ ^ 2 + E.a₄ * x₁ + E.a₆ := (E.equation_iff x₁ y₁).mp h₁
  have h2 : y₂ ^ 2 + E.a₁ * x₂ * y₂ + E.a₃ * y₂ =
      x₂ ^ 3 + E.a₂ * x₂ ^ 2 + E.a₄ * x₂ + E.a₆ := (E.equation_iff x₂ y₂).mp h₂
  have hℓ₁ : ℓ₁ = (y₁ - y₂) / (x₁ - x₂) := E.slope_of_X_ne hx
  have hℓ₂ : ℓ₂ = (y₁ - E.negY x₂ y₂) / (x₁ - x₂) := E.slope_of_X_ne hx
  ext i
  fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue, WeierstrassCurve.addSubMap, Pi.smul_apply, smul_eq_mul,
      Matrix.cons_val_zero, MvPolynomial.eval_sub, MvPolynomial.eval_pow, MvPolynomial.eval_mul,
      MvPolynomial.eval_C, MvPolynomial.eval_X, Matrix.cons_val_one, Matrix.cons_val]
    set N₁ := (x₁ - x₂) ^ 2 * x₃
    set N₂ := (x₁ - x₂) ^ 2 * x₄
    have hN₁ : N₁ = (y₁ - y₂) ^ 2 + E.a₁ * (y₁ - y₂) * (x₁ - x₂) -
        (E.a₂ + x₁ + x₂) * (x₁ - x₂) ^ 2 := by
      simp only [N₁, show x₃ = ℓ₁ ^ 2 + E.a₁ * ℓ₁ - E.a₂ - x₁ - x₂ from rfl, hℓ₁]
      field_simp [hdx]; ring
    have hN₂ : N₂ = (y₁ - E.negY x₂ y₂) ^ 2 + E.a₁ * (y₁ - E.negY x₂ y₂) * (x₁ - x₂) -
        (E.a₂ + x₁ + x₂) * (x₁ - x₂) ^ 2 := by
      simp only [N₂, show x₄ = ℓ₂ ^ 2 + E.a₁ * ℓ₂ - E.a₂ - x₁ - x₂ from rfl, hℓ₂]
      field_simp [hdx]; ring
    have hsum : N₁ + N₂ =
        2 * (x₁ ^ 3 + E.a₂ * x₁ ^ 2 + E.a₄ * x₁ + E.a₆) +
        2 * (x₂ ^ 3 + E.a₂ * x₂ ^ 2 + E.a₄ * x₂ + E.a₆) +
        (E.a₁ * x₁ + E.a₃) * (E.a₁ * x₂ + E.a₃) -
        2 * (E.a₂ + x₁ + x₂) * (x₁ - x₂) ^ 2 := by
      rw [hN₁, hN₂, WeierstrassCurve.Affine.negY]
      linear_combination 2 * h1 + 2 * h2
    have hdiff : N₁ - N₂ = -(2 * y₁ + E.a₁ * x₁ + E.a₃) * (2 * y₂ + E.a₁ * x₂ + E.a₃) := by
      rw [hN₁, hN₂, WeierstrassCurve.Affine.negY]; ring
    have hsq1 : (2 * y₁ + E.a₁ * x₁ + E.a₃) ^ 2 =
        4 * (x₁ ^ 3 + E.a₂ * x₁ ^ 2 + E.a₄ * x₁ + E.a₆) + (E.a₁ * x₁ + E.a₃) ^ 2 := by
      linear_combination 4 * h1
    have hsq2 : (2 * y₂ + E.a₁ * x₂ + E.a₃) ^ 2 =
        4 * (x₂ ^ 3 + E.a₂ * x₂ ^ 2 + E.a₄ * x₂ + E.a₆) + (E.a₁ * x₂ + E.a₃) ^ 2 := by
      linear_combination 4 * h2
    have h4prod : 4 * (N₁ * N₂) = (N₁ + N₂) ^ 2 - (N₁ - N₂) ^ 2 := by ring
    have hdiff_sq : (N₁ - N₂) ^ 2 =
        (4 * (x₁ ^ 3 + E.a₂ * x₁ ^ 2 + E.a₄ * x₁ + E.a₆) + (E.a₁ * x₁ + E.a₃) ^ 2) *
        (4 * (x₂ ^ 3 + E.a₂ * x₂ ^ 2 + E.a₄ * x₂ + E.a₆) + (E.a₁ * x₂ + E.a₃) ^ 2) := by
      rw [hdiff, show (-(2 * y₁ + E.a₁ * x₁ + E.a₃) * (2 * y₂ + E.a₁ * x₂ + E.a₃)) ^ 2 =
        (2 * y₁ + E.a₁ * x₁ + E.a₃) ^ 2 * (2 * y₂ + E.a₁ * x₂ + E.a₃) ^ 2 by ring, hsq1, hsq2]
    apply mul_left_cancel₀ (pow_ne_zero 2 hdx)
    apply mul_left_cancel₀ (by norm_num : (4 : F) ≠ 0)
    have hmul : 4 * ((x₁ - x₂) ^ 2 * ((x₁ - x₂) ^ 2 * (x₃ * x₄))) = 4 * (N₁ * N₂) := by
      simp only [N₁, N₂]; ring
    rw [hmul, h4prod, hsum, hdiff_sq, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
      WeierstrassCurve.b₈]
    ring
  · simp only [Fin.mk_one, Fin.isValue, WeierstrassCurve.addSubMap, Pi.smul_apply, smul_eq_mul,
      Matrix.cons_val_one, Matrix.cons_val_zero, MvPolynomial.eval_add, MvPolynomial.eval_mul,
      MvPolynomial.eval_C, MvPolynomial.eval_X, MvPolynomial.eval_pow, Matrix.cons_val]
    rw [show x₃ = ℓ₁ ^ 2 + E.a₁ * ℓ₁ - E.a₂ - x₁ - x₂ from rfl,
        show x₄ = ℓ₂ ^ 2 + E.a₁ * ℓ₂ - E.a₂ - x₁ - x₂ from rfl,
        hℓ₁, hℓ₂, WeierstrassCurve.Affine.negY, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
        WeierstrassCurve.b₆]
    field_simp [hdx]
    linear_combination -2 * h1 - 2 * h2
  · simp only [Fin.reduceFinMk, Fin.isValue, WeierstrassCurve.addSubMap, Pi.smul_apply,
      smul_eq_mul, Matrix.cons_val, MvPolynomial.eval_sub, MvPolynomial.eval_pow,
      MvPolynomial.eval_mul, MvPolynomial.eval_C, MvPolynomial.eval_X, Matrix.cons_val_one,
      Matrix.cons_val_zero]
    ring

/-- Algebraic identity for `addSubMap` on the doubling triple `![x^2, 2*x, 1]`. -/
private lemma addSubMap_eval_double {F : Type*} [Field F] (E : WeierstrassCurve.Affine F)
    {x y : F} (h : E.Equation x y) (hy : y ≠ E.negY x y) :
    let ℓ := E.slope x x y y
    let x₂ := E.addX x x ℓ
    (fun i : Fin 3 => (E.addSubMap i).eval ![x * x, x + x, 1]) =
      ((2 * y + E.a₁ * x + E.a₃) ^ 2) • ![x₂, 1, 0] := by
  intro ℓ x₂
  have hd : 2 * y + E.a₁ * x + E.a₃ ≠ 0 := by
    intro h0
    apply hy
    rw [WeierstrassCurve.Affine.negY]
    linear_combination h0
  have h1 : y ^ 2 + E.a₁ * x * y + E.a₃ * y =
      x ^ 3 + E.a₂ * x ^ 2 + E.a₄ * x + E.a₆ := (E.equation_iff x y).mp h
  have hℓ : ℓ = (3 * x ^ 2 + 2 * E.a₂ * x + E.a₄ - E.a₁ * y) / (2 * y + E.a₁ * x + E.a₃) := by
    rw [show ℓ = E.slope x x y y from rfl, E.slope_of_Y_ne rfl hy, WeierstrassCurve.Affine.negY]
    congr 1
    ring
  ext i
  fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue, WeierstrassCurve.addSubMap, Pi.smul_apply, smul_eq_mul,
      Matrix.cons_val_zero, MvPolynomial.eval_sub, MvPolynomial.eval_pow, MvPolynomial.eval_mul,
      MvPolynomial.eval_C, MvPolynomial.eval_X, Matrix.cons_val_one, Matrix.cons_val]
    rw [show x₂ = ℓ ^ 2 + E.a₁ * ℓ - E.a₂ - x - x from rfl, hℓ,
        WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈]
    have hmul : (2 * y + E.a₁ * x + E.a₃) ^ 2 *
        (((3 * x ^ 2 + 2 * E.a₂ * x + E.a₄ - E.a₁ * y) / (2 * y + E.a₁ * x + E.a₃)) ^ 2 +
          E.a₁ * ((3 * x ^ 2 + 2 * E.a₂ * x + E.a₄ - E.a₁ * y) / (2 * y + E.a₁ * x + E.a₃)) -
          E.a₂ - x - x) =
        (3 * x ^ 2 + 2 * E.a₂ * x + E.a₄ - E.a₁ * y) ^ 2 +
          E.a₁ * (3 * x ^ 2 + 2 * E.a₂ * x + E.a₄ - E.a₁ * y) * (2 * y + E.a₁ * x + E.a₃) -
          (E.a₂ + 2 * x) * (2 * y + E.a₁ * x + E.a₃) ^ 2 := by
      field_simp [hd]
      ring
    rw [hmul]
    linear_combination (8 * x + 4 * E.a₂ + E.a₁ ^ 2) * h1
  · simp only [Fin.mk_one, Fin.isValue, WeierstrassCurve.addSubMap, Pi.smul_apply, smul_eq_mul,
      Matrix.cons_val_one, Matrix.cons_val_zero, MvPolynomial.eval_add, MvPolynomial.eval_mul,
      MvPolynomial.eval_C, MvPolynomial.eval_X, MvPolynomial.eval_pow, Matrix.cons_val]
    rw [WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆]
    linear_combination -4 * h1
  · simp only [Fin.reduceFinMk, Fin.isValue, WeierstrassCurve.addSubMap, Pi.smul_apply,
      smul_eq_mul, Matrix.cons_val, MvPolynomial.eval_sub, MvPolynomial.eval_pow,
      MvPolynomial.eval_mul, MvPolynomial.eval_C, MvPolynomial.eval_X, Matrix.cons_val_one,
      Matrix.cons_val_zero]
    ring

/-- The map `addSubMap` sends `P.sym2x Q` to a nonzero scalar multiple of
`(P + Q).sym2x (P - Q)`. -/
private lemma addSubMap_sym2x_smul {F : Type*} [Field F] [CharZero F]
    (E : WeierstrassCurve.Affine F) [E.IsElliptic] (P Q : E.Point) :
    ∃ c : F, c ≠ 0 ∧
      (fun i : Fin 3 => (E.addSubMap i).eval (P.sym2x Q)) =
        c • ((P + Q).sym2x (P - Q)) := by
  cases P with
  | zero =>
    cases Q with
    | zero =>
      refine ⟨1, one_ne_zero, ?_⟩
      rw [← WeierstrassCurve.Affine.Point.zero_def, zero_add, sub_zero,
        WeierstrassCurve.Affine.Point.sym2x_zero_zero]
      ext i; fin_cases i <;> simp [WeierstrassCurve.addSubMap]
    | some x y h =>
      refine ⟨1, one_ne_zero, ?_⟩
      rw [← WeierstrassCurve.Affine.Point.zero_def, zero_add, zero_sub,
        WeierstrassCurve.Affine.Point.sym2x_neg_right,
        WeierstrassCurve.Affine.Point.sym2x_zero_some,
        WeierstrassCurve.Affine.Point.sym2x_some_some]
      ext i; fin_cases i <;>
        simp [WeierstrassCurve.addSubMap] <;> ring
  | some x₁ y₁ h₁ =>
    cases Q with
    | zero =>
      refine ⟨1, one_ne_zero, ?_⟩
      rw [← WeierstrassCurve.Affine.Point.zero_def, add_zero, sub_zero,
        WeierstrassCurve.Affine.Point.sym2x_some_zero,
        WeierstrassCurve.Affine.Point.sym2x_some_some]
      ext i; fin_cases i <;>
        simp [WeierstrassCurve.addSubMap] <;> ring
    | some x₂ y₂ h₂ =>
      by_cases hx : x₁ = x₂
      · subst hx
        have hP2 : ∀ (y : F) (hy : E.Nonsingular x₁ y),
            ∃ c : F, c ≠ 0 ∧
              (fun i : Fin 3 => (E.addSubMap i).eval ![x₁ * x₁, x₁ + x₁, 1]) =
                c • ((WeierstrassCurve.Affine.Point.some x₁ y hy +
                  WeierstrassCurve.Affine.Point.some x₁ y hy).sym2x 0) := by
          intro y hy
          by_cases h2y : y = E.negY x₁ y
          · rw [WeierstrassCurve.Affine.Point.add_self_of_Y_eq h2y,
              WeierstrassCurve.Affine.Point.sym2x_zero_zero]
            have hval0 : (E.addSubMap 1).eval ![x₁ * x₁, x₁ + x₁, 1] = 0 := by
              have h1 := (E.equation_iff x₁ y).mp hy.1
              have h0 : 2 * y + E.a₁ * x₁ + E.a₃ = 0 := by
                rw [WeierstrassCurve.Affine.negY] at h2y; linear_combination h2y
              simp only [Fin.isValue, WeierstrassCurve.addSubMap, Matrix.cons_val_one,
                Matrix.cons_val_zero, MvPolynomial.eval_add, MvPolynomial.eval_mul,
                MvPolynomial.eval_C, MvPolynomial.eval_X, MvPolynomial.eval_pow, Matrix.cons_val,
                WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆]
              linear_combination (2 * y + E.a₁ * x₁ + E.a₃) * h0 - 4 * h1
            have hval2 : (E.addSubMap 2).eval ![x₁ * x₁, x₁ + x₁, 1] = 0 := by
              simp [WeierstrassCurve.addSubMap]; ring
            have hne : (fun i : Fin 3 => (E.addSubMap i).eval ![x₁ * x₁, x₁ + x₁, 1]) ≠ 0 :=
              E.addSubMap_ne_zero (by simp)
            have hval_ne : (E.addSubMap 0).eval ![x₁ * x₁, x₁ + x₁, 1] ≠ 0 := by
              intro h0
              apply hne
              ext i; fin_cases i
              · exact h0
              · exact hval0
              · exact hval2
            refine ⟨(E.addSubMap 0).eval ![x₁ * x₁, x₁ + x₁, 1], hval_ne, ?_⟩
            ext i; fin_cases i
            · simp
            · simp [hval0]
            · simp [hval2]
          · rw [WeierstrassCurve.Affine.Point.add_self_of_Y_ne h2y,
              WeierstrassCurve.Affine.Point.sym2x_some_zero]
            have hd : 2 * y + E.a₁ * x₁ + E.a₃ ≠ 0 := by
              intro h0; apply h2y; rw [WeierstrassCurve.Affine.negY]; linear_combination h0
            exact ⟨(2 * y + E.a₁ * x₁ + E.a₃) ^ 2, pow_ne_zero 2 hd,
              addSubMap_eval_double E hy.1 h2y⟩
        rcases WeierstrassCurve.Affine.Y_eq_of_X_eq h₁.1 h₂.1 rfl with rfl | hy
        · rw [sub_self, WeierstrassCurve.Affine.Point.sym2x_some_some]
          exact hP2 y₁ h₁
        · have hQ : WeierstrassCurve.Affine.Point.some x₁ y₂ h₂ =
              -WeierstrassCurve.Affine.Point.some x₁ y₁ h₁ := by
            rw [WeierstrassCurve.Affine.Point.neg_some]
            congr 1
            rw [hy, WeierstrassCurve.Affine.negY_negY]
          rw [hQ, add_neg_cancel, sub_neg_eq_add, WeierstrassCurve.Affine.Point.sym2x_comm 0,
            WeierstrassCurve.Affine.Point.sym2x_neg_right,
            WeierstrassCurve.Affine.Point.sym2x_some_some]
          exact hP2 y₁ h₁
      · rw [WeierstrassCurve.Affine.Point.sym2x_some_some,
          sub_eq_add_neg, WeierstrassCurve.Affine.Point.neg_some,
          WeierstrassCurve.Affine.Point.add_of_X_ne hx,
          WeierstrassCurve.Affine.Point.add_of_X_ne hx,
          WeierstrassCurve.Affine.Point.sym2x_some_some]
        exact ⟨(x₁ - x₂) ^ 2, pow_ne_zero 2 (sub_ne_zero.mpr hx),
          addSubMap_eval_ne E h₁.1 h₂.1 hx⟩

/-- Local nonarchimedean Gauss lemma for products of linear forms. -/
private lemma iSup_sym2_nonarch {F : Type*} [Field F] {v : AbsoluteValue F ℝ}
    (hv : IsNonarchimedean v) (a b : Fin 2 → F) :
    (⨆ i : Fin 3, v (![a 0 * b 0, a 0 * b 1 + a 1 * b 0, a 1 * b 1] i)) =
      (⨆ i : Fin 2, v (a i)) * (⨆ i : Fin 2, v (b i)) := by
  have hsup2 : ∀ u : Fin 2 → F, (⨆ i : Fin 2, v (u i)) = max (v (u 0)) (v (u 1)) := by
    intro u
    refine le_antisymm (ciSup_le fun i => by fin_cases i <;> simp) ?_
    exact max_le (Finite.le_ciSup_of_le 0 le_rfl) (Finite.le_ciSup_of_le 1 le_rfl)
  have hsup3 : ∀ w : Fin 3 → F,
      (⨆ i : Fin 3, v (w i)) = max (v (w 0)) (max (v (w 1)) (v (w 2))) := by
    intro w
    refine le_antisymm (ciSup_le fun i => by
      fin_cases i
      · exact le_max_left _ _
      · exact le_trans (le_max_left _ _) (le_max_right _ _)
      · exact le_trans (le_max_right _ _) (le_max_right _ _)) ?_
    exact max_le (Finite.le_ciSup_of_le 0 le_rfl)
      (max_le (Finite.le_ciSup_of_le 1 le_rfl) (Finite.le_ciSup_of_le 2 le_rfl))
  rw [hsup3, hsup2, hsup2]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  have hle : max (v (a 0 * b 0)) (max (v (a 0 * b 1 + a 1 * b 0)) (v (a 1 * b 1))) ≤
      max (v (a 0)) (v (a 1)) * max (v (b 0)) (v (b 1)) := by
    refine max_le ?_ (max_le ?_ ?_)
    · rw [map_mul]; exact mul_le_mul (le_max_left _ _) (le_max_left _ _) (v.nonneg _) (le_trans (v.nonneg _) (le_max_left _ _))
    · refine le_trans (hv _ _) (max_le ?_ ?_)
      · rw [map_mul]; exact mul_le_mul (le_max_left _ _) (le_max_right _ _) (v.nonneg _) (le_trans (v.nonneg _) (le_max_left _ _))
      · rw [map_mul]; exact mul_le_mul (le_max_right _ _) (le_max_left _ _) (v.nonneg _) (le_trans (v.nonneg _) (le_max_left _ _))
    · rw [map_mul]; exact mul_le_mul (le_max_right _ _) (le_max_right _ _) (v.nonneg _) (le_trans (v.nonneg _) (le_max_left _ _))
  refine le_antisymm hle ?_
  rcases le_total (v (a 0)) (v (a 1)) with ha | ha <;>
    rcases le_total (v (b 0)) (v (b 1)) with hb | hb
  · rw [max_eq_right ha, max_eq_right hb, ← map_mul]
    exact le_trans (le_max_right _ _) (le_max_right _ _)
  · rw [max_eq_right ha, max_eq_left hb]
    by_cases hlt : v (a 0 * b 1) < v (a 1 * b 0)
    · have heq := hv.add_eq_right_of_lt hlt
      rw [← map_mul, ← heq]
      exact le_trans (le_max_left _ _) (le_max_right _ _)
    · push Not at hlt
      have hprod : v (a 1) * v (b 0) ≤ v (a 0) * v (b 1) := by simpa [map_mul] using hlt
      have h1 : v (a 1) * v (b 0) ≤ v (a 0 * b 0) := by
        rw [map_mul]
        exact hprod.trans (mul_le_mul_of_nonneg_left hb (v.nonneg _))
      exact h1.trans (le_max_left _ _)
  · rw [max_eq_left ha, max_eq_right hb]
    by_cases hlt : v (a 1 * b 0) < v (a 0 * b 1)
    · have heq := hv.add_eq_left_of_lt hlt
      rw [← map_mul, ← heq]
      exact le_trans (le_max_left _ _) (le_max_right _ _)
    · push Not at hlt
      have hprod : v (a 0) * v (b 1) ≤ v (a 1) * v (b 0) := by simpa [map_mul] using hlt
      have h1 : v (a 0) * v (b 1) ≤ v (a 1 * b 1) := by
        rw [map_mul]
        exact hprod.trans (mul_le_mul_of_nonneg_left hb (v.nonneg _))
      exact h1.trans (le_trans (le_max_right _ _) (le_max_right _ _))
  · rw [max_eq_left ha, max_eq_left hb, ← map_mul]
    exact le_max_left _ _

/-- Local archimedean bounds for products of linear forms. -/
private lemma iSup_sym2_arch {F : Type*} [Field F] (v : AbsoluteValue F ℝ) (a b : Fin 2 → F) :
    (1 / 2 : ℝ) * ((⨆ i : Fin 2, v (a i)) * (⨆ i : Fin 2, v (b i))) ≤
      (⨆ i : Fin 3, v (![a 0 * b 0, a 0 * b 1 + a 1 * b 0, a 1 * b 1] i)) ∧
    (⨆ i : Fin 3, v (![a 0 * b 0, a 0 * b 1 + a 1 * b 0, a 1 * b 1] i)) ≤
      2 * ((⨆ i : Fin 2, v (a i)) * (⨆ i : Fin 2, v (b i))) := by
  have hsup2 : ∀ u : Fin 2 → F, (⨆ i : Fin 2, v (u i)) = max (v (u 0)) (v (u 1)) := by
    intro u
    refine le_antisymm (ciSup_le fun i => by fin_cases i <;> simp) ?_
    exact max_le (Finite.le_ciSup_of_le 0 le_rfl) (Finite.le_ciSup_of_le 1 le_rfl)
  have hsup3 : ∀ w : Fin 3 → F,
      (⨆ i : Fin 3, v (w i)) = max (v (w 0)) (max (v (w 1)) (v (w 2))) := by
    intro w
    refine le_antisymm (ciSup_le fun i => by
      fin_cases i
      · exact le_max_left _ _
      · exact le_trans (le_max_left _ _) (le_max_right _ _)
      · exact le_trans (le_max_right _ _) (le_max_right _ _)) ?_
    exact max_le (Finite.le_ciSup_of_le 0 le_rfl)
      (max_le (Finite.le_ciSup_of_le 1 le_rfl) (Finite.le_ciSup_of_le 2 le_rfl))
  rw [hsup3, hsup2, hsup2]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  set M := max (v (a 0)) (v (a 1)) * max (v (b 0)) (v (b 1))
  have hM : 0 ≤ M := mul_nonneg (le_trans (v.nonneg _) (le_max_left _ _))
    (le_trans (v.nonneg _) (le_max_left _ _))
  constructor
  · rcases le_total (v (a 0)) (v (a 1)) with ha | ha <;>
      rcases le_total (v (b 0)) (v (b 1)) with hb | hb
    · have hEq : M = v (a 1 * b 1) := by simp [M, max_eq_right ha, max_eq_right hb, map_mul]
      have hle : v (a 1 * b 1) ≤ max (v (a 0 * b 0)) (max (v (a 0 * b 1 + a 1 * b 0)) (v (a 1 * b 1))) :=
        le_trans (le_max_right _ _) (le_max_right _ _)
      linarith
    · have hEq : M = v (a 1) * v (b 0) := by simp [M, max_eq_right ha, max_eq_left hb]
      by_cases hc : v (a 0) * v (b 1) ≤ (1 / 2 : ℝ) * (v (a 1) * v (b 0))
      · have htri : v (a 1 * b 0) - v (a 0 * b 1) ≤ v (a 0 * b 1 + a 1 * b 0) := by
          have h := v.add_le (a 0 * b 1 + a 1 * b 0) (-(a 0 * b 1))
          rw [add_neg_cancel_comm, AbsoluteValue.map_neg] at h
          linarith
        rw [map_mul, map_mul] at htri
        have hle : v (a 0 * b 1 + a 1 * b 0) ≤
            max (v (a 0 * b 0)) (max (v (a 0 * b 1 + a 1 * b 0)) (v (a 1 * b 1))) :=
          le_trans (le_max_left _ _) (le_max_right _ _)
        linarith
      · push Not at hc
        have h1 : (1 / 2 : ℝ) * M ≤ v (a 0 * b 0) := by
          rw [map_mul, hEq]
          exact hc.le.trans (mul_le_mul_of_nonneg_left hb (v.nonneg _))
        exact h1.trans (le_max_left _ _)
    · have hEq : M = v (a 0) * v (b 1) := by simp [M, max_eq_left ha, max_eq_right hb]
      by_cases hc : v (a 1) * v (b 0) ≤ (1 / 2 : ℝ) * (v (a 0) * v (b 1))
      · have htri : v (a 0 * b 1) - v (a 1 * b 0) ≤ v (a 0 * b 1 + a 1 * b 0) := by
          have h := v.add_le (a 0 * b 1 + a 1 * b 0) (-(a 1 * b 0))
          rw [add_neg_cancel_right, AbsoluteValue.map_neg] at h
          linarith
        rw [map_mul, map_mul] at htri
        have hle : v (a 0 * b 1 + a 1 * b 0) ≤
            max (v (a 0 * b 0)) (max (v (a 0 * b 1 + a 1 * b 0)) (v (a 1 * b 1))) :=
          le_trans (le_max_left _ _) (le_max_right _ _)
        linarith
      · push Not at hc
        have h1 : (1 / 2 : ℝ) * M ≤ v (a 1 * b 1) := by
          rw [map_mul, hEq]
          exact hc.le.trans (mul_le_mul_of_nonneg_left hb (v.nonneg _))
        exact h1.trans (le_trans (le_max_right _ _) (le_max_right _ _))
    · have hEq : M = v (a 0 * b 0) := by simp [M, max_eq_left ha, max_eq_left hb, map_mul]
      have hle : v (a 0 * b 0) ≤ max (v (a 0 * b 0)) (max (v (a 0 * b 1 + a 1 * b 0)) (v (a 1 * b 1))) :=
        le_max_left _ _
      linarith
  · refine max_le ?_ (max_le ?_ ?_)
    · have h1 : v (a 0 * b 0) ≤ M := by
        rw [map_mul]; exact mul_le_mul (le_max_left _ _) (le_max_left _ _) (v.nonneg _) (le_trans (v.nonneg _) (le_max_left _ _))
      linarith
    · have h1 : v (a 0 * b 1) ≤ M := by
        rw [map_mul]; exact mul_le_mul (le_max_left _ _) (le_max_right _ _) (v.nonneg _) (le_trans (v.nonneg _) (le_max_left _ _))
      have h2 : v (a 1 * b 0) ≤ M := by
        rw [map_mul]; exact mul_le_mul (le_max_right _ _) (le_max_left _ _) (v.nonneg _) (le_trans (v.nonneg _) (le_max_left _ _))
      linarith [v.add_le (a 0 * b 1) (a 1 * b 0)]
    · have h1 : v (a 1 * b 1) ≤ M := by
        rw [map_mul]; exact mul_le_mul (le_max_right _ _) (le_max_right _ _) (v.nonneg _) (le_trans (v.nonneg _) (le_max_left _ _))
      linarith

/-- Comparison between `logHeight (P.sym2x Q)` and `naiveHeight P + naiveHeight Q`. -/
private lemma abs_logHeight_sym2x_sub_le {E : WeierstrassCurve.Affine K} (P Q : E.Point) :
    |Height.logHeight (P.sym2x Q) - (naiveHeight P + naiveHeight Q)| ≤
      (Height.totalWeight K : ℝ) * Real.log 2 := by
  set a := P.xRep
  set b := Q.xRep
  have ha : a ≠ 0 := P.xRep_ne_zero
  have hb : b ≠ 0 := Q.xRep_ne_zero
  have hs : P.sym2x Q ≠ 0 := P.sym2x_ne_zero Q
  have hmul_a := Height.mulHeight_eq ha
  have hmul_b := Height.mulHeight_eq hb
  have hmul_s := Height.mulHeight_eq hs
  have hnonarch :
      (∏ᶠ v : Height.AdmissibleAbsValues.nonarchAbsVal (K := K), ⨆ i, v.val (P.sym2x Q i)) =
      (∏ᶠ v : Height.AdmissibleAbsValues.nonarchAbsVal (K := K), ⨆ i, v.val (a i)) *
      (∏ᶠ v : Height.AdmissibleAbsValues.nonarchAbsVal (K := K), ⨆ i, v.val (b i)) := by
    rw [← finprod_mul_distrib (by fun_prop) (by fun_prop)]
    refine finprod_congr fun v => ?_
    exact iSup_sym2_nonarch (Height.AdmissibleAbsValues.isNonarchimedean v.val v.prop) a b
  have harch_nonneg : ∀ (u : Fin 2 → K) (v : AbsoluteValue K ℝ), 0 ≤ ⨆ i, v (u i) :=
    fun u v => Real.iSup_nonneg_of_nonnegHomClass v u
  have harch_lo :
      (1 / 2 : ℝ) ^ Height.totalWeight K *
        ((Height.AdmissibleAbsValues.archAbsVal (K := K)).map (fun v => ⨆ i, v (a i))).prod *
        ((Height.AdmissibleAbsValues.archAbsVal (K := K)).map (fun v => ⨆ i, v (b i))).prod ≤
      ((Height.AdmissibleAbsValues.archAbsVal (K := K)).map (fun v => ⨆ i, v (P.sym2x Q i))).prod := by
    rw [mul_assoc, ← Multiset.prod_map_mul, Height.totalWeight, ← Multiset.prod_replicate,
      ← Multiset.map_const, ← Multiset.prod_map_mul]
    refine Multiset.prod_map_le_prod_map₀ _ _
      (fun v _ => mul_nonneg (by norm_num) (mul_nonneg (harch_nonneg a v) (harch_nonneg b v)))
      (fun v _ => (iSup_sym2_arch v a b).1)
  have harch_hi :
      ((Height.AdmissibleAbsValues.archAbsVal (K := K)).map (fun v => ⨆ i, v (P.sym2x Q i))).prod ≤
      (2 : ℝ) ^ Height.totalWeight K *
        (((Height.AdmissibleAbsValues.archAbsVal (K := K)).map (fun v => ⨆ i, v (a i))).prod *
        ((Height.AdmissibleAbsValues.archAbsVal (K := K)).map (fun v => ⨆ i, v (b i))).prod) := by
    rw [← Multiset.prod_map_mul, Height.totalWeight, ← Multiset.prod_replicate,
      ← Multiset.map_const, ← Multiset.prod_map_mul]
    refine Multiset.prod_map_le_prod_map₀ _ _
      (fun v _ => Real.iSup_nonneg_of_nonnegHomClass v (P.sym2x Q))
      (fun v _ => (iSup_sym2_arch v a b).2)
  have hfn_nonneg : 0 ≤ (∏ᶠ v : Height.AdmissibleAbsValues.nonarchAbsVal (K := K), ⨆ i, v.val (a i)) *
      (∏ᶠ v : Height.AdmissibleAbsValues.nonarchAbsVal (K := K), ⨆ i, v.val (b i)) :=
    mul_nonneg (finprod_nonneg fun v => harch_nonneg a v.val)
      (finprod_nonneg fun v => harch_nonneg b v.val)
  have hprod_lo : (1 / 2 : ℝ) ^ Height.totalWeight K * (Height.mulHeight a * Height.mulHeight b) ≤
      Height.mulHeight (P.sym2x Q) := by
    rw [hmul_a, hmul_b, hmul_s, hnonarch]
    calc (1 / 2 : ℝ) ^ Height.totalWeight K * _
        = ((1 / 2 : ℝ) ^ Height.totalWeight K *
            ((Height.AdmissibleAbsValues.archAbsVal (K := K)).map (fun v => ⨆ i, v (a i))).prod *
            ((Height.AdmissibleAbsValues.archAbsVal (K := K)).map (fun v => ⨆ i, v (b i))).prod) *
          ((∏ᶠ v : Height.AdmissibleAbsValues.nonarchAbsVal (K := K), ⨆ i, v.val (a i)) *
            ∏ᶠ v : Height.AdmissibleAbsValues.nonarchAbsVal (K := K), ⨆ i, v.val (b i)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right harch_lo hfn_nonneg
  have hprod_hi : Height.mulHeight (P.sym2x Q) ≤
      (2 : ℝ) ^ Height.totalWeight K * (Height.mulHeight a * Height.mulHeight b) := by
    rw [hmul_a, hmul_b, hmul_s, hnonarch]
    calc _ ≤ _ := mul_le_mul_of_nonneg_right harch_hi hfn_nonneg
      _ = _ := by ring
  have hha : 0 < Height.mulHeight a := Height.mulHeight_pos a
  have hhb : 0 < Height.mulHeight b := Height.mulHeight_pos b
  have hhs : 0 < Height.mulHeight (P.sym2x Q) := Height.mulHeight_pos (P.sym2x Q)
  have hlog_lo : -(Height.totalWeight K : ℝ) * Real.log 2 + (naiveHeight P + naiveHeight Q) ≤
      Height.logHeight (P.sym2x Q) := by
    have h := Real.log_le_log (by positivity) hprod_lo
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, one_div, Real.log_inv,
      Real.log_mul hha.ne' hhb.ne'] at h
    simpa [naiveHeight, Height.logHeight_eq_log_mulHeight] using by linarith
  have hlog_hi : Height.logHeight (P.sym2x Q) ≤
      (Height.totalWeight K : ℝ) * Real.log 2 + (naiveHeight P + naiveHeight Q) := by
    have h := Real.log_le_log hhs hprod_hi
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow,
      Real.log_mul hha.ne' hhb.ne'] at h
    simpa [naiveHeight, Height.logHeight_eq_log_mulHeight] using by linarith
  rw [abs_le]
  constructor <;> linarith

/-- Approximate parallelogram law for the naive height on an elliptic curve over a number field. -/
private lemma approx_parallelogram (E : WeierstrassCurve.Affine K) [E.IsElliptic] :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ P Q : E.Point,
      |naiveHeight (P + Q) + naiveHeight (P - Q) - 2 * (naiveHeight P + naiveHeight Q)| ≤ C := by
  obtain ⟨C₀, hC₀⟩ := WeierstrassCurve.abs_logHeight_addSubMap_sub_two_mul_logHeight_le E
  let w : ℝ := (Height.totalWeight K : ℝ) * Real.log 2
  have hw : 0 ≤ w := mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by norm_num))
  refine ⟨max C₀ 0 + 3 * w, by linarith [le_max_right C₀ 0], fun P Q => ?_⟩
  obtain ⟨c, hc, hsmul⟩ := addSubMap_sym2x_smul E P Q
  have h1 : |Height.logHeight ((P + Q).sym2x (P - Q)) - 2 * Height.logHeight (P.sym2x Q)| ≤ C₀ := by
    have h2 := hC₀ (P.sym2x Q)
    rw [hsmul, Height.logHeight_smul_eq_logHeight _ hc] at h2
    exact h2
  have h3 := abs_logHeight_sym2x_sub_le (P + Q) (P - Q)
  have h4 := abs_logHeight_sym2x_sub_le P Q
  rw [abs_le] at h1 h3 h4 ⊢
  constructor <;> linarith [le_max_left C₀ 0]

/-- Northcott property for the naive height on `E.Point`. -/
private lemma finite_naiveHeight_le (E : WeierstrassCurve.Affine K) (B : ℝ) :
    {P : E.Point | naiveHeight P ≤ B}.Finite := by
  have hfinX : {x : K | Height.logHeight₁ x ≤ B}.Finite :=
    NumberField.finite_setOfPred_logHeight₁_le (K := K) B
  let T : Set (Fin 2 → K) := {![1, 0]} ∪ (fun x : K => ![x, 1]) '' {x : K | Height.logHeight₁ x ≤ B}
  have hT : T.Finite := (Set.finite_singleton _).union (hfinX.image _)
  have himg : (WeierstrassCurve.Affine.Point.xRep '' {P : E.Point | naiveHeight P ≤ B}) ⊆ T := by
    rintro _ ⟨P, hP, rfl⟩
    cases P with
    | zero => exact Or.inl rfl
    | some x y h =>
      refine Or.inr ⟨x, ?_, rfl⟩
      simpa [naiveHeight_some h] using hP
  have hfinImg : (WeierstrassCurve.Affine.Point.xRep '' {P : E.Point | naiveHeight P ≤ B}).Finite :=
    hT.subset himg
  have hfib : ∀ v : Fin 2 → K,
      {P : E.Point | P.xRep = v}.Finite := by
    intro v
    by_cases hne : ∃ P : E.Point, P.xRep = v
    · obtain ⟨P₀, rfl⟩ := hne
      refine (Set.Finite.insert P₀ (Set.finite_singleton (-P₀))).subset fun P hP => ?_
      exact WeierstrassCurve.Affine.Point.eq_or_eq_neg_of_xRep_eq_xRep hP
    · push Not at hne
      have : {P : E.Point | P.xRep = v} = ∅ := Set.eq_empty_iff_forall_notMem.mpr hne
      rw [this]
      exact Set.finite_empty
  have hsub : {P : E.Point | naiveHeight P ≤ B} ⊆
      ⋃ v ∈ (WeierstrassCurve.Affine.Point.xRep '' {P : E.Point | naiveHeight P ≤ B}),
        {P : E.Point | P.xRep = v} := by
    intro P hP
    exact Set.mem_biUnion ⟨P, hP, rfl⟩ rfl
  exact (hfinImg.biUnion fun v _ => hfib v).subset hsub

/-- Mordell-Weil descent: finiteness of `E(K) / 2 E(K)` implies `E(K)` is finitely generated. -/
private lemma module_finite_of_finite_quot_two (E : WeierstrassCurve.Affine K) [E.IsElliptic]
    (hq : Finite (E.Point ⧸ (nsmulAddMonoidHom (α := E.Point) 2).range)) :
    Module.Finite ℤ E.Point := by
  obtain ⟨C, hC, hpara⟩ := approx_parallelogram E
  let _ : Fintype (E.Point ⧸ (nsmulAddMonoidHom (α := E.Point) 2).range) := Fintype.ofFinite _
  let rep : (E.Point ⧸ (nsmulAddMonoidHom (α := E.Point) 2).range) → E.Point := Quotient.out
  let T : Finset E.Point := Finset.univ.image rep
  have hTne : T.Nonempty := Finset.image_nonempty.mpr Finset.univ_nonempty
  let M : ℝ := T.sup' hTne naiveHeight
  have hM_nonneg : 0 ≤ M := by
    obtain ⟨Q, hQ⟩ := hTne
    exact (naiveHeight_nonneg Q).trans (Finset.le_sup' naiveHeight hQ)
  let B : ℝ := 2 * M + 2 * C + 2
  have hSfin : ({P : E.Point | naiveHeight P ≤ B} ∪ (T : Set E.Point)).Finite :=
    (finite_naiveHeight_le E B).union T.finite_toSet
  let S : Finset E.Point := hSfin.toFinset
  have hgen : AddSubgroup.closure (S : Set E.Point) = ⊤ := by
    rw [eq_top_iff]
    intro P _
    suffices ∀ n : ℕ, ∀ P : E.Point, Nat.ceil (naiveHeight P) ≤ n →
        P ∈ AddSubgroup.closure (S : Set E.Point) by
      exact this (Nat.ceil (naiveHeight P)) P le_rfl
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro P hn
      by_cases hle : naiveHeight P ≤ B
      · exact AddSubgroup.subset_closure (hSfin.mem_toFinset.mpr (Or.inl hle))
      · push Not at hle
        let q := QuotientAddGroup.mk (s := (nsmulAddMonoidHom (α := E.Point) 2).range) P
        let Q := rep q
        have hQ_mem : Q ∈ T := Finset.mem_image_of_mem rep (Finset.mem_univ q)
        have hQ_S : Q ∈ S := hSfin.mem_toFinset.mpr (Or.inr hQ_mem)
        have hQ_le : naiveHeight Q ≤ M := Finset.le_sup' naiveHeight hQ_mem
        have hdiff : P - Q ∈ (nsmulAddMonoidHom (α := E.Point) 2).range := by
          rw [← QuotientAddGroup.eq_iff_sub_mem]
          exact (Quotient.out_eq q).symm
        obtain ⟨R, hR⟩ := hdiff
        have h2R : 2 • R = P - Q := hR
        have hdouble : 4 * naiveHeight R - C ≤ naiveHeight (2 • R) := by
          have hp := (abs_le.mp (hpara R R)).1
          rw [sub_self, naiveHeight_zero, add_zero, ← two_nsmul] at hp
          linarith
        have htrans : naiveHeight (P - Q) ≤ 2 * naiveHeight P + 2 * naiveHeight Q + C := by
          have hp := (abs_le.mp (hpara P Q)).2
          linarith [naiveHeight_nonneg (P + Q)]
        have hR_lt : naiveHeight R ≤ naiveHeight P - 1 := by
          rw [h2R] at hdouble
          linarith
        have hceil_lt : Nat.ceil (naiveHeight R) < Nat.ceil (naiveHeight P) := by
          have h1 : naiveHeight R + 1 ≤ naiveHeight P := by linarith
          have h2 : (Nat.ceil (naiveHeight R) : ℝ) < naiveHeight R + 1 :=
            Nat.ceil_lt_add_one (naiveHeight_nonneg R)
          have h3 : naiveHeight P ≤ (Nat.ceil (naiveHeight P) : ℝ) := Nat.le_ceil _
          exact_mod_cast (lt_of_lt_of_le (lt_of_lt_of_le h2 h1) h3)
        have hR_mem : R ∈ AddSubgroup.closure (S : Set E.Point) :=
          ih (Nat.ceil (naiveHeight R)) (lt_of_lt_of_le hceil_lt hn) R le_rfl
        have hP_eq : P = Q + (R + R) := by
          rw [← two_nsmul, h2R]; abel
        rw [hP_eq]
        exact AddSubgroup.add_mem _ (AddSubgroup.subset_closure hQ_S)
          (AddSubgroup.add_mem _ hR_mem hR_mem)
  rw [Module.Finite.iff_addGroup_fg]
  exact ⟨S, hgen⟩

end HeightDescent

section VariableChangeEquiv

variable {F : Type*} [Field F]

/-- Auxiliary map from `(C • E).Point` to `E.Point` induced by a variable change `C`. -/
private lemma variableChange_equation_iff (C : WeierstrassCurve.VariableChange F)
    (E : WeierstrassCurve.Affine F) (x' y' : F) :
    (C • E).Equation x' y' ↔
      E.Equation ((C.u : F) ^ 2 * x' + C.r)
        ((C.u : F) ^ 3 * y' + (C.u : F) ^ 2 * C.s * x' + C.t) := by
  rw [WeierstrassCurve.Affine.equation_iff, WeierstrassCurve.Affine.equation_iff,
    WeierstrassCurve.variableChange_def]
  have hu : (C.u : F) ≠ 0 := C.u.ne_zero
  constructor <;> intro h
  · have hmul := congr_arg ((C.u : F) ^ 6 * ·) h
    simp only [Units.val_inv_eq_inv_val] at hmul
    have hu6 : (C.u : F) ^ 6 * ((C.u : F)⁻¹) ^ 6 = 1 := by field_simp [hu]
    field_simp [hu] at hmul
    linear_combination hmul
  · simp only [Units.val_inv_eq_inv_val]
    field_simp [hu]
    linear_combination h

private lemma variableChange_nonsingular_iff (C : WeierstrassCurve.VariableChange F)
    (E : WeierstrassCurve.Affine F) (x' y' : F) :
    (C • E).Nonsingular x' y' ↔
      E.Nonsingular ((C.u : F) ^ 2 * x' + C.r)
        ((C.u : F) ^ 3 * y' + (C.u : F) ^ 2 * C.s * x' + C.t) := by
  rw [WeierstrassCurve.Affine.nonsingular_iff, WeierstrassCurve.Affine.nonsingular_iff,
    variableChange_equation_iff C E x' y']
  have hu : (C.u : F) ≠ 0 := C.u.ne_zero
  refine and_congr_right fun _ => ?_
  rw [WeierstrassCurve.variableChange_def]
  simp only [Units.val_inv_eq_inv_val]
  set px := 3 * ((C.u : F) ^ 2 * x' + C.r) ^ 2 + 2 * E.a₂ * ((C.u : F) ^ 2 * x' + C.r) + E.a₄ -
      E.a₁ * ((C.u : F) ^ 3 * y' + (C.u : F) ^ 2 * C.s * x' + C.t)
  set py := 2 * ((C.u : F) ^ 3 * y' + (C.u : F) ^ 2 * C.s * x' + C.t) +
      E.a₁ * ((C.u : F) ^ 2 * x' + C.r) + E.a₃
  set px' := (C.u : F)⁻¹ ^ 4 * (E.a₄ - C.s * E.a₃ + 2 * C.r * E.a₂ -
      (C.t + C.r * C.s) * E.a₁ + 3 * C.r ^ 2 - 2 * C.s * C.t) +
      2 * ((C.u : F)⁻¹ ^ 2 * (E.a₂ - C.s * E.a₁ + 3 * C.r - C.s ^ 2)) * x' + 3 * x' ^ 2 -
      (C.u : F)⁻¹ * (E.a₁ + 2 * C.s) * y'
  set py' := (C.u : F)⁻¹ ^ 3 * (E.a₃ + C.r * E.a₁ + 2 * C.t) +
      (C.u : F)⁻¹ * (E.a₁ + 2 * C.s) * x' + 2 * y'
  have hpy : (C.u : F) ^ 3 * py' = py := by
    simp only [py, py']; field_simp [hu]; ring
  have hpx : (C.u : F) ^ 4 * px' = px - C.s * py := by
    simp only [px, py, px']; field_simp [hu]; ring
  have hgoal : (px' ≠ 0 ∨ py' ≠ 0) ↔ (px ≠ 0 ∨ py ≠ 0) := by
    constructor
    · rintro (h | h)
      · by_cases hpy0 : py = 0
        · left; intro hpx0; apply h
          have : (C.u : F) ^ 4 * px' = 0 := by rw [hpx, hpx0, hpy0]; ring
          exact (mul_eq_zero.mp this).resolve_left (pow_ne_zero 4 hu)
        · exact Or.inr hpy0
      · right; intro hpy0; apply h
        have : (C.u : F) ^ 3 * py' = 0 := by rw [hpy, hpy0]
        exact (mul_eq_zero.mp this).resolve_left (pow_ne_zero 3 hu)
    · rintro (h | h)
      · by_cases hpy'0 : py' = 0
        · left; intro hpx'0; apply h
          have hpy0 : py = 0 := by rw [← hpy, hpy'0, mul_zero]
          have : px - C.s * py = 0 := by rw [← hpx, hpx'0, mul_zero]
          rw [hpy0, mul_zero, sub_zero] at this
          exact this
        · exact Or.inr hpy'0
      · right; intro hpy'0; apply h; rw [← hpy, hpy'0, mul_zero]
  have hiff : ∀ a b : F, (a ≠ b) ↔ (b - a ≠ 0) := fun a b => by
    rw [sub_ne_zero, ne_comm]
  have he1 :
      (3 * x' ^ 2 + 2 * ((C.u : F)⁻¹ ^ 2 * (E.a₂ - C.s * E.a₁ + 3 * C.r - C.s ^ 2)) * x' +
        (C.u : F)⁻¹ ^ 4 * (E.a₄ - C.s * E.a₃ + 2 * C.r * E.a₂ -
          (C.t + C.r * C.s) * E.a₁ + 3 * C.r ^ 2 - 2 * C.s * C.t) -
        (C.u : F)⁻¹ * (E.a₁ + 2 * C.s) * y') = px' := by simp only [px']; ring
  have he2 :
      (-y' - (C.u : F)⁻¹ * (E.a₁ + 2 * C.s) * x' -
        (C.u : F)⁻¹ ^ 3 * (E.a₃ + C.r * E.a₁ + 2 * C.t) - y') = -py' := by simp only [py']; ring
  have he3 :
      (3 * ((C.u : F) ^ 2 * x' + C.r) ^ 2 + 2 * E.a₂ * ((C.u : F) ^ 2 * x' + C.r) + E.a₄ -
        E.a₁ * ((C.u : F) ^ 3 * y' + (C.u : F) ^ 2 * C.s * x' + C.t)) = px := rfl
  have he4 :
      (-((C.u : F) ^ 3 * y' + (C.u : F) ^ 2 * C.s * x' + C.t) -
        E.a₁ * ((C.u : F) ^ 2 * x' + C.r) - E.a₃ -
        ((C.u : F) ^ 3 * y' + (C.u : F) ^ 2 * C.s * x' + C.t)) = -py := by
    simp only [py]; ring
  have h1' : ((C.u : F)⁻¹ * (E.a₁ + 2 * C.s) * y' ≠
      3 * x' ^ 2 + 2 * ((C.u : F)⁻¹ ^ 2 * (E.a₂ - C.s * E.a₁ + 3 * C.r - C.s ^ 2)) * x' +
        (C.u : F)⁻¹ ^ 4 * (E.a₄ - C.s * E.a₃ + 2 * C.r * E.a₂ -
          (C.t + C.r * C.s) * E.a₁ + 3 * C.r ^ 2 - 2 * C.s * C.t)) ↔ px' ≠ 0 := by
    rw [hiff, he1]
  have h2' : (y' ≠ -y' - (C.u : F)⁻¹ * (E.a₁ + 2 * C.s) * x' -
      (C.u : F)⁻¹ ^ 3 * (E.a₃ + C.r * E.a₁ + 2 * C.t)) ↔ py' ≠ 0 := by
    rw [hiff, he2, neg_ne_zero]
  have h3' : (E.a₁ * ((C.u : F) ^ 3 * y' + (C.u : F) ^ 2 * C.s * x' + C.t) ≠
      3 * ((C.u : F) ^ 2 * x' + C.r) ^ 2 + 2 * E.a₂ * ((C.u : F) ^ 2 * x' + C.r) + E.a₄) ↔
      px ≠ 0 := by
    rw [hiff]
  have h4' : (((C.u : F) ^ 3 * y' + (C.u : F) ^ 2 * C.s * x' + C.t) ≠
      -((C.u : F) ^ 3 * y' + (C.u : F) ^ 2 * C.s * x' + C.t) -
        E.a₁ * ((C.u : F) ^ 2 * x' + C.r) - E.a₃) ↔ py ≠ 0 := by
    rw [hiff, he4, neg_ne_zero]
  rw [h1', h2', h3', h4']
  exact hgoal

/-- Group homomorphism `(C • E).Point →+ E.Point` induced by a variable change `C`. -/
private noncomputable def variableChangeToAddHom (C : WeierstrassCurve.VariableChange F)
    (E : WeierstrassCurve.Affine F) : (C • E).Point →+ E.Point where
  toFun P := match P with
    | 0 => 0
    | .some x' y' h' =>
      .some ((C.u : F) ^ 2 * x' + C.r) ((C.u : F) ^ 3 * y' + (C.u : F) ^ 2 * C.s * x' + C.t)
        ((variableChange_nonsingular_iff C E x' y').mp h')
  map_zero' := rfl
  map_add' P Q := by
    have hu : (C.u : F) ≠ 0 := C.u.ne_zero
    have hnegY : ∀ x' y' : F,
        (C.u : F) ^ 3 * (C • E).negY x' y' + (C.u : F) ^ 2 * C.s * x' + C.t =
          E.negY ((C.u : F) ^ 2 * x' + C.r)
            ((C.u : F) ^ 3 * y' + (C.u : F) ^ 2 * C.s * x' + C.t) := by
      intro x' y'
      simp only [WeierstrassCurve.Affine.negY, WeierstrassCurve.variableChange_def,
        Units.val_inv_eq_inv_val]
      field_simp [hu]; ring
    cases P with
    | zero =>
      rw [← WeierstrassCurve.Affine.Point.zero_def, zero_add]
      change _ = 0 + _
      rw [zero_add]
    | some x₁ y₁ h₁ =>
      cases Q with
      | zero =>
        rw [← WeierstrassCurve.Affine.Point.zero_def, add_zero]
        change _ = _ + 0
        rw [add_zero]
      | some x₂ y₂ h₂ =>
        set X₁ := (C.u : F) ^ 2 * x₁ + C.r
        set Y₁ := (C.u : F) ^ 3 * y₁ + (C.u : F) ^ 2 * C.s * x₁ + C.t
        set X₂ := (C.u : F) ^ 2 * x₂ + C.r
        set Y₂ := (C.u : F) ^ 3 * y₂ + (C.u : F) ^ 2 * C.s * x₂ + C.t
        have hX_eq : X₁ = X₂ ↔ x₁ = x₂ := by
          simp only [X₁, X₂, add_left_inj, mul_eq_mul_left_iff, pow_eq_zero_iff', hu, ne_eq,
            OfNat.ofNat_ne_zero, false_and, or_false]
        by_cases hxy : x₁ = x₂ ∧ y₁ = (C • E).negY x₂ y₂
        · have hXY : X₁ = X₂ ∧ Y₁ = E.negY X₂ Y₂ := by
            refine ⟨hX_eq.mpr hxy.1, ?_⟩
            rw [← hnegY x₂ y₂]
            simp only [Y₁, hxy.1, hxy.2]
          rw [WeierstrassCurve.Affine.Point.add_of_Y_eq hxy.1 hxy.2,
            WeierstrassCurve.Affine.Point.add_of_Y_eq hXY.1 hXY.2]
        · have hXY : ¬(X₁ = X₂ ∧ Y₁ = E.negY X₂ Y₂) := by
            rintro ⟨hx, hy⟩
            have hx' := hX_eq.mp hx
            apply hxy; refine ⟨hx', ?_⟩
            rw [← hnegY x₂ y₂] at hy
            have hy' : (C.u : F) ^ 3 * y₁ = (C.u : F) ^ 3 * (C • E).negY x₂ y₂ := by
              simp only [Y₁, hx'] at hy; linear_combination hy
            exact mul_left_cancel₀ (pow_ne_zero 3 hu) hy'
          rw [WeierstrassCurve.Affine.Point.add_some hxy,
            WeierstrassCurve.Affine.Point.add_some hXY]
          dsimp only
          have hslope : E.slope X₁ X₂ Y₁ Y₂ = (C.u : F) * (C • E).slope x₁ x₂ y₁ y₂ + C.s := by
            by_cases hx : x₁ = x₂
            · subst hx
              have hyne : y₁ ≠ (C • E).negY x₁ y₂ := fun h => hxy ⟨rfl, h⟩
              have hy12 : y₁ = y₂ := WeierstrassCurve.Affine.Y_eq_of_Y_ne h₁.1 h₂.1 rfl hyne
              subst hy12
              have hy' : y₁ ≠ (C • E).negY x₁ y₁ := fun h => hxy ⟨rfl, h⟩
              have hY' : Y₁ ≠ E.negY X₁ Y₁ := fun h => hXY ⟨rfl, h⟩
              rw [show X₂ = X₁ from rfl, show Y₂ = Y₁ from rfl,
                E.slope_of_Y_ne rfl hY', (C • E).slope_of_Y_ne rfl hy']
              have hd1 : Y₁ - E.negY X₁ Y₁ ≠ 0 := sub_ne_zero.mpr hY'
              have hd2 : y₁ - (C • E).negY x₁ y₁ ≠ 0 := sub_ne_zero.mpr hy'
              have hrel : Y₁ - E.negY X₁ Y₁ = (C.u : F) ^ 3 * (y₁ - (C • E).negY x₁ y₁) := by
                simp only [X₁, Y₁, WeierstrassCurve.Affine.negY, WeierstrassCurve.variableChange_def,
                  Units.val_inv_eq_inv_val]
                field_simp [hu]; ring
              apply mul_left_cancel₀ hd1
              rw [mul_div_cancel₀ _ hd1, hrel,
                mul_add ((C.u : F) ^ 3 * (y₁ - (C • E).negY x₁ y₁)),
                show (C.u : F) ^ 3 * (y₁ - (C • E).negY x₁ y₁) *
                  ((C.u : F) * ((3 * x₁ ^ 2 + 2 * (C • E).a₂ * x₁ + (C • E).a₄ - (C • E).a₁ * y₁) /
                    (y₁ - (C • E).negY x₁ y₁))) =
                  (C.u : F) ^ 4 * (3 * x₁ ^ 2 + 2 * (C • E).a₂ * x₁ + (C • E).a₄ - (C • E).a₁ * y₁) by
                  field_simp [hd2]]
              simp only [X₁, Y₁, WeierstrassCurve.Affine.negY, WeierstrassCurve.variableChange_def,
                Units.val_inv_eq_inv_val]
              field_simp [hu]; ring
            · have hX : X₁ ≠ X₂ := mt hX_eq.mp hx
              rw [E.slope_of_X_ne hX, (C • E).slope_of_X_ne hx]
              have hd1 : X₁ - X₂ ≠ 0 := sub_ne_zero.mpr hX
              have hd2 : x₁ - x₂ ≠ 0 := sub_ne_zero.mpr hx
              simp only [X₁, X₂, Y₁, Y₂] at hd1 ⊢
              field_simp [hu, hd1, hd2]
              ring
          congr 1
          · simp only [WeierstrassCurve.Affine.addX, hslope, X₁, X₂,
              WeierstrassCurve.variableChange_def, Units.val_inv_eq_inv_val]
            field_simp [hu]; ring
          · simp only [WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negAddY,
              WeierstrassCurve.Affine.negY, WeierstrassCurve.Affine.addX, hslope, X₁, X₂, Y₁,
              WeierstrassCurve.variableChange_def, Units.val_inv_eq_inv_val]
            field_simp [hu]; ring

/-- Group isomorphism `(C • E).Point ≃+ E.Point` induced by a variable change `C`. -/
private noncomputable def variableChangeAddEquiv (C : WeierstrassCurve.VariableChange F)
    (E : WeierstrassCurve.Affine F) : (C • E).Point ≃+ E.Point where
  toFun := variableChangeToAddHom C E
  invFun P := variableChangeToAddHom C⁻¹ (C • E) (cast (by rw [inv_smul_smul]) P)
  map_add' := (variableChangeToAddHom C E).map_add'
  left_inv P := by
    cases P with
    | zero =>
      have hcast0 : ∀ (W₁ W₂ : WeierstrassCurve.Affine F) (heq : W₁ = W₂),
          cast (congrArg WeierstrassCurve.Affine.Point heq) (0 : W₁.Point) = (0 : W₂.Point) := by
        rintro W _ rfl; rfl
      change variableChangeToAddHom C⁻¹ (C • E)
        (cast (congrArg WeierstrassCurve.Affine.Point (inv_smul_smul C E).symm) (0 : E.Point)) = 0
      rw [hcast0 E (C⁻¹ • (C • E)) (inv_smul_smul C E).symm]; rfl
    | some x y h =>
      have hu : (C.u : F) ≠ 0 := C.u.ne_zero
      have hcast : ∀ (W₁ W₂ : WeierstrassCurve.Affine F) (heq : W₁ = W₂) (x y : F)
          (h : W₁.Nonsingular x y),
          cast (congrArg WeierstrassCurve.Affine.Point heq)
            (WeierstrassCurve.Affine.Point.some x y h) =
          WeierstrassCurve.Affine.Point.some x y (heq ▸ h) := by
        rintro W _ rfl _ _ _; rfl
      change variableChangeToAddHom C⁻¹ (C • E)
        (cast (congrArg WeierstrassCurve.Affine.Point (inv_smul_smul C E).symm)
          (variableChangeToAddHom C E (WeierstrassCurve.Affine.Point.some x y h))) = _
      simp only [variableChangeToAddHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
      rw [hcast E (C⁻¹ • (C • E)) (inv_smul_smul C E).symm]
      simp only [WeierstrassCurve.VariableChange.inv_def, Units.val_inv_eq_inv_val]
      congr 1 <;> (field_simp [hu]; ring)
  right_inv P := by
    cases P with
    | zero =>
      have hcast0 : ∀ (W₁ W₂ : WeierstrassCurve.Affine F) (heq : W₁ = W₂),
          cast (congrArg WeierstrassCurve.Affine.Point heq) (0 : W₁.Point) = (0 : W₂.Point) := by
        rintro W _ rfl; rfl
      change variableChangeToAddHom C E (variableChangeToAddHom C⁻¹ (C • E)
        (cast (congrArg WeierstrassCurve.Affine.Point (inv_smul_smul C E).symm) (0 : E.Point))) = 0
      rw [hcast0 E (C⁻¹ • (C • E)) (inv_smul_smul C E).symm]; rfl
    | some x y h =>
      have hu : (C.u : F) ≠ 0 := C.u.ne_zero
      have hcast : ∀ (W₁ W₂ : WeierstrassCurve.Affine F) (heq : W₁ = W₂) (x y : F)
          (h : W₁.Nonsingular x y),
          cast (congrArg WeierstrassCurve.Affine.Point heq)
            (WeierstrassCurve.Affine.Point.some x y h) =
          WeierstrassCurve.Affine.Point.some x y (heq ▸ h) := by
        rintro W _ rfl _ _ _; rfl
      change variableChangeToAddHom C E (variableChangeToAddHom C⁻¹ (C • E)
        (cast (congrArg WeierstrassCurve.Affine.Point (inv_smul_smul C E).symm)
          (WeierstrassCurve.Affine.Point.some x y h))) = _
      rw [hcast E (C⁻¹ • (C • E)) (inv_smul_smul C E).symm]
      simp only [variableChangeToAddHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk,
        WeierstrassCurve.VariableChange.inv_def, Units.val_inv_eq_inv_val]
      congr 1 <;> (field_simp [hu]; ring)

end VariableChangeEquiv

section GaloisDescent

/-- If `A ≃+ B` and `B / 2B` is finite, then `A / 2A` is finite. -/
private lemma finite_quot_two_of_addEquiv {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (e : A ≃+ B)
    (hB : Finite (B ⧸ (nsmulAddMonoidHom (α := B) 2).range)) :
    Finite (A ⧸ (nsmulAddMonoidHom (α := A) 2).range) := by
  let f : A ⧸ (nsmulAddMonoidHom (α := A) 2).range → B ⧸ (nsmulAddMonoidHom (α := B) 2).range :=
    QuotientAddGroup.map _ _ e.toAddMonoidHom (by
      rintro _ ⟨a, rfl⟩
      exact ⟨e a, by simp⟩)
  have hf : Function.Injective f := by
    intro q₁ q₂ hq
    induction q₁ using QuotientAddGroup.induction_on with
    | H a₁ =>
      induction q₂ using QuotientAddGroup.induction_on with
      | H a₂ =>
        change QuotientAddGroup.mk (e a₁) = QuotientAddGroup.mk (e a₂) at hq
        rw [QuotientAddGroup.eq] at hq ⊢
        obtain ⟨b, hb⟩ := hq
        refine ⟨e.symm b, ?_⟩
        apply e.injective
        simp only [nsmulAddMonoidHom_apply, map_nsmul, AddEquiv.apply_symm_apply, map_add, map_neg]
        exact hb
  exact Finite.of_injective f hf

/-- Galois descent for `E(K) / 2E(K)` across a finite Galois extension `L / K`. -/
private lemma finite_quot_two_of_galois {K L : Type*} [Field K] [Field L] [CharZero L]
    [Algebra K L] [FiniteDimensional K L] [IsGalois K L]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic] [E.IsShortNF]
    (hL : Finite ((E.baseChange L).Point ⧸ (nsmulAddMonoidHom (α := (E.baseChange L).Point) 2).range)) :
    Finite ((E.baseChange K).Point ⧸ (nsmulAddMonoidHom (α := (E.baseChange K).Point) 2).range) := by
  let ι : (E.baseChange K).Point →+ (E.baseChange L).Point :=
    WeierstrassCurve.Affine.Point.baseChange (W' := E) K L
  have hι_inj : Function.Injective ι := WeierstrassCurve.Affine.Point.map_injective _
  let qL := (nsmulAddMonoidHom (α := (E.baseChange L).Point) 2).range
  let qK := (nsmulAddMonoidHom (α := (E.baseChange K).Point) 2).range
  let ψ : (E.baseChange K).Point ⧸ qK → (E.baseChange L).Point ⧸ qL :=
    QuotientAddGroup.map qK qL ι (by
      rintro _ ⟨P, rfl⟩
      exact ⟨ι P, by simp⟩)
  -- The 2-torsion of `E(L)` is finite (at most 4 points).
  have h2tors_fin : Finite {T : (E.baseChange L).Point // 2 • T = 0} := by
    let g : L[X] := Polynomial.X ^ 3 + Polynomial.C (algebraMap K L E.a₄) * Polynomial.X +
      Polynomial.C (algebraMap K L E.a₆)
    have hg : g ≠ 0 := by
      intro h0
      have hc := congr_arg (fun p => p.coeff 3) h0
      simp [g] at hc
    have hSfin : (({0} : Set (E.baseChange L).Point) ∪
        ⋃ x ∈ (g.roots.toFinset : Set L),
          {T : (E.baseChange L).Point | ∃ h, T = WeierstrassCurve.Affine.Point.some x 0 h}).Finite := by
      refine (Set.finite_singleton 0).union ((g.roots.toFinset.finite_toSet).biUnion fun x _ => ?_)
      by_cases hns : (E.baseChange L).Nonsingular x 0
      · refine (Set.finite_singleton (WeierstrassCurve.Affine.Point.some x 0 hns)).subset ?_
        rintro _ ⟨_, rfl⟩
        rfl
      · have hemp : {T : (E.baseChange L).Point | ∃ h, T = WeierstrassCurve.Affine.Point.some x 0 h} = ∅ := by
          ext T; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
          rintro ⟨h, _⟩; exact hns h
        rw [hemp]; exact Set.finite_empty
    refine Set.Finite.to_subtype (hSfin.subset ?_)
    rintro T hT
    cases T with
    | zero => exact Or.inl rfl
    | some x y h =>
      have h2 : WeierstrassCurve.Affine.Point.some x y h +
          WeierstrassCurve.Affine.Point.some x y h = 0 := by
        have hT' : 2 • WeierstrassCurve.Affine.Point.some x y h = 0 := hT
        simpa [two_nsmul] using hT'
      have hneg : y = (E.baseChange L).negY x y := by
        by_contra hy
        have hne := WeierstrassCurve.Affine.Point.add_self_of_Y_ne (h₁ := h) hy
        rw [h2] at hne
        exact WeierstrassCurve.Affine.Point.some_ne_zero _ hne.symm
      have ha1 : (E.baseChange L).a₁ = 0 := by simp
      have ha2 : (E.baseChange L).a₂ = 0 := by simp
      have ha3 : (E.baseChange L).a₃ = 0 := by simp
      have hy0 : y = 0 := by
        rw [WeierstrassCurve.Affine.negY, ha1, ha3] at hneg
        have h2y : (2 : L) * y = 0 := by linear_combination hneg
        exact (mul_eq_zero.mp h2y).resolve_left (by norm_num)
      subst hy0
      right
      refine Set.mem_biUnion ?_ ⟨h, rfl⟩
      rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hg]
      have heq := ((E.baseChange L).equation_iff x 0).mp h.1
      rw [ha1, ha2, ha3] at heq
      simp only [Polynomial.IsRoot, g, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X,
        Polynomial.eval_mul, Polynomial.eval_C]
      change x ^ 3 + (E.baseChange L).a₄ * x + (E.baseChange L).a₆ = 0
      linear_combination -heq
  -- Each fiber of `ψ` injects into `(L ≃ₐ[K] L) → {T // 2 • T = 0}`, which is finite.
  have hfib : ∀ y : (E.baseChange L).Point ⧸ qL, Finite {x : (E.baseChange K).Point ⧸ qK // ψ x = y} := by
    intro y
    by_cases hne : Nonempty {x : (E.baseChange K).Point ⧸ qK // ψ x = y}
    · obtain ⟨⟨x₀, hx₀⟩⟩ := hne
      let P₀ : (E.baseChange K).Point := Quotient.out x₀
      have hP₀ : QuotientAddGroup.mk P₀ = x₀ := Quotient.out_eq x₀
      have hdiff : ∀ x : {x : (E.baseChange K).Point ⧸ qK // ψ x = y},
          ∃ Q : (E.baseChange L).Point, 2 • Q = ι (Quotient.out x.1 - P₀) := by
        intro x
        have heq : ψ x.1 = ψ x₀ := x.2.trans hx₀.symm
        rw [← Quotient.out_eq x.1, ← hP₀] at heq
        change QuotientAddGroup.mk (ι (Quotient.out x.1)) = QuotientAddGroup.mk (ι P₀) at heq
        rw [QuotientAddGroup.eq] at heq
        obtain ⟨Q, hQ⟩ := heq
        refine ⟨-Q, ?_⟩
        rw [smul_neg, show 2 • Q = -(ι (Quotient.out x.1)) + ι P₀ from hQ, map_sub]
        abel
      choose Q hQ using hdiff
      let cocycle : {x : (E.baseChange K).Point ⧸ qK // ψ x = y} →
          (L ≃ₐ[K] L) → {T : (E.baseChange L).Point // 2 • T = 0} :=
        fun x σ => ⟨WeierstrassCurve.Affine.Point.map σ.toAlgHom (Q x) - Q x, by
          rw [smul_sub, ← map_nsmul, hQ x,
            WeierstrassCurve.Affine.Point.map_baseChange σ.toAlgHom, sub_self]⟩
      have hcoc_inj : Function.Injective cocycle := by
        intro x₁ x₂ h12
        have hfix : ∀ σ : L ≃ₐ[K] L,
            WeierstrassCurve.Affine.Point.map σ.toAlgHom (Q x₁ - Q x₂) = Q x₁ - Q x₂ := by
          intro σ
          have hσ := congr_arg Subtype.val (congr_fun h12 σ)
          dsimp only [cocycle] at hσ
          rw [map_sub]
          abel_nf at hσ ⊢
          exact eq_of_sub_eq_zero (by
            have : WeierstrassCurve.Affine.Point.map σ.toAlgHom (Q x₁) - Q x₁ -
                (WeierstrassCurve.Affine.Point.map σ.toAlgHom (Q x₂) - Q x₂) = 0 :=
              sub_eq_zero.mpr hσ
            abel_nf at this ⊢
            exact this)
        have hmem_K : ∃ R : (E.baseChange K).Point, ι R = Q x₁ - Q x₂ := by
          cases hD : Q x₁ - Q x₂ with
          | zero => exact ⟨0, rfl⟩
          | some lx ly hl =>
            have hfix_x : ∀ σ : L ≃ₐ[K] L, σ lx = lx := by
              intro σ
              have hσ := hfix σ
              rw [hD, WeierstrassCurve.Affine.Point.map_some] at hσ
              exact (WeierstrassCurve.Affine.Point.some.inj hσ).1
            have hfix_y : ∀ σ : L ≃ₐ[K] L, σ ly = ly := by
              intro σ
              have hσ := hfix σ
              rw [hD, WeierstrassCurve.Affine.Point.map_some] at hσ
              exact (WeierstrassCurve.Affine.Point.some.inj hσ).2
            have hlx : lx ∈ IntermediateField.fixedField (⊤ : Subgroup (L ≃ₐ[K] L)) :=
              fun ⟨σ, _⟩ => hfix_x σ
            have hly : ly ∈ IntermediateField.fixedField (⊤ : Subgroup (L ≃ₐ[K] L)) :=
              fun ⟨σ, _⟩ => hfix_y σ
            rw [IsGalois.fixedField_top] at hlx hly
            obtain ⟨kx, rfl⟩ := hlx
            obtain ⟨ky, rfl⟩ := hly
            have hns : (E.baseChange K).Nonsingular kx ky :=
              (E.baseChange_nonsingular (algebraMap K L).injective kx ky).mp hl
            exact ⟨WeierstrassCurve.Affine.Point.some kx ky hns, rfl⟩
        obtain ⟨R, hR⟩ := hmem_K
        have h2eq : ι (Quotient.out x₁.1 - Quotient.out x₂.1) = ι (2 • R) := by
          rw [map_nsmul, hR, smul_sub, hQ x₁, hQ x₂, ← map_sub]
          congr 1; abel
        have hsub : Quotient.out x₁.1 - Quotient.out x₂.1 = 2 • R := hι_inj h2eq
        apply Subtype.ext
        rw [← Quotient.out_eq x₁.1, ← Quotient.out_eq x₂.1, QuotientAddGroup.eq]
        refine ⟨-R, ?_⟩
        change 2 • (-R) = -(Quotient.out x₁.1) + Quotient.out x₂.1
        rw [smul_neg, ← hsub]
        abel
      have : Finite (L ≃ₐ[K] L) := inferInstance
      exact Finite.of_injective cocycle hcoc_inj
    · rw [not_nonempty_iff] at hne
      exact Finite.of_subsingleton
  exact Finite.of_injective (fun x : (E.baseChange K).Point ⧸ qK =>
      (⟨ψ x, ⟨x, rfl⟩⟩ : Σ y : (E.baseChange L).Point ⧸ qL, {x // ψ x = y}))
    (fun a b h => by
      obtain ⟨h1, h2⟩ := Sigma.mk.inj_iff.mp h
      have heq : (⟨a, rfl⟩ : {x // ψ x = ψ a}) ≍ (⟨b, rfl⟩ : {x // ψ x = ψ b}) := h2
      have hcast : ∀ (y₁ y₂ : (E.baseChange L).Point ⧸ qL) (hy : y₁ = y₂)
          (s₁ : {x // ψ x = y₁}) (s₂ : {x // ψ x = y₂}), s₁ ≍ s₂ → s₁.1 = s₂.1 := by
        rintro y _ rfl s₁ s₂ hs; exact congr_arg Subtype.val (eq_of_heq hs)
      exact hcast (ψ a) (ψ b) h1 ⟨a, rfl⟩ ⟨b, rfl⟩ heq)

end GaloisDescent

section TwoDescent

/-- The subgroup of squares in `Lˣ`. -/
private def sqSubgroup (L : Type*) [Field L] : Subgroup Lˣ :=
  (powMonoidHom (α := Lˣ) 2).range

private instance sqSubgroup_normal (L : Type*) [Field L] : (sqSubgroup L).Normal :=
  Subgroup.normal_of_isMulCommutative _

private instance sqQuot_commGroup (L : Type*) [Field L] : CommGroup (Lˣ ⧸ sqSubgroup L) :=
  QuotientGroup.Quotient.commGroup (sqSubgroup L)

private lemma mem_sqSubgroup_iff {L : Type*} [Field L] {u : Lˣ} :
    u ∈ sqSubgroup L ↔ ∃ v : Lˣ, v ^ 2 = u := Iff.rfl

private lemma sqSubgroup_mk_mul_self {L : Type*} [Field L] (u : Lˣ) :
    (QuotientGroup.mk u : Lˣ ⧸ sqSubgroup L) * QuotientGroup.mk u = 1 := by
  rw [← QuotientGroup.mk_mul, QuotientGroup.eq_one_iff]
  exact ⟨u, by simp [powMonoidHom_apply, sq]⟩

/-- Helper: build an element of `Lˣ ⧸ sqSubgroup L` from a nonzero element of `L`. -/
private noncomputable def mkSq {L : Type*} [Field L] (x : L) (hx : x ≠ 0) :
    Lˣ ⧸ sqSubgroup L :=
  QuotientGroup.mk (Units.mk0 x hx)

private lemma mkSq_mul {L : Type*} [Field L] {x y : L} (hx : x ≠ 0) (hy : y ≠ 0) :
    mkSq (x * y) (mul_ne_zero hx hy) = mkSq x hx * mkSq y hy := by
  simp only [mkSq, ← QuotientGroup.mk_mul]
  congr 1
  ext; rfl

private lemma mkSq_sq {L : Type*} [Field L] {x : L} (hx : x ≠ 0) :
    mkSq (x ^ 2) (pow_ne_zero 2 hx) = 1 := by
  rw [mkSq, QuotientGroup.eq_one_iff]
  refine ⟨Units.mk0 x hx, ?_⟩
  ext; simp

private lemma mkSq_eq_one_iff {L : Type*} [Field L] {x : L} (hx : x ≠ 0) :
    mkSq x hx = 1 ↔ ∃ u : L, u ^ 2 = x := by
  rw [mkSq, QuotientGroup.eq_one_iff, mem_sqSubgroup_iff]
  constructor
  · rintro ⟨v, hv⟩
    exact ⟨(v : L), congr_arg Units.val hv⟩
  · rintro ⟨u, hu⟩
    have hu0 : u ≠ 0 := by intro h0; apply hx; rw [← hu, h0]; norm_num
    exact ⟨Units.mk0 u hu0, by ext; exact hu⟩

/-- The 2-descent map for a split short Weierstrass curve `y² = (x - e₁)(x - e₂)(x - e₃)`
with `e₁ + e₂ + e₃ = 0` and `e₁, e₂, e₃` pairwise distinct. -/
private noncomputable def descentMap {L : Type*} [Field L] [CharZero L]
    (E : WeierstrassCurve.Affine L) (e₁ e₂ e₃ : L)
    (ha₁ : E.a₁ = 0) (ha₂ : E.a₂ = 0) (ha₃ : E.a₃ = 0)
    (hsum : e₁ + e₂ + e₃ = 0)
    (ha₄ : E.a₄ = e₁ * e₂ + e₁ * e₃ + e₂ * e₃)
    (ha₆ : E.a₆ = -(e₁ * e₂ * e₃))
    (h12 : e₁ ≠ e₂) (h13 : e₁ ≠ e₃) :
    E.Point →+ Additive (Lˣ ⧸ sqSubgroup L) where
  toFun P := match P with
    | 0 => 0
    | .some x _ _ =>
      Additive.ofMul (if hx : x = e₁ then
        mkSq ((e₁ - e₂) * (e₁ - e₃)) (mul_ne_zero (sub_ne_zero.mpr h12) (sub_ne_zero.mpr h13))
      else
        mkSq (x - e₁) (sub_ne_zero.mpr hx))
  map_zero' := rfl
  map_add' := by
    have heq_form : ∀ x y : L, E.Equation x y ↔ y ^ 2 = (x - e₁) * (x - e₂) * (x - e₃) := by
      intro x y
      rw [E.equation_iff, ha₁, ha₂, ha₃, ha₄, ha₆]
      constructor
      · intro h; linear_combination h + x ^ 2 * hsum
      · intro h; linear_combination h - x ^ 2 * hsum
    have hnegY : ∀ x y : L, E.negY x y = -y := by
      intro x y; rw [WeierstrassCurve.Affine.negY, ha₁, ha₃]; ring
    have hd12 : e₁ - e₂ ≠ 0 := sub_ne_zero.mpr h12
    have hd13 : e₁ - e₃ ≠ 0 := sub_ne_zero.mpr h13
    have hprod_ne : (e₁ - e₂) * (e₁ - e₃) ≠ 0 := mul_ne_zero hd12 hd13
    -- Core helper for adding `some x₁ y₁` and `some x₂ y₂` when `x₁ = e₁` and `x₂ ≠ e₁`.
    have hadd_e1 : ∀ {x₂ y₁ y₂ : L} (h₁ : E.Nonsingular e₁ y₁) (h₂ : E.Nonsingular x₂ y₂)
        (hx2 : x₂ ≠ e₁),
        let ℓ := E.slope e₁ x₂ y₁ y₂
        let x₃ := E.addX e₁ x₂ ℓ
        x₃ ≠ e₁ ∧ mkSq (x₃ - e₁) (sub_ne_zero.mpr (by
          intro h3
          have h1e := (heq_form e₁ y₁).mp h₁.1
          have hy1 : y₁ = 0 := sq_eq_zero_iff.mp (by simpa using h1e)
          have h2e := (heq_form x₂ y₂).mp h₂.1
          have hℓ : ℓ = -y₂ / (e₁ - x₂) := by
            rw [show ℓ = E.slope e₁ x₂ y₁ y₂ from rfl, E.slope_of_X_ne hx2.symm, hy1]; ring
          have hx3_eq : (x₂ - e₁) * (x₃ - e₁) = (e₁ - e₂) * (e₁ - e₃) := by
            have hd : e₁ - x₂ ≠ 0 := sub_ne_zero.mpr hx2.symm
            have h2' : (x₂ - e₁) * ((x₂ - e₁) * (x₃ - e₁)) =
                (x₂ - e₁) * ((e₁ - e₂) * (e₁ - e₃)) := by
              rw [show x₃ = ℓ ^ 2 + E.a₁ * ℓ - E.a₂ - e₁ - x₂ from rfl, ha₁, ha₂, hℓ]
              have hc : (x₂ - e₁) * ((x₂ - e₁) * ((-y₂ / (e₁ - x₂)) ^ 2 + 0 * (-y₂ / (e₁ - x₂)) - 0 - e₁ - x₂ - e₁)) =
                  y₂ ^ 2 - (x₂ - e₁) ^ 2 * (2 * e₁ + x₂) := by
                field_simp [hd]; ring
              rw [hc, h2e]
              linear_combination -(x₂ - e₁) * (x₂ - e₁) * hsum
            exact mul_left_cancel₀ (sub_ne_zero.mpr hx2) h2'
          rw [h3, sub_self, mul_zero] at hx3_eq
          exact hprod_ne hx3_eq.symm)) =
          mkSq ((e₁ - e₂) * (e₁ - e₃)) hprod_ne * mkSq (x₂ - e₁) (sub_ne_zero.mpr hx2) := by
      intro x₂ y₁ y₂ h₁ h₂ hx2 ℓ x₃
      have h1e := (heq_form e₁ y₁).mp h₁.1
      have hy1 : y₁ = 0 := sq_eq_zero_iff.mp (by simpa using h1e)
      have h2e := (heq_form x₂ y₂).mp h₂.1
      have hℓ : ℓ = -y₂ / (e₁ - x₂) := by
        rw [show ℓ = E.slope e₁ x₂ y₁ y₂ from rfl, E.slope_of_X_ne hx2.symm, hy1]; ring
      have hx3_eq : (x₂ - e₁) * (x₃ - e₁) = (e₁ - e₂) * (e₁ - e₃) := by
        have hd : e₁ - x₂ ≠ 0 := sub_ne_zero.mpr hx2.symm
        have h2' : (x₂ - e₁) * ((x₂ - e₁) * (x₃ - e₁)) =
            (x₂ - e₁) * ((e₁ - e₂) * (e₁ - e₃)) := by
          rw [show x₃ = ℓ ^ 2 + E.a₁ * ℓ - E.a₂ - e₁ - x₂ from rfl, ha₁, ha₂, hℓ]
          have hc : (x₂ - e₁) * ((x₂ - e₁) * ((-y₂ / (e₁ - x₂)) ^ 2 + 0 * (-y₂ / (e₁ - x₂)) - 0 - e₁ - x₂ - e₁)) =
              y₂ ^ 2 - (x₂ - e₁) ^ 2 * (2 * e₁ + x₂) := by
            field_simp [hd]; ring
          rw [hc, h2e]
          linear_combination -(x₂ - e₁) * (x₂ - e₁) * hsum
        exact mul_left_cancel₀ (sub_ne_zero.mpr hx2) h2'
      have hx3_ne : x₃ ≠ e₁ := by
        intro h3; rw [h3, sub_self, mul_zero] at hx3_eq; exact hprod_ne hx3_eq.symm
      refine ⟨hx3_ne, ?_⟩
      have hsq_id : (x₃ - e₁) * (x₂ - e₁) ^ 2 = (e₁ - e₂) * (e₁ - e₃) * (x₂ - e₁) := by
        linear_combination (x₂ - e₁) * hx3_eq
      have hlhs : mkSq ((x₃ - e₁) * (x₂ - e₁) ^ 2)
          (mul_ne_zero (sub_ne_zero.mpr hx3_ne) (pow_ne_zero 2 (sub_ne_zero.mpr hx2))) =
          mkSq (x₃ - e₁) (sub_ne_zero.mpr hx3_ne) := by
        rw [mkSq_mul (sub_ne_zero.mpr hx3_ne) (pow_ne_zero 2 (sub_ne_zero.mpr hx2)),
          mkSq_sq (sub_ne_zero.mpr hx2), mul_one]
      rw [← hlhs]
      simpa only [hsq_id] using mkSq_mul hprod_ne (sub_ne_zero.mpr hx2)
    -- Main `map_add'` case analysis.
    intro P Q
    apply Additive.toMul.injective
    rw [toMul_add]
    cases P with
    | zero =>
      rw [← WeierstrassCurve.Affine.Point.zero_def, zero_add]
      have h1 : Additive.toMul (0 : Additive (Lˣ ⧸ sqSubgroup L)) = (1 : Lˣ ⧸ sqSubgroup L) := rfl
      rw [h1, one_mul]
    | some x₁ y₁ h₁ =>
      cases Q with
      | zero =>
        rw [← WeierstrassCurve.Affine.Point.zero_def, add_zero]
        have h1 : Additive.toMul (0 : Additive (Lˣ ⧸ sqSubgroup L)) = (1 : Lˣ ⧸ sqSubgroup L) := rfl
        rw [h1, mul_one]
      | some x₂ y₂ h₂ =>
        by_cases hxy : x₁ = x₂ ∧ y₁ = E.negY x₂ y₂
        · rw [WeierstrassCurve.Affine.Point.add_of_Y_eq hxy.1 hxy.2]
          change (1 : Lˣ ⧸ sqSubgroup L) = _
          simp only [toMul_ofMul, hxy.1]
          split_ifs
          · rw [mkSq, sqSubgroup_mk_mul_self]
          · rw [mkSq, sqSubgroup_mk_mul_self]
        · rw [WeierstrassCurve.Affine.Point.add_some hxy]
          simp only [toMul_ofMul]
          set ℓ := E.slope x₁ x₂ y₁ y₂
          set x₃ := E.addX x₁ x₂ ℓ
          by_cases hx1 : x₁ = e₁
          · subst x₁
            have hx2 : x₂ ≠ e₁ := by
              intro hx2; subst x₂
              apply hxy; refine ⟨rfl, ?_⟩
              have hy1 : y₁ = 0 := sq_eq_zero_iff.mp (by simpa using (heq_form e₁ y₁).mp h₁.1)
              have hy2 : y₂ = 0 := sq_eq_zero_iff.mp (by simpa using (heq_form e₁ y₂).mp h₂.1)
              rw [hnegY, hy1, hy2, neg_zero]
            obtain ⟨hx3, hval⟩ := hadd_e1 h₁ h₂ hx2
            rw [dif_neg hx3, dif_pos rfl, dif_neg hx2]
            exact hval
          · by_cases hx2 : x₂ = e₁
            · subst x₂
              have hcomm : E.slope x₁ e₁ y₁ y₂ = E.slope e₁ x₁ y₂ y₁ := by
                rw [E.slope_of_X_ne hx1, E.slope_of_X_ne (Ne.symm hx1)]
                have h1 : x₁ - e₁ ≠ 0 := sub_ne_zero.mpr hx1
                have h2 : e₁ - x₁ ≠ 0 := sub_ne_zero.mpr (Ne.symm hx1)
                field_simp [h1, h2]; ring
              have hx3_comm : x₃ = E.addX e₁ x₁ (E.slope e₁ x₁ y₂ y₁) := by
                simp only [x₃, ℓ, hcomm, WeierstrassCurve.Affine.addX]; ring
              obtain ⟨hx3', hval⟩ := hadd_e1 h₂ h₁ hx1
              rw [hx3_comm, dif_neg hx3', dif_neg hx1, dif_pos rfl, mul_comm]
              exact hval
            · -- Neither `x₁` nor `x₂` is `e₁`.
              have hcol : (x₁ - e₁) * (x₂ - e₁) * (x₃ - e₁) = (ℓ * (e₁ - x₁) + y₁) ^ 2 := by
                have he3_eq : e₃ = -(e₁ + e₂) := by linear_combination hsum
                have h1e := (heq_form x₁ y₁).mp h₁.1
                have h2e := (heq_form x₂ y₂).mp h₂.1
                have hx3_def : x₃ = ℓ ^ 2 - x₁ - x₂ := by
                  simp only [x₃, WeierstrassCurve.Affine.addX, ha₁, ha₂]; ring
                by_cases h12x : x₁ = x₂
                · subst h12x
                  have hyne : y₁ ≠ E.negY x₁ y₂ := fun h => hxy ⟨rfl, h⟩
                  have hy12 : y₁ = y₂ := WeierstrassCurve.Affine.Y_eq_of_Y_ne h₁.1 h₂.1 rfl hyne
                  subst hy12
                  have hy0 : y₁ ≠ 0 := by
                    intro h0; apply hyne; rw [hnegY, h0, neg_zero]
                  have hℓ : ℓ = (3 * x₁ ^ 2 + E.a₄) / (2 * y₁) := by
                    rw [show ℓ = E.slope x₁ x₁ y₁ y₁ from rfl, E.slope_of_Y_ne rfl hyne,
                      ha₁, ha₂, hnegY]
                    congr 1 <;> ring
                  have h2y : 2 * y₁ ≠ 0 := mul_ne_zero (by norm_num) hy0
                  apply mul_left_cancel₀ (pow_ne_zero 2 h2y)
                  rw [hx3_def, hℓ, ha₄]
                  have hlhs : (2 * y₁) ^ 2 * ((x₁ - e₁) * (x₁ - e₁) * (((3 * x₁ ^ 2 + (e₁ * e₂ + e₁ * e₃ + e₂ * e₃)) / (2 * y₁)) ^ 2 - x₁ - x₁ - e₁)) =
                      (x₁ - e₁) ^ 2 * ((3 * x₁ ^ 2 + (e₁ * e₂ + e₁ * e₃ + e₂ * e₃)) ^ 2 - (2 * x₁ + e₁) * (2 * y₁) ^ 2) := by
                    field_simp [h2y]; ring
                  have hrhs : (2 * y₁) ^ 2 * (((3 * x₁ ^ 2 + (e₁ * e₂ + e₁ * e₃ + e₂ * e₃)) / (2 * y₁) * (e₁ - x₁) + y₁) ^ 2) =
                      ((3 * x₁ ^ 2 + (e₁ * e₂ + e₁ * e₃ + e₂ * e₃)) * (e₁ - x₁) + 2 * y₁ ^ 2) ^ 2 := by
                    field_simp [h2y]
                  rw [hlhs, hrhs, he3_eq]
                  rw [he3_eq] at h1e
                  linear_combination
                    (4 * y₁ ^ 2 + 4 * (x₁ - e₁) * (x₁ - e₂) * (x₁ - -(e₁ + e₂)) -
                      4 * (x₁ - e₁) * (3 * x₁ ^ 2 + e₁ * e₂ + e₁ * -(e₁ + e₂) + e₂ * -(e₁ + e₂)) +
                      4 * (x₁ - e₁) ^ 2 * (2 * x₁ + e₁)) * (-h1e)
                · have hdx : x₁ - x₂ ≠ 0 := sub_ne_zero.mpr h12x
                  have hℓ : ℓ = (y₁ - y₂) / (x₁ - x₂) := E.slope_of_X_ne h12x
                  apply mul_left_cancel₀ (pow_ne_zero 2 hdx)
                  rw [hx3_def, hℓ]
                  have hlhs : (x₁ - x₂) ^ 2 * ((x₁ - e₁) * (x₂ - e₁) * (((y₁ - y₂) / (x₁ - x₂)) ^ 2 - x₁ - x₂ - e₁)) =
                      (x₁ - e₁) * (x₂ - e₁) * ((y₁ - y₂) ^ 2 - (x₁ + x₂ + e₁) * (x₁ - x₂) ^ 2) := by
                    field_simp [hdx]; ring
                  have hrhs : (x₁ - x₂) ^ 2 * (((y₁ - y₂) / (x₁ - x₂) * (e₁ - x₁) + y₁) ^ 2) =
                      ((y₁ - y₂) * (e₁ - x₁) + y₁ * (x₁ - x₂)) ^ 2 := by
                    field_simp [hdx]
                  rw [hlhs, hrhs]
                  rw [he3_eq] at h1e h2e
                  linear_combination
                    (x₂ - e₁) * (x₁ - x₂) * h1e - (x₁ - e₁) * (x₁ - x₂) * h2e
              by_cases hx3 : x₃ = e₁
              · rw [dif_pos hx3, dif_neg hx1, dif_neg hx2]
                -- Since `x₃ = e₁`, `(x₁, y₁) + (x₂, y₂) = (e₁, 0)`, so `(e₁, 0) + (x₁, y₁) = (x₂, -y₂)`.
                have hP3 : WeierstrassCurve.Affine.Point.some x₁ y₁ h₁ +
                    WeierstrassCurve.Affine.Point.some x₂ y₂ h₂ =
                    WeierstrassCurve.Affine.Point.some e₁ 0 (by
                      have hns3 := WeierstrassCurve.Affine.nonsingular_add h₁ h₂ hxy
                      have hy3 : E.addY x₁ x₂ y₁ ℓ = 0 := by
                        have h3e := (heq_form x₃ (E.addY x₁ x₂ y₁ ℓ)).mp hns3.1
                        rw [hx3, sub_self, zero_mul, zero_mul] at h3e
                        exact sq_eq_zero_iff.mp h3e
                      rw [← hx3, ← hy3]; exact hns3) := by
                  rw [WeierstrassCurve.Affine.Point.add_some hxy]
                  have hns3 := WeierstrassCurve.Affine.nonsingular_add h₁ h₂ hxy
                  have hy3 : E.addY x₁ x₂ y₁ ℓ = 0 := by
                    have h3e := (heq_form x₃ (E.addY x₁ x₂ y₁ ℓ)).mp hns3.1
                    rw [hx3, sub_self, zero_mul, zero_mul] at h3e
                    exact sq_eq_zero_iff.mp h3e
                  congr 1
                set T₁ := WeierstrassCurve.Affine.Point.some e₁ 0 (by
                  have hns3 := WeierstrassCurve.Affine.nonsingular_add h₁ h₂ hxy
                  have hy3 : E.addY x₁ x₂ y₁ ℓ = 0 := by
                    have h3e := (heq_form x₃ (E.addY x₁ x₂ y₁ ℓ)).mp hns3.1
                    rw [hx3, sub_self, zero_mul, zero_mul] at h3e
                    exact sq_eq_zero_iff.mp h3e
                  rw [← hx3, ← hy3]; exact hns3)
                have hT1_2 : T₁ + T₁ = 0 := by
                  apply WeierstrassCurve.Affine.Point.add_self_of_Y_eq
                  rw [hnegY, neg_zero]
                have hT1_add : T₁ + WeierstrassCurve.Affine.Point.some x₁ y₁ h₁ =
                    -WeierstrassCurve.Affine.Point.some x₂ y₂ h₂ := by
                  have := congr_arg (T₁ + ·) hP3
                  rw [hT1_2] at this
                  have hsub : T₁ + WeierstrassCurve.Affine.Point.some x₁ y₁ h₁ +
                      WeierstrassCurve.Affine.Point.some x₂ y₂ h₂ = 0 := by
                    rw [add_assoc]; exact this
                  exact eq_neg_of_add_eq_zero_left hsub
                have hT1_ns : E.Nonsingular e₁ 0 := by
                  have hns3 := WeierstrassCurve.Affine.nonsingular_add h₁ h₂ hxy
                  have hy3 : E.addY x₁ x₂ y₁ ℓ = 0 := by
                    have h3e := (heq_form x₃ (E.addY x₁ x₂ y₁ ℓ)).mp hns3.1
                    rw [hx3, sub_self, zero_mul, zero_mul] at h3e
                    exact sq_eq_zero_iff.mp h3e
                  rw [← hx3, ← hy3]; exact hns3
                obtain ⟨_, hval⟩ := hadd_e1 hT1_ns h₁ hx1
                have hx_eq : E.addX e₁ x₁ (E.slope e₁ x₁ 0 y₁) = x₂ := by
                  have hadd_eq : T₁ + WeierstrassCurve.Affine.Point.some x₁ y₁ h₁ =
                      WeierstrassCurve.Affine.Point.some (E.addX e₁ x₁ (E.slope e₁ x₁ 0 y₁))
                        (E.addY e₁ x₁ 0 (E.slope e₁ x₁ 0 y₁))
                        (WeierstrassCurve.Affine.nonsingular_add hT1_ns h₁ (fun h => hx1 h.1.symm)) :=
                    WeierstrassCurve.Affine.Point.add_of_X_ne (Ne.symm hx1)
                  rw [hadd_eq, WeierstrassCurve.Affine.Point.neg_some] at hT1_add
                  exact (WeierstrassCurve.Affine.Point.some.inj hT1_add).1
                have hval' : mkSq (x₂ - e₁) (sub_ne_zero.mpr hx2) =
                    mkSq ((e₁ - e₂) * (e₁ - e₃)) hprod_ne * mkSq (x₁ - e₁) (sub_ne_zero.mpr hx1) := by
                  simpa only [hx_eq] using hval
                calc mkSq ((e₁ - e₂) * (e₁ - e₃)) hprod_ne
                    = mkSq ((e₁ - e₂) * (e₁ - e₃)) hprod_ne *
                        (mkSq (x₁ - e₁) (sub_ne_zero.mpr hx1) * mkSq (x₁ - e₁) (sub_ne_zero.mpr hx1)) := by
                      have hsq1 : mkSq (x₁ - e₁) (sub_ne_zero.mpr hx1) *
                          mkSq (x₁ - e₁) (sub_ne_zero.mpr hx1) = 1 :=
                        sqSubgroup_mk_mul_self _
                      rw [hsq1, mul_one]
                  _ = (mkSq ((e₁ - e₂) * (e₁ - e₃)) hprod_ne * mkSq (x₁ - e₁) (sub_ne_zero.mpr hx1)) *
                        mkSq (x₁ - e₁) (sub_ne_zero.mpr hx1) := by rw [mul_assoc]
                  _ = mkSq (x₂ - e₁) (sub_ne_zero.mpr hx2) * mkSq (x₁ - e₁) (sub_ne_zero.mpr hx1) := by
                      rw [hval']
                  _ = mkSq (x₁ - e₁) (sub_ne_zero.mpr hx1) * mkSq (x₂ - e₁) (sub_ne_zero.mpr hx2) :=
                      mul_comm _ _
              · rw [dif_neg hx3, dif_neg hx1, dif_neg hx2]
                have hprod0 : (x₁ - e₁) * (x₂ - e₁) * (x₃ - e₁) ≠ 0 :=
                  mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr hx1) (sub_ne_zero.mpr hx2))
                    (sub_ne_zero.mpr hx3)
                have hv0 : ℓ * (e₁ - x₁) + y₁ ≠ 0 := by
                  intro h0; apply hprod0; rw [hcol, h0]; norm_num
                have h123 : mkSq (x₁ - e₁) (sub_ne_zero.mpr hx1) *
                    mkSq (x₂ - e₁) (sub_ne_zero.mpr hx2) *
                    mkSq (x₃ - e₁) (sub_ne_zero.mpr hx3) = 1 := by
                  rw [← mkSq_mul, ← mkSq_mul]
                  simpa only [hcol] using mkSq_sq hv0
                calc mkSq (x₃ - e₁) (sub_ne_zero.mpr hx3)
                    = (mkSq (x₁ - e₁) (sub_ne_zero.mpr hx1) * mkSq (x₂ - e₁) (sub_ne_zero.mpr hx2)) *
                      ((mkSq (x₁ - e₁) (sub_ne_zero.mpr hx1) * mkSq (x₂ - e₁) (sub_ne_zero.mpr hx2)) *
                        mkSq (x₃ - e₁) (sub_ne_zero.mpr hx3)) := by
                      rw [← mul_assoc]
                      have hsq12 : (mkSq (x₁ - e₁) (sub_ne_zero.mpr hx1) * mkSq (x₂ - e₁) (sub_ne_zero.mpr hx2)) *
                          (mkSq (x₁ - e₁) (sub_ne_zero.mpr hx1) * mkSq (x₂ - e₁) (sub_ne_zero.mpr hx2)) = 1 := by
                        rw [← mkSq_mul, mkSq, sqSubgroup_mk_mul_self]
                      rw [hsq12, one_mul]
                  _ = mkSq (x₁ - e₁) (sub_ne_zero.mpr hx1) * mkSq (x₂ - e₁) (sub_ne_zero.mpr hx2) := by
                      rw [h123, mul_one]

/-- Explicit halving formula: if `P ∈ ker δ₁ ∩ ker δ₂`, then `P ∈ 2 E(L)`. -/
private lemma mem_two_range_of_ker_descent {L : Type*} [Field L] [CharZero L]
    (E : WeierstrassCurve.Affine L) (e₁ e₂ e₃ : L)
    (ha₁ : E.a₁ = 0) (ha₂ : E.a₂ = 0) (ha₃ : E.a₃ = 0)
    (hsum : e₁ + e₂ + e₃ = 0)
    (ha₄ : E.a₄ = e₁ * e₂ + e₁ * e₃ + e₂ * e₃)
    (ha₆ : E.a₆ = -(e₁ * e₂ * e₃))
    (h12 : e₁ ≠ e₂) (h13 : e₁ ≠ e₃) (h23 : e₂ ≠ e₃)
    (P : E.Point)
    (hker1 : descentMap E e₁ e₂ e₃ ha₁ ha₂ ha₃ hsum ha₄ ha₆ h12 h13 P = 0)
    (hker2 : descentMap E e₂ e₁ e₃ ha₁ ha₂ ha₃ (by linear_combination hsum)
      (by rw [ha₄]; ring) (by rw [ha₆]; ring) h12.symm h23 P = 0) :
    P ∈ (nsmulAddMonoidHom (α := E.Point) 2).range := by
  have heq_form : ∀ x y : L, E.Equation x y ↔ y ^ 2 = (x - e₁) * (x - e₂) * (x - e₃) := by
    intro x y
    rw [E.equation_iff, ha₁, ha₂, ha₃, ha₄, ha₆]
    constructor
    · intro h; linear_combination h + x ^ 2 * hsum
    · intro h; linear_combination h - x ^ 2 * hsum
  have hnegY : ∀ x y : L, E.negY x y = -y := by
    intro x y; rw [WeierstrassCurve.Affine.negY, ha₁, ha₃]; ring
  cases P with
  | zero => exact ⟨0, by rw [nsmulAddMonoidHom_apply, smul_zero]; rfl⟩
  | some x y h =>
    -- Obtain `u₁, u₂, u₃ : L` with `u_i² = x - e_i` and `u₁ * u₂ * u₃ = y`.
    have hex_u : ∃ u₁ u₂ u₃ : L, u₁ ^ 2 = x - e₁ ∧ u₂ ^ 2 = x - e₂ ∧ u₃ ^ 2 = x - e₃ ∧
        u₁ * u₂ * u₃ = y := by
      have hy2 : y ^ 2 = (x - e₁) * (x - e₂) * (x - e₃) := (heq_form x y).mp h.1
      by_cases hx1 : x = e₁
      · subst x
        have hy0 : y = 0 := sq_eq_zero_iff.mp (by simpa using hy2)
        have h1sq : ∃ w₁ : L, w₁ ^ 2 = (e₁ - e₂) * (e₁ - e₃) := by
          simp only [descentMap, AddMonoidHom.coe_mk, ZeroHom.coe_mk, dif_pos trivial] at hker1
          exact (mkSq_eq_one_iff _).mp hker1
        have h2sq : ∃ u₂ : L, u₂ ^ 2 = e₁ - e₂ := by
          simp only [descentMap, AddMonoidHom.coe_mk, ZeroHom.coe_mk] at hker2
          rw [dif_neg h12] at hker2
          exact (mkSq_eq_one_iff _).mp hker2
        obtain ⟨w₁, hw₁⟩ := h1sq
        obtain ⟨u₂, hu₂⟩ := h2sq
        have hu20 : u₂ ≠ 0 := by intro h0; apply sub_ne_zero.mpr h12; rw [← hu₂, h0]; norm_num
        refine ⟨0, u₂, w₁ / u₂, by simp, hu₂, ?_, by simp [hy0]⟩
        rw [div_pow, hw₁, hu₂]
        field_simp [sub_ne_zero.mpr h12]
      · by_cases hx2 : x = e₂
        · subst x
          have hy0 : y = 0 := sq_eq_zero_iff.mp (by simpa using hy2)
          have h1sq : ∃ u₁ : L, u₁ ^ 2 = e₂ - e₁ := by
            simp only [descentMap, AddMonoidHom.coe_mk, ZeroHom.coe_mk] at hker1
            rw [dif_neg h12.symm] at hker1
            exact (mkSq_eq_one_iff _).mp hker1
          have h2sq : ∃ w₂ : L, w₂ ^ 2 = (e₂ - e₁) * (e₂ - e₃) := by
            simp only [descentMap, AddMonoidHom.coe_mk, ZeroHom.coe_mk, dif_pos trivial] at hker2
            exact (mkSq_eq_one_iff _).mp hker2
          obtain ⟨u₁, hu₁⟩ := h1sq
          obtain ⟨w₂, hw₂⟩ := h2sq
          have hu10 : u₁ ≠ 0 := by intro h0; apply sub_ne_zero.mpr h12.symm; rw [← hu₁, h0]; norm_num
          refine ⟨u₁, 0, w₂ / u₁, hu₁, by simp, ?_, by simp [hy0]⟩
          rw [div_pow, hw₂, hu₁]
          field_simp [sub_ne_zero.mpr h12.symm]
        · have h1sq : ∃ u₁ : L, u₁ ^ 2 = x - e₁ := by
            simp only [descentMap, AddMonoidHom.coe_mk, ZeroHom.coe_mk, dif_neg hx1] at hker1
            exact (mkSq_eq_one_iff _).mp hker1
          have h2sq : ∃ u₂ : L, u₂ ^ 2 = x - e₂ := by
            simp only [descentMap, AddMonoidHom.coe_mk, ZeroHom.coe_mk, dif_neg hx2] at hker2
            exact (mkSq_eq_one_iff _).mp hker2
          obtain ⟨u₁, hu₁⟩ := h1sq
          obtain ⟨u₂, hu₂⟩ := h2sq
          have hu10 : u₁ ≠ 0 := by intro h0; apply sub_ne_zero.mpr hx1; rw [← hu₁, h0]; norm_num
          have hu20 : u₂ ≠ 0 := by intro h0; apply sub_ne_zero.mpr hx2; rw [← hu₂, h0]; norm_num
          refine ⟨u₁, u₂, y / (u₁ * u₂), hu₁, hu₂, ?_, ?_⟩
          · rw [div_pow, mul_pow, hu₁, hu₂, hy2]
            field_simp [sub_ne_zero.mpr hx1, sub_ne_zero.mpr hx2]
          · field_simp [hu10, hu20]
    obtain ⟨u₁, u₂, u₃, hu₁, hu₂, hu₃, hu123⟩ := hex_u
    -- Explicit halving point `Q = (x₀, y₀)` with `2 • Q = (x, y)`.
    let x₀ : L := x + u₁ * u₂ + u₁ * u₃ + u₂ * u₃
    let y₀ : L := (u₁ + u₂) * (u₁ + u₃) * (u₂ + u₃)
    have hx0_1 : x₀ - e₁ = (u₁ + u₂) * (u₁ + u₃) := by
      simp only [x₀]; linear_combination -hu₁
    have hx0_2 : x₀ - e₂ = (u₂ + u₁) * (u₂ + u₃) := by
      simp only [x₀]; linear_combination -hu₂
    have hx0_3 : x₀ - e₃ = (u₃ + u₁) * (u₃ + u₂) := by
      simp only [x₀]; linear_combination -hu₃
    have hQ_eq : E.Equation x₀ y₀ := by
      rw [heq_form, hx0_1, hx0_2, hx0_3]
      simp only [y₀]; ring
    have hu12_ne : u₁ + u₂ ≠ 0 := by
      intro h0
      have hsq : u₁ ^ 2 = u₂ ^ 2 := by linear_combination (u₁ - u₂) * h0
      rw [hu₁, hu₂] at hsq
      exact h12 (by linear_combination -hsq)
    have hu13_ne : u₁ + u₃ ≠ 0 := by
      intro h0
      have hsq : u₁ ^ 2 = u₃ ^ 2 := by linear_combination (u₁ - u₃) * h0
      rw [hu₁, hu₃] at hsq
      exact h13 (by linear_combination -hsq)
    have hu23_ne : u₂ + u₃ ≠ 0 := by
      intro h0
      have hsq : u₂ ^ 2 = u₃ ^ 2 := by linear_combination (u₂ - u₃) * h0
      rw [hu₂, hu₃] at hsq
      exact h23 (by linear_combination -hsq)
    have hy0_ne : y₀ ≠ 0 := mul_ne_zero (mul_ne_zero hu12_ne hu13_ne) hu23_ne
    have hQ_neg : y₀ ≠ E.negY x₀ y₀ := by
      rw [hnegY]
      intro h0
      have : (2 : L) * y₀ = 0 := by linear_combination h0
      exact hy0_ne ((mul_eq_zero.mp this).resolve_left (by norm_num))
    have hQ_ns : E.Nonsingular x₀ y₀ := by
      rw [WeierstrassCurve.Affine.nonsingular_iff]
      refine ⟨hQ_eq, Or.inr ?_⟩
      simpa only [WeierstrassCurve.Affine.polynomialY, Polynomial.evalEval, ha₁, ha₃] using
        (by
          intro h0
          have : (2 : L) * y₀ = 0 := by linear_combination h0
          exact hy0_ne ((mul_eq_zero.mp this).resolve_left (by norm_num)))
    refine ⟨WeierstrassCurve.Affine.Point.some x₀ y₀ hQ_ns, ?_⟩
    rw [nsmulAddMonoidHom_apply, two_nsmul, WeierstrassCurve.Affine.Point.add_self_of_Y_ne hQ_neg]
    have hslope : E.slope x₀ x₀ y₀ y₀ = u₁ + u₂ + u₃ := by
      rw [E.slope_of_Y_ne rfl hQ_neg, ha₁, ha₂, ha₄, hnegY]
      have h2y0 : y₀ - -y₀ ≠ 0 := by
        rw [sub_neg_eq_add, ← two_mul]; exact mul_ne_zero (by norm_num) hy0_ne
      rw [div_eq_iff h2y0]
      have hderiv : 3 * x₀ ^ 2 + (e₁ * e₂ + e₁ * e₃ + e₂ * e₃) =
          (x₀ - e₁) * (x₀ - e₂) + (x₀ - e₁) * (x₀ - e₃) + (x₀ - e₂) * (x₀ - e₃) := by
        linear_combination 2 * x₀ * hsum
      rw [show 3 * x₀ ^ 2 + 2 * 0 * x₀ + (e₁ * e₂ + e₁ * e₃ + e₂ * e₃) - 0 * y₀ =
        3 * x₀ ^ 2 + (e₁ * e₂ + e₁ * e₃ + e₂ * e₃) by ring, hderiv, hx0_1, hx0_2, hx0_3]
      simp only [y₀]; ring
    congr 1
    · rw [WeierstrassCurve.Affine.addX, hslope, ha₁, ha₂]
      simp only [x₀]
      linear_combination hu₁ + hu₂ + hu₃ - hsum
    · rw [WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negAddY, hnegY,
        WeierstrassCurve.Affine.addX, hslope, ha₁, ha₂]
      have hx2_eq : (u₁ + u₂ + u₃) ^ 2 + 0 * (u₁ + u₂ + u₃) - 0 - x₀ - x₀ = x := by
        simp only [x₀]; linear_combination hu₁ + hu₂ + hu₃ - hsum
      rw [hx2_eq]
      simp only [x₀, y₀]
      linear_combination hu123

end TwoDescent

section FiniteSelmer

variable {L : Type*} [Field L] [NumberField L]

/-- An element `u ∈ Lˣ` has even `v`-adic valuation at a finite prime `v`. -/
private def evenValAt (v : IsDedekindDomain.HeightOneSpectrum (𝓞 L)) (u : Lˣ) : Prop :=
  ∃ k : ℤ, v.valuation L (u : L) = WithZero.exp (2 * k)

private lemma evenValAt_mul_sq (v : IsDedekindDomain.HeightOneSpectrum (𝓞 L))
    (u w : Lˣ) : evenValAt v (u * w ^ 2) ↔ evenValAt v u := by
  have hw0 : (w : L) ≠ 0 := w.ne_zero
  have hv_w : v.valuation L (w : L) ≠ 0 := (v.valuation L).ne_zero_iff.mpr hw0
  obtain ⟨m, hm⟩ := WithZero.ne_zero_iff_exists.mp hv_w
  have hm' : v.valuation L (w : L) = WithZero.exp (Multiplicative.toAdd m) := by
    rw [← hm]; rfl
  simp only [evenValAt, Units.val_mul, Units.val_pow_eq_pow_val, map_mul, map_pow, hm',
    ← WithZero.exp_nsmul, nsmul_eq_mul, Nat.cast_ofNat]
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨k - Multiplicative.toAdd m, ?_⟩
    have hmul : v.valuation L (u : L) * WithZero.exp (2 * Multiplicative.toAdd m) =
        WithZero.exp (2 * (k - Multiplicative.toAdd m)) * WithZero.exp (2 * Multiplicative.toAdd m) := by
      rw [hk, ← WithZero.exp_add]; congr 2; ring
    exact mul_right_cancel₀ WithZero.coe_ne_zero hmul
  · rintro ⟨k, hk⟩
    exact ⟨k + Multiplicative.toAdd m, by rw [hk, ← WithZero.exp_add]; congr 2; ring⟩

private def evenValQuot (v : IsDedekindDomain.HeightOneSpectrum (𝓞 L)) :
    Lˣ ⧸ sqSubgroup L → Prop :=
  Quotient.lift (evenValAt v) (by
    intro a b hab
    change QuotientGroup.leftRel (sqSubgroup L) a b at hab
    rw [QuotientGroup.leftRel_apply] at hab
    obtain ⟨w, hw⟩ := hab
    have hba : b = a * w ^ 2 := by
      have h1 : a⁻¹ * b = w ^ 2 := by simpa [powMonoidHom_apply] using hw.symm
      calc b = a * (a⁻¹ * b) := by group
        _ = a * w ^ 2 := by rw [h1]
    rw [propext_iff]
    rw [hba, evenValAt_mul_sq])

/-- Every element of `Lˣ ⧸ sqSubgroup L` has an integral representative `a ∈ 𝓞 L`, `a ≠ 0`. -/
private lemma exists_integral_rep (q : Lˣ ⧸ sqSubgroup L) :
    ∃ (a : 𝓞 L) (ha : a ≠ 0),
      mkSq (a : L) (NumberField.RingOfIntegers.coe_ne_zero_iff.mpr ha) = q := by
  induction q using QuotientGroup.induction_on with
  | H u =>
    obtain ⟨a, ⟨b, hb⟩, hab⟩ := IsLocalization.exists_mk'_eq (nonZeroDivisors (𝓞 L)) (u : L)
    have hb0 : b ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hb
    have ha0 : a ≠ 0 := by
      intro h0
      have hu0 : (u : L) = 0 := by
        rw [← hab, h0, IsLocalization.mk'_zero]
      exact u.ne_zero hu0
    have hab' : (u : L) * (b : L) = (a : L) := by
      rw [← hab, mul_comm]
      exact IsLocalization.mk'_spec' L a ⟨b, hb⟩
    refine ⟨a * b, mul_ne_zero ha0 hb0, ?_⟩
    have hbL : (b : L) ≠ 0 := NumberField.RingOfIntegers.coe_ne_zero_iff.mpr hb0
    have hmul : ((a * b : 𝓞 L) : L) = (u : L) * (b : L) ^ 2 := by
      push_cast; linear_combination -(b : L) * hab'
    rw [mkSq]
    change QuotientGroup.mk (Units.mk0 ((a * b : 𝓞 L) : L) _) = QuotientGroup.mk u
    rw [QuotientGroup.eq]
    refine ⟨Units.mk0 (b : L)⁻¹ (inv_ne_zero hbL), ?_⟩
    ext
    simp only [powMonoidHom_apply, Units.val_mul, Units.val_inv_eq_inv_val,
      Units.val_pow_eq_pow_val, Units.val_mk0, hmul]
    field_simp [hbL, u.ne_zero]

/-- Finiteness of `(𝓞 L)ˣ / ((𝓞 L)ˣ)²` via Dirichlet's Unit Theorem. -/
private lemma finite_units_mod_sq (L : Type*) [Field L] [NumberField L] :
    Finite (Set.range (fun u : (𝓞 L)ˣ =>
      (QuotientGroup.mk (Units.map (algebraMap (𝓞 L) L).toMonoidHom u) : Lˣ ⧸ sqSubgroup L))) := by
  let f : NumberField.Units.torsion L × (Fin (NumberField.Units.rank L) → ZMod 2) →
      Lˣ ⧸ sqSubgroup L :=
    fun p =>
      QuotientGroup.mk (Units.map (algebraMap (𝓞 L) L).toMonoidHom
        (p.1.1 * ∏ i : Fin (NumberField.Units.rank L),
          (NumberField.Units.fundSystem L i) ^ (p.2 i).val))
  have hsub : Set.range (fun u : (𝓞 L)ˣ =>
      (QuotientGroup.mk (Units.map (algebraMap (𝓞 L) L).toMonoidHom u) : Lˣ ⧸ sqSubgroup L)) ⊆
      Set.range f := by
    rintro _ ⟨u, rfl⟩
    obtain ⟨⟨ζ, e⟩, hu, _⟩ := NumberField.Units.exist_unique_eq_mul_prod L u
    refine ⟨(ζ, fun i => (e i : ZMod 2)), ?_⟩
    dsimp only [f]
    rw [hu, map_mul, map_mul, QuotientGroup.mk_mul, QuotientGroup.mk_mul]
    congr 1
    rw [map_prod, map_prod, QuotientGroup.mk_prod, QuotientGroup.mk_prod]
    refine Finset.prod_congr rfl fun i _ => ?_
    have hmod : ((e i - ((e i : ZMod 2).val : ℤ) : ℤ) : ZMod 2) = 0 := by simp
    have h2dvd : (2 : ℤ) ∣ (e i - ((e i : ZMod 2).val : ℤ)) :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp hmod
    obtain ⟨k, hk⟩ := h2dvd
    have heq : e i = ((e i : ZMod 2).val : ℤ) + 2 * k := by linarith
    change _ = QuotientGroup.mk (Units.map (algebraMap (𝓞 L) L).toMonoidHom
        ((NumberField.Units.fundSystem L i) ^ (e i)))
    conv_rhs => rw [heq, zpow_add, map_mul, QuotientGroup.mk_mul, zpow_natCast]
    have hsq : QuotientGroup.mk
        (Units.map (algebraMap (𝓞 L) L).toMonoidHom ((NumberField.Units.fundSystem L i) ^ (2 * k))) =
        (1 : Lˣ ⧸ sqSubgroup L) := by
      rw [QuotientGroup.eq_one_iff]
      refine ⟨Units.map (algebraMap (𝓞 L) L).toMonoidHom ((NumberField.Units.fundSystem L i) ^ k), ?_⟩
      rw [powMonoidHom_apply, ← map_pow, ← zpow_natCast, ← zpow_mul, mul_comm]
      norm_cast
    rw [hsq, mul_one]
  have : Finite (NumberField.Units.torsion L × (Fin (NumberField.Units.rank L) → ZMod 2)) :=
    inferInstance
  exact Set.Finite.to_subtype ((Set.finite_range f).subset hsub)

/-- Finiteness of the unramified-outside-`S` 2-Selmer subgroup `L(S, 2)`. -/
private lemma finite_selmer_subgroup (S : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 L))) :
    Finite {q : Lˣ ⧸ sqSubgroup L // ∀ v ∉ S, evenValQuot v q} := by
  let U : Set (Lˣ ⧸ sqSubgroup L) :=
    Set.range (fun u : (𝓞 L)ˣ =>
      (QuotientGroup.mk (Units.map (algebraMap (𝓞 L) L).toMonoidHom u) : Lˣ ⧸ sqSubgroup L))
  have hUfin : U.Finite := Set.finite_coe_iff.mp (finite_units_mod_sq L)
  -- For each `q ∈ L(S, 2)`, pick integral `a ≠ 0` representing `q` and factor `(a) = B * J²`
  -- where `B = ∏_{v ∈ S} v^{r_v}` with `r_v ∈ {0, 1}`.
  have hfact : ∀ q : {q : Lˣ ⧸ sqSubgroup L // ∀ v ∉ S, evenValQuot v q},
      ∃ (a : 𝓞 L) (ha : a ≠ 0) (r : S → Bool) (J : (Ideal (𝓞 L))⁰),
        mkSq (a : L) (NumberField.RingOfIntegers.coe_ne_zero_iff.mpr ha) = q.1 ∧
        Ideal.span ({a} : Set (𝓞 L)) =
          (∏ v ∈ S.attach, if r v then v.1.asIdeal else 1) * (J : Ideal (𝓞 L)) ^ 2 := by
    intro q
    obtain ⟨a, ha, haq⟩ := exists_integral_rep q.1
    have hI0 : (Ideal.span ({a} : Set (𝓞 L))) ≠ ⊥ := mt Ideal.span_singleton_eq_bot.mp ha
    let m : Multiset (Ideal (𝓞 L)) := UniqueFactorizationMonoid.normalizedFactors (Ideal.span ({a} : Set (𝓞 L)))
    have hm_prod : m.prod = Ideal.span ({a} : Set (𝓞 L)) := Ideal.prod_normalizedFactors_eq_self hI0
    let F : Finset (Ideal (𝓞 L)) := m.toFinset
    have hcount_even : ∀ P ∈ F, (∀ v ∈ S, v.asIdeal ≠ P) → Even (m.count P) := by
      intro P hPF hPnotS
      have hPm : P ∈ m := Multiset.mem_toFinset.mp hPF
      have hPirr : Irreducible P := UniqueFactorizationMonoid.irreducible_of_normalized_factor P hPm
      have hPprime : P.IsPrime := (Ideal.isPrime_of_prime (UniqueFactorizationMonoid.irreducible_iff_prime.mp hPirr))
      have hPne : P ≠ ⊥ := hPirr.ne_zero
      let v : IsDedekindDomain.HeightOneSpectrum (𝓞 L) := ⟨P, hPprime, hPne⟩
      have hvnotS : v ∉ S := fun hvS => hPnotS v hvS rfl
      have hev : evenValAt v (Units.mk0 (a : L) (NumberField.RingOfIntegers.coe_ne_zero_iff.mpr ha)) := by
        have h := q.2 v hvnotS
        rw [← haq] at h
        exact h
      obtain ⟨k, hk⟩ := hev
      rw [Units.val_mk0, IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap,
        IsDedekindDomain.HeightOneSpectrum.intValuation_apply, v.intValuationDef_if_neg ha] at hk
      have hcnt : (Associates.mk v.asIdeal).count (Associates.mk (Ideal.span ({a} : Set (𝓞 L)))).factors =
          m.count P :=
        Ideal.count_associates_factors_eq hI0 hPprime hPne
      have hinj : -(m.count P : ℤ) = 2 * k := by
        rw [hcnt] at hk
        exact WithZero.exp_injective hk
      exact ⟨m.count P / 2, by omega⟩
    let r : S → Bool := fun v => decide (Odd (m.count v.1.asIdeal))
    let J_ideal : Ideal (𝓞 L) := ∏ P ∈ F, P ^ (m.count P / 2)
    have hJ0 : J_ideal ≠ ⊥ := by
      change J_ideal ≠ 0
      rw [Finset.prod_ne_zero_iff]
      intro P hPF
      exact pow_ne_zero _ (UniqueFactorizationMonoid.irreducible_of_normalized_factor P
        (Multiset.mem_toFinset.mp hPF)).ne_zero
    let J : (Ideal (𝓞 L))⁰ := ⟨J_ideal, mem_nonZeroDivisors_iff_ne_zero.mpr hJ0⟩
    refine ⟨a, ha, r, J, haq, ?_⟩
    rw [← hm_prod, Finset.prod_multiset_count]
    change ∏ P ∈ F, P ^ m.count P =
      (∏ v ∈ S.attach, if r v then v.1.asIdeal else 1) * (∏ P ∈ F, P ^ (m.count P / 2)) ^ 2
    rw [← Finset.prod_pow]
    -- Split `m.count P = (m.count P % 2) + 2 * (m.count P / 2)`.
    have hsplit : ∏ P ∈ F, P ^ m.count P =
        (∏ P ∈ F, P ^ (m.count P % 2)) * ∏ P ∈ F, (P ^ (m.count P / 2)) ^ 2 := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun P _ => ?_
      rw [← pow_mul, ← pow_add, mul_comm (m.count P / 2) 2, Nat.mod_add_div]
    rw [hsplit]
    congr 1
    -- Show `∏ P ∈ F, P ^ (m.count P % 2) = ∏ v ∈ S.attach, if r v then v.1.asIdeal else 1`.
    let B₁ : Finset (Ideal (𝓞 L)) := F.filter (fun P => Odd (m.count P))
    have hL1 : ∏ P ∈ F, P ^ (m.count P % 2) = ∏ P ∈ B₁, P := by
      rw [← Finset.prod_filter_mul_prod_filter_not F (fun P => Odd (m.count P))]
      have h1 : ∏ P ∈ F.filter (fun P => Odd (m.count P)), P ^ (m.count P % 2) =
          ∏ P ∈ B₁, P := by
        refine Finset.prod_congr rfl fun P hP => ?_
        have ho : Odd (m.count P) := (Finset.mem_filter.mp hP).2
        rw [Nat.odd_iff.mp ho, pow_one]
      have h2 : ∏ P ∈ F.filter (fun P => ¬ Odd (m.count P)), P ^ (m.count P % 2) = 1 := by
        refine Finset.prod_eq_one fun P hP => ?_
        have he : Even (m.count P) := Nat.not_odd_iff_even.mp (Finset.mem_filter.mp hP).2
        rw [Nat.even_iff.mp he, pow_zero]
      rw [h1, h2, mul_one]
    let B₂ : Finset {v // v ∈ S} := S.attach.filter (fun v => Odd (m.count v.1.asIdeal))
    have hR1 : (∏ v ∈ S.attach, if r v then v.1.asIdeal else 1) = ∏ v ∈ B₂, v.1.asIdeal := by
      rw [← Finset.prod_filter_mul_prod_filter_not S.attach (fun v => Odd (m.count v.1.asIdeal))]
      have h1 : ∏ v ∈ B₂, (if r v then v.1.asIdeal else 1) = ∏ v ∈ B₂, v.1.asIdeal := by
        refine Finset.prod_congr rfl fun v hv => ?_
        simp [r, (Finset.mem_filter.mp hv).2]
      have h2 : ∏ v ∈ S.attach.filter (fun v => ¬ Odd (m.count v.1.asIdeal)),
          (if r v then v.1.asIdeal else 1) = 1 := by
        refine Finset.prod_eq_one fun v hv => ?_
        simp [r, (Finset.mem_filter.mp hv).2]
      rw [h1, h2, mul_one]
    rw [hL1, hR1]
    refine (Finset.prod_bij (fun v _ => v.1.asIdeal) ?_ ?_ ?_ (fun _ _ => rfl)).symm
    · intro v hv
      have ho : Odd (m.count v.1.asIdeal) := (Finset.mem_filter.mp hv).2
      have hpos : 0 < m.count v.1.asIdeal := Nat.pos_of_ne_zero (by rintro h0; simp [h0] at ho)
      exact Finset.mem_filter.mpr ⟨Multiset.mem_toFinset.mpr (Multiset.count_pos.mp hpos), ho⟩
    · intro v₁ _ v₂ _ heq
      exact Subtype.ext (IsDedekindDomain.HeightOneSpectrum.ext heq)
    · intro P hP
      obtain ⟨hPF, ho⟩ := Finset.mem_filter.mp hP
      have hex : ∃ v ∈ S, v.asIdeal = P := by
        by_contra hnone
        push Not at hnone
        exact (Nat.not_odd_iff_even.mpr (hcount_even P hPF hnone)) ho
      obtain ⟨v, hvS, rfl⟩ := hex
      exact ⟨⟨v, hvS⟩, Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, ho⟩, rfl⟩
  choose a ha r J haq hideal using hfact
  let φ : {q : Lˣ ⧸ sqSubgroup L // ∀ v ∉ S, evenValQuot v q} →
      (S → Bool) × ClassGroup (𝓞 L) :=
    fun q => (r q, ClassGroup.mk0 (J q))
  let _ : Fintype ((S → Bool) × ClassGroup (𝓞 L)) := inferInstance
  -- Each fiber of `φ` has cardinality at most `|U|`.
  have hfib : ∀ y : (S → Bool) × ClassGroup (𝓞 L),
      Finite {q : {q : Lˣ ⧸ sqSubgroup L // ∀ v ∉ S, evenValQuot v q} // φ q = y} := by
    intro y
    by_cases hne : Nonempty {q : {q : Lˣ ⧸ sqSubgroup L // ∀ v ∉ S, evenValQuot v q} // φ q = y}
    · obtain ⟨⟨q₀, hq₀⟩⟩ := hne
      let img : {q : {q : Lˣ ⧸ sqSubgroup L // ∀ v ∉ S, evenValQuot v q} // φ q = y} →
          Lˣ ⧸ sqSubgroup L :=
        fun q => q.1.1 * q₀.1⁻¹
      have himg_inj : Function.Injective img := by
        intro q₁ q₂ h12
        apply Subtype.ext; apply Subtype.ext
        exact mul_right_cancel h12
      have himg_sub : Set.range img ⊆ U := by
        rintro _ ⟨⟨q, hq⟩, rfl⟩
        have hrel : φ q = φ q₀ := hq.trans hq₀.symm
        have hr : r q = r q₀ := congr_arg Prod.fst hrel
        have hJ : ClassGroup.mk0 (J q) = ClassGroup.mk0 (J q₀) := congr_arg Prod.snd hrel
        obtain ⟨x, z, hx, hz, hxz⟩ := ClassGroup.mk0_eq_mk0_iff.mp hJ
        have hspan_sq : Ideal.span ({a q * x ^ 2} : Set (𝓞 L)) =
            Ideal.span ({a q₀ * z ^ 2} : Set (𝓞 L)) := by
          have hsq : Ideal.span ({x ^ 2} : Set (𝓞 L)) * (J q : Ideal (𝓞 L)) ^ 2 =
              Ideal.span ({z ^ 2} : Set (𝓞 L)) * (J q₀ : Ideal (𝓞 L)) ^ 2 := by
            have := congr_arg (fun I : Ideal (𝓞 L) => I ^ 2) hxz
            simpa only [mul_pow, Ideal.span_singleton_pow] using this
          set B := ∏ v ∈ S.attach, if r q₀ v then v.1.asIdeal else 1
          have hB1 : Ideal.span ({a q} : Set (𝓞 L)) = B * (J q : Ideal (𝓞 L)) ^ 2 := by
            simpa only [B, hr] using hideal q
          have hB0 : Ideal.span ({a q₀} : Set (𝓞 L)) = B * (J q₀ : Ideal (𝓞 L)) ^ 2 := hideal q₀
          calc Ideal.span ({a q * x ^ 2} : Set (𝓞 L))
              = Ideal.span ({a q} : Set (𝓞 L)) * Ideal.span ({x ^ 2} : Set (𝓞 L)) := by
                rw [Ideal.span_singleton_mul_span_singleton]
            _ = B * (Ideal.span ({x ^ 2} : Set (𝓞 L)) * (J q : Ideal (𝓞 L)) ^ 2) := by
                rw [hB1]; ring
            _ = B * (Ideal.span ({z ^ 2} : Set (𝓞 L)) * (J q₀ : Ideal (𝓞 L)) ^ 2) := by
                rw [hsq]
            _ = Ideal.span ({a q₀} : Set (𝓞 L)) * Ideal.span ({z ^ 2} : Set (𝓞 L)) := by
                rw [hB0]; ring
            _ = Ideal.span ({a q₀ * z ^ 2} : Set (𝓞 L)) := by
                rw [Ideal.span_singleton_mul_span_singleton]
        obtain ⟨u, hu⟩ := Ideal.span_singleton_eq_span_singleton.mp hspan_sq
        refine ⟨u⁻¹, ?_⟩
        dsimp only [img]
        rw [← haq q, ← haq q₀]
        have hxL : (x : L) ≠ 0 := NumberField.RingOfIntegers.coe_ne_zero_iff.mpr hx
        have hzL : (z : L) ≠ 0 := NumberField.RingOfIntegers.coe_ne_zero_iff.mpr hz
        have haq0L : (a q₀ : L) ≠ 0 := NumberField.RingOfIntegers.coe_ne_zero_iff.mpr (ha q₀)
        have hu_eq : (a q : L) * (x : L) ^ 2 * (u : L) = (a q₀ : L) * (z : L) ^ 2 := by
          have := congr_arg (algebraMap (𝓞 L) L) hu
          simpa using this
        have huL : (u : L) ≠ 0 := NumberField.RingOfIntegers.coe_ne_zero_iff.mpr u.ne_zero
        have hratio : (a q : L) * (a q₀ : L)⁻¹ = (u : L)⁻¹ * ((z : L) / (x : L)) ^ 2 := by
          field_simp [hxL, hzL, haq0L, huL]
          linear_combination hu_eq
        rw [mkSq, mkSq, ← QuotientGroup.mk_inv, ← QuotientGroup.mk_mul, QuotientGroup.eq]
        refine ⟨Units.mk0 ((z : L) / (x : L)) (div_ne_zero hzL hxL), ?_⟩
        ext
        simp only [powMonoidHom_apply, Units.val_mul, Units.val_inv_eq_inv_val,
          Units.val_pow_eq_pow_val, Units.val_mk0, Units.coe_map, hratio]
        have hu_inv : (algebraMap (𝓞 L) L) (u⁻¹ : (𝓞 L)ˣ) = ((algebraMap (𝓞 L) L) (u : (𝓞 L)ˣ))⁻¹ := by
          apply mul_right_cancel₀ huL
          rw [← map_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, map_one, inv_mul_cancel₀ huL]
        symm
        change ((algebraMap (𝓞 L) L) (u⁻¹ : (𝓞 L)ˣ))⁻¹ * (((algebraMap (𝓞 L) L) (u : (𝓞 L)ˣ))⁻¹ * ((z : L) / (x : L)) ^ 2) =
            ((z : L) / (x : L)) ^ 2
        rw [hu_inv, inv_inv, ← mul_assoc, mul_inv_cancel₀ huL, one_mul]
      have hfin_range : Finite (Set.range img) := Set.Finite.to_subtype (hUfin.subset himg_sub)
      exact Finite.of_injective (Set.rangeFactorization img)
        (fun x₁ x₂ h => himg_inj (congr_arg Subtype.val h))
    · rw [not_nonempty_iff] at hne
      exact Finite.of_subsingleton
  exact Finite.of_injective (fun q : {q : Lˣ ⧸ sqSubgroup L // ∀ v ∉ S, evenValQuot v q} =>
      (⟨φ q, ⟨q, rfl⟩⟩ : Σ y : (S → Bool) × ClassGroup (𝓞 L), {q // φ q = y}))
    (fun a b h => by
      obtain ⟨h1, h2⟩ := Sigma.mk.inj_iff.mp h
      have hcast : ∀ (y₁ y₂ : (S → Bool) × ClassGroup (𝓞 L)) (hy : y₁ = y₂)
          (s₁ : {q // φ q = y₁}) (s₂ : {q // φ q = y₂}), s₁ ≍ s₂ → s₁.1 = s₂.1 := by
        rintro y _ rfl s₁ s₂ hs; exact congr_arg Subtype.val (eq_of_heq hs)
      exact hcast (φ a) (φ b) h1 ⟨a, rfl⟩ ⟨b, rfl⟩ h2)

end FiniteSelmer

section WeakMordellWeil

/-- Weak Mordell-Weil for a split integral short Weierstrass curve over a number field `L`. -/
private lemma finite_quot_two_split_integral {L : Type*} [Field L] [NumberField L]
    (E : WeierstrassCurve.Affine L) (e₁ e₂ e₃ : 𝓞 L)
    (ha₁ : E.a₁ = 0) (ha₂ : E.a₂ = 0) (ha₃ : E.a₃ = 0)
    (hsum : (e₁ : L) + (e₂ : L) + (e₃ : L) = 0)
    (ha₄ : E.a₄ = (e₁ : L) * (e₂ : L) + (e₁ : L) * (e₃ : L) + (e₂ : L) * (e₃ : L))
    (ha₆ : E.a₆ = -((e₁ : L) * (e₂ : L) * (e₃ : L)))
    (h12 : (e₁ : L) ≠ (e₂ : L)) (h13 : (e₁ : L) ≠ (e₃ : L)) (h23 : (e₂ : L) ≠ (e₃ : L)) :
    Finite (E.Point ⧸ (nsmulAddMonoidHom (α := E.Point) 2).range) := by
  let D : 𝓞 L := (e₁ - e₂) * (e₁ - e₃) * (e₂ - e₃)
  have hD0 : D ≠ 0 := by
    intro h0
    have hDL : (D : L) = 0 := by rw [h0]; exact map_zero (algebraMap (𝓞 L) L)
    simp only [D, map_mul, map_sub] at hDL
    rcases mul_eq_zero.mp hDL with h | h
    · rcases mul_eq_zero.mp h with h' | h'
      · exact h12 (sub_eq_zero.mp h')
      · exact h13 (sub_eq_zero.mp h')
    · exact h23 (sub_eq_zero.mp h)
  have hI0 : Ideal.span ({D} : Set (𝓞 L)) ≠ ⊥ := mt Ideal.span_singleton_eq_bot.mp hD0
  -- Finite set `S` of primes dividing `D`.
  let S : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 L)) :=
    (UniqueFactorizationMonoid.normalizedFactors (Ideal.span ({D} : Set (𝓞 L)))).toFinset.attach.image
      fun ⟨P, hP⟩ =>
        have hPm := Multiset.mem_toFinset.mp hP
        have hPirr := UniqueFactorizationMonoid.irreducible_of_normalized_factor P hPm
        ⟨P, Ideal.isPrime_of_prime (UniqueFactorizationMonoid.irreducible_iff_prime.mp hPirr),
          hPirr.ne_zero⟩
  have hv_D_one : ∀ v : IsDedekindDomain.HeightOneSpectrum (𝓞 L), v ∉ S →
      v.valuation L (D : L) = 1 := by
    intro v hvS
    rw [IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap,
      IsDedekindDomain.HeightOneSpectrum.intValuation_eq_one_iff]
    intro hmem
    apply hvS
    have hle : Ideal.span ({D} : Set (𝓞 L)) ≤ v.asIdeal :=
      Ideal.span_singleton_le_iff_mem _ |>.mpr hmem
    have hmem_nf : v.asIdeal ∈ UniqueFactorizationMonoid.normalizedFactors (Ideal.span ({D} : Set (𝓞 L))) := by
      rw [← Ideal.prod_normalizedFactors_eq_self hI0] at hle
      obtain ⟨Q, hQm, hQle⟩ := v.isPrime.multiset_prod_le.mp hle
      have hQirr := UniqueFactorizationMonoid.irreducible_of_normalized_factor Q hQm
      have hQpr : Q.IsPrime := Ideal.isPrime_of_prime (UniqueFactorizationMonoid.irreducible_iff_prime.mp hQirr)
      have hQmax : Q.IsMaximal := hQpr.isMaximal hQirr.ne_zero
      have hveq : v.asIdeal = Q := (hQmax.eq_of_le v.isPrime.ne_top hQle).symm
      rwa [hveq]
    refine Finset.mem_image.mpr ⟨⟨v.asIdeal, Multiset.mem_toFinset.mpr hmem_nf⟩,
      Finset.mem_attach _ _, IsDedekindDomain.HeightOneSpectrum.ext rfl⟩
  have h_even_descent : ∀ (e_a e_b e_c : 𝓞 L)
      (hsum' : (e_a : L) + (e_b : L) + (e_c : L) = 0)
      (ha₄' : E.a₄ = (e_a : L) * (e_b : L) + (e_a : L) * (e_c : L) + (e_b : L) * (e_c : L))
      (ha₆' : E.a₆ = -((e_a : L) * (e_b : L) * (e_c : L)))
      (hab : (e_a : L) ≠ (e_b : L)) (hac : (e_a : L) ≠ (e_c : L))
      (hdvd_ab : (e_a - e_b) ∣ D) (hdvd_ac : (e_a - e_c) ∣ D)
      (P : E.Point) (v : IsDedekindDomain.HeightOneSpectrum (𝓞 L)), v ∉ S →
      evenValQuot v (Additive.toMul (descentMap E e_a e_b e_c ha₁ ha₂ ha₃ hsum' ha₄' ha₆' hab hac P)) := by
    intro e_a e_b e_c hsum' ha₄' ha₆' hab hac hdvd_ab hdvd_ac P v hvS
    have hvD : v.valuation L (D : L) = 1 := hv_D_one v hvS
    have hv_unit : ∀ t : 𝓞 L, t ∣ D → v.valuation L (t : L) = 1 := by
      rintro t ⟨s, hs⟩
      have h1 : v.valuation L (t : L) * v.valuation L (s : L) = 1 := by
        rw [← map_mul, ← map_mul, ← hs]; exact hvD
      have htle : v.valuation L (t : L) ≤ 1 := by
        rw [IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap]
        exact v.intValuation_le_one t
      have hsle : v.valuation L (s : L) ≤ 1 := by
        rw [IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap]
        exact v.intValuation_le_one s
      by_contra hne
      have hlt : v.valuation L (t : L) < 1 := lt_of_le_of_ne htle hne
      have hprod_lt : v.valuation L (t : L) * v.valuation L (s : L) < 1 := by
        calc v.valuation L (t : L) * v.valuation L (s : L)
            ≤ v.valuation L (t : L) * 1 := mul_le_mul' le_rfl hsle
          _ = v.valuation L (t : L) := mul_one _
          _ < 1 := hlt
      exact hprod_lt.ne h1
    have hv_ab : v.valuation L ((e_a : L) - (e_b : L)) = 1 := by
      simpa using hv_unit (e_a - e_b) hdvd_ab
    have hv_ac : v.valuation L ((e_a : L) - (e_c : L)) = 1 := by
      simpa using hv_unit (e_a - e_c) hdvd_ac
    cases P with
    | zero => exact ⟨0, by simp⟩
    | some x y h =>
      simp only [descentMap, AddMonoidHom.coe_mk, ZeroHom.coe_mk, toMul_ofMul]
      by_cases hx : x = (e_a : L)
      · rw [dif_pos hx]
        refine ⟨0, ?_⟩
        simp [map_mul, hv_ab, hv_ac]
      · rw [dif_neg hx]
        show evenValAt v (Units.mk0 (x - (e_a : L)) (sub_ne_zero.mpr hx))
        have hy2 : y ^ 2 = (x - (e_a : L)) * (x - (e_b : L)) * (x - (e_c : L)) := by
          have := (E.equation_iff x y).mp h.1
          rw [ha₁, ha₂, ha₃, ha₄', ha₆'] at this
          linear_combination this + x ^ 2 * hsum'
        have hve_le : ∀ t : 𝓞 L, v.valuation L (t : L) ≤ 1 := fun t => by
          rw [IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap]; exact v.intValuation_le_one t
        rcases le_or_gt (v.valuation L x) 1 with hvx | hvx
        · -- `v(x) ≤ 1`
          have hvxa_le : v.valuation L (x - (e_a : L)) ≤ 1 :=
            le_trans ((v.valuation L).map_sub x _) (max_le hvx (hve_le e_a))
          rcases eq_or_lt_of_le hvxa_le with h1 | hlt
          · exact ⟨0, by simp [h1]⟩
          · -- `v(x - e_a) < 1`, so `v(x - e_b) = v(e_a - e_b) = 1` and `v(x - e_c) = 1`.
            have hvxb : v.valuation L (x - (e_b : L)) = 1 := by
              have hsub : x - (e_b : L) = (x - (e_a : L)) + ((e_a : L) - (e_b : L)) := by ring
              rw [hsub, Valuation.map_add_eq_of_lt_right _ (by rw [hv_ab]; exact hlt), hv_ab]
            have hvxc : v.valuation L (x - (e_c : L)) = 1 := by
              have hsub : x - (e_c : L) = (x - (e_a : L)) + ((e_a : L) - (e_c : L)) := by ring
              rw [hsub, Valuation.map_add_eq_of_lt_right _ (by rw [hv_ac]; exact hlt), hv_ac]
            have hvy2 : v.valuation L y ^ 2 = v.valuation L (x - (e_a : L)) := by
              rw [← map_pow, hy2, map_mul, map_mul, hvxb, hvxc, mul_one, mul_one]
            have hvy0 : v.valuation L y ≠ 0 := by
              intro h0; rw [h0, zero_pow (by norm_num)] at hvy2
              exact ((v.valuation L).ne_zero_iff.mpr (sub_ne_zero.mpr hx)) hvy2.symm
            obtain ⟨m, hm⟩ := WithZero.ne_zero_iff_exists.mp hvy0
            refine ⟨Multiplicative.toAdd m, ?_⟩
            rw [Units.val_mk0, ← hvy2, ← hm]
            change (WithZero.exp (Multiplicative.toAdd m)) ^ 2 = WithZero.exp (2 * Multiplicative.toAdd m)
            rw [← WithZero.exp_nsmul]; simp
        · -- `v(x) > 1`, so `v(x - e_i) = v(x)` and `2 v(y) = 3 v(x)`.
          have hvxe : ∀ t : 𝓞 L, v.valuation L (x - (t : L)) = v.valuation L x := fun t =>
            Valuation.map_sub_eq_of_lt_left _ (lt_of_le_of_lt (hve_le t) hvx)
          have hvy2 : v.valuation L y ^ 2 = v.valuation L x ^ 3 := by
            rw [← map_pow, hy2, map_mul, map_mul, hvxe e_a, hvxe e_b, hvxe e_c, pow_succ, sq]
          have hvx0 : v.valuation L x ≠ 0 := (ne_of_gt (lt_trans zero_lt_one hvx))
          have hvy0 : v.valuation L y ≠ 0 := by
            intro h0; rw [h0, zero_pow (by norm_num)] at hvy2
            exact pow_ne_zero 3 hvx0 hvy2.symm
          obtain ⟨mx, hmx⟩ := WithZero.ne_zero_iff_exists.mp hvx0
          obtain ⟨my, hmy⟩ := WithZero.ne_zero_iff_exists.mp hvy0
          have h23 : 2 * Multiplicative.toAdd my = 3 * Multiplicative.toAdd mx := by
            have heq : WithZero.exp (2 * Multiplicative.toAdd my) =
                WithZero.exp (3 * Multiplicative.toAdd mx) := by
              have h1 : (WithZero.exp (Multiplicative.toAdd my)) ^ 2 =
                  (WithZero.exp (Multiplicative.toAdd mx)) ^ 3 := by
                change (my : WithZero (Multiplicative ℤ)) ^ 2 = (mx : WithZero (Multiplicative ℤ)) ^ 3
                rw [hmy, hmx, hvy2]
              simpa [← WithZero.exp_nsmul] using h1
            exact WithZero.exp_injective heq
          refine ⟨Multiplicative.toAdd my - Multiplicative.toAdd mx, ?_⟩
          rw [Units.val_mk0, hvxe e_a, ← hmx]
          change WithZero.exp (Multiplicative.toAdd mx) =
            WithZero.exp (2 * (Multiplicative.toAdd my - Multiplicative.toAdd mx))
          congr 1; linarith
  -- Combine `δ₁` and `δ₂` into a homomorphism into `L(S, 2) × L(S, 2)`.
  let δ₁ := descentMap E (e₁ : L) (e₂ : L) (e₃ : L) ha₁ ha₂ ha₃ hsum ha₄ ha₆ h12 h13
  let δ₂ := descentMap E (e₂ : L) (e₁ : L) (e₃ : L) ha₁ ha₂ ha₃
    (by linear_combination hsum) (by rw [ha₄]; ring) (by rw [ha₆]; ring) h12.symm h23
  let Sel := {q : Lˣ ⧸ sqSubgroup L // ∀ v ∉ S, evenValQuot v q}
  let Φ : E.Point ⧸ (nsmulAddMonoidHom (α := E.Point) 2).range → Sel × Sel :=
    Quotient.lift
      (fun P =>
        (⟨Additive.toMul (δ₁ P), h_even_descent e₁ e₂ e₃ hsum ha₄ ha₆ h12 h13
            ⟨(e₁ - e₃) * (e₂ - e₃), by simp only [D]; ring⟩
            ⟨(e₁ - e₂) * (e₂ - e₃), by simp only [D]; ring⟩ P⟩,
         ⟨Additive.toMul (δ₂ P), h_even_descent e₂ e₁ e₃ (by linear_combination hsum)
            (by rw [ha₄]; ring) (by rw [ha₆]; ring) h12.symm h23
            ⟨-(e₁ - e₃) * (e₂ - e₃), by simp only [D]; ring⟩
            ⟨(e₁ - e₂) * (e₁ - e₃), by simp only [D]; ring⟩ P⟩))
      (by
        intro P₁ P₂ hrel
        change QuotientAddGroup.leftRel (nsmulAddMonoidHom (α := E.Point) 2).range P₁ P₂ at hrel
        rw [QuotientAddGroup.leftRel_apply] at hrel
        obtain ⟨R, hR⟩ := hrel
        have hP2 : P₂ = P₁ + 2 • R := by
          have : 2 • R = -P₁ + P₂ := hR
          rw [this]; abel
        have h2z : ∀ (f : E.Point →+ Additive (Lˣ ⧸ sqSubgroup L)), Additive.toMul (f (2 • R)) = 1 := by
          intro f
          rw [map_nsmul, two_nsmul, toMul_add]
          induction (Additive.toMul (f R)) using QuotientGroup.induction_on with
          | H u => exact sqSubgroup_mk_mul_self u
        ext
        · change Additive.toMul (δ₁ P₁) = Additive.toMul (δ₁ P₂)
          rw [hP2, map_add, toMul_add, h2z δ₁, mul_one]
        · change Additive.toMul (δ₂ P₁) = Additive.toMul (δ₂ P₂)
          rw [hP2, map_add, toMul_add, h2z δ₂, mul_one])
  have hΦ_inj : Function.Injective Φ := by
    intro q₁ q₂ h12'
    induction q₁ using QuotientAddGroup.induction_on with
    | H P₁ =>
      induction q₂ using QuotientAddGroup.induction_on with
      | H P₂ =>
        rw [QuotientAddGroup.eq]
        have h1eq : Additive.toMul (δ₁ P₁) = Additive.toMul (δ₁ P₂) :=
          congr_arg (fun p => p.1.1) h12'
        have h2eq : Additive.toMul (δ₂ P₁) = Additive.toMul (δ₂ P₂) :=
          congr_arg (fun p => p.2.1) h12'
        have hk1 : δ₁ (-P₁ + P₂) = 0 := by
          apply Additive.toMul.injective
          rw [map_add, map_neg, toMul_add, toMul_neg, h1eq, inv_mul_cancel]; rfl
        have hk2 : δ₂ (-P₁ + P₂) = 0 := by
          apply Additive.toMul.injective
          rw [map_add, map_neg, toMul_add, toMul_neg, h2eq, inv_mul_cancel]; rfl
        exact mem_two_range_of_ker_descent E (e₁ : L) (e₂ : L) (e₃ : L) ha₁ ha₂ ha₃ hsum ha₄ ha₆
          h12 h13 h23 (-P₁ + P₂) hk1 hk2
  have : Finite Sel := finite_selmer_subgroup S
  exact Finite.of_injective Φ hΦ_inj

/-- Full Weak Mordell-Weil Theorem for any elliptic curve over any number field `K`. -/
private lemma weak_mordell_weil {K : Type*} [Field K] [NumberField K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic] :
    Finite (E.Point ⧸ (nsmulAddMonoidHom (α := E.Point) 2).range) := by
  -- Step 1: Put `E` in short normal form over `K`.
  let _ : Invertible (2 : K) := invertibleOfNonzero (by norm_num)
  let _ : Invertible (3 : K) := invertibleOfNonzero (by norm_num)
  let E₁ : WeierstrassCurve.Affine K := E.toShortNF • E
  have : E₁.IsShortNF := E.toShortNF_spec
  have : E₁.IsElliptic := inferInstance
  refine finite_quot_two_of_addEquiv (variableChangeAddEquiv E.toShortNF E).symm ?_
  -- Step 2: Pass to the splitting field `L` of `f(X) = X³ + E₁.a₄ X + E₁.a₆`.
  let f : K[X] := Polynomial.X ^ 3 + Polynomial.C E₁.a₄ * Polynomial.X + Polynomial.C E₁.a₆
  let L := f.SplittingField
  have : FiniteDimensional K L := inferInstance
  have : Algebra.IsSeparable K L := inferInstance
  have : IsGalois K L := {}
  have : IsScalarTower ℚ K L := IsScalarTower.of_algebraMap_eq fun q => by
    rw [← RingHom.comp_apply]
    exact congr_fun (congr_arg DFunLike.coe
      (Subsingleton.elim (algebraMap ℚ L) ((algebraMap K L).comp (algebraMap ℚ K)))) q
  have : FiniteDimensional ℚ L := Module.Finite.trans K L
  have : NumberField L := {}
  have hbc : E₁.baseChange K = E₁ := WeierstrassCurve.map_id E₁
  change Finite (E₁.Point ⧸ (nsmulAddMonoidHom (α := E₁.Point) 2).range)
  rw [← hbc]
  refine finite_quot_two_of_galois (K := K) (L := L) E₁ ?_
  -- Step 3: Extract the three roots `r₁, r₂, r₃ ∈ L` of `f.map (algebraMap K L)`.
  let fL : L[X] := f.map (algebraMap K L)
  have hf_deg_lt : (Polynomial.C E₁.a₄ * Polynomial.X + Polynomial.C E₁.a₆).degree <
      (Polynomial.X ^ 3 : K[X]).degree := by
    rw [Polynomial.degree_X_pow]
    refine lt_of_le_of_lt (Polynomial.degree_add_le _ _) (max_lt ?_ ?_)
    · exact lt_of_le_of_lt (Polynomial.degree_mul_le _ _)
        (lt_of_le_of_lt (add_le_add Polynomial.degree_C_le Polynomial.degree_X_le) (by decide))
    · exact lt_of_le_of_lt Polynomial.degree_C_le (by decide)
  have hf_monic : f.Monic := by
    simp only [f, add_assoc]
    exact (Polynomial.monic_X_pow 3).add_of_left hf_deg_lt
  have hfL_monic : fL.Monic := hf_monic.map (algebraMap K L)
  have hfL_deg : fL.natDegree = 3 := by
    change (f.map (algebraMap K L)).natDegree = 3
    rw [hf_monic.natDegree_map]
    simp only [f, add_assoc]
    rw [Polynomial.natDegree_add_eq_left_of_degree_lt hf_deg_lt, Polynomial.natDegree_X_pow]
  have hfL_splits : fL.Splits := Polynomial.SplittingField.splits f
  have hcard : fL.roots.card = 3 := by
    rw [Polynomial.Splits.natDegree_eq_card_roots hfL_splits] at hfL_deg
    exact hfL_deg
  obtain ⟨r₁, r₂, r₃, hroots⟩ : ∃ r₁ r₂ r₃ : L, fL.roots = {r₁, r₂, r₃} := by
    obtain ⟨l, hl⟩ := Quotient.exists_rep fL.roots
    have hlen : l.length = 3 := by simpa [← hl] using hcard
    match l, hlen with
    | [r₁, r₂, r₃], _ => exact ⟨r₁, r₂, r₃, by rw [← hl]; rfl⟩
  have hfL_prod : fL = (Polynomial.X - Polynomial.C r₁) * (Polynomial.X - Polynomial.C r₂) *
      (Polynomial.X - Polynomial.C r₃) := by
    have h := hfL_splits.eq_prod_roots_of_monic hfL_monic
    rw [hroots] at h
    simpa [mul_assoc] using h
  have hfL_expand : fL = Polynomial.X ^ 3 - Polynomial.C (r₁ + r₂ + r₃) * Polynomial.X ^ 2 +
      Polynomial.C (r₁ * r₂ + r₁ * r₃ + r₂ * r₃) * Polynomial.X -
      Polynomial.C (r₁ * r₂ * r₃) := by
    rw [hfL_prod]
    simp only [map_add, map_mul]
    ring
  have hr_sum : r₁ + r₂ + r₃ = 0 := by
    have hc2 := congr_arg (fun p : L[X] => p.coeff 2) hfL_expand
    simp only [fL, f, Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_mul,
      Polynomial.map_C, Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_X_pow,
      Polynomial.coeff_C_mul, Polynomial.coeff_X, Polynomial.coeff_C] at hc2
    norm_num at hc2
    linear_combination hc2
  have hr_a₄ : (E₁.baseChange L).a₄ = r₁ * r₂ + r₁ * r₃ + r₂ * r₃ := by
    have hc1 := congr_arg (fun p : L[X] => p.coeff 1) hfL_expand
    simp only [fL, f, Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_mul,
      Polynomial.map_C, Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_X_pow,
      Polynomial.coeff_C_mul, Polynomial.coeff_X, Polynomial.coeff_C] at hc1
    norm_num at hc1
    exact hc1
  have hr_a₆ : (E₁.baseChange L).a₆ = -(r₁ * r₂ * r₃) := by
    have hc0 := congr_arg (fun p : L[X] => p.coeff 0) hfL_expand
    simp only [fL, f, Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_mul,
      Polynomial.map_C, Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_X_pow,
      Polynomial.coeff_C_mul, Polynomial.coeff_X, Polynomial.coeff_C] at hc0
    norm_num at hc0
    exact hc0
  have hΔ_ne : (E₁.baseChange L).Δ ≠ 0 := by
    change (E₁.map (algebraMap K L)).Δ ≠ 0
    rw [WeierstrassCurve.map_Δ]
    exact (map_ne_zero (algebraMap K L)).mpr (E₁.coe_Δ' ▸ E₁.Δ'.ne_zero)
  have hΔ_eq : (E₁.baseChange L).Δ = 16 * ((r₁ - r₂) * (r₁ - r₃) * (r₂ - r₃)) ^ 2 := by
    have ha1L : (E₁.baseChange L).a₁ = 0 := by simp
    have ha2L : (E₁.baseChange L).a₂ = 0 := by simp
    have ha3L : (E₁.baseChange L).a₃ = 0 := by simp
    have hr3_eq : r₃ = -(r₁ + r₂) := by linear_combination hr_sum
    rw [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
      WeierstrassCurve.b₈, ha1L, ha2L, ha3L, hr_a₄, hr_a₆, hr3_eq]
    ring
  have hr12 : r₁ ≠ r₂ := by
    intro h; apply hΔ_ne; rw [hΔ_eq, h, sub_self, zero_mul, zero_mul, zero_pow (by norm_num), mul_zero]
  have hr13 : r₁ ≠ r₃ := by
    intro h; apply hΔ_ne; rw [hΔ_eq, h, sub_self, mul_zero, zero_mul, zero_pow (by norm_num), mul_zero]
  have hr23 : r₂ ≠ r₃ := by
    intro h; apply hΔ_ne; rw [hΔ_eq, h, sub_self, mul_zero, zero_pow (by norm_num), mul_zero]
  -- Step 4: Scale by `d ∈ 𝓞 L` (`d ≠ 0`) so `d² * r_i ∈ 𝓞 L`.
  obtain ⟨a₁, ⟨b₁, hb₁⟩, h₁⟩ := IsLocalization.exists_mk'_eq (nonZeroDivisors (𝓞 L)) r₁
  obtain ⟨a₂, ⟨b₂, hb₂⟩, h₂⟩ := IsLocalization.exists_mk'_eq (nonZeroDivisors (𝓞 L)) r₂
  obtain ⟨a₃, ⟨b₃, hb₃⟩, h₃⟩ := IsLocalization.exists_mk'_eq (nonZeroDivisors (𝓞 L)) r₃
  let d : 𝓞 L := b₁ * b₂ * b₃
  have hd0 : d ≠ 0 := mul_ne_zero (mul_ne_zero (mem_nonZeroDivisors_iff_ne_zero.mp hb₁)
    (mem_nonZeroDivisors_iff_ne_zero.mp hb₂)) (mem_nonZeroDivisors_iff_ne_zero.mp hb₃)
  have hdL : (d : L) ≠ 0 := NumberField.RingOfIntegers.coe_ne_zero_iff.mpr hd0
  have hd_r1 : (d : L) * r₁ = ((a₁ * b₂ * b₃ : 𝓞 L) : L) := by
    have hsp : (b₁ : L) * r₁ = (a₁ : L) := by
      rw [← h₁]; exact IsLocalization.mk'_spec' L a₁ ⟨b₁, hb₁⟩
    simp only [d, map_mul]; linear_combination (b₂ : L) * (b₃ : L) * hsp
  have hd_r2 : (d : L) * r₂ = ((b₁ * a₂ * b₃ : 𝓞 L) : L) := by
    have hsp : (b₂ : L) * r₂ = (a₂ : L) := by
      rw [← h₂]; exact IsLocalization.mk'_spec' L a₂ ⟨b₂, hb₂⟩
    simp only [d, map_mul]; linear_combination (b₁ : L) * (b₃ : L) * hsp
  have hd_r3 : (d : L) * r₃ = ((b₁ * b₂ * a₃ : 𝓞 L) : L) := by
    have hsp : (b₃ : L) * r₃ = (a₃ : L) := by
      rw [← h₃]; exact IsLocalization.mk'_spec' L a₃ ⟨b₃, hb₃⟩
    simp only [d, map_mul]; linear_combination (b₁ : L) * (b₂ : L) * hsp
  let C : WeierstrassCurve.VariableChange L := ⟨Units.mk0 (d : L)⁻¹ (inv_ne_zero hdL), 0, 0, 0⟩
  let E₂ : WeierstrassCurve.Affine L := C • (E₁.baseChange L)
  let e₁ : 𝓞 L := d * (a₁ * b₂ * b₃)
  let e₂ : 𝓞 L := d * (b₁ * a₂ * b₃)
  let e₃ : 𝓞 L := d * (b₁ * b₂ * a₃)
  have he₁ : (e₁ : L) = (d : L) ^ 2 * r₁ := by simp only [e₁, map_mul, ← hd_r1]; ring
  have he₂ : (e₂ : L) = (d : L) ^ 2 * r₂ := by simp only [e₂, map_mul, ← hd_r2]; ring
  have he₃ : (e₃ : L) = (d : L) ^ 2 * r₃ := by simp only [e₃, map_mul, ← hd_r3]; ring
  refine finite_quot_two_of_addEquiv (variableChangeAddEquiv C (E₁.baseChange L)).symm ?_
  refine finite_quot_two_split_integral E₂ e₁ e₂ e₃ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · simp [E₂, C, WeierstrassCurve.variableChange_def]
  · simp [E₂, C, WeierstrassCurve.variableChange_def]
  · simp [E₂, C, WeierstrassCurve.variableChange_def]
  · rw [he₁, he₂, he₃]; linear_combination (d : L) ^ 2 * hr_sum
  · simp only [E₂, C, WeierstrassCurve.variableChange_def, Units.val_inv_eq_inv_val,
      Units.val_mk0, hr_a₄, he₁, he₂, he₃]
    rw [inv_inv]
    ring
  · simp only [E₂, C, WeierstrassCurve.variableChange_def, Units.val_inv_eq_inv_val,
      Units.val_mk0, hr_a₆, he₁, he₂, he₃]
    rw [inv_inv]
    ring
  · rw [he₁, he₂]; exact fun h => hr12 (mul_left_cancel₀ (pow_ne_zero 2 hdL) h)
  · rw [he₁, he₃]; exact fun h => hr13 (mul_left_cancel₀ (pow_ne_zero 2 hdL) h)
  · rw [he₂, he₃]; exact fun h => hr23 (mul_left_cancel₀ (pow_ne_zero 2 hdL) h)

/-- **Mordell-Weil Theorem**: for any elliptic curve `E` over any number field `K`,
the Mordell-Weil group `E(K)` is a finitely generated abelian group. -/
private theorem mordell_weil_numberField (K : Type) [Field K] [NumberField K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic] :
    Module.Finite ℤ E.Point :=
  module_finite_of_finite_quot_two E (weak_mordell_weil E)

end WeakMordellWeil

end MordellWeilSub2

namespace ShaQuadraticDescentSub2

open CategoryTheory TopRep ContRepresentation ContinuousCohomology
open scoped Classical

/- ============================================================================
Section 1: Explicit 1-Cocycle / 1-Coboundary Description of H¹ and Conjugation
============================================================================ -/

section AbstractComplexH1

universe u v

variable {k : Type u} [Ring k] [TopologicalSpace k]

private noncomputable def complexD01Lift (C : CochainComplex (TopModuleCat.{v} k) ℕ) :
    C.X 0 ⟶ TopModuleCat.ker (C.d 1 2) :=
  TopModuleCat.ofHom <|
    (C.d 0 1).hom.codRestrict (C.d 1 2).hom.ker fun α => by
      rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe,
        ← ConcreteCategory.comp_apply (C.d 0 1) (C.d 1 2),
        HomologicalComplex.d_comp_d, TopModuleCat.hom_zero_apply]

/-- Explicit left homology data for the degree-1 short complex of an abstract cochain complex
in `TopModuleCat k`. Keeping the complex abstract prevents `whnf` from unfolding `TopRep`
resolutions when checking `LeftHomologyData`. -/
private noncomputable def complexH1LeftData (C : CochainComplex (TopModuleCat.{v} k) ℕ) :
    (C.sc' 0 1 2).LeftHomologyData where
  K := TopModuleCat.ker (C.d 1 2)
  H := TopModuleCat.coker (complexD01Lift C)
  i := TopModuleCat.kerι (C.d 1 2)
  π := TopModuleCat.cokerπ (complexD01Lift C)
  wi := TopModuleCat.kerι_comp _
  hi := TopModuleCat.isLimitKer _
  wπ := TopModuleCat.comp_cokerπ _
  hπ := TopModuleCat.isColimitCoker _

private noncomputable def complexH1Iso (C : CochainComplex (TopModuleCat.{v} k) ℕ) :
    C.homology 1 ≅ (complexH1LeftData C).H :=
  (C.homologyIsoSc' 0 1 2 (by simp) (by simp)).trans
    ((C.sc' 0 1 2).leftHomologyIso.symm.trans (complexH1LeftData C).leftHomologyIso)

private noncomputable def complexH1Mk (C : CochainComplex (TopModuleCat.{v} k) ℕ) :
    (C.d 1 2).hom.ker →+ C.homology 1 :=
  (CategoryStruct.comp (complexH1LeftData C).π (complexH1Iso C).inv).hom.toAddMonoidHom

private noncomputable def complexCocycleMap {C₁ C₂ : CochainComplex (TopModuleCat.{v} k) ℕ}
    (F : C₁ ⟶ C₂) (σ : (C₁.d 1 2).hom.ker) : (C₂.d 1 2).hom.ker :=
  ⟨(F.f 1).hom σ.1, by
    rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe,
      ← ConcreteCategory.comp_apply (F.f 1) (C₂.d 1 2),
      F.comm 1 2, ConcreteCategory.comp_apply]
    have hσ : (C₁.d 1 2).hom σ.1 = 0 := σ.2
    change (F.f 2).hom ((C₁.d 1 2).hom σ.1) = 0
    rw [hσ, map_zero]⟩

private lemma complexH1Mk_surjective (C : CochainComplex (TopModuleCat.{v} k) ℕ) :
    Function.Surjective (complexH1Mk C) := by
  intro x
  obtain ⟨σ, hσ⟩ := TopModuleCat.cokerπ_surjective (complexD01Lift C) ((complexH1Iso C).hom x)
  refine ⟨σ, ?_⟩
  change (complexH1Iso C).inv.hom ((TopModuleCat.cokerπ (complexD01Lift C)).hom σ) = x
  rw [hσ]
  exact congrArg (fun f : C.homology 1 ⟶ C.homology 1 => f.hom x) (complexH1Iso C).hom_inv_id

private lemma complexH1Mk_eq_zero_iff (C : CochainComplex (TopModuleCat.{v} k) ℕ)
    (σ : (C.d 1 2).hom.ker) :
    complexH1Mk C σ = 0 ↔ ∃ α : C.X 0, (C.d 0 1).hom α = σ.1 := by
  have hinj : Function.Injective (complexH1Iso C).inv.hom := by
    intro x y hxy
    have h1 := congrArg (complexH1Iso C).hom.hom hxy
    have h2 : CategoryStruct.comp (complexH1Iso C).inv (complexH1Iso C).hom = 𝟙 _ :=
      (complexH1Iso C).inv_hom_id
    simpa [← ConcreteCategory.comp_apply, h2] using h1
  change (complexH1Iso C).inv.hom ((complexH1LeftData C).π.hom σ) = 0 ↔ _
  rw [show (0 : C.homology 1) = (complexH1Iso C).inv.hom 0 from (map_zero _).symm, hinj.eq_iff]
  change (TopModuleCat.cokerπ (complexD01Lift C)).hom σ = 0 ↔ _
  have hmk : (TopModuleCat.cokerπ (complexD01Lift C)).hom σ = 0 ↔
      σ ∈ (complexD01Lift C).hom.toLinearMap.range :=
    Submodule.Quotient.mk_eq_zero _
  rw [hmk, LinearMap.mem_range]
  constructor
  · rintro ⟨α, hα⟩
    exact ⟨α, congrArg Subtype.val hα⟩
  · rintro ⟨α, hα⟩
    exact ⟨α, Subtype.ext hα⟩

private lemma complexH1Mk_map {C₁ C₂ : CochainComplex (TopModuleCat.{v} k) ℕ}
    (F : C₁ ⟶ C₂) (σ : (C₁.d 1 2).hom.ker) :
    (HomologicalComplex.homologyMap F 1).hom (complexH1Mk C₁ σ) =
      complexH1Mk C₂ (complexCocycleMap F σ) := by
  let S₁ := C₁.sc' 0 1 2
  let S₂ := C₂.sc' 0 1 2
  let ψ : S₁ ⟶ S₂ := (HomologicalComplex.shortComplexFunctor' _ _ 0 1 2).map F
  let γ := ShortComplex.leftHomologyMapData ψ (complexH1LeftData C₁) (complexH1LeftData C₂)
  have hcomm_hom :
      CategoryStruct.comp (HomologicalComplex.homologyMap F 1) (complexH1Iso C₂).hom =
        CategoryStruct.comp (complexH1Iso C₁).hom γ.φH := by
    have h1 :
        CategoryStruct.comp (HomologicalComplex.homologyMap F 1)
          (C₂.homologyIsoSc' 0 1 2 (by simp) (by simp)).hom =
        CategoryStruct.comp (C₁.homologyIsoSc' 0 1 2 (by simp) (by simp)).hom
          (ShortComplex.homologyMap ψ) := by
      rw [← cancel_epi (C₁.homologyπ 1)]
      rw [← Category.assoc, HomologicalComplex.homologyπ_naturality, Category.assoc,
        HomologicalComplex.π_homologyIsoSc'_hom, ← Category.assoc,
        HomologicalComplex.π_homologyIsoSc'_hom_assoc]
      have hc : CategoryStruct.comp (HomologicalComplex.cyclesMap F 1)
          (C₂.cyclesIsoSc' 0 1 2 (by simp) (by simp)).hom =
          CategoryStruct.comp (C₁.cyclesIsoSc' 0 1 2 (by simp) (by simp)).hom
            (ShortComplex.cyclesMap ψ) := by
        rw [← cancel_mono S₂.iCycles, Category.assoc, Category.assoc, ShortComplex.cyclesMap_i]
        have hi₁ : CategoryStruct.comp (C₁.cyclesIsoSc' 0 1 2 (by simp) (by simp)).hom
            S₁.iCycles = C₁.iCycles 1 :=
          HomologicalComplex.cyclesIsoSc'_hom_iCycles C₁ 0 1 2 (by simp) (by simp)
        have hi₂ : CategoryStruct.comp (C₂.cyclesIsoSc' 0 1 2 (by simp) (by simp)).hom
            S₂.iCycles = C₂.iCycles 1 :=
          HomologicalComplex.cyclesIsoSc'_hom_iCycles C₂ 0 1 2 (by simp) (by simp)
        rw [hi₂, ← Category.assoc, hi₁]
        exact HomologicalComplex.cyclesMap_i F 1
      rw [← Category.assoc, hc, Category.assoc, ← ShortComplex.homologyπ_naturality, Category.assoc]
    have h2 : CategoryStruct.comp (ShortComplex.homologyMap ψ) S₂.leftHomologyIso.inv =
        CategoryStruct.comp S₁.leftHomologyIso.inv (ShortComplex.leftHomologyMap ψ) :=
      (ShortComplex.leftHomologyIso_inv_naturality ψ).symm
    have hiso1 : (complexH1Iso C₁).hom =
        CategoryStruct.comp (C₁.homologyIsoSc' 0 1 2 (by simp) (by simp)).hom
          (CategoryStruct.comp S₁.leftHomologyIso.inv (complexH1LeftData C₁).leftHomologyIso.hom) := by
      simp [complexH1Iso, S₁]
    have hiso2 : (complexH1Iso C₂).hom =
        CategoryStruct.comp (C₂.homologyIsoSc' 0 1 2 (by simp) (by simp)).hom
          (CategoryStruct.comp S₂.leftHomologyIso.inv (complexH1LeftData C₂).leftHomologyIso.hom) := by
      simp [complexH1Iso, S₂]
    rw [hiso1, hiso2]
    calc
      CategoryStruct.comp (HomologicalComplex.homologyMap F 1)
          (CategoryStruct.comp (C₂.homologyIsoSc' 0 1 2 (by simp) (by simp)).hom
            (CategoryStruct.comp S₂.leftHomologyIso.inv (complexH1LeftData C₂).leftHomologyIso.hom))
          = CategoryStruct.comp
              (CategoryStruct.comp (HomologicalComplex.homologyMap F 1)
                (C₂.homologyIsoSc' 0 1 2 (by simp) (by simp)).hom)
              (CategoryStruct.comp S₂.leftHomologyIso.inv (complexH1LeftData C₂).leftHomologyIso.hom) := by
              simp [Category.assoc]
      _ = CategoryStruct.comp (C₁.homologyIsoSc' 0 1 2 (by simp) (by simp)).hom
            (CategoryStruct.comp
              (CategoryStruct.comp (ShortComplex.homologyMap ψ) S₂.leftHomologyIso.inv)
              (complexH1LeftData C₂).leftHomologyIso.hom) := by
              rw [h1, Category.assoc, Category.assoc]
      _ = CategoryStruct.comp (C₁.homologyIsoSc' 0 1 2 (by simp) (by simp)).hom
            (CategoryStruct.comp S₁.leftHomologyIso.inv
              (CategoryStruct.comp (ShortComplex.leftHomologyMap ψ)
                (complexH1LeftData C₂).leftHomologyIso.hom)) := by
              rw [h2, Category.assoc]
      _ = CategoryStruct.comp
            (CategoryStruct.comp (C₁.homologyIsoSc' 0 1 2 (by simp) (by simp)).hom
              (CategoryStruct.comp S₁.leftHomologyIso.inv
                (complexH1LeftData C₁).leftHomologyIso.hom)) γ.φH := by
              rw [γ.leftHomologyMap_comm]
              simp [Category.assoc]
  have hπ_comm :
      CategoryStruct.comp (complexH1LeftData C₁).π
        (CategoryStruct.comp (complexH1Iso C₁).inv (HomologicalComplex.homologyMap F 1)) =
        CategoryStruct.comp γ.φK
          (CategoryStruct.comp (complexH1LeftData C₂).π (complexH1Iso C₂).inv) := by
    have hinv : CategoryStruct.comp (complexH1Iso C₁).inv (HomologicalComplex.homologyMap F 1) =
        CategoryStruct.comp γ.φH (complexH1Iso C₂).inv := by
      rw [Iso.inv_comp_eq, ← Category.assoc, ← hcomm_hom, Category.assoc, Iso.hom_inv_id,
        Category.comp_id]
    rw [hinv, ← Category.assoc, γ.commπ, Category.assoc]
  have hval := congrArg (fun m : (complexH1LeftData C₁).K ⟶ C₂.homology 1 => m.hom σ) hπ_comm
  have hφK_val : ((γ.φK).hom σ).1 = (F.f 1).hom σ.1 :=
    congrArg (fun m : (complexH1LeftData C₁).K ⟶ S₂.X₂ => m.hom σ) γ.commi
  have hφK_eq : (γ.φK).hom σ = complexCocycleMap F σ := Subtype.ext hφK_val
  change (HomologicalComplex.homologyMap F 1).hom
      ((complexH1Iso C₁).inv.hom ((complexH1LeftData C₁).π.hom σ)) =
    (complexH1Iso C₂).inv.hom ((complexH1LeftData C₂).π.hom (complexCocycleMap F σ))
  rw [← hφK_eq]
  exact hval

end AbstractComplexH1

section ContCohomologyH1

universe u v

variable {k : Type u} [Ring k] [TopologicalSpace k]
variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

private noncomputable def h1Mk (A : TopRep k G) :
    ((homogeneousCochains A).d 1 2).hom.ker →+ continuousCohomology 1 A :=
  complexH1Mk (homogeneousCochains A)

private lemma h1Mk_surjective (A : TopRep k G) : Function.Surjective (h1Mk A) :=
  complexH1Mk_surjective (homogeneousCochains A)

private lemma h1Mk_eq_zero_iff (A : TopRep k G)
    (σ : ((homogeneousCochains A).d 1 2).hom.ker) :
    h1Mk A σ = 0 ↔
      ∃ α : (homogeneousCochains A).X 0, ((homogeneousCochains A).d 0 1).hom α = σ.1 :=
  complexH1Mk_eq_zero_iff (homogeneousCochains A) σ

private lemma map_h1Mk {H : Type v} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    {A : TopRep k G} {B : TopRep k H} (φ : H →ₜ* G) (f : res φ A ⟶ B)
    (σ : ((homogeneousCochains A).d 1 2).hom.ker) :
    (ContinuousCohomology.map φ f 1).hom (h1Mk A σ) =
      h1Mk B (complexCocycleMap (cochainsMap φ f) σ) :=
  complexH1Mk_map (cochainsMap φ f) σ

private def cochain0Mk (A : TopRep k G) (f : C(G, A))
    (hf : f ∈ (resolutionX A 1).ρ.invariants) : (homogeneousCochains A).X 0 :=
  (⟨f, hf⟩ : (resolutionX A 1).ρ.invariants)

private def cochain1Mk (A : TopRep k G) (f : C(G, C(G, A)))
    (hf : f ∈ (resolutionX A 2).ρ.invariants) : (homogeneousCochains A).X 1 :=
  (⟨f, hf⟩ : (resolutionX A 2).ρ.invariants)

private lemma cochain0_invariant (A : TopRep k G)
    (α : (homogeneousCochains A).X 0) (g x : G) :
    A.ρ g (α.1 (g⁻¹ * x)) = α.1 x := by
  have h := DFunLike.ext_iff.1 (α.2 g) x
  simpa [ContRepresentation.coind₁_apply_apply] using h

private lemma cochain0_apply (A : TopRep k G)
    (α : (homogeneousCochains A).X 0) (g : G) :
    α.1 g = A.ρ g (α.1 1) := by
  simpa using (cochain0_invariant A α g g).symm

private lemma cochain1_invariant (A : TopRep k G)
    (σ : (homogeneousCochains A).X 1) (g x y : G) :
    A.ρ g (σ.1 (g⁻¹ * x) (g⁻¹ * y)) = σ.1 x y := by
  have h := DFunLike.ext_iff.1 (DFunLike.ext_iff.1 (σ.2 g) x) y
  simpa [ContRepresentation.coind₁_apply_apply] using h

private lemma d01_apply (A : TopRep k G)
    (α : (homogeneousCochains A).X 0) (g₁ g₂ : G) :
    (((homogeneousCochains A).d 0 1).hom α).1 g₁ g₂ = α.1 g₂ - α.1 g₁ := by
  rw [homogeneousCochains.d_apply]
  simp [TopRep.d_succ, TopRep.d_zero, TopRep.hom_sub, ContIntertwiningMap.sub_apply]

private lemma d12_apply (A : TopRep k G)
    (σ : (homogeneousCochains A).X 1) (g₀ g₁ g₂ : G) :
    (((homogeneousCochains A).d 1 2).hom σ).1 g₀ g₁ g₂ =
      σ.1 g₁ g₂ - (σ.1 g₀ g₂ - σ.1 g₀ g₁) := by
  rw [homogeneousCochains.d_apply]
  simp [TopRep.d_succ, TopRep.d_zero, TopRep.hom_sub, ContIntertwiningMap.sub_apply]

private lemma cocycle1_add (A : TopRep k G)
    (σ : ((homogeneousCochains A).d 1 2).hom.ker) (g₀ g₁ g₂ : G) :
    σ.1.1 g₀ g₁ + σ.1.1 g₁ g₂ = σ.1.1 g₀ g₂ := by
  have h0 : (((homogeneousCochains A).d 1 2).hom σ.1).1 g₀ g₁ g₂ = 0 := by
    have hσ : ((homogeneousCochains A).d 1 2).hom σ.1 = 0 := σ.2
    rw [hσ]; rfl
  rw [d12_apply] at h0
  have h1 : σ.1.1 g₁ g₂ = σ.1.1 g₀ g₂ - σ.1.1 g₀ g₁ := sub_eq_zero.mp h0
  rw [h1, add_sub_cancel]

/-- Continuous conjugation homomorphism `g ↦ γ * g * γ⁻¹`. -/
private def conjHom (γ : G) : G →ₜ* G where
  toFun g := γ * g * γ⁻¹
  map_one' := by simp
  map_mul' a b := by group
  continuous_toFun := (continuous_const.mul continuous_id).mul continuous_const

/-- Intertwining action `x ↦ A.ρ γ⁻¹ x` from `res (conjHom γ) A` to `A`. -/
private def actHom (A : TopRep k G) (γ : G) : res (conjHom γ) A ⟶ A :=
  TopRep.ofHom
    { toContinuousLinearMap := A.ρ γ⁻¹
      isIntertwining' := fun g => by
        ext x
        change (A.ρ γ⁻¹ * A.ρ (γ * g * γ⁻¹)) x = (A.ρ g * A.ρ γ⁻¹) x
        rw [← map_mul, ← map_mul]
        congr 2
        group }

/-- Inner conjugation induces the identity on `H¹(G, A)` whenever orbit maps `g ↦ g • x`
are continuous. -/
private lemma map_conj_eq_id (A : TopRep k G)
    (hcont : ∀ x : A, Continuous (fun g : G => A.ρ g x)) (γ : G) :
    (ContinuousCohomology.map (conjHom γ) (actHom A γ) 1).hom =
      ContinuousLinearMap.id k (continuousCohomology 1 A) := by
  ext x
  obtain ⟨σ, rfl⟩ := h1Mk_surjective A x
  rw [map_h1Mk, ContinuousLinearMap.id_apply]
  rw [← sub_eq_zero, ← map_sub, h1Mk_eq_zero_iff]
  let v₀ : A := σ.1.1 1 γ⁻¹
  let α₀ : C(G, A) := ⟨fun g => A.ρ g v₀, hcont v₀⟩
  have hα₀ : α₀ ∈ (resolutionX A 1).ρ.invariants := by
    rw [ContRepresentation.mem_invariants]
    intro g
    ext y
    change (A.ρ g * A.ρ (g⁻¹ * y)) v₀ = A.ρ y v₀
    rw [← map_mul]
    simp
  refine ⟨cochain0Mk A α₀ hα₀, ?_⟩
  refine Subtype.ext (ContinuousMap.ext fun g₁ => ContinuousMap.ext fun g₂ => ?_)
  rw [d01_apply]
  change A.ρ g₂ (σ.1.1 1 γ⁻¹) - A.ρ g₁ (σ.1.1 1 γ⁻¹) =
    A.ρ γ⁻¹ (σ.1.1 (γ * g₁ * γ⁻¹) (γ * g₂ * γ⁻¹)) - σ.1.1 g₁ g₂
  have hinv_γ : A.ρ γ⁻¹ (σ.1.1 (γ * g₁ * γ⁻¹) (γ * g₂ * γ⁻¹)) =
      σ.1.1 (g₁ * γ⁻¹) (g₂ * γ⁻¹) := by
    have h := cochain1_invariant A σ.1 γ⁻¹ (g₁ * γ⁻¹) (g₂ * γ⁻¹)
    simpa [mul_assoc] using h
  have hinv₁ : A.ρ g₁ (σ.1.1 1 γ⁻¹) = σ.1.1 g₁ (g₁ * γ⁻¹) := by
    have h := cochain1_invariant A σ.1 g₁ g₁ (g₁ * γ⁻¹)
    simpa [mul_assoc] using h
  have hinv₂ : A.ρ g₂ (σ.1.1 1 γ⁻¹) = σ.1.1 g₂ (g₂ * γ⁻¹) := by
    have h := cochain1_invariant A σ.1 g₂ g₂ (g₂ * γ⁻¹)
    simpa [mul_assoc] using h
  rw [hinv_γ, hinv₁, hinv₂]
  have hc1 := cocycle1_add A σ g₁ (g₁ * γ⁻¹) (g₂ * γ⁻¹)
  have hc2 := cocycle1_add A σ g₁ g₂ (g₂ * γ⁻¹)
  have heq : σ.1.1 g₁ (g₁ * γ⁻¹) + σ.1.1 (g₁ * γ⁻¹) (g₂ * γ⁻¹) =
      σ.1.1 g₁ g₂ + σ.1.1 g₂ (g₂ * γ⁻¹) := hc1.trans hc2.symm
  rw [sub_eq_sub_iff_add_eq_add]
  simpa [add_comm] using heq.symm

private lemma map_eq_of_hom_eq {H : Type v} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    {A : TopRep k G} {B : TopRep k H}
    {φ₁ φ₂ : H →ₜ* G} (hφ : φ₁ = φ₂) {f₁ : res φ₁ A ⟶ B} {f₂ : res φ₂ A ⟶ B}
    (hf : ∀ x : A, f₁.hom x = f₂.hom x) :
    ContinuousCohomology.map φ₁ f₁ 1 = ContinuousCohomology.map φ₂ f₂ 1 := by
  subst hφ
  congr 1
  ext x
  exact hf x

/-- Abstract vanishing transport along a square of continuous group homomorphisms that commutes
up to inner conjugation. -/
private lemma vanish_of_conj_square
    {G₁ G₂ G₃ G₄ : Type v}
    [Group G₁] [TopologicalSpace G₁] [IsTopologicalGroup G₁]
    [Group G₂] [TopologicalSpace G₂] [IsTopologicalGroup G₂]
    [Group G₃] [TopologicalSpace G₃] [IsTopologicalGroup G₃]
    [Group G₄] [TopologicalSpace G₄] [IsTopologicalGroup G₄]
    {A : TopRep k G₁} {B : TopRep k G₂}
    (hcont : ∀ P : A, Continuous (fun g : G₁ => A.ρ g P))
    (φ_K : G₂ →ₜ* G₁) (pt : res φ_K A ⟶ B)
    (φ_w : G₄ →ₜ* G₂) (φ_v : G₃ →ₜ* G₁) (φ_ψ : G₄ →ₜ* G₃)
    (γ : G₁) (hφ_eq : φ_K.comp φ_w = ((conjHom γ).comp φ_v).comp φ_ψ)
    {x : continuousCohomology 1 A}
    (hx_v : (ContinuousCohomology.map φ_v (𝟙 _) 1).hom x = 0) :
    (ContinuousCohomology.map φ_w (𝟙 _) 1).hom
      ((ContinuousCohomology.map φ_K pt 1).hom x) = 0 := by
  let gRep : res φ_ψ (res φ_v A) ⟶ res φ_w B :=
    TopRep.ofHom
      { toContinuousLinearMap := pt.hom.toContinuousLinearMap.comp (A.ρ γ)
        isIntertwining' := fun σ => by
          ext P
          change pt.hom (A.ρ γ (A.ρ (φ_v (φ_ψ σ)) P)) =
            B.ρ (φ_w σ) (pt.hom (A.ρ γ P))
          rw [← TopRep.hom_comm_apply pt (φ_w σ)]
          congr 1
          change (A.ρ γ * A.ρ (φ_v (φ_ψ σ))) P = (A.ρ (φ_K (φ_w σ)) * A.ρ γ) P
          rw [← map_mul, ← map_mul]
          have hconj : φ_K (φ_w σ) = γ * φ_v (φ_ψ σ) * γ⁻¹ :=
            congrArg (fun m => m σ) hφ_eq
          rw [hconj]
          congr 2
          group }
  have hmaps :
      CategoryStruct.comp (ContinuousCohomology.map φ_K pt 1)
        (ContinuousCohomology.map φ_w (𝟙 _) 1) =
      CategoryStruct.comp (ContinuousCohomology.map (conjHom γ) (actHom A γ) 1)
        (CategoryStruct.comp (ContinuousCohomology.map φ_v (𝟙 _) 1)
          (ContinuousCohomology.map φ_ψ gRep 1)) := by
    rw [← ContinuousCohomology.map_comp, ← Category.assoc, ← ContinuousCohomology.map_comp,
      ← ContinuousCohomology.map_comp]
    refine map_eq_of_hom_eq hφ_eq fun P => ?_
    change pt.hom P = pt.hom ((A.ρ γ * A.ρ γ⁻¹) P)
    rw [← map_mul]
    simp
  have happ := congrArg (fun m : continuousCohomology 1 A ⟶ _ => m.hom x) hmaps
  change (CategoryStruct.comp (ContinuousCohomology.map φ_K pt 1)
    (ContinuousCohomology.map φ_w (𝟙 _) 1)).hom x = 0
  rw [happ]
  change (ContinuousCohomology.map φ_ψ gRep 1).hom
    ((ContinuousCohomology.map φ_v (𝟙 _) 1).hom
      ((ContinuousCohomology.map (conjHom γ) (actHom A γ) 1).hom x)) = 0
  rw [map_conj_eq_id A hcont γ, ContinuousLinearMap.id_apply, hx_v, map_zero]

end ContCohomologyH1

/- ============================================================================
Section 2: Galois Representations, Place Embeddings, and Sha Restriction
============================================================================ -/

section GaloisAndPlaces

open NumberField IsDedekindDomain

private lemma isGalois_algClosure (K : Type*) [Field K] [CharZero K] :
    IsGalois K (AlgebraicClosure K) := by
  have : Algebra.IsAlgebraic K (AlgebraicClosure K) := AlgebraicClosure.isAlgebraic K
  have hnorm : Normal K (AlgebraicClosure K) :=
    { toIsAlgebraic := this
      splits' := fun _ => IsAlgClosed.splits _ }
  exact { to_isSeparable := inferInstance, to_normal := hnorm }

/-- Every orbit map `g ↦ g • P` of `W.galoisRepresentation` is continuous (locally constant). -/
private lemma continuous_galoisAction {K : Type*} [Field K] [CharZero K]
    (W : WeierstrassCurve.Affine K) (P : W.galoisRepresentation) :
    Continuous (fun g : Field.absoluteGaloisGroup K => W.galoisRepresentation.ρ g P) := by
  refine IsLocallyConstant.continuous ?_
  change IsLocallyConstant (fun g : Field.absoluteGaloisGroup K =>
    WeierstrassCurve.Affine.Point.map (W' := W) g.toAlgHom P)
  cases P with
  | zero =>
    have hconst : (fun g : Field.absoluteGaloisGroup K =>
        WeierstrassCurve.Affine.Point.map (W' := W) g.toAlgHom
          (0 : (W.baseChange (AlgebraicClosure K)).Point)) =
        fun _ => (0 : (W.baseChange (AlgebraicClosure K)).Point) := by
      ext g; exact WeierstrassCurve.Affine.Point.map_zero _
    change IsLocallyConstant (fun g : Field.absoluteGaloisGroup K =>
      WeierstrassCurve.Affine.Point.map (W' := W) g.toAlgHom
        (0 : (W.baseChange (AlgebraicClosure K)).Point))
    rw [hconst]
    exact IsLocallyConstant.const _
  | some x y hxy =>
    have : IsGalois K (AlgebraicClosure K) := isGalois_algClosure K
    let L : IntermediateField K (AlgebraicClosure K) :=
      IntermediateField.adjoin K ({x, y} : Set _)
    have hfin : FiniteDimensional K L := by
      have : Algebra.IsAlgebraic K (AlgebraicClosure K) := AlgebraicClosure.isAlgebraic K
      exact IntermediateField.finiteDimensional_adjoin fun z _ =>
        Algebra.IsIntegral.isIntegral z
    let S : Set (Field.absoluteGaloisGroup K) := (L.fixingSubgroup : Set Gal(AlgebraicClosure K/K))
    have hopen : IsOpen S := (InfiniteGalois.isOpen_iff_finite L).mpr hfin
    rw [IsLocallyConstant.iff_eventually_eq]
    intro g₀
    have hmem : g₀ ∈ (fun g => g₀ * g) '' S := ⟨1, L.fixingSubgroup.one_mem, mul_one g₀⟩
    have hopen' : IsOpen ((fun g => g₀ * g) '' S) := (Homeomorph.mulLeft g₀).isOpenMap _ hopen
    filter_upwards [hopen'.mem_nhds hmem] with g hg
    rcases hg with ⟨h, hh, rfl⟩
    have hx : h.toAlgHom x = x := hh ⟨x, IntermediateField.subset_adjoin K _ (by simp)⟩
    have hy : h.toAlgHom y = y := hh ⟨y, IntermediateField.subset_adjoin K _ (by simp)⟩
    simp [WeierstrassCurve.Affine.Point.map_some, hx, hy]

/-- Underlying algebraic-closure embedding chosen by `Field.absoluteGaloisGroup.map f`. -/
private noncomputable def mapLift {K L : Type*} [Field K] [Field L] (f : K →+* L) :
    AlgebraicClosure K →+* AlgebraicClosure L :=
  letI : Algebra K L := f.toAlgebra
  (IsAlgClosed.lift (R := K) (S := AlgebraicClosure K) (M := AlgebraicClosure L)).toRingHom

private lemma mapLift_algebraMap {K L : Type*} [Field K] [Field L] (f : K →+* L) (k : K) :
    mapLift f (algebraMap K (AlgebraicClosure K) k) =
      algebraMap L (AlgebraicClosure L) (f k) := by
  let : Algebra K L := f.toAlgebra
  exact (IsAlgClosed.lift (R := K) (S := AlgebraicClosure K) (M := AlgebraicClosure L)).commutes k

private lemma map_commutes {K L : Type*} [Field K] [Field L] (f : K →+* L)
    (σ : Field.absoluteGaloisGroup L) (x : AlgebraicClosure K) :
    mapLift f ((Field.absoluteGaloisGroup.map f σ).toAlgHom x) = σ.toAlgHom (mapLift f x) := by
  let : Algebra K L := f.toAlgebra
  let g : AlgebraicClosure K →ₐ[K] AlgebraicClosure L := IsAlgClosed.lift
  let : Algebra (AlgebraicClosure K) (AlgebraicClosure L) := g.toAlgebra
  exact (σ.restrictScalarsHom K).restrictNormal_commutes (AlgebraicClosure K) x

/-- Any `K`-linear embedding `AlgebraicClosure K →ₐ[K] AlgebraicClosure M` has the same range as
any other such embedding, so they differ by precomposition with an automorphism in `G_K`. -/
private lemma exists_aut_comp_eq {K M : Type*} [Field K] [Field M]
    [Algebra K M] (e₁ e₂ : AlgebraicClosure K →ₐ[K] AlgebraicClosure M) :
    ∃ γ : Field.absoluteGaloisGroup K, ∀ x, e₂ x = e₁ (γ.toAlgHom x) := by
  have hrange : ∀ (e e' : AlgebraicClosure K →ₐ[K] AlgebraicClosure M) (y : AlgebraicClosure K),
      e' y ∈ Set.range e := by
    intro e e' y
    have hy : IsIntegral K y := Algebra.IsIntegral.isIntegral y
    let p := minpoly K y
    have hp0 : p ≠ 0 := minpoly.ne_zero hy
    have hsp : (p.map (algebraMap K (AlgebraicClosure K))).Splits := IsAlgClosed.splits _
    have hroots := hsp.roots_map_of_injective (i := e.toRingHom) e.injective
    have hcomp : e.toRingHom.comp (algebraMap K (AlgebraicClosure K)) =
        algebraMap K (AlgebraicClosure M) := e.comp_algebraMap
    rw [Polynomial.map_map, hcomp] at hroots
    have hroot : Polynomial.IsRoot (p.map (algebraMap K (AlgebraicClosure M))) (e' y) := by
      rw [Polynomial.IsRoot.def, Polynomial.eval_map, ← Polynomial.aeval_def,
        Polynomial.aeval_algHom_apply, minpoly.aeval, map_zero]
    have hmem : e' y ∈ (p.map (algebraMap K (AlgebraicClosure M))).roots :=
      (Polynomial.mem_roots (Polynomial.map_ne_zero hp0)).mpr hroot
    rw [hroots, Multiset.mem_map] at hmem
    rcases hmem with ⟨r, _, hr⟩
    exact ⟨r, hr⟩
  choose γfun hγfun using fun y => hrange e₁ e₂ y
  have he₁_inj : Function.Injective e₁ := e₁.injective
  have he₂_inj : Function.Injective e₂ := e₂.injective
  have hγ_inj : Function.Injective γfun := fun a b hab =>
    he₂_inj (by rw [← hγfun a, ← hγfun b, hab])
  have hγ_surj : Function.Surjective γfun := by
    intro x
    obtain ⟨y, hy⟩ := hrange e₂ e₁ x
    exact ⟨y, he₁_inj (by rw [hγfun y, hy])⟩
  let γ : Field.absoluteGaloisGroup K :=
    AlgEquiv.ofBijective
      { toFun := γfun
        map_one' := he₁_inj (by rw [hγfun, map_one, map_one])
        map_mul' := fun a b => he₁_inj (by rw [hγfun, map_mul, map_mul, hγfun, hγfun])
        map_zero' := he₁_inj (by rw [hγfun, map_zero, map_zero])
        map_add' := fun a b => he₁_inj (by rw [hγfun, map_add, map_add, hγfun, hγfun])
        commutes' := fun r => he₁_inj (by rw [hγfun, e₂.commutes, e₁.commutes]) }
      ⟨hγ_inj, hγ_surj⟩
  exact ⟨γ, fun x => (hγfun x).symm⟩

/-- Functoriality of `Field.absoluteGaloisGroup.map` up to inner conjugation. -/
private lemma galois_map_comp_conj {K L M : Type*} [Field K] [Field L] [Field M]
    (f : K →+* L) (h : L →+* M) :
    ∃ γ : Field.absoluteGaloisGroup K,
      (Field.absoluteGaloisGroup.map f).comp (Field.absoluteGaloisGroup.map h) =
        (conjHom γ).comp (Field.absoluteGaloisGroup.map (h.comp f)) := by
  let : Algebra K M := (h.comp f).toAlgebra
  let e₁ : AlgebraicClosure K →ₐ[K] AlgebraicClosure M :=
    { toRingHom := (mapLift h).comp (mapLift f)
      commutes' := fun k => by
        change mapLift h (mapLift f (algebraMap K (AlgebraicClosure K) k)) =
          algebraMap M (AlgebraicClosure M) (h (f k))
        rw [mapLift_algebraMap, mapLift_algebraMap] }
  let e₂ : AlgebraicClosure K →ₐ[K] AlgebraicClosure M :=
    { toRingHom := mapLift (h.comp f)
      commutes' := fun k => by
        change mapLift (h.comp f) (algebraMap K (AlgebraicClosure K) k) =
          algebraMap M (AlgebraicClosure M) (h (f k))
        exact mapLift_algebraMap (h.comp f) k }
  obtain ⟨γ, hγ⟩ := exists_aut_comp_eq e₁ e₂
  refine ⟨γ, ?_⟩
  ext σ
  apply AlgEquiv.ext
  intro x
  have h1 : ∀ y, e₁ (γ.toAlgHom ((Field.absoluteGaloisGroup.map (h.comp f) σ).toAlgHom y)) =
      e₁ ((Field.absoluteGaloisGroup.map f (Field.absoluteGaloisGroup.map h σ)).toAlgHom
        (γ.toAlgHom y)) := by
    intro y
    rw [← hγ]
    change mapLift (h.comp f) ((Field.absoluteGaloisGroup.map (h.comp f) σ).toAlgHom y) =
      mapLift h (mapLift f ((Field.absoluteGaloisGroup.map f
        (Field.absoluteGaloisGroup.map h σ)).toAlgHom (γ.toAlgHom y)))
    rw [map_commutes, map_commutes, map_commutes]
    exact congrArg σ.toAlgHom (hγ y)
  have h2 := e₁.injective (h1 (γ⁻¹.toAlgHom x))
  have hγinv : γ.toAlgHom (γ⁻¹.toAlgHom x) = x := AlgEquiv.apply_symm_apply γ x
  change (Field.absoluteGaloisGroup.map f (Field.absoluteGaloisGroup.map h σ)).toAlgHom x =
    (γ * Field.absoluteGaloisGroup.map (h.comp f) σ * γ⁻¹).toAlgHom x
  simp only [Field.absoluteGaloisGroup.mul_toAlgHom, AlgHom.comp_apply]
  rw [hγinv] at h2
  exact h2.symm

/-- For a number field `K`, `mapLift (algebraMap ℚ K)` is an isomorphism
`AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure K`. -/
private noncomputable def algClosureEquiv (K : Type) [Field K] [NumberField K] :
    AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure K := by
  let e : AlgebraicClosure ℚ →ₐ[ℚ] AlgebraicClosure K :=
    { toRingHom := mapLift (algebraMap ℚ K)
      commutes' := fun q => by
        have hsub : (mapLift (algebraMap ℚ K)).comp (algebraMap ℚ (AlgebraicClosure ℚ)) =
            algebraMap ℚ (AlgebraicClosure K) := Subsingleton.elim _ _
        exact congrArg (fun f : ℚ →+* AlgebraicClosure K => f q) hsub }
  have hsurj : Function.Surjective e := by
    intro y
    have : Algebra.IsAlgebraic ℚ K := Algebra.IsAlgebraic.of_finite ℚ K
    have : Algebra.IsAlgebraic K (AlgebraicClosure K) := AlgebraicClosure.isAlgebraic K
    have : Algebra.IsAlgebraic ℚ (AlgebraicClosure K) :=
      Algebra.IsAlgebraic.trans ℚ K (AlgebraicClosure K)
    have hy : IsIntegral ℚ y := Algebra.IsIntegral.isIntegral y
    let p := minpoly ℚ y
    have hp0 : p ≠ 0 := minpoly.ne_zero hy
    have hsp : (p.map (algebraMap ℚ (AlgebraicClosure ℚ))).Splits := IsAlgClosed.splits _
    have hroots := hsp.roots_map_of_injective (i := e.toRingHom) e.injective
    have hcomp : e.toRingHom.comp (algebraMap ℚ (AlgebraicClosure ℚ)) =
        algebraMap ℚ (AlgebraicClosure K) := e.comp_algebraMap
    rw [Polynomial.map_map, hcomp] at hroots
    have hroot : Polynomial.IsRoot (p.map (algebraMap ℚ (AlgebraicClosure K))) y := by
      rw [Polynomial.IsRoot.def, Polynomial.eval_map, ← Polynomial.aeval_def]
      exact minpoly.aeval ℚ y
    have hmem : y ∈ (p.map (algebraMap ℚ (AlgebraicClosure K))).roots :=
      (Polynomial.mem_roots (Polynomial.map_ne_zero hp0)).mpr hroot
    rw [hroots, Multiset.mem_map] at hmem
    rcases hmem with ⟨r, _, hr⟩
    exact ⟨r, hr⟩
  exact AlgEquiv.ofBijective e ⟨e.injective, hsurj⟩

private lemma algClosureEquiv_commutes (K : Type) [Field K] [NumberField K]
    (σ : Field.absoluteGaloisGroup K) (x : AlgebraicClosure ℚ) :
    algClosureEquiv K ((Field.absoluteGaloisGroup.map (algebraMap ℚ K) σ).toAlgHom x) =
      σ.toAlgHom (algClosureEquiv K x) :=
  map_commutes (algebraMap ℚ K) σ x

/-- Cast equivalence of nonsingular points along an equality of affine Weierstrass curves. -/
private noncomputable def pointCast {F : Type*} [Field F]
    {W₁ W₂ : WeierstrassCurve.Affine F} (h : W₁ = W₂) :
    W₁.Point ≃+ W₂.Point := by
  subst h; exact AddEquiv.refl _

private lemma pointCast_zero {F : Type*} [Field F] {W₁ W₂ : WeierstrassCurve.Affine F}
    (h : W₁ = W₂) : pointCast h 0 = 0 := by subst h; rfl

private lemma pointCast_some {F : Type*} [Field F] {W₁ W₂ : WeierstrassCurve.Affine F}
    (h : W₁ = W₂) (x y : F) (hxy : W₁.Nonsingular x y) :
    pointCast h (.some x y hxy) = .some x y (h ▸ hxy) := by subst h; rfl

private lemma baseChange_eq_baseChange (E : WeierstrassCurve.Affine ℚ)
    (K : Type) [Field K] [NumberField K] :
    E.baseChange (AlgebraicClosure K) =
      (E.baseChange K).toAffine.baseChange (AlgebraicClosure K) := by
  ext <;> simp [WeierstrassCurve.Affine.baseChange, WeierstrassCurve.baseChange,
    WeierstrassCurve.map, IsScalarTower.algebraMap_apply ℚ K (AlgebraicClosure K)]

/-- `G_K`-equivariant isomorphism between `res φ_K E.galoisRepresentation` and
`(E.baseChange K).toAffine.galoisRepresentation`. -/
private noncomputable def galoisRepIso (E : WeierstrassCurve.Affine ℚ)
    (K : Type) [Field K] [NumberField K] :
    res (Field.absoluteGaloisGroup.map (algebraMap ℚ K)) E.galoisRepresentation ≅
      (E.baseChange K).toAffine.galoisRepresentation := by
  let e := algClosureEquiv K
  let hW := baseChange_eq_baseChange E K
  let toAddEquiv : (E.baseChange (AlgebraicClosure ℚ)).Point ≃+
      ((E.baseChange K).toAffine.baseChange (AlgebraicClosure K)).Point :=
    { toFun := fun P => pointCast hW (WeierstrassCurve.Affine.Point.map (W' := E) e.toAlgHom P)
      invFun := fun Q =>
        WeierstrassCurve.Affine.Point.map (W' := E) e.symm.toAlgHom ((pointCast hW).symm Q)
      left_inv := fun P => by
        dsimp only
        rw [AddEquiv.symm_apply_apply, WeierstrassCurve.Affine.Point.map_map]
        have h2 : e.symm.toAlgHom.comp e.toAlgHom = AlgHom.id ℚ (AlgebraicClosure ℚ) := by
          ext x; simp
        rw [h2, WeierstrassCurve.Affine.Point.map_id']
      right_inv := fun Q => by
        dsimp only
        rw [WeierstrassCurve.Affine.Point.map_map]
        have h2 : e.toAlgHom.comp e.symm.toAlgHom = AlgHom.id ℚ (AlgebraicClosure K) := by
          ext x; simp
        rw [h2, WeierstrassCurve.Affine.Point.map_id', AddEquiv.apply_symm_apply]
      map_add' := fun P Q => by simp }
  have hintertwine : ∀ (σ : Field.absoluteGaloisGroup K) (P : E.galoisRepresentation.V),
      toAddEquiv (E.galoisRepresentation.ρ
        (Field.absoluteGaloisGroup.map (algebraMap ℚ K) σ) P) =
      (E.baseChange K).toAffine.galoisRepresentation.ρ σ (toAddEquiv P) := by
    intro σ P
    cases P with
    | zero =>
      change pointCast hW (WeierstrassCurve.Affine.Point.map (W' := E) e.toAlgHom
        (WeierstrassCurve.Affine.Point.map (W' := E)
          (Field.absoluteGaloisGroup.map (algebraMap ℚ K) σ).toAlgHom 0)) =
        WeierstrassCurve.Affine.Point.map (W' := (E.baseChange K).toAffine) σ.toAlgHom
          (pointCast hW (WeierstrassCurve.Affine.Point.map (W' := E) e.toAlgHom 0))
      simp [pointCast_zero, WeierstrassCurve.Affine.Point.map_zero]
    | some x y hxy =>
      change pointCast hW (.some (e ((Field.absoluteGaloisGroup.map (algebraMap ℚ K) σ).toAlgHom x))
          (e ((Field.absoluteGaloisGroup.map (algebraMap ℚ K) σ).toAlgHom y)) _) =
        .some (σ.toAlgHom (e x)) (σ.toAlgHom (e y)) _
      refine (pointCast_some hW _ _ _).trans ?_
      congr 1
      · exact algClosureEquiv_commutes K σ x
      · exact algClosureEquiv_commutes K σ y
  letI : TopologicalSpace (E.baseChange (AlgebraicClosure ℚ)).Point := ⊥
  letI : DiscreteTopology (E.baseChange (AlgebraicClosure ℚ)).Point := ⟨rfl⟩
  letI : TopologicalSpace ((E.baseChange K).toAffine.baseChange (AlgebraicClosure K)).Point := ⊥
  letI : DiscreteTopology ((E.baseChange K).toAffine.baseChange (AlgebraicClosure K)).Point := ⟨rfl⟩
  let homCLM : (E.baseChange (AlgebraicClosure ℚ)).Point →L[ℤ]
      ((E.baseChange K).toAffine.baseChange (AlgebraicClosure K)).Point :=
    { toLinearMap := toAddEquiv.toAddMonoidHom.toIntLinearMap
      cont := continuous_of_discreteTopology }
  let invCLM : ((E.baseChange K).toAffine.baseChange (AlgebraicClosure K)).Point →L[ℤ]
      (E.baseChange (AlgebraicClosure ℚ)).Point :=
    { toLinearMap := toAddEquiv.symm.toAddMonoidHom.toIntLinearMap
      cont := continuous_of_discreteTopology }
  refine
    { hom := TopRep.ofHom
        { toContinuousLinearMap := homCLM
          isIntertwining' := fun σ => by ext P; exact hintertwine σ P }
      inv := TopRep.ofHom
        { toContinuousLinearMap := invCLM
          isIntertwining' := fun σ => by
            ext Q
            apply toAddEquiv.injective
            let Q' : (E.baseChange K).toAffine.galoisRepresentation := Q
            have h1 : toAddEquiv (toAddEquiv.symm
                ((E.baseChange K).toAffine.galoisRepresentation.ρ σ Q')) =
                (E.baseChange K).toAffine.galoisRepresentation.ρ σ Q' :=
              toAddEquiv.apply_symm_apply _
            have h2 := hintertwine σ (toAddEquiv.symm Q')
            have h3 : toAddEquiv (toAddEquiv.symm Q') = Q' := toAddEquiv.apply_symm_apply Q'
            rw [h3] at h2
            exact h1.trans h2.symm }
      hom_inv_id := by ext P; exact toAddEquiv.symm_apply_apply P
      inv_hom_id := by ext Q; exact toAddEquiv.apply_symm_apply Q }

/-- Every infinite place `w` of `K` receives a ring hom from an infinite place completion of `ℚ`. -/
private lemma exists_infPlace_hom (K : Type) [Field K] [NumberField K]
    (w : InfinitePlace K) :
    ∃ (v : InfinitePlace ℚ), Nonempty (v.Completion →+* w.Completion) := by
  let v : InfinitePlace ℚ := NumberField.InfinitePlace.mk (Rat.castHom ℂ)
  have hv : v.IsReal := by
    rw [NumberField.InfinitePlace.isReal_iff]
    ext q
    simp
  refine ⟨v, ?_⟩
  by_cases hw : w.IsReal
  · exact ⟨(NumberField.InfinitePlace.Completion.ringEquivRealOfIsReal hw).symm.toRingHom.comp
      (NumberField.InfinitePlace.Completion.ringEquivRealOfIsReal hv).toRingHom⟩
  · have hwc : w.IsComplex := NumberField.InfinitePlace.not_isReal_iff_isComplex.mp hw
    exact ⟨(NumberField.InfinitePlace.Completion.ringEquivComplexOfIsComplex hwc).symm.toRingHom.comp
      (Complex.ofRealHom.comp
        (NumberField.InfinitePlace.Completion.ringEquivRealOfIsReal hv).toRingHom)⟩

/-- Every finite place `w` of `K` receives a ring hom from the lying-under finite place
completion of `ℚ`. -/
private lemma exists_finPlace_hom (K : Type) [Field K] [NumberField K]
    (w : HeightOneSpectrum (𝓞 K)) :
    ∃ (v : HeightOneSpectrum (𝓞 ℚ)), Nonempty (v.adicCompletion ℚ →+* w.adicCompletion K) := by
  let iOK : 𝓞 ℚ →+* 𝓞 K := algebraMap (𝓞 ℚ) (𝓞 K)
  let I : Ideal (𝓞 ℚ) := w.asIdeal.comap iOK
  have hprime : I.IsPrime := w.isPrime.comap iOK
  let m : ℕ := Ideal.absNorm w.asIdeal
  have hm1 : 1 < m := NumberField.HeightOneSpectrum.one_lt_absNorm w
  have hm_ne : m ≠ 0 := by omega
  have hm_mem_w : (m : 𝓞 K) ∈ w.asIdeal := Ideal.absNorm_mem w.asIdeal
  have hm_mem_I : (m : 𝓞 ℚ) ∈ I := by
    show iOK (m : 𝓞 ℚ) ∈ w.asIdeal
    simpa using hm_mem_w
  have hne_bot : I ≠ ⊥ := by
    intro hbot
    rw [hbot, Ideal.mem_bot] at hm_mem_I
    exact (Nat.cast_ne_zero.mpr hm_ne) hm_mem_I
  let v : HeightOneSpectrum (𝓞 ℚ) := ⟨I, hprime, hne_bot⟩
  refine ⟨v, ?_⟩
  let f : WithVal (v.valuation ℚ) →+* WithVal (w.valuation K) :=
    (WithVal.equiv (w.valuation K)).symm.toRingHom.comp
      ((algebraMap ℚ K).comp (WithVal.equiv (v.valuation ℚ)).toRingHom)
  have hval_le_one : ∀ y : ℚ, v.valuation ℚ y ≤ 1 → w.valuation K (algebraMap ℚ K y) ≤ 1 := by
    intro y hy
    have hcop_nat : IsCoprime (y.num.natAbs : ℤ) (y.den : ℤ) :=
      Nat.isCoprime_iff_coprime.mpr y.reduced
    have hcop : IsCoprime y.num (y.den : ℤ) := by
      rcases Int.natAbs_eq y.num with h | h
      · simpa [← h] using hcop_nat
      · have h' : y.num = -(y.num.natAbs : ℤ) := by omega
        rw [h']; exact hcop_nat.neg_left
    have hden_not_v : ((y.den : ℤ) : 𝓞 ℚ) ∉ v.asIdeal := by
      intro hden_mem
      have hnum_not : ((y.num : ℤ) : 𝓞 ℚ) ∉ v.asIdeal := by
        intro hnum_mem
        rcases hcop with ⟨a, b, hab⟩
        have h1 : (1 : 𝓞 ℚ) ∈ v.asIdeal := by
          have := v.asIdeal.add_mem (v.asIdeal.mul_mem_left (a : 𝓞 ℚ) hnum_mem)
            (v.asIdeal.mul_mem_left (b : 𝓞 ℚ) hden_mem)
          have hcast : (a : 𝓞 ℚ) * ((y.num : ℤ) : 𝓞 ℚ) + (b : 𝓞 ℚ) * ((y.den : ℤ) : 𝓞 ℚ) = 1 := by
            exact_mod_cast hab
          rwa [hcast] at this
        exact v.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ h1 isUnit_one)
      have hnum_val : v.valuation ℚ (y.num : ℚ) = 1 := by
        have hcast : algebraMap (𝓞 ℚ) ℚ ((y.num : ℤ) : 𝓞 ℚ) = (y.num : ℚ) := by simp
        rw [← hcast, v.valuation_of_algebraMap]
        exact v.intValuation_eq_one_iff.mpr hnum_not
      have hden_val : v.valuation ℚ (y.den : ℚ) < 1 := by
        have hcast : algebraMap (𝓞 ℚ) ℚ ((y.den : ℤ) : 𝓞 ℚ) = (y.den : ℚ) := by simp
        rw [← hcast, v.valuation_of_algebraMap]
        exact (v.intValuation_lt_one_iff_mem _).mpr hden_mem
      have hden_pos : 0 < v.valuation ℚ (y.den : ℚ) := by
        rw [zero_lt_iff, ne_eq, Valuation.zero_iff]
        exact Nat.cast_ne_zero.mpr y.den_nz
      have hy_eq : y = (y.num : ℚ) / (y.den : ℚ) := (Rat.num_div_den y).symm
      rw [hy_eq, map_div₀, hnum_val, one_div] at hy
      have hle : 1 ≤ v.valuation ℚ (y.den : ℚ) := by
        have := mul_le_mul_of_nonneg_right hy (le_of_lt hden_pos)
        rwa [inv_mul_cancel₀ (ne_of_gt hden_pos), one_mul] at this
      exact not_lt_of_ge hle hden_val
    have hden_not_w : ((y.den : ℤ) : 𝓞 K) ∉ w.asIdeal := by
      intro hmem
      apply hden_not_v
      show iOK ((y.den : ℤ) : 𝓞 ℚ) ∈ w.asIdeal
      simpa using hmem
    have hden_w : w.valuation K (algebraMap ℚ K (y.den : ℚ)) = 1 := by
      have hcast : algebraMap (𝓞 K) K ((y.den : ℤ) : 𝓞 K) = algebraMap ℚ K (y.den : ℚ) := by
        simp
      rw [← hcast, w.valuation_of_algebraMap]
      exact w.intValuation_eq_one_iff.mpr hden_not_w
    have hnum_w : w.valuation K (algebraMap ℚ K (y.num : ℚ)) ≤ 1 := by
      have hcast : algebraMap (𝓞 K) K ((y.num : ℤ) : 𝓞 K) = algebraMap ℚ K (y.num : ℚ) := by
        simp
      rw [← hcast]
      exact w.valuation_le_one (K := K) ((y.num : ℤ) : 𝓞 K)
    have hy_eq : y = (y.num : ℚ) / (y.den : ℚ) := (Rat.num_div_den y).symm
    rw [hy_eq, map_div₀, map_div₀, hden_w, div_one]
    exact hnum_w
  have hm_val_w : w.valuation K (algebraMap ℚ K (m : ℚ)) < 1 := by
    have hcast : algebraMap (𝓞 K) K (m : 𝓞 K) = algebraMap ℚ K (m : ℚ) := by simp
    rw [← hcast, w.valuation_of_algebraMap]
    exact (w.intValuation_lt_one_iff_mem _).mpr hm_mem_w
  have hm_val_v_ne : v.valuation ℚ (m : ℚ) ≠ 0 := by
    rw [ne_eq, Valuation.zero_iff]
    exact Nat.cast_ne_zero.mpr hm_ne
  let negOne : WithZero (Multiplicative ℤ) := WithZero.coe (Multiplicative.ofAdd (-1 : ℤ))
  have hm_val_w_le : w.valuation K (algebraMap ℚ K (m : ℚ)) ≤ negOne := by
    cases hcase : w.valuation K (algebraMap ℚ K (m : ℚ)) with
    | zero => exact zero_le
    | coe a =>
      rw [hcase] at hm_val_w
      have ha : Multiplicative.toAdd a < 0 := by
        have h1 : a < 1 := WithZero.coe_lt_coe.mp hm_val_w
        exact h1
      have hle : Multiplicative.toAdd a ≤ (-1 : ℤ) := by omega
      exact WithZero.coe_le_coe.mpr hle
  have hcont : Continuous f := by
    apply continuous_of_continuousAt_zero f.toAddMonoidHom
    rw [ContinuousAt, map_zero]
    rw [(Valued.hasBasis_nhds_zero (WithVal (v.valuation ℚ)) (WithZero (Multiplicative ℤ))).tendsto_iff
      (Valued.hasBasis_nhds_zero (WithVal (w.valuation K)) (WithZero (Multiplicative ℤ)))]
    intro γ _
    let γ₀ : WithZero (Multiplicative ℤ) := MonoidWithZeroHom.ValueGroup₀.embedding γ.1
    have hγ₀_ne : γ₀ ≠ 0 := by simp [γ₀, γ.ne_zero]
    let n : ℕ := (-Multiplicative.toAdd (WithZero.unzero hγ₀_ne)).toNat + 1
    let xm : WithVal (v.valuation ℚ) := (WithVal.equiv (v.valuation ℚ)).symm (m : ℚ)
    have hxm_ne : (Valued.v (R := WithVal (v.valuation ℚ))).restrict xm ≠ 0 := by
      intro h0
      have h1 := congrArg MonoidWithZeroHom.ValueGroup₀.embedding h0
      rw [Valuation.embedding_restrict, map_zero] at h1
      exact hm_val_v_ne h1
    let δ : (MonoidWithZeroHom.ValueGroup₀ (.ofClass (Valued.v (R := WithVal (v.valuation ℚ)))))ˣ :=
      (Units.mk0 ((Valued.v (R := WithVal (v.valuation ℚ))).restrict xm) hxm_ne) ^ n
    refine ⟨δ, trivial, fun x hx => ?_⟩
    simp only [Set.mem_ofPred_eq, Valuation.restrict_lt_iff_lt_embedding] at hx ⊢
    let y : ℚ := WithVal.equiv (v.valuation ℚ) x
    have hy_lt : v.valuation ℚ y < (v.valuation ℚ (m : ℚ)) ^ n := by
      have hδ_emb : MonoidWithZeroHom.ValueGroup₀.embedding δ.1 = (v.valuation ℚ (m : ℚ)) ^ n := by
        simp only [δ, Units.val_pow_eq_pow_val, Units.val_mk0, map_pow, Valuation.embedding_restrict]
        rfl
      rw [hδ_emb] at hx
      exact hx
    have hdiv_le : v.valuation ℚ (y / (m : ℚ) ^ n) ≤ 1 := by
      rw [map_div₀, map_pow]
      have hpos : 0 < (v.valuation ℚ (m : ℚ)) ^ n := by
        rw [zero_lt_iff]
        exact pow_ne_zero n hm_val_v_ne
      rw [div_le_one₀ hpos]
      exact le_of_lt hy_lt
    have hw_div : w.valuation K (algebraMap ℚ K (y / (m : ℚ) ^ n)) ≤ 1 :=
      hval_le_one _ hdiv_le
    have hw_y : w.valuation K (algebraMap ℚ K y) ≤ negOne ^ n := by
      have hy_eq : y = (y / (m : ℚ) ^ n) * (m : ℚ) ^ n := by
        field_simp [Nat.cast_ne_zero.mpr hm_ne]
      calc
        w.valuation K (algebraMap ℚ K y)
            = w.valuation K (algebraMap ℚ K ((y / (m : ℚ) ^ n) * (m : ℚ) ^ n)) := by
              rw [← hy_eq]
        _ = w.valuation K (algebraMap ℚ K (y / (m : ℚ) ^ n)) *
              (w.valuation K (algebraMap ℚ K (m : ℚ))) ^ n := by
              rw [map_mul, map_pow, map_mul, map_pow]
        _ ≤ 1 * negOne ^ n := mul_le_mul' hw_div (pow_le_pow_left' hm_val_w_le n)
        _ = negOne ^ n := one_mul _
    have hlt_γ : negOne ^ n < γ₀ := by
      have hγ_eq : γ₀ = WithZero.coe (WithZero.unzero hγ₀_ne) := (WithZero.coe_unzero hγ₀_ne).symm
      rw [hγ_eq]
      change (WithZero.coe (Multiplicative.ofAdd (-1 : ℤ))) ^ n <
        WithZero.coe (WithZero.unzero hγ₀_ne)
      rw [← WithZero.coe_pow, WithZero.coe_lt_coe]
      change Multiplicative.toAdd (Multiplicative.ofAdd (-1 : ℤ) ^ n) <
        Multiplicative.toAdd (WithZero.unzero hγ₀_ne)
      rw [toAdd_pow, toAdd_ofAdd, nsmul_eq_mul]
      have hn_cast : (n : ℤ) = ((-Multiplicative.toAdd (WithZero.unzero hγ₀_ne)).toNat : ℤ) + 1 := by
        simp [n]
      omega
    exact lt_of_le_of_lt hw_y hlt_γ
  exact ⟨(HeightOneSpectrum.adicCompletion.equiv K w).symm.toRingHom.comp
    ((UniformSpace.Completion.mapRingHom f hcont).comp
      (HeightOneSpectrum.adicCompletion.equiv ℚ v).toRingHom)⟩

/-- Restriction homomorphism on `H¹` induced by `ℚ → K`. -/
private noncomputable def resH1 (E : WeierstrassCurve.Affine ℚ)
    (K : Type) [Field K] [NumberField K] :
    continuousCohomology 1 E.galoisRepresentation →+
      continuousCohomology 1 (E.baseChange K).toAffine.galoisRepresentation :=
  (ContinuousCohomology.map (Field.absoluteGaloisGroup.map (algebraMap ℚ K))
    (galoisRepIso E K).hom 1).hom.toAddMonoidHom

private lemma resH1_maps_tateShafarevich (E : WeierstrassCurve.Affine ℚ)
    (K : Type) [Field K] [NumberField K]
    {x : continuousCohomology 1 E.galoisRepresentation}
    (hx : x ∈ E.tateShafarevich) :
    resH1 E K x ∈ (E.baseChange K).toAffine.tateShafarevich := by
  have hvanish_of_hom :
      ∀ {L_v L_w : Type} [Field L_v] [Field L_w] [Algebra ℚ L_v] [Algebra K L_w]
        (ψ : L_v →+* L_w),
        (ContinuousCohomology.map (Field.absoluteGaloisGroup.map (algebraMap ℚ L_v)) (𝟙 _) 1).hom x = 0 →
        (ContinuousCohomology.map (Field.absoluteGaloisGroup.map (algebraMap K L_w)) (𝟙 _) 1).hom
          (resH1 E K x) = 0 := by
    intro L_v L_w _ _ _ _ ψ hx_v
    let φ_K := Field.absoluteGaloisGroup.map (algebraMap ℚ K)
    let φ_w := Field.absoluteGaloisGroup.map (algebraMap K L_w)
    let φ_v := Field.absoluteGaloisGroup.map (algebraMap ℚ L_v)
    let φ_ψ := Field.absoluteGaloisGroup.map ψ
    have hring : (algebraMap K L_w).comp (algebraMap ℚ K) = ψ.comp (algebraMap ℚ L_v) :=
      Subsingleton.elim _ _
    obtain ⟨γ₁, hγ₁⟩ := galois_map_comp_conj (algebraMap ℚ K) (algebraMap K L_w)
    obtain ⟨γ₂, hγ₂⟩ := galois_map_comp_conj (algebraMap ℚ L_v) ψ
    let γ : Field.absoluteGaloisGroup ℚ := γ₁ * γ₂⁻¹
    have hφ_eq : φ_K.comp φ_w = ((conjHom γ).comp φ_v).comp φ_ψ := by
      ext σ
      have h1 : φ_K (φ_w σ) =
          γ₁ * Field.absoluteGaloisGroup.map ((algebraMap K L_w).comp (algebraMap ℚ K)) σ * γ₁⁻¹ :=
        congrArg (fun m => m σ) hγ₁
      have h2 : φ_v (φ_ψ σ) =
          γ₂ * Field.absoluteGaloisGroup.map (ψ.comp (algebraMap ℚ L_v)) σ * γ₂⁻¹ :=
        congrArg (fun m => m σ) hγ₂
      have h3 : Field.absoluteGaloisGroup.map ((algebraMap K L_w).comp (algebraMap ℚ K)) σ =
          Field.absoluteGaloisGroup.map (ψ.comp (algebraMap ℚ L_v)) σ := by
        rw [hring]
      change φ_K (φ_w σ) = γ₁ * γ₂⁻¹ * φ_v (φ_ψ σ) * (γ₁ * γ₂⁻¹)⁻¹
      rw [h1, h3, h2]
      group
    exact vanish_of_conj_square (continuous_galoisAction E) φ_K (galoisRepIso E K).hom
      φ_w φ_v φ_ψ γ hφ_eq hx_v
  rw [WeierstrassCurve.Affine.tateShafarevich, AddSubgroup.mem_inf] at hx ⊢
  rw [ContinuousCohomology.mem_tateShafarevich, ContinuousCohomology.mem_tateShafarevich] at hx ⊢
  constructor
  · intro w
    obtain ⟨v, ⟨ψ⟩⟩ := exists_infPlace_hom K w
    exact hvanish_of_hom ψ (hx.1 v)
  · intro w
    obtain ⟨v, ⟨ψ⟩⟩ := exists_finPlace_hom K w
    exact hvanish_of_hom ψ (hx.2 v)

private noncomputable def resShaHom (E : WeierstrassCurve.Affine ℚ)
    (K : Type) [Field K] [NumberField K] :
    E.tateShafarevich →+ (E.baseChange K).toAffine.tateShafarevich where
  toFun x := ⟨resH1 E K x.1, resH1_maps_tateShafarevich E K x.2⟩
  map_zero' := Subtype.ext (map_zero _)
  map_add' _ _ := Subtype.ext (map_add _ _ _)

end GaloisAndPlaces

/- ============================================================================
Section 3: Quadratic Inflation-Restriction and Finiteness from Mordell-Weil
============================================================================ -/

section QuadraticDescent

open NumberField

/-- Every quadratic extension of `ℚ` is Galois. -/
private lemma isGalois_of_finrank_two (K : Type) [Field K] [NumberField K]
    (hdeg : Module.finrank ℚ K = 2) : IsGalois ℚ K := by
  have hnorm : Normal ℚ K :=
    { toIsAlgebraic := Algebra.IsAlgebraic.of_finite ℚ K
      splits' := fun x => by
        have hx : IsIntegral ℚ x := Algebra.IsIntegral.isIntegral x
        let p := minpoly ℚ x
        have hdeg_le : p.natDegree ≤ 2 := by
          have hd1 : p.natDegree = Module.finrank ℚ (IntermediateField.adjoin ℚ ({x} : Set K)) := by
            rw [← IntermediateField.adjoin.finrank hx]
          have hd2 : Module.finrank ℚ (IntermediateField.adjoin ℚ ({x} : Set K)) ≤
              Module.finrank ℚ K :=
            Submodule.finrank_le (IntermediateField.adjoin ℚ ({x} : Set K)).toSubmodule
          omega
        have hroot : (p.map (algebraMap ℚ K)).IsRoot x := by
          rw [Polynomial.IsRoot.def, Polynomial.eval_map, ← Polynomial.aeval_def]
          exact minpoly.aeval ℚ x
        have hdvd : (Polynomial.X - Polynomial.C x) ∣ p.map (algebraMap ℚ K) :=
          Polynomial.dvd_iff_isRoot.mpr hroot
        rcases hdvd with ⟨q, hq⟩
        have hq_deg : q.natDegree ≤ 1 := by
          have hq0 : q ≠ 0 := by
            intro h0; rw [h0, mul_zero] at hq
            exact (Polynomial.map_ne_zero (minpoly.ne_zero hx)) hq
          have hdeg_prod := Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero x) hq0
          rw [← hq, Polynomial.natDegree_map_eq_of_injective (algebraMap ℚ K).injective,
            Polynomial.natDegree_X_sub_C] at hdeg_prod
          omega
        rw [hq]
        exact (Polynomial.Splits.X_sub_C x).mul (Polynomial.Splits.of_natDegree_le_one hq_deg) }
  exact { to_isSeparable := inferInstance, to_normal := hnorm }

/-- Structure of the index-2 open normal subgroup `H = range (map (algebraMap ℚ K)) ⊆ G_ℚ`. -/
private lemma exists_quadratic_coset_rep (K : Type) [Field K] [NumberField K]
    (hdeg : Module.finrank ℚ K = 2) :
    let φ_K := Field.absoluteGaloisGroup.map (algebraMap ℚ K)
    let H : Subgroup (Field.absoluteGaloisGroup ℚ) := φ_K.toMonoidHom.range
    IsOpen (H : Set (Field.absoluteGaloisGroup ℚ)) ∧ H.Normal ∧
      ∃ τ : Field.absoluteGaloisGroup ℚ, τ ∉ H ∧ τ * τ ∈ H ∧
        ∀ g : Field.absoluteGaloisGroup ℚ, g ∈ H ∨ ∃ h ∈ H, g = τ * h := by
  have : IsGalois ℚ K := isGalois_of_finrank_two K hdeg
  have : IsGalois ℚ (AlgebraicClosure ℚ) := isGalois_algClosure ℚ
  have : Algebra.IsAlgebraic ℚ (AlgebraicClosure K) := by
    have : Algebra.IsAlgebraic ℚ K := Algebra.IsAlgebraic.of_finite ℚ K
    have : Algebra.IsAlgebraic K (AlgebraicClosure K) := AlgebraicClosure.isAlgebraic K
    exact Algebra.IsAlgebraic.trans ℚ K (AlgebraicClosure K)
  have : Normal ℚ (AlgebraicClosure K) :=
    { toIsAlgebraic := inferInstance
      splits' := fun _ => IsAlgClosed.splits _ }
  let φ_K := Field.absoluteGaloisGroup.map (algebraMap ℚ K)
  let H : Subgroup (Field.absoluteGaloisGroup ℚ) := φ_K.toMonoidHom.range
  let e := algClosureEquiv K
  let K_sub : IntermediateField ℚ (AlgebraicClosure ℚ) :=
    (e.symm.toAlgHom.comp (IsScalarTower.toAlgHom ℚ K (AlgebraicClosure K))).fieldRange
  have hK_fin : FiniteDimensional ℚ K_sub := by
    let eK : K ≃ₐ[ℚ] K_sub :=
      AlgEquiv.ofInjectiveField (e.symm.toAlgHom.comp (IsScalarTower.toAlgHom ℚ K (AlgebraicClosure K)))
    exact eK.toLinearEquiv.finiteDimensional
  have hH_eq_fix : H = K_sub.fixingSubgroup := by
    ext g
    constructor
    · rintro ⟨σ, rfl⟩
      rintro ⟨y, k, rfl⟩
      apply e.injective
      change e ((φ_K σ).toAlgHom (e.symm (algebraMap K (AlgebraicClosure K) k))) =
        e (e.symm (algebraMap K (AlgebraicClosure K) k))
      rw [algClosureEquiv_commutes, e.apply_symm_apply]
      exact σ.commutes k
    · intro hg
      let σ : Field.absoluteGaloisGroup K :=
        { toRingEquiv := (e.symm.trans (g.trans e)).toRingEquiv
          commutes' := fun k => by
            change e (g.toAlgHom (e.symm (algebraMap K (AlgebraicClosure K) k))) =
              algebraMap K (AlgebraicClosure K) k
            have hk := hg ⟨e.symm (algebraMap K (AlgebraicClosure K) k), k, rfl⟩
            change g.toAlgHom (e.symm (algebraMap K (AlgebraicClosure K) k)) =
              e.symm (algebraMap K (AlgebraicClosure K) k) at hk
            rw [hk, e.apply_symm_apply] }
      refine ⟨σ, ?_⟩
      apply AlgEquiv.ext
      intro x
      apply e.injective
      change e ((φ_K σ).toAlgHom x) = e (g.toAlgHom x)
      rw [algClosureEquiv_commutes]
      change e (g.toAlgHom (e.symm (e x))) = e (g.toAlgHom x)
      rw [e.symm_apply_apply]
  have hopen : IsOpen (H : Set (Field.absoluteGaloisGroup ℚ)) := by
    rw [hH_eq_fix]
    change IsOpen (K_sub.fixingSubgroup : Set Gal(AlgebraicClosure ℚ/ℚ))
    exact (InfiniteGalois.isOpen_iff_finite K_sub).mpr hK_fin
  let eGal : Field.absoluteGaloisGroup ℚ ≃* (AlgebraicClosure K ≃ₐ[ℚ] AlgebraicClosure K) :=
    { toFun := fun g => e.symm.trans (g.trans e)
      invFun := fun σ => e.trans (σ.trans e.symm)
      left_inv := fun g => by
        apply AlgEquiv.ext; intro x
        change e.symm (e (g.toAlgHom (e.symm (e x)))) = g.toAlgHom x
        simp
      right_inv := fun σ => by
        apply AlgEquiv.ext; intro x
        change e (e.symm (σ (e (e.symm x)))) = σ x
        simp
      map_mul' := fun g₁ g₂ => by
        apply AlgEquiv.ext; intro x
        change e ((g₁ * g₂).toAlgHom (e.symm x)) = e (g₁.toAlgHom (e.symm (e (g₂.toAlgHom (e.symm x)))))
        simp [Field.absoluteGaloisGroup.mul_toAlgHom] }
  let resGal : Field.absoluteGaloisGroup ℚ →* (K ≃ₐ[ℚ] K) :=
    (AlgEquiv.restrictNormalHom K).comp eGal.toMonoidHom
  have hker : resGal.ker = H := by
    rw [hH_eq_fix]
    ext g
    simp only [MonoidHom.mem_ker, resGal, MonoidHom.comp_apply, AlgEquiv.ext_iff]
    constructor
    · intro hg
      rintro ⟨y, k, rfl⟩
      apply e.injective
      have h1 : algebraMap K (AlgebraicClosure K) ((eGal g).restrictNormal K k) =
          algebraMap K (AlgebraicClosure K) k :=
        congrArg (algebraMap K (AlgebraicClosure K)) (hg k)
      have h2 := (eGal g).restrictNormal_commutes K k
      rw [h1] at h2
      change e (g.toAlgHom (e.symm (algebraMap K (AlgebraicClosure K) k))) =
        e (e.symm (algebraMap K (AlgebraicClosure K) k))
      rw [e.apply_symm_apply]
      exact h2.symm
    · intro hg k
      apply (algebraMap K (AlgebraicClosure K)).injective
      change algebraMap K (AlgebraicClosure K) ((eGal g).restrictNormal K k) =
        algebraMap K (AlgebraicClosure K) k
      have h2 := (eGal g).restrictNormal_commutes K k
      rw [h2]
      have hk := hg ⟨e.symm (algebraMap K (AlgebraicClosure K) k), k, rfl⟩
      change e (g.toAlgHom (e.symm (algebraMap K (AlgebraicClosure K) k))) =
        algebraMap K (AlgebraicClosure K) k
      have hk' : g.toAlgHom (e.symm (algebraMap K (AlgebraicClosure K) k)) =
          e.symm (algebraMap K (AlgebraicClosure K) k) := hk
      rw [hk', e.apply_symm_apply]
  have hnorm : H.Normal := by rw [← hker]; exact resGal.normal_ker
  have hsurj : Function.Surjective resGal :=
    (AlgEquiv.restrictNormalHom_surjective (AlgebraicClosure K)).comp eGal.surjective
  have hcard : Fintype.card (K ≃ₐ[ℚ] K) = 2 := by
    rw [← Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank ℚ K, hdeg]
  have hne : ∃ τ_K : K ≃ₐ[ℚ] K, τ_K ≠ 1 := by
    by_contra hall
    push Not at hall
    have hle : Fintype.card (K ≃ₐ[ℚ] K) ≤ 1 :=
      Fintype.card_le_one_iff.mpr fun a b => by rw [hall a, hall b]
    omega
  obtain ⟨τ_K, hτ_K_ne⟩ := hne
  have hτ_K_all : ∀ σ : K ≃ₐ[ℚ] K, σ = 1 ∨ σ = τ_K := by
    intro σ
    by_contra h
    push Not at h
    have h3 : 3 ≤ Fintype.card (K ≃ₐ[ℚ] K) := by
      have : ({1, τ_K, σ} : Finset (K ≃ₐ[ℚ] K)).card ≤ Fintype.card (K ≃ₐ[ℚ] K) :=
        Finset.card_le_univ _
      have hc : ({1, τ_K, σ} : Finset (K ≃ₐ[ℚ] K)).card = 3 := by
        rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
        · simpa using h.2.symm
        · simp [hτ_K_ne.symm, h.1.symm]
      omega
    omega
  have hτ_K_sq : τ_K * τ_K = 1 := by
    rcases hτ_K_all (τ_K * τ_K) with h1 | h2
    · exact h1
    · exfalso; exact hτ_K_ne (mul_left_cancel (h2.trans (mul_one τ_K).symm))
  obtain ⟨τ, hτ⟩ := hsurj τ_K
  refine ⟨hopen, hnorm, τ, ?_, ?_, ?_⟩
  · change τ ∉ H; rw [← hker, MonoidHom.mem_ker, hτ]; exact hτ_K_ne
  · change τ * τ ∈ H; rw [← hker, MonoidHom.mem_ker, map_mul, hτ, hτ_K_sq]
  · intro g
    rcases hτ_K_all (resGal g) with h1 | h2
    · left; change g ∈ H; rw [← hker, MonoidHom.mem_ker]; exact h1
    · right
      refine ⟨τ⁻¹ * g, ?_, by group⟩
      change τ⁻¹ * g ∈ H
      rw [← hker, MonoidHom.mem_ker, map_mul, map_inv, hτ, h2, inv_mul_cancel]

/-- A `G_K`-fixed point of `(W.baseChange (AlgebraicClosure K)).Point` comes from `W.Point`. -/
private lemma exists_point_of_galois_fixed {K : Type} [Field K] [CharZero K]
    (W : WeierstrassCurve.Affine K) (P : (W.baseChange (AlgebraicClosure K)).Point)
    (hfix : ∀ σ : Field.absoluteGaloisGroup K,
      WeierstrassCurve.Affine.Point.map (W' := W) σ.toAlgHom P = P) :
    ∃ Q : W.Point, WeierstrassCurve.Affine.Point.map (W' := W) (Algebra.ofId K (AlgebraicClosure K)) Q = P := by
  cases P with
  | zero => exact ⟨0, rfl⟩
  | some x y hxy =>
    have hx_fix : ∀ σ : Field.absoluteGaloisGroup K, σ.toAlgHom x = x := by
      intro σ
      have h := hfix σ
      simp only [WeierstrassCurve.Affine.Point.map_some,
        WeierstrassCurve.Affine.Point.some.injEq] at h
      exact h.1
    have hy_fix : ∀ σ : Field.absoluteGaloisGroup K, σ.toAlgHom y = y := by
      intro σ
      have h := hfix σ
      simp only [WeierstrassCurve.Affine.Point.map_some,
        WeierstrassCurve.Affine.Point.some.injEq] at h
      exact h.2
    have : IsGalois K (AlgebraicClosure K) := isGalois_algClosure K
    obtain ⟨x₀, hx₀⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed x).mpr hx_fix
    obtain ⟨y₀, hy₀⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed y).mpr hy_fix
    have hns : W.Nonsingular x₀ y₀ := by
      have h' : (W.baseChange (AlgebraicClosure K)).Nonsingular
          (Algebra.ofId K (AlgebraicClosure K) x₀) (Algebra.ofId K (AlgebraicClosure K) y₀) := by
        simpa [Algebra.ofId_apply, hx₀, hy₀] using hxy
      exact (W.baseChange_nonsingular (Algebra.ofId K (AlgebraicClosure K)).injective x₀ y₀).mp h'
    refine ⟨.some x₀ y₀ hns, ?_⟩
    change WeierstrassCurve.Affine.Point.some
      (Algebra.ofId K (AlgebraicClosure K) x₀) (Algebra.ofId K (AlgebraicClosure K) y₀) _ =
      WeierstrassCurve.Affine.Point.some x y hxy
    simp only [WeierstrassCurve.Affine.Point.some.injEq, Algebra.ofId_apply]
    exact ⟨hx₀, hy₀⟩

/-- Quadratic inflation-restriction kernel finiteness from Mordell-Weil over `K`. -/
private lemma ker_resH1_finite (E : WeierstrassCurve.Affine ℚ)
    (K : Type) [Field K] [NumberField K]
    (hdeg : Module.finrank ℚ K = 2)
    (hMW : Module.Finite ℤ (E.baseChange K).toAffine.Point) :
    Finite (resH1 E K).ker := by
  let A := E.galoisRepresentation
  let A_K := (E.baseChange K).toAffine.galoisRepresentation
  let φ_K := Field.absoluteGaloisGroup.map (algebraMap ℚ K)
  let pt := galoisRepIso E K
  let H : Subgroup (Field.absoluteGaloisGroup ℚ) := φ_K.toMonoidHom.range
  obtain ⟨hH_open, hH_norm, τ, hτ_not, hτ_sq, hcoset⟩ := exists_quadratic_coset_rep K hdeg
  have hH_open' : IsOpen (H : Set (Field.absoluteGaloisGroup ℚ)) := hH_open
  have hH_closed : IsClosed (H : Set (Field.absoluteGaloisGroup ℚ)) := by
    have hcompl : (H : Set (Field.absoluteGaloisGroup ℚ))ᶜ =
        (fun g => τ * g) '' (H : Set (Field.absoluteGaloisGroup ℚ)) := by
      ext g
      simp only [Set.mem_compl_iff, SetLike.mem_coe, Set.mem_image]
      constructor
      · intro hg
        rcases hcoset g with h1 | ⟨h, hh, rfl⟩
        · exact (hg h1).elim
        · exact ⟨h, hh, rfl⟩
      · rintro ⟨h, hh, rfl⟩ hmem
        have : τ ∈ H := by
          have := H.mul_mem hmem (H.inv_mem hh)
          simpa [mul_assoc] using this
        exact hτ_not this
    rw [← isOpen_compl_iff, hcompl]
    exact (Homeomorph.mulLeft τ).isOpenMap _ hH_open'
  let B : AddSubgroup A :=
    { carrier := { Q : A | (∀ h ∈ H, A.ρ h Q = Q) ∧ A.ρ τ Q = -Q }
      zero_mem' := by simp
      add_mem' := fun {a b} ha hb => by
        exact ⟨fun h hh => by rw [map_add, ha.1 h hh, hb.1 h hh],
          by rw [map_add, ha.2, hb.2, neg_add]⟩
      neg_mem' := fun {a} ha => by
        exact ⟨fun h hh => by rw [map_neg, ha.1 h hh],
          by rw [map_neg, ha.2]⟩ }
  let fFun (Q : A) : Field.absoluteGaloisGroup ℚ → A := fun g => if g ∈ H then 0 else Q
  have hfFun_cont : ∀ Q : A, Continuous (fFun Q) := by
    intro Q
    refine continuous_iff_isClosed.mpr fun s _ => ?_
    by_cases h0 : (0 : A) ∈ s <;> by_cases hQ : Q ∈ s
    · convert isClosed_univ; ext g; simp only [Set.mem_preimage, Set.mem_univ, iff_true, fFun]
      split_ifs <;> assumption
    · convert hH_closed; ext g; simp only [Set.mem_preimage, SetLike.mem_coe, fFun]
      split_ifs with hg <;> simp [hg, h0, hQ]
    · convert hH_open'.isClosed_compl; ext g; simp only [Set.mem_preimage, Set.mem_compl_iff,
        SetLike.mem_coe, fFun]
      split_ifs with hg <;> simp [hg, h0, hQ]
    · convert isClosed_empty; ext g; simp only [Set.mem_preimage, Set.mem_empty_iff_false,
        iff_false, fFun]
      split_ifs <;> assumption
  let cMap (Q : A) : C(Field.absoluteGaloisGroup ℚ, C(Field.absoluteGaloisGroup ℚ, A)) :=
    let c0 : C(Field.absoluteGaloisGroup ℚ, A) := ⟨fun g₂ => fFun Q g₂, hfFun_cont Q⟩
    let c1 : C(Field.absoluteGaloisGroup ℚ, A) :=
      ⟨fun g₂ => fFun Q g₂ - Q, (hfFun_cont Q).sub continuous_const⟩
    ⟨fun g₁ => if g₁ ∈ H then c0 else c1, by
      refine continuous_iff_isClosed.mpr fun s _ => ?_
      by_cases h0 : c0 ∈ s <;> by_cases h1 : c1 ∈ s
      · convert isClosed_univ; ext g; simp only [Set.mem_preimage, Set.mem_univ, iff_true]
        split_ifs <;> assumption
      · convert hH_closed; ext g; simp only [Set.mem_preimage, SetLike.mem_coe]
        split_ifs with hg <;> simp [hg, h0, h1]
      · convert hH_open'.isClosed_compl; ext g; simp only [Set.mem_preimage, Set.mem_compl_iff,
          SetLike.mem_coe]
        split_ifs with hg <;> simp [hg, h0, h1]
      · convert isClosed_empty; ext g; simp only [Set.mem_preimage, Set.mem_empty_iff_false,
          iff_false]
        split_ifs <;> assumption⟩
  have hcMap_apply : ∀ (Q : A) (g₁ g₂ : Field.absoluteGaloisGroup ℚ),
      cMap Q g₁ g₂ = fFun Q g₂ - fFun Q g₁ := by
    intro Q g₁ g₂
    by_cases hg₁ : g₁ ∈ H <;> simp [cMap, fFun, hg₁]
  have hcMap_inv : ∀ Q : B, cMap Q.1 ∈ (resolutionX A 2).ρ.invariants := by
    intro Q
    rw [ContRepresentation.mem_invariants]
    intro g
    ext g₁ g₂
    change A.ρ g (cMap Q.1 (g⁻¹ * g₁) (g⁻¹ * g₂)) = cMap Q.1 g₁ g₂
    rw [hcMap_apply, hcMap_apply, map_sub]
    rcases hcoset g with hgH | ⟨h, hh, rfl⟩
    · have hmem : ∀ x, g⁻¹ * x ∈ H ↔ x ∈ H := fun x =>
        ⟨fun hx => by simpa [mul_assoc] using H.mul_mem hgH hx,
         fun hx => H.mul_mem (H.inv_mem hgH) hx⟩
      have hact : ∀ x, A.ρ g (fFun Q.1 (g⁻¹ * x)) = fFun Q.1 x := by
        intro x
        by_cases hx : x ∈ H
        · simp [fFun, hx, (hmem x).mpr hx]
        · simp [fFun, hx, (hmem x).not.mpr hx, Q.2.1 g hgH]
      rw [hact g₂, hact g₁]
    · have hmem : ∀ x, (τ * h)⁻¹ * x ∈ H ↔ x ∉ H := by
        intro x
        constructor
        · intro h1 hx
          have h2 : τ⁻¹ ∈ H := by
            have := H.mul_mem (H.mul_mem hh h1) (H.inv_mem hx)
            simpa [mul_assoc] using this
          have h3 : τ ∈ H := by simpa using H.inv_mem h2
          exact hτ_not h3
        · intro hx
          rcases hcoset x with hxH | ⟨h', hh', rfl⟩
          · exact (hx hxH).elim
          · have : (τ * h)⁻¹ * (τ * h') = h⁻¹ * h' := by group
            rw [this]
            exact H.mul_mem (H.inv_mem hh) hh'
      have hact : ∀ x, A.ρ (τ * h) (fFun Q.1 ((τ * h)⁻¹ * x)) = fFun Q.1 x - Q.1 := by
        intro x
        by_cases hx : x ∈ H
        · have hx' : (τ * h)⁻¹ * x ∉ H := (hmem x).not.mpr (not_not.mpr hx)
          change A.ρ (τ * h) (if (τ * h)⁻¹ * x ∈ H then 0 else Q.1) =
            (if x ∈ H then 0 else Q.1) - Q.1
          rw [if_neg hx', if_pos hx, zero_sub, map_mul]
          change A.ρ τ (A.ρ h Q.1) = -Q.1
          rw [Q.2.1 h hh, Q.2.2]
        · have hx' : (τ * h)⁻¹ * x ∈ H := (hmem x).mpr hx
          change A.ρ (τ * h) (if (τ * h)⁻¹ * x ∈ H then 0 else Q.1) =
            (if x ∈ H then 0 else Q.1) - Q.1
          rw [if_pos hx', if_neg hx, map_zero, sub_self]
      rw [hact g₂, hact g₁, sub_sub_sub_cancel_right]
  let cCocycle (Q : B) : ((homogeneousCochains A).d 1 2).hom.ker :=
    ⟨cochain1Mk A (cMap Q.1) (hcMap_inv Q), by
      rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe]
      refine Subtype.ext (ContinuousMap.ext fun g₀ => ContinuousMap.ext fun g₁ =>
        ContinuousMap.ext fun g₂ => ?_)
      rw [d12_apply]
      change cMap Q.1 g₁ g₂ - (cMap Q.1 g₀ g₂ - cMap Q.1 g₀ g₁) = 0
      rw [hcMap_apply, hcMap_apply, hcMap_apply]
      abel⟩
  let Ψ : B →+ continuousCohomology 1 A :=
    { toFun := fun Q => h1Mk A (cCocycle Q)
      map_zero' := by
        have h0 : cCocycle 0 = 0 := by
          refine Subtype.ext (Subtype.ext (ContinuousMap.ext fun g₁ => ContinuousMap.ext fun g₂ => ?_))
          change cMap 0 g₁ g₂ = 0; rw [hcMap_apply]; simp [fFun]
        rw [h0, map_zero]
      map_add' := fun Q₁ Q₂ => by
        rw [← map_add]
        congr 1
        refine Subtype.ext (Subtype.ext (ContinuousMap.ext fun g₁ => ContinuousMap.ext fun g₂ => ?_))
        change cMap (Q₁.1 + Q₂.1) g₁ g₂ = cMap Q₁.1 g₁ g₂ + cMap Q₂.1 g₁ g₂
        rw [hcMap_apply, hcMap_apply, hcMap_apply]
        by_cases hg₁ : g₁ ∈ H <;> by_cases hg₂ : g₂ ∈ H <;>
          simp only [fFun, hg₁, hg₂, ↓reduceIte, zero_sub, sub_zero, sub_self, add_zero,
            neg_add] }
  have hker_sub_range : ∀ x : (resH1 E K).ker, x.1 ∈ Set.range Ψ := by
    intro ⟨x, hx⟩
    obtain ⟨σ, rfl⟩ := h1Mk_surjective A x
    have hx0 : (ContinuousCohomology.map φ_K pt.hom 1).hom (h1Mk A σ) = 0 := hx
    rw [map_h1Mk, h1Mk_eq_zero_iff] at hx0
    obtain ⟨β, hβ⟩ := hx0
    let P : A := pt.inv.hom (β.1 1)
    let α₀ : C(Field.absoluteGaloisGroup ℚ, A) := ⟨fun g => A.ρ g P, continuous_galoisAction E P⟩
    have hα₀ : α₀ ∈ (resolutionX A 1).ρ.invariants := by
      rw [ContRepresentation.mem_invariants]
      intro g; ext y
      change (A.ρ g * A.ρ (g⁻¹ * y)) P = A.ρ y P
      rw [← map_mul]; simp
    let α : (homogeneousCochains A).X 0 := cochain0Mk A α₀ hα₀
    let dα : ((homogeneousCochains A).d 1 2).hom.ker :=
      ⟨((homogeneousCochains A).d 0 1).hom α, by
        rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe,
          ← ConcreteCategory.comp_apply ((homogeneousCochains A).d 0 1)
            ((homogeneousCochains A).d 1 2),
          HomologicalComplex.d_comp_d, TopModuleCat.hom_zero_apply]⟩
    have hdα_zero : h1Mk A dα = 0 := (h1Mk_eq_zero_iff A dα).mpr ⟨α, rfl⟩
    let σ' : ((homogeneousCochains A).d 1 2).hom.ker := σ - dα
    have hσ'_class : h1Mk A σ' = h1Mk A σ := by simp [σ', map_sub, hdα_zero]
    have hσ'_H : ∀ u ∈ H, ∀ v ∈ H, σ'.1.1 u v = 0 := by
      rintro u ⟨h₁, rfl⟩ v ⟨h₂, rfl⟩
      have hβ_app := DFunLike.ext_iff.1 (DFunLike.ext_iff.1 (congrArg Subtype.val hβ) h₁) h₂
      rw [d01_apply] at hβ_app
      change β.1 h₂ - β.1 h₁ = pt.hom.hom (σ.1.1 (φ_K h₁) (φ_K h₂)) at hβ_app
      rw [cochain0_apply A_K β h₂, cochain0_apply A_K β h₁] at hβ_app
      have hpt_inj : Function.Injective pt.hom.hom := by
        intro a b hab
        have := congrArg pt.inv.hom hab
        have hcomp : CategoryStruct.comp pt.hom pt.inv = 𝟙 _ := pt.hom_inv_id
        simpa [← TopRep.comp_apply, hcomp] using this
      apply hpt_inj
      rw [map_zero]
      have hdα_app : dα.1.1 (φ_K h₁) (φ_K h₂) = A.ρ (φ_K h₂) P - A.ρ (φ_K h₁) P :=
        d01_apply A α (φ_K h₁) (φ_K h₂)
      change pt.hom.hom (σ.1.1 (φ_K h₁) (φ_K h₂) - dα.1.1 (φ_K h₁) (φ_K h₂)) = 0
      rw [hdα_app, map_sub, map_sub, ← hβ_app]
      have hP : pt.hom.hom P = β.1 1 := by
        have hcomp : CategoryStruct.comp pt.inv pt.hom = 𝟙 _ := pt.inv_hom_id
        have h := congrArg (fun f : A_K ⟶ A_K => f.hom (β.1 1)) hcomp
        exact h
      have hc1 := TopRep.hom_comm_apply pt.hom h₁ P
      have hc2 := TopRep.hom_comm_apply pt.hom h₂ P
      change pt.hom.hom (A.ρ (φ_K h₁) P) = A_K.ρ h₁ (pt.hom.hom P) at hc1
      change pt.hom.hom (A.ρ (φ_K h₂) P) = A_K.ρ h₂ (pt.hom.hom P) at hc2
      rw [hc1, hc2, hP, sub_self]
    let Q : A := σ'.1.1 1 τ
    have hQ_H : ∀ h ∈ H, A.ρ h Q = Q := by
      intro h hh
      have hinv : A.ρ h (σ'.1.1 1 τ) = σ'.1.1 h (h * τ) := by
        have := cochain1_invariant A σ'.1 h h (h * τ)
        simpa [mul_assoc] using this
      rw [hinv]
      have hconj : τ⁻¹ * h * τ ∈ H := hH_norm.conj_mem' h hh τ
      let h' := τ⁻¹ * h * τ
      have hht : h * τ = τ * h' := by simp [h', mul_assoc]
      rw [hht]
      have hc1 := cocycle1_add A σ' h 1 (τ * h')
      have hc2 := cocycle1_add A σ' 1 τ (τ * h')
      have hzero1 : σ'.1.1 h 1 = 0 := hσ'_H h hh 1 H.one_mem
      have hzero2 : σ'.1.1 τ (τ * h') = 0 := by
        have := cochain1_invariant A σ'.1 τ τ (τ * h')
        rw [← (by simpa [mul_assoc] using this : A.ρ τ (σ'.1.1 1 h') = σ'.1.1 τ (τ * h'))]
        rw [hσ'_H 1 H.one_mem h' hconj, map_zero]
      rw [← hc1, hzero1, zero_add, ← hc2, hzero2, add_zero]
    have hQ_τ : A.ρ τ Q = -Q := by
      have hinv : A.ρ τ (σ'.1.1 1 τ) = σ'.1.1 τ (τ * τ) := by
        have := cochain1_invariant A σ'.1 τ τ (τ * τ)
        simpa [mul_assoc] using this
      rw [hinv]
      have hc := cocycle1_add A σ' 1 τ (τ * τ)
      rw [hσ'_H 1 H.one_mem (τ * τ) hτ_sq] at hc
      exact eq_neg_of_add_eq_zero_right hc
    refine ⟨⟨Q, hQ_H, hQ_τ⟩, ?_⟩
    dsimp only
    rw [← hσ'_class]
    change h1Mk A (cCocycle ⟨Q, hQ_H, hQ_τ⟩) = h1Mk A σ'
    congr 1
    refine Subtype.ext (Subtype.ext (ContinuousMap.ext fun g₁ => ContinuousMap.ext fun g₂ => ?_))
    change cMap Q g₁ g₂ = σ'.1.1 g₁ g₂
    rw [hcMap_apply]
    have h1g : ∀ g, σ'.1.1 1 g = fFun Q g := by
      intro g
      rcases hcoset g with hg | ⟨h, hh, rfl⟩
      · have hg' : g ∈ H := hg
        simp [fFun, hg', hσ'_H 1 H.one_mem g hg']
      · have hnot : τ * h ∉ H := by
          intro hmem
          have : τ ∈ H := by simpa [mul_assoc] using H.mul_mem hmem (H.inv_mem hh)
          exact hτ_not this
        simp only [fFun, hnot, ↓reduceIte]
        have hc := cocycle1_add A σ' 1 τ (τ * h)
        have hzero : σ'.1.1 τ (τ * h) = 0 := by
          have := cochain1_invariant A σ'.1 τ τ (τ * h)
          rw [← (by simpa [mul_assoc] using this : A.ρ τ (σ'.1.1 1 h) = σ'.1.1 τ (τ * h))]
          rw [hσ'_H 1 H.one_mem h hh, map_zero]
        rw [← hc, hzero, add_zero]
    have hc := cocycle1_add A σ' 1 g₁ g₂
    rw [h1g g₁, h1g g₂] at hc
    exact (eq_sub_of_add_eq' hc).symm
  have hΨ_two : ∀ R : B, Ψ (R + R) = 0 := by
    intro R
    change h1Mk A (cCocycle (R + R)) = 0
    rw [h1Mk_eq_zero_iff]
    let α₀ : C(Field.absoluteGaloisGroup ℚ, A) :=
      ⟨fun g => A.ρ g (-R.1), continuous_galoisAction E (-R.1)⟩
    have hα₀ : α₀ ∈ (resolutionX A 1).ρ.invariants := by
      rw [ContRepresentation.mem_invariants]
      intro g; ext y
      change (A.ρ g * A.ρ (g⁻¹ * y)) (-R.1) = A.ρ y (-R.1)
      rw [← map_mul]; simp
    refine ⟨cochain0Mk A α₀ hα₀, ?_⟩
    refine Subtype.ext (ContinuousMap.ext fun g₁ => ContinuousMap.ext fun g₂ => ?_)
    rw [d01_apply]
    change A.ρ g₂ (-R.1) - A.ρ g₁ (-R.1) = cMap (R.1 + R.1) g₁ g₂
    rw [hcMap_apply]
    have hact : ∀ g, A.ρ g (-R.1) = fFun (R.1 + R.1) g - R.1 := by
      intro g
      change A.ρ g (-R.1) = (if g ∈ H then 0 else R.1 + R.1) - R.1
      rcases hcoset g with hg | ⟨h, hh, rfl⟩
      · have hg' : g ∈ H := hg
        rw [if_pos hg', zero_sub, map_neg, R.2.1 g hg']
      · have hh' : h ∈ H := hh
        have hnot : τ * h ∉ H := by
          intro hmem
          have hτ_in : τ ∈ H := by simpa [mul_assoc] using H.mul_mem hmem (H.inv_mem hh')
          exact hτ_not hτ_in
        rw [if_neg hnot, map_mul]
        change A.ρ τ (A.ρ h (-R.1)) = (R.1 + R.1) - R.1
        rw [map_neg, R.2.1 h hh', map_neg, R.2.2, neg_neg, add_sub_cancel_right]
    rw [hact g₂, hact g₁, sub_sub_sub_cancel_right]
  let ιK : (E.baseChange K).toAffine.Point →+ A_K :=
    WeierstrassCurve.Affine.Point.map (W' := (E.baseChange K).toAffine)
      (Algebra.ofId K (AlgebraicClosure K))
  have hιK_inj : Function.Injective ιK := WeierstrassCurve.Affine.Point.map_injective _
  have hB_lift : ∀ Q : B, ∃ P : (E.baseChange K).toAffine.Point, ιK P = pt.hom.hom Q.1 := by
    intro Q
    apply exists_point_of_galois_fixed (E.baseChange K).toAffine (pt.hom.hom Q.1)
    intro σ
    have hcomm := TopRep.hom_comm_apply pt.hom σ Q.1
    change pt.hom.hom (A.ρ (φ_K σ) Q.1) = A_K.ρ σ (pt.hom.hom Q.1) at hcomm
    change A_K.ρ σ (pt.hom.hom Q.1) = pt.hom.hom Q.1
    rw [← hcomm, Q.2.1 (φ_K σ) ⟨σ, rfl⟩]
  choose liftB hliftB using hB_lift
  let embB : B →ₗ[ℤ] (E.baseChange K).toAffine.Point :=
    AddMonoidHom.toIntLinearMap
      { toFun := liftB
        map_zero' := hιK_inj (by rw [hliftB, map_zero]; exact map_zero _)
        map_add' := fun a b => hιK_inj (by
          rw [map_add, hliftB, hliftB, hliftB]; exact map_add _ _ _) }
  have hembB_inj : Function.Injective embB := by
    intro a b hab
    have hab' : liftB a = liftB b := hab
    have h1 : pt.hom.hom a.1 = pt.hom.hom b.1 := by
      rw [← hliftB a, ← hliftB b, hab']
    have h2 := congrArg pt.inv.hom h1
    have hcomp : CategoryStruct.comp pt.hom pt.inv = 𝟙 _ := pt.hom_inv_id
    exact Subtype.ext (by simpa [← TopRep.comp_apply, hcomp] using h2)
  have hB_fg : Module.Finite ℤ B := by
    have : IsNoetherian ℤ (E.baseChange K).toAffine.Point :=
      isNoetherian_of_isNoetherianRing_of_finite ℤ _
    have hrange_fg : (LinearMap.range embB).FG := IsNoetherian.noetherian _
    have : Module.Finite ℤ (LinearMap.range embB) := Module.Finite.iff_fg.mpr hrange_fg
    exact Module.Finite.of_surjective (LinearEquiv.ofInjective embB hembB_inj).symm.toLinearMap
      (LinearEquiv.ofInjective embB hembB_inj).symm.surjective
  obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := ℤ) (M := B)
  let Φ : (s → Bool) → continuousCohomology 1 A :=
    fun f => ∑ i : s, if f i then Ψ i.1 else 0
  have hker_in_Φ : ∀ x : (resH1 E K).ker, x.1 ∈ Set.range Φ := by
    intro x
    obtain ⟨Q, hQ⟩ := hker_sub_range x
    have hQ_span : Q ∈ Submodule.span ℤ (s : Set B) := by rw [hs]; trivial
    rw [Submodule.mem_span_finset] at hQ_span
    obtain ⟨c, -, hc_sum⟩ := hQ_span
    have hQ_eq : Q = ∑ i : s, c i.1 • i.1 := by
      rw [← hc_sum, ← Finset.sum_coe_sort s (fun b => c b • b)]
    have hΨ_zsmul : ∀ (n : ℤ) (R : B), Ψ (n • R) = if Odd n then Ψ R else 0 := by
      intro n R
      rcases Int.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · have hnot : ¬ Odd (k + k) := Int.not_odd_iff_even.mpr ⟨k, rfl⟩
        simp only [hnot, ↓reduceIte]
        rw [add_zsmul, ← zsmul_add, map_zsmul, hΨ_two R, zsmul_zero]
      · have hodd : Odd (2 * k + 1) := ⟨k, rfl⟩
        simp only [hodd, ↓reduceIte]
        rw [add_zsmul, one_zsmul, mul_comm, mul_zsmul, two_zsmul, map_add, map_zsmul,
          hΨ_two R, zsmul_zero, zero_add]
    refine ⟨fun i => decide (Odd (c i.1)), ?_⟩
    rw [← hQ, hQ_eq, map_sum]
    simp only [Φ]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hΨ_zsmul]
    by_cases h : Odd (c i.1) <;> simp [h]
  have hfin_range : (Set.range Φ).Finite := Set.finite_range Φ
  have hsub : ((resH1 E K).ker : Set (continuousCohomology 1 A)) ⊆ Set.range Φ :=
    fun x hx => hker_in_Φ ⟨x, hx⟩
  exact Set.Finite.to_subtype (hfin_range.subset hsub)

/-- General finiteness of the domain of an `AddMonoidHom` with finite kernel and finite codomain. -/
private lemma finite_of_finite_ker {M N : Type*} [AddCommGroup M] [AddCommGroup N]
    (f : M →+ N) [Finite f.ker] [Finite N] : Finite M := by
  have hsec : ∀ y : Set.range f, ∃ m : M, f m = y.1 := fun y => y.2
  choose sec hsec using hsec
  let g : M → Set.range f × f.ker := fun m =>
    (⟨f m, m, rfl⟩, ⟨m - sec ⟨f m, m, rfl⟩, by simp [map_sub, hsec]⟩)
  have hginj : Function.Injective g := by
    intro m₁ m₂ hm
    have h1 : (⟨f m₁, m₁, rfl⟩ : Set.range f) = ⟨f m₂, m₂, rfl⟩ := congrArg Prod.fst hm
    have h2 : m₁ - sec ⟨f m₁, m₁, rfl⟩ = m₂ - sec ⟨f m₂, m₂, rfl⟩ :=
      congrArg (fun p => p.2.1) hm
    rw [h1] at h2
    exact sub_left_inj.mp h2
  exact Finite.of_injective g hginj

/-- **Quadratic Descent of Finiteness of `Ш(E/ℚ)`** (given Mordell-Weil over `K`). -/
private theorem sha_finite_of_quadratic_baseChange
    (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic]
    (K : Type) [Field K] [NumberField K]
    (hdeg : Module.finrank ℚ K = 2)
    (hMW : Module.Finite ℤ (E.baseChange K).toAffine.Point)
    (hShaK : Finite (E.baseChange K).toAffine.tateShafarevich) :
    Finite E.tateShafarevich := by
  have : Finite (resH1 E K).ker := ker_resH1_finite E K hdeg hMW
  have : Finite (resShaHom E K).ker := by
    refine Finite.of_injective
      (fun x : (resShaHom E K).ker => (⟨x.1.1, congrArg Subtype.val x.2⟩ : (resH1 E K).ker)) ?_
    intro a b hab
    have h : a.1.1 = b.1.1 := congrArg (fun z : (resH1 E K).ker => z.1) hab
    exact Subtype.ext (Subtype.ext h)
  exact finite_of_finite_ker (resShaHom E K)

end QuadraticDescent

end ShaQuadraticDescentSub2

theorem OMA.solution : OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H3_R4_H2_R1_H3_R1_H1_R1_H2_R1.H2 := by
  intro E _ K _ _ _ hdeg hShaK
  have : (E.baseChange K).toAffine.IsElliptic :=
    ⟨by simpa [WeierstrassCurve.baseChange, WeierstrassCurve.map_Δ] using
      IsUnit.map (algebraMap ℚ K) (WeierstrassCurve.IsElliptic.isUnit (W := E))⟩
  exact ShaQuadraticDescentSub2.sha_finite_of_quadratic_baseChange E K hdeg
    (MordellWeilSub2.mordell_weil_numberField K (E.baseChange K).toAffine) hShaK
