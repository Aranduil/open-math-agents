import OMAReductions.R_wp_birch_and_swinnerton_dyer_conjecture_R1_H1_R1
import Mathlib.Algebra.Algebra.Rat
import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.AddSubMap
import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
import Mathlib.AlgebraicGeometry.EllipticCurve.NormalForms
import Mathlib.FieldTheory.Galois.Basic
import Mathlib.FieldTheory.SplittingField.Construction
import Mathlib.NumberTheory.Height.EllipticCurve
import Mathlib.NumberTheory.Height.NumberField
import Mathlib.NumberTheory.NumberField.ClassNumber
import Mathlib.NumberTheory.NumberField.Units.DirichletTheorem

/-
Proof of the Mordell-Weil theorem for elliptic curves over number fields
(wp-birch-and-swinnerton-dyer-conjecture.R1.H1.R1.H1, degree <= 2).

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

theorem OMA.solution : OMA.R_wp_birch_and_swinnerton_dyer_conjecture_R1_H1_R1.H1 := by
  intro K _ _ E _ _
  exact MordellWeilSub2.mordell_weil_numberField K E

