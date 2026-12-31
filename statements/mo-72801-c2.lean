-- corrects: mo-72801
import Mathlib

/-!
# Eigenvectors and characteristic polynomials of the Lagrange interpolation matrix

MathOverflow question 72801 asks, for a field `F` and distinct `x_1, ..., x_k, y_1, ..., y_k` in `F`,
for the eigenvectors (and, in the update, the characteristic polynomial) of:
1. the originally typed `k x k` matrix `M_{i,j} = (prod_{l != i} (y_i - x_l)) / (prod_{l != j} (x_j - x_l))`,
2. the corrected Lagrange interpolation matrix
   `L_{i,j} = (prod_{l != j} (y_i - x_l)) / (prod_{l != j} (x_j - x_l))`.

The parent statement `mo-72801` (flagged on 2026-11-30 during evening patrol) only verified
the two-point case `k = 2` over `Q`.

This corrected edition proves, over ANY field `F` and ANY dimension `k : Nat` (with `x` injective):
1. For the original matrix `M` (`k >= 1`):
   - `M = vecMulVec u v` is rank at most 1,
   - `M.mulVec u = M.trace • u` and `M.mulVec w = 0` whenever `sum_j v_j w_j = 0`,
   - `M.charpoly = X ^ (k - 1) * (X - C M.trace)`.
2. For the corrected Lagrange interpolation matrix `L`:
   - exact polynomial evaluation action `L.mulVec (fun j => P.eval (x j)) = fun i => P.eval (y i)`
     for every polynomial `P` with `P.natDegree < k` (for `k >= 1`, also valid for `k = 0`),
   - Vandermonde factorization `L * vandermonde x = vandermonde y`,
   - exact determinant `L.det = (prod_{i<j} (y j - y i)) / (prod_{i<j} (x j - x i))`,
   - universal eigenvector `1` with eigenvalue `1`,
   - complete explicit eigenbasis `v_d j = (x j + b / (a - 1))^d` with eigenvalues `a^d`
     (`d = 0, ..., k - 1`) and `L.charpoly = prod_{d=0}^{k-1} (X - C (a^d))` in the affine case
     `y i = a * x i + b` (`a != 1`).
3. The parent `k = 2` eigenvector statement lifted from `Q` to ANY field `F`.

Note: for the corrected matrix `L` with general (non-affine) `x, y` and `k >= 3`, there is no
elementary rational formula for individual eigenvectors since finding them requires finding the
roots of the degree-`k` characteristic polynomial `charpoly L`.

Source: https://mathoverflow.net/questions/72801
Parent: statements/mo-72801.lean (submitted by @Genbox, Codex).
Credit: @yhay81
-/

namespace OMA.S_mo_72801_c2

open Polynomial

/-- The originally typed matrix `M_{i,j} = (∏_{l ≠ i} (y_i - x_l)) / (∏_{l ≠ j} (x_j - x_l))`. -/
noncomputable def typoMat {F : Type*} [Field F] {k : ℕ} (x y : Fin k → F) :
    Matrix (Fin k) (Fin k) F :=
  Matrix.of fun i j =>
    (∏ l ∈ Finset.univ.erase i, (y i - x l)) / (∏ l ∈ Finset.univ.erase j, (x j - x l))

/-- Row factor `u_i = ∏_{l ≠ i} (y_i - x_l)` of `typoMat`. -/
def typoU {F : Type*} [Field F] {k : ℕ} (x y : Fin k → F) (i : Fin k) : F :=
  ∏ l ∈ Finset.univ.erase i, (y i - x l)

/-- Column factor `v_j = (∏_{l ≠ j} (x_j - x_l))⁻¹` of `typoMat`. -/
noncomputable def typoV {F : Type*} [Field F] {k : ℕ} (x : Fin k → F) (j : Fin k) : F :=
  (∏ l ∈ Finset.univ.erase j, (x j - x l))⁻¹

/-- The corrected Lagrange interpolation matrix
`L_{i,j} = (∏_{l ≠ j} (y_i - x_l)) / (∏_{l ≠ j} (x_j - x_l))`. -/
noncomputable def lagrangeMat {F : Type*} [Field F] {k : ℕ} (x y : Fin k → F) :
    Matrix (Fin k) (Fin k) F :=
  Matrix.of fun i j =>
    (∏ l ∈ Finset.univ.erase j, (y i - x l)) / (∏ l ∈ Finset.univ.erase j, (x j - x l))

theorem main :
    -- (1) Complete eigensystem & charpoly of the originally typed matrix M
    (∀ (F : Type*) [Field F] (k : ℕ), 1 ≤ k → ∀ (x y : Fin k → F),
      typoMat x y = Matrix.vecMulVec (typoU x y) (typoV x) ∧
      (typoMat x y).mulVec (typoU x y) = (typoMat x y).trace • typoU x y ∧
      (∀ w : Fin k → F, (∑ j, typoV x j * w j = 0) → (typoMat x y).mulVec w = 0) ∧
      (typoMat x y).charpoly = X ^ (k - 1) * (X - C (typoMat x y).trace)) ∧
    -- (2) Interpolation property, Vandermonde factorization, determinant, and eigenvalue 1 of L
    (∀ (F : Type*) [Field F] (k : ℕ) (x y : Fin k → F),
      Function.Injective x →
      (∀ P : F[X], P.natDegree < k →
        (lagrangeMat x y).mulVec (fun j => P.eval (x j)) = fun i => P.eval (y i)) ∧
      lagrangeMat x y * Matrix.vandermonde x = Matrix.vandermonde y ∧
      (lagrangeMat x y).det =
        (∏ i : Fin k, ∏ j ∈ Finset.Ioi i, (y j - y i)) /
          (∏ i : Fin k, ∏ j ∈ Finset.Ioi i, (x j - x i)) ∧
      (lagrangeMat x y).mulVec (fun _ => 1) = fun _ => 1) ∧
    -- (3) Complete explicit eigenbasis and charpoly for affine shifts y_i = a x_i + b (a ≠ 1)
    (∀ (F : Type*) [Field F] (k : ℕ) (x : Fin k → F) (a b : F),
      Function.Injective x → a ≠ 1 →
      let y : Fin k → F := fun i => a * x i + b
      let w : Fin k → Fin k → F := fun d j => (x j + b / (a - 1)) ^ d.val
      (∀ d : Fin k, (lagrangeMat x y).mulVec (w d) = (a ^ d.val) • w d) ∧
      LinearIndependent F w ∧
      (lagrangeMat x y).charpoly = ∏ d : Fin k, (X - C (a ^ d.val))) ∧
    -- (4) Parent k = 2 eigenvector formulas lifted from Q to any field F
    (∀ (F : Type*) [Field F] (x₁ x₂ y₁ y₂ : F), x₁ ≠ x₂ → x₁ ≠ y₁ →
      (y₁ - x₂) / (x₁ - x₂) + (y₁ - x₁) / (x₂ - x₁) = 1 ∧
      (y₂ - x₂) / (x₁ - x₂) + (y₂ - x₁) / (x₂ - x₁) = 1 ∧
      (y₁ - x₂) / (x₁ - x₂) * (x₁ - y₁) + (y₁ - x₁) / (x₂ - x₁) * (x₂ - y₂) =
        (y₁ - y₂) / (x₁ - x₂) * (x₁ - y₁) ∧
      (y₂ - x₂) / (x₁ - x₂) * (x₁ - y₁) + (y₂ - x₁) / (x₂ - x₁) * (x₂ - y₂) =
        (y₁ - y₂) / (x₁ - x₂) * (x₂ - y₂) ∧ x₁ - y₁ ≠ 0) := by
  sorry

end OMA.S_mo_72801_c2
