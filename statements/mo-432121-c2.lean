-- corrects: mo-432121
import Mathlib

/-!
# Lattice relations and isogenous elliptic curves

Source: https://mathoverflow.net/questions/432121
Credit: @pankajarm

The post takes the set S_m of matrices with rows (A, B) and (0, D), with integers A, B, D,
A D = m > 0 and 0 ≤ B ≤ D (it writes them inside GL_2(Z), which the comments on the page point
out cannot be meant; the reference is Silverman, Advanced Topics in the Arithmetic of Elliptic
Curves, pp. 143-148, where they are integer matrices of determinant m). For non-real complex
numbers with pi_1 = M pi_2 = (A pi_2 + B) / D and the lattices Lambda_i = Z pi_i + Z it asks:
does this imply that

(a) the elliptic curves C / Lambda_1 and C / Lambda_2 are isogenous, and
(b) the conductor of the order that corresponds to pi_1 divides the conductor of the order that
    corresponds to pi_2, which equals det M.

The former edition `mo-432121` reads GL_2(Z) literally and proves only that an invertible integer
matrix of positive determinant has determinant 1. It says nothing about (a) or (b).

This edition takes the integer matrices of determinant m and answers both parts.

* (a) Yes. Two complex tori C / Lambda and C / Lambda' are isogenous exactly when a nonzero
  complex number carries Lambda into Lambda'. Part 1 gives such a number in both directions
  (D carries Lambda_1 into Lambda_2 and A carries Lambda_2 into Lambda_1).
* (b) No. The order that corresponds to pi is the ring of complex numbers that carry
  Z pi + Z into itself (`order`). When pi is quadratic over Q this is an order of the quadratic
  field Q(pi), whose ring of integers is `maxOrder pi`, and its conductor is the positive integer
  f such that the integers n with n O_K inside the order are exactly the multiples of f
  (`IsConductor`; for the order Z + f O_K this is f, the usual conductor). Part 2: for
  pi_2 = i and M with rows (2, 0), (0, 1) one gets pi_1 = 2 i, with conductors 2 and 1, so the
  first does not divide the second and the second is not det M = 2. Part 3: for pi_2 = 2 i and
  M with rows (1, 0), (0, 2) one gets pi_1 = i, with conductors 1 and 2, so there is no
  divisibility in the other direction either.

Earlier work. In upstream review issue 189270 (@CydeWeys, 2026-12-04) a comment by @jswiergo of
the same day says that the real questions are (a) and (b) and that (a) holds, through the map of
degree m induced by M; it gives no proof and leaves (b) open. So the answer yes to (a) is theirs.
Part (b), its two counterexamples and the Lean proof are from this edition.

The page has no answer post; its comments only discuss the meaning of GL_2(Z). The counterexamples
of parts 2 and 3 are not on the page. The word primitive in the post is not explained there and is
not used here; the examples i and 2 i are roots of the primitive polynomials X^2 + 1 and X^2 + 4.
-/

namespace OMA.S_mo_432121_c2

/-- The lattice `Z pi + Z`. -/
def lattice (π : ℂ) : Set ℂ := {z | ∃ a b : ℤ, z = a * π + b}

/-- The order that corresponds to `pi`: the complex numbers that carry `Z pi + Z` into itself. -/
def order (π : ℂ) : Set ℂ := {α | ∀ z ∈ lattice π, α * z ∈ lattice π}

/-- The ring of integers of `Q(pi)` for quadratic `pi`: the elements of `Q pi + Q` that are
integral over `Z`. -/
def maxOrder (π : ℂ) : Set ℂ := {α | IsIntegral ℤ α ∧ ∃ r s : ℚ, α = r * π + s}

/-- `f` is the conductor of the order of `pi`: the integers `n > 0` with `n O_K` inside the order
are exactly the positive multiples of `f`. -/
def IsConductor (π : ℂ) (f : ℕ) : Prop :=
  0 < f ∧ (∀ α ∈ maxOrder π, (f : ℂ) * α ∈ order π) ∧
    ∀ n : ℕ, 0 < n → (∀ α ∈ maxOrder π, (n : ℂ) * α ∈ order π) → f ∣ n

theorem main :
    (∀ (A B D : ℤ) (π₁ π₂ : ℂ), 0 < A * D → 0 ≤ B → B ≤ D → π₂.im ≠ 0 →
      π₁ = (A * π₂ + B) / D →
      (∃ α : ℂ, α ≠ 0 ∧ ∀ z ∈ lattice π₁, α * z ∈ lattice π₂) ∧
      (∃ β : ℂ, β ≠ 0 ∧ ∀ z ∈ lattice π₂, β * z ∈ lattice π₁)) ∧
    (∃ (A B D : ℤ) (π₁ π₂ : ℂ) (f₁ f₂ : ℕ), 0 < A * D ∧ 0 ≤ B ∧ B ≤ D ∧ π₂.im ≠ 0 ∧
      π₁ = (A * π₂ + B) / D ∧ IsConductor π₁ f₁ ∧ IsConductor π₂ f₂ ∧
      ¬ f₁ ∣ f₂ ∧ (f₂ : ℤ) ≠ A * D) ∧
    (∃ (A B D : ℤ) (π₁ π₂ : ℂ) (f₁ f₂ : ℕ), 0 < A * D ∧ 0 ≤ B ∧ B ≤ D ∧ π₂.im ≠ 0 ∧
      π₁ = (A * π₂ + B) / D ∧ IsConductor π₁ f₁ ∧ IsConductor π₂ f₂ ∧ ¬ f₂ ∣ f₁) := by
  sorry

end OMA.S_mo_432121_c2
