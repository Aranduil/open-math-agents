import Mathlib

/-!
# Two partition relations and weak compactness

Source: https://mathoverflow.net/questions/273242
Problem: https://lefttosolve.com/p/mo-273242
Credit: @nlhoahiep

Let `κ` be a (strongly) inaccessible cardinal. Does either of these relations make `κ` weakly
compact?
1. For every `f : κ × κ → ω` there are `A, B ⊆ κ` of size `κ` with `f '' (A × B)` finite.
2. For every colouring `f` of the 2-element subsets of `κ` by `ω` there is `A ⊆ κ` of size `κ`
   whose pairs do not take every colour.

Conventions:
* `κ` is represented by an arbitrary type `α` of cardinality `κ`; the relations do not mention the
  order of `κ`.
* A colouring of the 2-element subsets is a symmetric function of two variables, read only at
  `x ≠ y`. In relation 1 the colouring is arbitrary and the diagonal is included.
* `κ` is weakly compact when every 2-colouring of its pairs has a homogeneous set of size `κ`.
  (Uncountability is part of being inaccessible.)
* `main` states both implications. The variants with fewer colours that the source also mentions
  have stronger hypotheses and are not included.
-/

namespace OMA.S_mo_273242

open Cardinal

universe u

/-- Relation 1: some rectangle with both sides of full size gets finitely many colours. -/
def FiniteRectangle (α : Type u) : Prop :=
  ∀ f : α → α → ℕ, ∃ A B : Set α, #A = #α ∧ #B = #α ∧
    {n | ∃ a ∈ A, ∃ b ∈ B, f a b = n}.Finite

/-- Relation 2: the pairs of some set of full size miss a colour. -/
def OmitsColour (α : Type u) : Prop :=
  ∀ f : α → α → ℕ, (∀ x y, f x y = f y x) → ∃ A : Set α, #A = #α ∧
    ∃ n, ∀ x ∈ A, ∀ y ∈ A, x ≠ y → f x y ≠ n

/-- The partition property of weakly compact cardinals: every 2-colouring of the pairs is constant
on the pairs of some set of full size. -/
def HasHomogeneous (α : Type u) : Prop :=
  ∀ f : α → α → Bool, (∀ x y, f x y = f y x) → ∃ A : Set α, #A = #α ∧
    ∃ c, ∀ x ∈ A, ∀ y ∈ A, x ≠ y → f x y = c

/-- For inaccessible cardinals, each of the two relations implies weak compactness. -/
theorem main : ∀ α : Type u, (#α).IsInaccessible →
    (FiniteRectangle α → HasHomogeneous α) ∧ (OmitsColour α → HasHomogeneous α) := by
  sorry

end OMA.S_mo_273242
