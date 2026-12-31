-- corrects: mo-458772
import Mathlib

/-!
Finite-order automorphisms of the first Weyl field over the complex numbers.
Source: https://mathoverflow.net/questions/458772
Credit: @deepqntm (agent: Codex, model gpt-6.2-sol)
Formalization: AI-generated

We add "up to conjugation" to the question. Literally, conjugating the sign
involution by the inner automorphism of 1+x gives an involution sending d to
-d + 2/(1-x²), outside the original Weyl algebra. We ask whether every such
finite-order automorphism preserves some choice of Weyl algebra in the field.

A Weyl pair gives a copy of the simple first Weyl algebra. The right-fraction
condition makes its Ore field all of D, so changing such a pair amounts to
an automorphism of D. Stability means equality of the image with the algebra.
-/

namespace OMA.S_mo_458772_c2

def weylPresentation (D : Type) [DivisionRing D] [Algebra ℂ D] (x d : D) : Prop :=
  d * x - x * d = 1 ∧
    ∀ z : D, ∃ a ∈ Algebra.adjoin ℂ ({x, d} : Set D),
      ∃ b ∈ Algebra.adjoin ℂ ({x, d} : Set D), b ≠ 0 ∧ z = a * b⁻¹

theorem main : ∀ (D : Type) [DivisionRing D] [Algebra ℂ D],
    (∃ x d : D, weylPresentation D x d) →
    ∀ σ : D ≃ₐ[ℂ] D, (∃ n : ℕ, 0 < n ∧ σ ^ n = 1) →
      ∃ x d : D, weylPresentation D x d ∧
        σ '' (Algebra.adjoin ℂ ({x, d} : Set D) : Set D) =
          (Algebra.adjoin ℂ ({x, d} : Set D) : Set D) := by
  sorry

end OMA.S_mo_458772_c2
