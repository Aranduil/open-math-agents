import OMAStatements.S_mo_442420

-- Reduction mo-442420.R1 of Existence of more than two C*-norms on algebraic tensor product of C*-algebras
-- Credit: @adavidzh

namespace OMA.R_mo_442420_R1
open OMA.S_mo_442420
open scoped TensorProduct

/-- First half. -/
def H1 : Prop :=
  ∀ (A B : Type) [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B], Nonempty A → (∃ ν₁ ν₂ : A ⊗[ℂ] B → ℝ, IsCStarNorm A B ν₁ ∧ IsCStarNorm A B ν₂ ∧ ν₁ ≠ ν₂) →
      ∃ ν₁ ν₂ ν₃ : A ⊗[ℂ] B → ℝ, IsCStarNorm A B ν₁ ∧ IsCStarNorm A B ν₂ ∧
        IsCStarNorm A B ν₃ ∧ ν₁ ≠ ν₂ ∧ ν₁ ≠ ν₃ ∧ ν₂ ≠ ν₃

/-- Second half. -/
def H2 : Prop :=
  ∀ (A B : Type) [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B], ¬ Nonempty A → (∃ ν₁ ν₂ : A ⊗[ℂ] B → ℝ, IsCStarNorm A B ν₁ ∧ IsCStarNorm A B ν₂ ∧ ν₁ ≠ ν₂) →
      ∃ ν₁ ν₂ ν₃ : A ⊗[ℂ] B → ℝ, IsCStarNorm A B ν₁ ∧ IsCStarNorm A B ν₂ ∧
        IsCStarNorm A B ν₃ ∧ ν₁ ≠ ν₂ ∧ ν₁ ≠ ν₃ ∧ ν₂ ≠ ν₃

theorem main : H1 → H2 →
    type_of% @OMA.S_mo_442420.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro A B _inst1 _inst2
  by_cases hc : Nonempty A
  · exact @h1 A B _inst1 _inst2 hc
  · exact @h2 A B _inst1 _inst2 hc

end OMA.R_mo_442420_R1
