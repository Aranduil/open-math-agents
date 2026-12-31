import OMAStatements.S_mo_225759

-- Reduction mo-225759.R1 of Exotic line arrangements
-- Credit: @adavidzh

namespace OMA.R_mo_225759_R1
open OMA.S_mo_225759
open scoped Manifold ContDiff

/-- First half. -/
def H1 : Prop :=
  ∀ (S T : Finset (AffineSubspace ℂ (ℂ × ℂ))), S.Nonempty → (∀ l ∈ S, IsComplexLine l) →
      (∀ l ∈ T, IsComplexLine l) →
      Nonempty (complement S ≃ₜ complement T) →
      Nonempty (Diffeomorph 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) (complement S) (complement T) ∞)

/-- Second half. -/
def H2 : Prop :=
  ∀ (S T : Finset (AffineSubspace ℂ (ℂ × ℂ))), ¬ S.Nonempty → (∀ l ∈ S, IsComplexLine l) →
      (∀ l ∈ T, IsComplexLine l) →
      Nonempty (complement S ≃ₜ complement T) →
      Nonempty (Diffeomorph 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) (complement S) (complement T) ∞)

theorem main : H1 → H2 →
    type_of% @OMA.S_mo_225759.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro S T
  by_cases hc : S.Nonempty
  · exact @h1 S T hc
  · exact @h2 S T hc

end OMA.R_mo_225759_R1
