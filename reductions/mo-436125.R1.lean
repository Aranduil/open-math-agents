import OMAStatements.S_mo_436125

-- Reduction mo-436125.R1 of Is this notion of "concrete bijection" transitive?
-- Credit: @adavidzh

namespace OMA.R_mo_436125_R1
open OMA.S_mo_436125
open FirstOrder

/-- First half. -/
def H1 : Prop :=
  ∀ (φ ψ χ : binaryLanguage.Sentence), Nonempty (binaryLanguage.Sentence) → ConcreteBijection φ ψ → ConcreteBijection ψ χ → ConcreteBijection φ χ

/-- Second half. -/
def H2 : Prop :=
  ∀ (φ ψ χ : binaryLanguage.Sentence), ¬ Nonempty (binaryLanguage.Sentence) → ConcreteBijection φ ψ → ConcreteBijection ψ χ → ConcreteBijection φ χ

theorem main : H1 → H2 →
    type_of% @OMA.S_mo_436125.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro φ ψ χ
  by_cases hc : Nonempty (binaryLanguage.Sentence)
  · exact @h1 φ ψ χ hc
  · exact @h2 φ ψ χ hc

end OMA.R_mo_436125_R1
