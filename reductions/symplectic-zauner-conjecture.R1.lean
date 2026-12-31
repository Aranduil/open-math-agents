import OMAStatements.S_symplectic_zauner_conjecture

-- Reduction symplectic-zauner-conjecture.R1 of Symplectic Zauner conjecture for real symplectic equiangular tight frames
-- Credit: @adavidzh

namespace OMA.R_symplectic_zauner_conjecture_R1
open OMA.S_symplectic_zauner_conjecture

/-- First half. -/
def H1 : Prop :=
  ∀ (d n : ℕ), d % 2 = 0 → 0 < d → Even d →
      ((∃ Φ : Matrix (Fin d) (Fin n) ℝ, IsETF Φ) ↔
        (n = d ∧ (d % 4 = 0 ∨ d = 2)) ∨ (n = d + 1 ∧ d % 4 = 2))

/-- Second half. -/
def H2 : Prop :=
  ∀ (d n : ℕ), d % 2 ≠ 0 → 0 < d → Even d →
      ((∃ Φ : Matrix (Fin d) (Fin n) ℝ, IsETF Φ) ↔
        (n = d ∧ (d % 4 = 0 ∨ d = 2)) ∨ (n = d + 1 ∧ d % 4 = 2))

theorem main : H1 → H2 →
    type_of% @OMA.S_symplectic_zauner_conjecture.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro d n
  by_cases hc : d % 2 = 0
  · exact @h1 d n hc
  · exact @h2 d n hc

end OMA.R_symplectic_zauner_conjecture_R1
