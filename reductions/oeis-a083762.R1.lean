import OMAStatements.S_oeis_a083762

-- Reduction oeis-a083762.R1 of A083762: Rearrangement of natural numbers such that concatenation of terms beginning with the first one with a 1 as the least significant d
-- Credit: @adavidzh

namespace OMA.R_oeis_a083762_R1
open OMA.S_oeis_a083762

/-- First half. -/
def H1 : Prop :=
  ∀ (m : ℕ), m % 2 = 0 → 0 < m → ∃ n : ℕ, a n = m

/-- Second half. -/
def H2 : Prop :=
  ∀ (m : ℕ), m % 2 ≠ 0 → 0 < m → ∃ n : ℕ, a n = m

theorem main : H1 → H2 →
    type_of% @OMA.S_oeis_a083762.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro m
  by_cases hc : m % 2 = 0
  · exact @h1 m hc
  · exact @h2 m hc

end OMA.R_oeis_a083762_R1
