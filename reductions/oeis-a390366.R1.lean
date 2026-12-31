import OMAStatements.S_oeis_a390366

-- Reduction oeis-a390366.R1 of A390366: The total length of the base n sequence when starting from 2 and creating the smallest unused prime number, when read in base n, b
-- Credit: @adavidzh

namespace OMA.R_oeis_a390366_R1
open OMA.S_oeis_a390366

/-- First half. -/
def H1 : Prop :=
  ∀ (b : ℕ), b % 2 = 0 → 2 ≤ b → Terminates b

/-- Second half. -/
def H2 : Prop :=
  ∀ (b : ℕ), b % 2 ≠ 0 → 2 ≤ b → Terminates b

theorem main : H1 → H2 →
    type_of% @OMA.S_oeis_a390366.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro b
  by_cases hc : b % 2 = 0
  · exact @h1 b hc
  · exact @h2 b hc

end OMA.R_oeis_a390366_R1
