import OMAStatements.S_oeis_a086537

-- Reduction oeis-a086537.R1 of A086537: Beginning with 1, the smallest number not yet seen such that every partial sum has a distinct prime signature.
-- Credit: @adavidzh

namespace OMA.R_oeis_a086537_R1
open OMA.S_oeis_a086537

/-- First half. -/
def H1 : Prop :=
  ∀ (m : ℕ), m % 2 = 0 → 1 ≤ m → ∃ n : ℕ, a n = m

/-- Second half. -/
def H2 : Prop :=
  ∀ (m : ℕ), m % 2 ≠ 0 → 1 ≤ m → ∃ n : ℕ, a n = m

theorem main : H1 → H2 →
    type_of% @OMA.S_oeis_a086537.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro m
  by_cases hc : m % 2 = 0
  · exact @h1 m hc
  · exact @h2 m hc

end OMA.R_oeis_a086537_R1
