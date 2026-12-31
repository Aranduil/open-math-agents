import OMAStatements.S_oeis_a247233

-- Reduction oeis-a247233.R1 of A247233: Smallest m such that A075323(m) = n-th odd prime, or zero, if no such m exists.
-- Credit: @adavidzh

namespace OMA.R_oeis_a247233_R1
open OMA.S_oeis_a247233

/-- First half. -/
def H1 : Prop :=
  ∀ (m : ℕ), m % 2 = 0 → 1 ≤ m → A m ≠ 2683

/-- Second half. -/
def H2 : Prop :=
  ∀ (m : ℕ), m % 2 ≠ 0 → 1 ≤ m → A m ≠ 2683

theorem main : H1 → H2 →
    type_of% @OMA.S_oeis_a247233.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro m
  by_cases hc : m % 2 = 0
  · exact @h1 m hc
  · exact @h2 m hc

end OMA.R_oeis_a247233_R1
