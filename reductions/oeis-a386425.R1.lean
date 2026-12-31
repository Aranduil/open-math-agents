import OMAStatements.S_oeis_a386425

-- Reduction oeis-a386425.R1 of A386425: Odd composites k such that sigma(k) has the same powerful part as k, where sigma is the sum of divisors function.
-- Credit: @adavidzh

namespace OMA.R_oeis_a386425_R1
open OMA.S_oeis_a386425

/-- First half. -/
def H1 : Prop :=
  ∀ (k : ℕ), k % 2 = 0 → InA386425 k → ¬ IsSquare k

/-- Second half. -/
def H2 : Prop :=
  ∀ (k : ℕ), k % 2 ≠ 0 → InA386425 k → ¬ IsSquare k

theorem main : H1 → H2 →
    type_of% @OMA.S_oeis_a386425.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro k
  by_cases hc : k % 2 = 0
  · exact @h1 k hc
  · exact @h2 k hc

end OMA.R_oeis_a386425_R1
