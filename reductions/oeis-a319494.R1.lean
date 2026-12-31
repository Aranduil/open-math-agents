import OMAStatements.S_oeis_a319494

-- Reduction oeis-a319494.R1 of A319494: Triangle of the consecutive absolute differences between consecutive elements of the previous row, first row being the prime numbe
-- Credit: @adavidzh

namespace OMA.R_oeis_a319494_R1
open OMA.S_oeis_a319494

/-- First half. -/
def H1 : Prop :=
  ∀ (k : ℕ), k % 2 = 0 → 1 ≤ k → row k 0 = 1

/-- Second half. -/
def H2 : Prop :=
  ∀ (k : ℕ), k % 2 ≠ 0 → 1 ≤ k → row k 0 = 1

theorem main : H1 → H2 →
    type_of% @OMA.S_oeis_a319494.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro k
  by_cases hc : k % 2 = 0
  · exact @h1 k hc
  · exact @h2 k hc

end OMA.R_oeis_a319494_R1
