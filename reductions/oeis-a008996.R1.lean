import OMAStatements.S_oeis_a008996

-- Reduction oeis-a008996.R1 of A008996: Increasing length runs of consecutive composite numbers (records).
-- Credit: @adavidzh

namespace OMA.R_oeis_a008996_R1
open OMA.S_oeis_a008996

/-- First half. -/
def H1 : Prop :=
  ∀ (n : ℕ), n % 2 = 0 → 1 ≤ n → a n ≤ n ^ 2

/-- Second half. -/
def H2 : Prop :=
  ∀ (n : ℕ), n % 2 ≠ 0 → 1 ≤ n → a n ≤ n ^ 2

theorem main : H1 → H2 →
    type_of% @OMA.S_oeis_a008996.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro n
  by_cases hc : n % 2 = 0
  · exact @h1 n hc
  · exact @h2 n hc

end OMA.R_oeis_a008996_R1
