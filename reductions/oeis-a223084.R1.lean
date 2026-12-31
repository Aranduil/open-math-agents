import OMAStatements.S_oeis_a223084

-- Reduction oeis-a223084.R1 of A223084: Trajectory of 80 under the map n-> A006369(n).
-- Credit: @adavidzh

namespace OMA.R_oeis_a223084_R1
open OMA.S_oeis_a223084

/-- First half. -/
def H1 : Prop :=
  ∀ (n : ℕ), n % 2 = 0 → 2 ≤ n → a n ≠ a 1

/-- Second half. -/
def H2 : Prop :=
  ∀ (n : ℕ), n % 2 ≠ 0 → 2 ≤ n → a n ≠ a 1

theorem main : H1 → H2 →
    type_of% @OMA.S_oeis_a223084.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro n
  by_cases hc : n % 2 = 0
  · exact @h1 n hc
  · exact @h2 n hc

end OMA.R_oeis_a223084_R1
