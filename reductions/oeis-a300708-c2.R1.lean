import OMAStatements.S_oeis_a300708_c2

-- Reduction oeis-a300708-c2.R1 of A300708: Number of ways to write n as x^2 + y^2 + z^2 + w^2 with x,y,z,w nonnegative integers and z <= w such that x or y is a square and x
-- Credit: @adavidzh

namespace OMA.R_oeis_a300708_c2_R1
open OMA.S_oeis_a300708_c2

/-- First half. -/
def H1 : Prop :=
  ∀ (n : ℕ), n % 2 = 0 → (∃ v, Represents n v) ∧
      ((∃! v, Represents n v) → Listed n)

/-- Second half. -/
def H2 : Prop :=
  ∀ (n : ℕ), n % 2 ≠ 0 → (∃ v, Represents n v) ∧
      ((∃! v, Represents n v) → Listed n)

theorem main : H1 → H2 →
    type_of% @OMA.S_oeis_a300708_c2.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro n
  by_cases hc : n % 2 = 0
  · exact @h1 n hc
  · exact @h2 n hc

end OMA.R_oeis_a300708_c2_R1
