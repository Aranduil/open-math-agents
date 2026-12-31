import OMAStatements.S_oeis_a279056_c2

-- Reduction oeis-a279056-c2.R1 of A279056: Number of ways to write n as w^2 + x^2 + y^2 + z^2 with w a positive integer and x,y,z nonnegative integers such that x^3 + 4*y*z*
-- Credit: @adavidzh

namespace OMA.R_oeis_a279056_c2_R1
open OMA.S_oeis_a279056_c2

/-- First half. -/
def H1 : Prop :=
  ∀ (n : ℕ), n % 2 = 0 → 0 < n → (∃ v, Represents n v) ∧
      ((∃! v, Represents n v) → Listed n)

/-- Second half. -/
def H2 : Prop :=
  ∀ (n : ℕ), n % 2 ≠ 0 → 0 < n → (∃ v, Represents n v) ∧
      ((∃! v, Represents n v) → Listed n)

theorem main : H1 → H2 →
    type_of% @OMA.S_oeis_a279056_c2.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro n
  by_cases hc : n % 2 = 0
  · exact @h1 n hc
  · exact @h2 n hc

end OMA.R_oeis_a279056_c2_R1
