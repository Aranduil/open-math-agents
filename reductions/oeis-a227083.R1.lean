import OMAStatements.S_oeis_a227083

-- Reduction oeis-a227083.R1 of A227083: Number of ways to write n as a + b/2 with a and b terms of the sequence A008407.
-- Credit: @adavidzh

namespace OMA.R_oeis_a227083_R1
open OMA.S_oeis_a227083

/-- First half. -/
def H1 : Prop :=
  ∀ (n : ℕ), n % 2 = 0 → 4 < n → ∃ j k : ℕ, 2 ≤ j ∧ 2 ≤ k ∧ 2 * s j + s k = 2 * n

/-- Second half. -/
def H2 : Prop :=
  ∀ (n : ℕ), n % 2 ≠ 0 → 4 < n → ∃ j k : ℕ, 2 ≤ j ∧ 2 ≤ k ∧ 2 * s j + s k = 2 * n

theorem main : H1 → H2 →
    type_of% @OMA.S_oeis_a227083.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro n
  by_cases hc : n % 2 = 0
  · exact @h1 n hc
  · exact @h2 n hc

end OMA.R_oeis_a227083_R1
