import OMAStatements.S_oeis_a248144

-- Reduction oeis-a248144.R1 of A248144: Least positive integer m such that m + n divides p(m*n), where p(.) is the partition function given by A000041.
-- Credit: @adavidzh

namespace OMA.R_oeis_a248144_R1
open OMA.S_oeis_a248144

/-- First half. -/
def H1 : Prop :=
  ∀ (n : ℕ), n % 2 = 0 → 0 < n → ∃ m : ℕ, 0 < m ∧ m + n ∣ p (m * n)

/-- Second half. -/
def H2 : Prop :=
  ∀ (n : ℕ), n % 2 ≠ 0 → 0 < n → ∃ m : ℕ, 0 < m ∧ m + n ∣ p (m * n)

theorem main : H1 → H2 →
    type_of% @OMA.S_oeis_a248144.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro n
  by_cases hc : n % 2 = 0
  · exact @h1 n hc
  · exact @h2 n hc

end OMA.R_oeis_a248144_R1
