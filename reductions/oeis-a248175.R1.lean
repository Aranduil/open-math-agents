import OMAStatements.S_oeis_a248175

-- Reduction oeis-a248175.R1 of A248175: Least positive integer m such that m + n divides q(m*n), where q(.) is the strict partition function given by A000009.
-- Credit: @adavidzh

namespace OMA.R_oeis_a248175_R1
open OMA.S_oeis_a248175

/-- First half. -/
def H1 : Prop :=
  ∀ (n : ℕ), n % 2 = 0 → 0 < n → ∃ m : ℕ, 0 < m ∧ m + n ∣ q (m * n)

/-- Second half. -/
def H2 : Prop :=
  ∀ (n : ℕ), n % 2 ≠ 0 → 0 < n → ∃ m : ℕ, 0 < m ∧ m + n ∣ q (m * n)

theorem main : H1 → H2 →
    type_of% @OMA.S_oeis_a248175.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro n
  by_cases hc : n % 2 = 0
  · exact @h1 n hc
  · exact @h2 n hc

end OMA.R_oeis_a248175_R1
