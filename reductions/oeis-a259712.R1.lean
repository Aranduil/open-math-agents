import OMAStatements.S_oeis_a259712

-- Reduction oeis-a259712.R1 of A259712: Least positive integer k such that prime(k) + prime(k*n) is a square.
-- Credit: @adavidzh

namespace OMA.R_oeis_a259712_R1
open OMA.S_oeis_a259712

/-- First half. -/
def H1 : Prop :=
  ∀ (n : ℕ), n % 2 = 0 → 0 < n → ∃ k : ℕ, 0 < k ∧ IsSquare (prime k + prime (k * n))

/-- Second half. -/
def H2 : Prop :=
  ∀ (n : ℕ), n % 2 ≠ 0 → 0 < n → ∃ k : ℕ, 0 < k ∧ IsSquare (prime k + prime (k * n))

theorem main : H1 → H2 →
    type_of% @OMA.S_oeis_a259712.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro n
  by_cases hc : n % 2 = 0
  · exact @h1 n hc
  · exact @h2 n hc

end OMA.R_oeis_a259712_R1
