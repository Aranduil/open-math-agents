import OMAStatements.S_oeis_a247965

-- Reduction oeis-a247965.R1 of A247965: a(n) is the smallest number k such that m*k^2+1 is prime for all m = 1 to n.
-- Credit: @adavidzh

namespace OMA.R_oeis_a247965_R1
open OMA.S_oeis_a247965

/-- First half. -/
def H1 : Prop :=
  ∀ (n : ℕ), n % 2 = 0 → 1 ≤ n → ∃ k : ℕ, 0 < k ∧ ∀ m : ℕ, 1 ≤ m → m ≤ n → (m * k ^ 2 + 1).Prime

/-- Second half. -/
def H2 : Prop :=
  ∀ (n : ℕ), n % 2 ≠ 0 → 1 ≤ n → ∃ k : ℕ, 0 < k ∧ ∀ m : ℕ, 1 ≤ m → m ≤ n → (m * k ^ 2 + 1).Prime

theorem main : H1 → H2 →
    type_of% @OMA.S_oeis_a247965.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro n
  by_cases hc : n % 2 = 0
  · exact @h1 n hc
  · exact @h2 n hc

end OMA.R_oeis_a247965_R1
