import OMAStatements.S_oeis_a333846

-- Reduction oeis-a333846.R1 of A333846: Numbers k such that the number of primes between k^2 and (k+1)^2 increases to a new record.
-- Credit: @adavidzh

namespace OMA.R_oeis_a333846_R1
open OMA.S_oeis_a333846

/-- First half. -/
def H1 : Prop :=
  ∀ (n : ℕ), n % 2 = 0 → 0 < n → ∃ p : ℕ, Nat.Prime p ∧ n ^ 2 < p ∧ p < (n + 1) ^ 2

/-- Second half. -/
def H2 : Prop :=
  ∀ (n : ℕ), n % 2 ≠ 0 → 0 < n → ∃ p : ℕ, Nat.Prime p ∧ n ^ 2 < p ∧ p < (n + 1) ^ 2

theorem main : H1 → H2 →
    type_of% @OMA.S_oeis_a333846.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro n
  by_cases hc : n % 2 = 0
  · exact @h1 n hc
  · exact @h2 n hc

end OMA.R_oeis_a333846_R1
