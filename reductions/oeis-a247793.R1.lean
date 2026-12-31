import OMAStatements.S_oeis_a247793

-- Reduction oeis-a247793.R1 of A247793: Least integer m > 0 such that pi(m*n) divides prime(m) + prime(n), where pi(x) denotes the number of primes not exceeding x.
-- Credit: @adavidzh

namespace OMA.R_oeis_a247793_R1
open OMA.S_oeis_a247793

/-- First half. -/
def H1 : Prop :=
  ∀ (n : ℕ), n % 2 = 0 → 1 ≤ n → ∃ m : ℕ, 0 < m ∧ Nat.primeCounting (m * n) ∣ prime m + prime n

/-- Second half. -/
def H2 : Prop :=
  ∀ (n : ℕ), n % 2 ≠ 0 → 1 ≤ n → ∃ m : ℕ, 0 < m ∧ Nat.primeCounting (m * n) ∣ prime m + prime n

theorem main : H1 → H2 →
    type_of% @OMA.S_oeis_a247793.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro n
  by_cases hc : n % 2 = 0
  · exact @h1 n hc
  · exact @h2 n hc

end OMA.R_oeis_a247793_R1
