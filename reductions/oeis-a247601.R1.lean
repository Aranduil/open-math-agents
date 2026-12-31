import OMAStatements.S_oeis_a247601

-- Reduction oeis-a247601.R1 of A247601: Least positive integer m with pi(m*n) = phi(m), where pi(.) is the prime-counting function and phi(.) is Euler's totient function.
-- Credit: @adavidzh

namespace OMA.R_oeis_a247601_R1
open OMA.S_oeis_a247601

/-- First half. -/
def H1 : Prop :=
  ∀ (n : ℕ), n % 2 = 0 → 0 < n → ∃ m : ℕ, 0 < m ∧ Nat.primeCounting (m * n) = Nat.totient m

/-- Second half. -/
def H2 : Prop :=
  ∀ (n : ℕ), n % 2 ≠ 0 → 0 < n → ∃ m : ℕ, 0 < m ∧ Nat.primeCounting (m * n) = Nat.totient m

theorem main : H1 → H2 →
    type_of% @OMA.S_oeis_a247601.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro n
  by_cases hc : n % 2 = 0
  · exact @h1 n hc
  · exact @h2 n hc

end OMA.R_oeis_a247601_R1
