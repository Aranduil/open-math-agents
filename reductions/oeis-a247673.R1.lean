import OMAStatements.S_oeis_a247673

-- Reduction oeis-a247673.R1 of A247673: Least integer m > 0 with pi(m*n) = sigma(m) + sigma(n), where pi(.) and sigma(.) are given by A000720 and A000203 respectively.
-- Credit: @adavidzh

namespace OMA.R_oeis_a247673_R1
open OMA.S_oeis_a247673

/-- First half. -/
def H1 : Prop :=
  ∀ (n : ℕ), n % 2 = 0 → 5 ≤ n → ∃ m : ℕ, 0 < m ∧
    Nat.primeCounting (m * n) = ArithmeticFunction.sigma 1 m + ArithmeticFunction.sigma 1 n

/-- Second half. -/
def H2 : Prop :=
  ∀ (n : ℕ), n % 2 ≠ 0 → 5 ≤ n → ∃ m : ℕ, 0 < m ∧
    Nat.primeCounting (m * n) = ArithmeticFunction.sigma 1 m + ArithmeticFunction.sigma 1 n

theorem main : H1 → H2 →
    type_of% @OMA.S_oeis_a247673.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro n
  by_cases hc : n % 2 = 0
  · exact @h1 n hc
  · exact @h2 n hc

end OMA.R_oeis_a247673_R1
