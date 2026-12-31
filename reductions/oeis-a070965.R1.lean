import OMAStatements.S_oeis_a070965

-- Reduction oeis-a070965.R1 of A070965: a(1) = 1; a(n+1) = sum{k|n} a(k) * mu(k), where the sum is over the positive divisors, k, of n; and mu(k) is the Moebius function.
-- Credit: @adavidzh

namespace OMA.R_oeis_a070965_R1
open OMA.S_oeis_a070965
open ArithmeticFunction

/-- First half. -/
def H1 : Prop :=
  ∀ (z : ℤ), z < 0 → ∃ n : ℕ, 1 ≤ n ∧ a n = z

/-- Second half. -/
def H2 : Prop :=
  ∀ (z : ℤ), ¬ (z < 0) → ∃ n : ℕ, 1 ≤ n ∧ a n = z

theorem main : H1 → H2 →
    type_of% @OMA.S_oeis_a070965.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro z
  by_cases hc : z < 0
  · exact @h1 z hc
  · exact @h2 z hc

end OMA.R_oeis_a070965_R1
