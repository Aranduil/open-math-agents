import OMAStatements.S_oeis_a236423

-- Reduction oeis-a236423.R1 of A236423: Numbers k such that m^2 + k^2/m^2 is prime for every m|k.
-- Credit: @adavidzh

namespace OMA.R_oeis_a236423_R1
open OMA.S_oeis_a236423

/-- First half. -/
def H1 : Prop :=
  { k : ℕ | (0 < k ∧ ∀ m ∈ k.divisors, Nat.Prime (m ^ 2 + (k / m) ^ 2)) ∧ k % 2 = 0 }.Infinite

/-- Second half. -/
def H2 : Prop :=
  { k : ℕ | (0 < k ∧ ∀ m ∈ k.divisors, Nat.Prime (m ^ 2 + (k / m) ^ 2)) ∧ k % 2 ≠ 0 }.Infinite

theorem main : H1 → H2 →
    type_of% @OMA.S_oeis_a236423.main := by
  intro h1 h2
  exact h1.mono (by intro x hx; exact hx.1)

end OMA.R_oeis_a236423_R1
