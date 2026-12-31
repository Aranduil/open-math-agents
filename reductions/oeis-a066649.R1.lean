import OMAStatements.S_oeis_a066649

-- Reduction oeis-a066649.R1 of A066649: Primes of the form a^2 + b^3 with a, b > 0.
-- Credit: @adavidzh

namespace OMA.R_oeis_a066649_R1
open OMA.S_oeis_a066649

/-- First half. -/
def H1 : Prop :=
  { p : ℕ | (p.Prime ∧ ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ p = a ^ 2 + b ^ 3) ∧ p % 2 = 0 }.Infinite

/-- Second half. -/
def H2 : Prop :=
  { p : ℕ | (p.Prime ∧ ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ p = a ^ 2 + b ^ 3) ∧ p % 2 ≠ 0 }.Infinite

theorem main : H1 → H2 →
    type_of% @OMA.S_oeis_a066649.main := by
  intro h1 h2
  exact h1.mono (by intro x hx; exact hx.1)

end OMA.R_oeis_a066649_R1
