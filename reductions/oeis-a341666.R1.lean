import OMAStatements.S_oeis_a341666

-- Reduction oeis-a341666.R1 of A341666: Primes p such that p^6 - 1 has 384 divisors.
-- Credit: @adavidzh

namespace OMA.R_oeis_a341666_R1
open OMA.S_oeis_a341666

/-- First half. -/
def H1 : Prop :=
  { p : ℕ | (p.Prime ∧ (p ^ 6 - 1).divisors.card = 384) ∧ p % 2 = 0 }.Infinite

/-- Second half. -/
def H2 : Prop :=
  { p : ℕ | (p.Prime ∧ (p ^ 6 - 1).divisors.card = 384) ∧ p % 2 ≠ 0 }.Infinite

theorem main : H1 → H2 →
    type_of% @OMA.S_oeis_a341666.main := by
  intro h1 h2
  exact h1.mono (by intro x hx; exact hx.1)

end OMA.R_oeis_a341666_R1
