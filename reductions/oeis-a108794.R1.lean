import OMAStatements.S_oeis_a108794

-- Reduction oeis-a108794.R1 of A108794: Primes whose 10's complement is a semiprime, i.e., p is prime and 10^L - p is a semiprime, where L is the number of digits in p.
-- Credit: @adavidzh

namespace OMA.R_oeis_a108794_R1
open OMA.S_oeis_a108794

/-- First half. -/
def H1 : Prop :=
  { p : ℕ | (IsA108794 p ∧ IsA108794 (p + 2)) ∧ p % 2 = 0 }.Infinite

/-- Second half. -/
def H2 : Prop :=
  { p : ℕ | (IsA108794 p ∧ IsA108794 (p + 2)) ∧ p % 2 ≠ 0 }.Infinite

theorem main : H1 → H2 →
    type_of% @OMA.S_oeis_a108794.main := by
  intro h1 h2
  exact h1.mono (by intro x hx; exact hx.1)

end OMA.R_oeis_a108794_R1
