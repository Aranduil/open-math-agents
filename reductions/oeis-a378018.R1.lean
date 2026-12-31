import OMAStatements.S_oeis_a378018

-- Reduction oeis-a378018.R1 of A378018: Primes p which can be written as p = (A060735(k) +- next largest prime factor not in A060735(k)) for some k.
-- Credit: @adavidzh

namespace OMA.R_oeis_a378018_R1
open OMA.S_oeis_a378018

/-- First half. -/
def H1 : Prop :=
  { p : ℕ | (InA378018 p) ∧ p % 2 = 0 }.Infinite

/-- Second half. -/
def H2 : Prop :=
  { p : ℕ | (InA378018 p) ∧ p % 2 ≠ 0 }.Infinite

theorem main : H1 → H2 →
    type_of% @OMA.S_oeis_a378018.main := by
  intro h1 h2
  exact h1.mono (by intro x hx; exact hx.1)

end OMA.R_oeis_a378018_R1
