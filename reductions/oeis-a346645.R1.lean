import OMAStatements.S_oeis_a346645

-- Reduction oeis-a346645.R1 of A346645: Mersenne prime exponents p which are twin primes, so p-2 and/or p+2 is prime.
-- Credit: @adavidzh

namespace OMA.R_oeis_a346645_R1
open OMA.S_oeis_a346645

/-- First half. -/
def H1 : Prop :=
  { p : ℕ | (Nat.Prime (2 ^ p - 1) ∧ (Nat.Prime (p - 2) ∨ Nat.Prime (p + 2))) ∧ p % 2 = 0 }.Infinite

/-- Second half. -/
def H2 : Prop :=
  { p : ℕ | (Nat.Prime (2 ^ p - 1) ∧ (Nat.Prime (p - 2) ∨ Nat.Prime (p + 2))) ∧ p % 2 ≠ 0 }.Infinite

theorem main : H1 → H2 →
    type_of% @OMA.S_oeis_a346645.main := by
  intro h1 h2
  exact h1.mono (by intro x hx; exact hx.1)

end OMA.R_oeis_a346645_R1
