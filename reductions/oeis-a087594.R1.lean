import OMAStatements.S_oeis_a087594

-- Reduction oeis-a087594.R1 of A087594: Define dd(n) = the number formed by concatenating the absolute difference of successive digits. Sequence contains primes p such th
-- Credit: @adavidzh

namespace OMA.R_oeis_a087594_R1
open OMA.S_oeis_a087594

/-- First half. -/
def H1 : Prop :=
  { p : ℕ | (T p) ∧ p % 2 = 0 }.Infinite

/-- Second half. -/
def H2 : Prop :=
  { p : ℕ | (T p) ∧ p % 2 ≠ 0 }.Infinite

theorem main : H1 → H2 →
    type_of% @OMA.S_oeis_a087594.main := by
  intro h1 h2
  exact h1.mono (by intro x hx; exact hx.1)

end OMA.R_oeis_a087594_R1
