import OMAStatements.S_oeis_a235914

-- Reduction oeis-a235914.R1 of A235914: Odd primes p = 2*m + 1 with m*(m-1) - prime(m) and m*(m+1) - prime(m) both prime.
-- Credit: @adavidzh

namespace OMA.R_oeis_a235914_R1
open OMA.S_oeis_a235914

/-- First half. -/
def H1 : Prop :=
  { p : ℕ | (T p) ∧ p % 2 = 0 }.Infinite

/-- Second half. -/
def H2 : Prop :=
  { p : ℕ | (T p) ∧ p % 2 ≠ 0 }.Infinite

theorem main : H1 → H2 →
    type_of% @OMA.S_oeis_a235914.main := by
  intro h1 h2
  exact h1.mono (by intro x hx; exact hx.1)

end OMA.R_oeis_a235914_R1
