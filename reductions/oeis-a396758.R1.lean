import OMAStatements.S_oeis_a396758

-- Reduction oeis-a396758.R1 of A396758: Larger term of pairs of consecutive primes of the form p, p+6 where both primes eventually reach a value of 1 under iteration of t
-- Credit: @adavidzh

namespace OMA.R_oeis_a396758_R1
open OMA.S_oeis_a396758

/-- First half. -/
def H1 : Prop :=
  { p : ℕ | (IsPairStart p) ∧ p % 2 = 0 }.Infinite

/-- Second half. -/
def H2 : Prop :=
  { p : ℕ | (IsPairStart p) ∧ p % 2 ≠ 0 }.Infinite

theorem main : H1 → H2 →
    type_of% @OMA.S_oeis_a396758.main := by
  intro h1 h2
  exact h1.mono (by intro x hx; exact hx.1)

end OMA.R_oeis_a396758_R1
