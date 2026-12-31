import OMAStatements.S_oeis_a348176

-- Reduction oeis-a348176.R1 of A348176: Numbers m such that the number of symmetrically distributed consecutive primes centered at m sets a new record.
-- Credit: @adavidzh

namespace OMA.R_oeis_a348176_R1
open OMA.S_oeis_a348176

/-- First half. -/
def H1 : Prop :=
  { m : ℕ | (IsA348176 m) ∧ m % 2 = 0 }.Infinite

/-- Second half. -/
def H2 : Prop :=
  { m : ℕ | (IsA348176 m) ∧ m % 2 ≠ 0 }.Infinite

theorem main : H1 → H2 →
    type_of% @OMA.S_oeis_a348176.main := by
  intro h1 h2
  exact h1.mono (by intro x hx; exact hx.1)

end OMA.R_oeis_a348176_R1
