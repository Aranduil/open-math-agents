import OMAStatements.S_oeis_a260803

-- Reduction oeis-a260803.R1 of A260803: Number of ways to write n as n = x*y*z + x + y + z where 1 <= x <= y <= z <= n.
-- Credit: @adavidzh

namespace OMA.R_oeis_a260803_R1
open OMA.S_oeis_a260803

/-- First half. -/
def H1 : Prop :=
  { n : ℕ | (a n = 0) ∧ n % 2 = 0 }.Infinite

/-- Second half. -/
def H2 : Prop :=
  { n : ℕ | (a n = 0) ∧ n % 2 ≠ 0 }.Infinite

theorem main : H1 → H2 →
    type_of% @OMA.S_oeis_a260803.main := by
  intro h1 h2
  exact h1.mono (by intro x hx; exact hx.1)

end OMA.R_oeis_a260803_R1
