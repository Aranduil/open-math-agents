import OMAStatements.S_oeis_a257922

-- Reduction oeis-a257922.R1 of A257922: Practical numbers m with m-1 and m+1 both prime, and prime(m)-1 and prime(m)+1 both practical.
-- Credit: @adavidzh

namespace OMA.R_oeis_a257922_R1
open OMA.S_oeis_a257922

/-- First half. -/
def H1 : Prop :=
  { m : ℕ | (T m) ∧ m % 2 = 0 }.Infinite

/-- Second half. -/
def H2 : Prop :=
  { m : ℕ | (T m) ∧ m % 2 ≠ 0 }.Infinite

theorem main : H1 → H2 →
    type_of% @OMA.S_oeis_a257922.main := by
  intro h1 h2
  exact h1.mono (by intro x hx; exact hx.1)

end OMA.R_oeis_a257922_R1
