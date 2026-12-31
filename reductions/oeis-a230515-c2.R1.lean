import OMAStatements.S_oeis_a230515_c2

-- Reduction oeis-a230515-c2.R1 of A230515: Numbers n such that n*(n+1)-1 is a Sophie Germain prime.
-- Credit: @adavidzh

namespace OMA.R_oeis_a230515_c2_R1
open OMA.S_oeis_a230515_c2

/-- First half. -/
def H1 : Prop :=
  { n : ℕ | (IsTerm n) ∧ n % 2 = 0 }.Infinite

/-- Second half. -/
def H2 : Prop :=
  { n : ℕ | (IsTerm n) ∧ n % 2 ≠ 0 }.Infinite

theorem main : H1 → H2 →
    type_of% @OMA.S_oeis_a230515_c2.main := by
  intro h1 h2
  exact h1.mono (by intro x hx; exact hx.1)

end OMA.R_oeis_a230515_c2_R1
