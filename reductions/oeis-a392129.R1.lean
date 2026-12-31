import OMAStatements.S_oeis_a392129

-- Reduction oeis-a392129.R1 of A392129: Integers k such that there are i groups of order k+i up to isomorphism, for 1 <= i <= 6.
-- Credit: @adavidzh

namespace OMA.R_oeis_a392129_R1
open OMA.S_oeis_a392129

/-- First half. -/
def H1 : Prop :=
  { k : ℕ | (InA392129 k) ∧ k % 2 = 0 }.Infinite

/-- Second half. -/
def H2 : Prop :=
  { k : ℕ | (InA392129 k) ∧ k % 2 ≠ 0 }.Infinite

theorem main : H1 → H2 →
    type_of% @OMA.S_oeis_a392129.main := by
  intro h1 h2
  exact h1.mono (by intro x hx; exact hx.1)

end OMA.R_oeis_a392129_R1
