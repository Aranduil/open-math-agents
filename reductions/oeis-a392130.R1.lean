import OMAStatements.S_oeis_a392130

-- Reduction oeis-a392130.R1 of A392130: Integers k such that there are i groups of order k+1 up to isomorphism, for i=1,2,3,4,5,6,7.
-- Credit: @adavidzh

namespace OMA.R_oeis_a392130_R1
open OMA.S_oeis_a392130

/-- First half. -/
def H1 : Prop :=
  { k : ℕ | (∀ i : Fin 7, ExactlyGroups (k + i.val + 1) (i.val + 1)) ∧ k % 2 = 0 }.Infinite

/-- Second half. -/
def H2 : Prop :=
  { k : ℕ | (∀ i : Fin 7, ExactlyGroups (k + i.val + 1) (i.val + 1)) ∧ k % 2 ≠ 0 }.Infinite

theorem main : H1 → H2 →
    type_of% @OMA.S_oeis_a392130.main := by
  intro h1 h2
  exact h1.mono (by intro x hx; exact hx.1)

end OMA.R_oeis_a392130_R1
