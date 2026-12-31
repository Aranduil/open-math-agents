import OMAStatements.S_oeis_a084141

-- Reduction oeis-a084141.R1 of A084141: a(n) is the index in sequence A084138 when the value of that sequence is 1; i.e., there is exactly one case where there are exactl
-- Credit: @adavidzh

namespace OMA.R_oeis_a084141_R1
open OMA.S_oeis_a084141

/-- First half. -/
def H1 : Prop :=
  { k : ℕ | (∃! m : ℕ, 0 < m ∧ cnt m = k) ∧ k % 2 = 0 }.Infinite

/-- Second half. -/
def H2 : Prop :=
  { k : ℕ | (∃! m : ℕ, 0 < m ∧ cnt m = k) ∧ k % 2 ≠ 0 }.Infinite

theorem main : H1 → H2 →
    type_of% @OMA.S_oeis_a084141.main := by
  intro h1 h2
  exact h1.mono (by intro x hx; exact hx.1)

end OMA.R_oeis_a084141_R1
