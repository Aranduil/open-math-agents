import OMAStatements.S_oeis_a355728

-- Reduction oeis-a355728.R1 of A355728: Indices k of partition function where consecutive p(k) and p(k+1) are prime.
-- Credit: @adavidzh

namespace OMA.R_oeis_a355728_R1
open OMA.S_oeis_a355728

/-- First half. -/
def H1 : Prop :=
  { k : ℕ | (1 ≤ k ∧ (partitionCount k).Prime ∧ (partitionCount (k + 1)).Prime) ∧ k % 2 = 0 }.Infinite

/-- Second half. -/
def H2 : Prop :=
  { k : ℕ | (1 ≤ k ∧ (partitionCount k).Prime ∧ (partitionCount (k + 1)).Prime) ∧ k % 2 ≠ 0 }.Infinite

theorem main : H1 → H2 →
    type_of% @OMA.S_oeis_a355728.main := by
  intro h1 h2
  exact h1.mono (by intro x hx; exact hx.1)

end OMA.R_oeis_a355728_R1
