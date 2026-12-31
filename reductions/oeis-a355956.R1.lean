import OMAStatements.S_oeis_a355956

-- Reduction oeis-a355956.R1 of A355956: Index k of partition function p such that p(k) is a member of a cousin prime pair.
-- Credit: @adavidzh

namespace OMA.R_oeis_a355956_R1
open OMA.S_oeis_a355956

/-- First half. -/
def H1 : Prop :=
  { k : ℕ | ((partNum k).Prime ∧ ((partNum k + 4).Prime ∨ (partNum k - 4).Prime)) ∧ k % 2 = 0 }.Infinite

/-- Second half. -/
def H2 : Prop :=
  { k : ℕ | ((partNum k).Prime ∧ ((partNum k + 4).Prime ∨ (partNum k - 4).Prime)) ∧ k % 2 ≠ 0 }.Infinite

theorem main : H1 → H2 →
    type_of% @OMA.S_oeis_a355956.main := by
  intro h1 h2
  exact h1.mono (by intro x hx; exact hx.1)

end OMA.R_oeis_a355956_R1
