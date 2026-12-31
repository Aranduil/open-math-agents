import OMAStatements.S_oeis_a102612

-- Reduction oeis-a102612.R1 of A102612: First nonzero terms in the sequences formed by the unique count of primes between an and (a+1)n.
-- Credit: @adavidzh

namespace OMA.R_oeis_a102612_R1
open OMA.S_oeis_a102612

/-- First half. -/
def H1 : Prop :=
  { a : ℕ | (contributes a) ∧ a % 2 = 0 }.Infinite

/-- Second half. -/
def H2 : Prop :=
  { a : ℕ | (contributes a) ∧ a % 2 ≠ 0 }.Infinite

theorem main : H1 → H2 →
    type_of% @OMA.S_oeis_a102612.main := by
  intro h1 h2
  exact h1.mono (by intro x hx; exact hx.1)

end OMA.R_oeis_a102612_R1
