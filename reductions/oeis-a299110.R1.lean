import OMAStatements.S_oeis_a299110

-- Reduction oeis-a299110.R1 of A299110: Prime(r) for r such that prime(r) - prime(r-1) = 12 and prime(r-1) - prime(r-2) = 2.
-- Credit: @adavidzh

namespace OMA.R_oeis_a299110_R1
open OMA.S_oeis_a299110

/-- First half. -/
def H1 : Prop :=
  { p : ℕ | (hasGaps p) ∧ p % 2 = 0 }.Infinite

/-- Second half. -/
def H2 : Prop :=
  { p : ℕ | (hasGaps p) ∧ p % 2 ≠ 0 }.Infinite

theorem main : H1 → H2 →
    type_of% @OMA.S_oeis_a299110.main := by
  intro h1 h2
  exact h1.mono (by intro x hx; exact hx.1)

end OMA.R_oeis_a299110_R1
