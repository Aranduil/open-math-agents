import OMAStatements.S_oeis_a391775

-- Reduction oeis-a391775.R1 of A391775: Discriminants of totally real quartic fields in which every additively indecomposable element is a unit.
-- Credit: @adavidzh

namespace OMA.R_oeis_a391775_R1
open OMA.S_oeis_a391775

/-- First half. -/
def H1 : Prop :=
  { D : ℤ | (HasQuarticField D) ∧ D ≤ 1 }.Infinite

/-- Second half. -/
def H2 : Prop :=
  { D : ℤ | (HasQuarticField D) ∧ ¬ D ≤ 1 }.Infinite

theorem main : H1 → H2 →
    type_of% @OMA.S_oeis_a391775.main := by
  intro h1 h2
  exact h1.mono (by intro x hx; exact hx.1)

end OMA.R_oeis_a391775_R1
