import OMAStatements.S_oeis_a333261

-- Reduction oeis-a333261.R1 of A333261: Numbers k such that A071324(k) = A071324(k+1).
-- Credit: @adavidzh

namespace OMA.R_oeis_a333261_R1
open OMA.S_oeis_a333261

/-- First half. -/
def H1 : Prop :=
  { k : ℕ | (1 ≤ k ∧ A071324 k = A071324 (k + 1)) ∧ k % 2 = 0 }.Infinite

/-- Second half. -/
def H2 : Prop :=
  { k : ℕ | (1 ≤ k ∧ A071324 k = A071324 (k + 1)) ∧ k % 2 ≠ 0 }.Infinite

theorem main : H1 → H2 →
    type_of% @OMA.S_oeis_a333261.main := by
  intro h1 h2
  exact h1.mono (by intro x hx; exact hx.1)

end OMA.R_oeis_a333261_R1
