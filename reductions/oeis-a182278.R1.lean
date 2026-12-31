import OMAStatements.S_oeis_a182278

-- Reduction oeis-a182278.R1 of A182278: Indices n such that A068869(n)<A068869(n-1).
-- Credit: @adavidzh

namespace OMA.R_oeis_a182278_R1
open OMA.S_oeis_a182278

/-- First half. -/
def H1 : Prop :=
  { n : ℕ | (2 ≤ n ∧ squareGap n < squareGap (n - 1)) ∧ n % 2 = 0 }.Infinite

/-- Second half. -/
def H2 : Prop :=
  { n : ℕ | (2 ≤ n ∧ squareGap n < squareGap (n - 1)) ∧ n % 2 ≠ 0 }.Infinite

theorem main : H1 → H2 →
    type_of% @OMA.S_oeis_a182278.main := by
  intro h1 h2
  exact h1.mono (by intro x hx; exact hx.1)

end OMA.R_oeis_a182278_R1
