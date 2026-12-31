import OMAStatements.S_oeis_a387048

-- Reduction oeis-a387048.R1 of A387048: Numbers k such that k^2 + sopfr(k)^2 is prime, where sopfr = A001414.
-- Credit: @adavidzh

namespace OMA.R_oeis_a387048_R1
open OMA.S_oeis_a387048

/-- First half. -/
def H1 : Prop :=
  { k : ℕ | ((k ^ 2 + sopfr k ^ 2).Prime) ∧ k % 2 = 0 }.Infinite

/-- Second half. -/
def H2 : Prop :=
  { k : ℕ | ((k ^ 2 + sopfr k ^ 2).Prime) ∧ k % 2 ≠ 0 }.Infinite

theorem main : H1 → H2 →
    type_of% @OMA.S_oeis_a387048.main := by
  intro h1 h2
  exact h1.mono (by intro x hx; exact hx.1)

end OMA.R_oeis_a387048_R1
