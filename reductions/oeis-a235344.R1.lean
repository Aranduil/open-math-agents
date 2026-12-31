import OMAStatements.S_oeis_a235344

-- Reduction oeis-a235344.R1 of A235344: Numbers m with m - 1, m + 1 and q(m) + 1 all prime, where q(.) is the strict partition function (A000009).
-- Credit: @adavidzh

namespace OMA.R_oeis_a235344_R1
open OMA.S_oeis_a235344

/-- First half. -/
def H1 : Prop :=
  { m : ℕ | (T m) ∧ m % 2 = 0 }.Infinite

/-- Second half. -/
def H2 : Prop :=
  { m : ℕ | (T m) ∧ m % 2 ≠ 0 }.Infinite

theorem main : H1 → H2 →
    type_of% @OMA.S_oeis_a235344.main := by
  intro h1 h2
  exact h1.mono (by intro x hx; exact hx.1)

end OMA.R_oeis_a235344_R1
