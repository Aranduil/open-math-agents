import OMAStatements.S_oeis_a280681

-- Reduction oeis-a280681.R1 of A280681: Numbers k such that Fibonacci(k) is a totient.
-- Credit: @adavidzh

namespace OMA.R_oeis_a280681_R1
open OMA.S_oeis_a280681

/-- First half. -/
def H1 : Prop :=
  { k : ℕ | (IsTerm k) ∧ k % 2 = 0 }.Infinite

/-- Second half. -/
def H2 : Prop :=
  { k : ℕ | (IsTerm k) ∧ k % 2 ≠ 0 }.Infinite

theorem main : H1 → H2 →
    type_of% @OMA.S_oeis_a280681.main := by
  intro h1 h2
  exact h1.mono (by intro x hx; exact hx.1)

end OMA.R_oeis_a280681_R1
