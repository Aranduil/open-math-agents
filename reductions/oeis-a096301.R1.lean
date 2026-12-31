import OMAStatements.S_oeis_a096301

-- Reduction oeis-a096301.R1 of A096301: Product of nonzero digits(sum of digits(n^n)).
-- Credit: @adavidzh

namespace OMA.R_oeis_a096301_R1
open OMA.S_oeis_a096301

/-- First half. -/
def H1 : Prop :=
  { n : ℕ | (0 < n ∧ a n = a (n + 1)) ∧ n % 2 = 0 }.Infinite

/-- Second half. -/
def H2 : Prop :=
  { n : ℕ | (0 < n ∧ a n = a (n + 1)) ∧ n % 2 ≠ 0 }.Infinite

theorem main : H1 → H2 →
    type_of% @OMA.S_oeis_a096301.main := by
  intro h1 h2
  exact h1.mono (by intro x hx; exact hx.1)

end OMA.R_oeis_a096301_R1
