import OMAStatements.S_oeis_a243839

-- Reduction oeis-a243839.R1 of A243839: Positive integers n such that prime(n+i) is a primitive root modulo prime(n+j) for any distinct i and j among 0, 1, 2, 3.
-- Credit: @adavidzh

namespace OMA.R_oeis_a243839_R1
open OMA.S_oeis_a243839

/-- First half. -/
def H1 : Prop :=
  { n : ℕ | (T n) ∧ n % 2 = 0 }.Infinite

/-- Second half. -/
def H2 : Prop :=
  { n : ℕ | (T n) ∧ n % 2 ≠ 0 }.Infinite

theorem main : H1 → H2 →
    type_of% @OMA.S_oeis_a243839.main := by
  intro h1 h2
  exact h1.mono (by intro x hx; exact hx.1)

end OMA.R_oeis_a243839_R1
