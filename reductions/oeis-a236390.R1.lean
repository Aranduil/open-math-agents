import OMAStatements.S_oeis_a236390

-- Reduction oeis-a236390.R1 of A236390: Positive integers m with 2^m*p(m) + 1 prime, where p(.) is the partition function (A000041).
-- Credit: @adavidzh

namespace OMA.R_oeis_a236390_R1
open OMA.S_oeis_a236390

/-- First half. -/
def H1 : Prop :=
  { m : ℕ | (T m) ∧ m % 2 = 0 }.Infinite

/-- Second half. -/
def H2 : Prop :=
  { m : ℕ | (T m) ∧ m % 2 ≠ 0 }.Infinite

theorem main : H1 → H2 →
    type_of% @OMA.S_oeis_a236390.main := by
  intro h1 h2
  exact h1.mono (by intro x hx; exact hx.1)

end OMA.R_oeis_a236390_R1
