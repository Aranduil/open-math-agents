import OMAStatements.S_oeis_a236242

-- Reduction oeis-a236242.R1 of A236242: Numbers m with C(2*m, m) + prime(m) prime, where C(2*m, m) = (2*m)!/(m!)^2.
-- Credit: @adavidzh

namespace OMA.R_oeis_a236242_R1
open OMA.S_oeis_a236242

/-- First half. -/
def H1 : Prop :=
  { m : ℕ | (T m) ∧ m % 2 = 0 }.Infinite

/-- Second half. -/
def H2 : Prop :=
  { m : ℕ | (T m) ∧ m % 2 ≠ 0 }.Infinite

theorem main : H1 → H2 →
    type_of% @OMA.S_oeis_a236242.main := by
  intro h1 h2
  exact h1.mono (by intro x hx; exact hx.1)

end OMA.R_oeis_a236242_R1
