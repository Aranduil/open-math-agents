import OMAStatements.S_oeis_a236509

-- Reduction oeis-a236509.R1 of A236509: Primes p with p + 2, p + 6 and prime(p) + 6 all prime.
-- Credit: @adavidzh

namespace OMA.R_oeis_a236509_R1
open OMA.S_oeis_a236509

/-- First half. -/
def H1 : Prop :=
  { p : ℕ | (T p) ∧ p % 2 = 0 }.Infinite

/-- Second half. -/
def H2 : Prop :=
  { p : ℕ | (T p) ∧ p % 2 ≠ 0 }.Infinite

theorem main : H1 → H2 →
    type_of% @OMA.S_oeis_a236509.main := by
  intro h1 h2
  exact h1.mono (by intro x hx; exact hx.1)

end OMA.R_oeis_a236509_R1
