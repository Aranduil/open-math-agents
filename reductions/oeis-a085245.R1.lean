import OMAStatements.S_oeis_a085245

-- Reduction oeis-a085245.R1 of A085245: Least k such that k*2^n + 1 is a semiprime.
-- Credit: @adavidzh

namespace OMA.R_oeis_a085245_R1
open OMA.S_oeis_a085245

/-- First half. -/
def H1 : Prop :=
  { n : ℕ | (IsSemiprime (78557 * 2 ^ n + 1)) ∧ n % 2 = 0 }.Infinite

/-- Second half. -/
def H2 : Prop :=
  { n : ℕ | (IsSemiprime (78557 * 2 ^ n + 1)) ∧ n % 2 ≠ 0 }.Infinite

theorem main : H1 → H2 →
    type_of% @OMA.S_oeis_a085245.main := by
  intro h1 h2
  exact h1.mono (by intro x hx; exact hx.1)

end OMA.R_oeis_a085245_R1
