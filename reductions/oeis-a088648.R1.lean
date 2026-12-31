import OMAStatements.S_oeis_a088648

-- Reduction oeis-a088648.R1 of A088648: a(1) = 1, then the smallest odd number not occurring earlier such that the concatenation a(r), a(s) is composite for all s > r.
-- Credit: @adavidzh

namespace OMA.R_oeis_a088648_R1
open OMA.S_oeis_a088648

/-- First half. -/
def H1 : Prop :=
  { n : ℕ | (a n % 10 ≠ 5) ∧ n % 2 = 0 }.Infinite

/-- Second half. -/
def H2 : Prop :=
  { n : ℕ | (a n % 10 ≠ 5) ∧ n % 2 ≠ 0 }.Infinite

theorem main : H1 → H2 →
    type_of% @OMA.S_oeis_a088648.main := by
  intro h1 h2
  exact h1.mono (by intro x hx; exact hx.1)

end OMA.R_oeis_a088648_R1
