import OMAStatements.S_oeis_a188269

-- Reduction oeis-a188269.R1 of A188269: Prime numbers of the form k^4 + k^3 + 4*k^2 + 7*k + 5 = k^4 + (k+1)^3 + (k+2)^2.
-- Credit: @adavidzh

namespace OMA.R_oeis_a188269_R1
open OMA.S_oeis_a188269

/-- First half. -/
def H1 : Prop :=
  { p : ℕ | (p.Prime ∧ ∃ k : ℕ, p = k ^ 4 + (k + 1) ^ 3 + (k + 2) ^ 2) ∧ p % 2 = 0 }.Infinite

/-- Second half. -/
def H2 : Prop :=
  { p : ℕ | (p.Prime ∧ ∃ k : ℕ, p = k ^ 4 + (k + 1) ^ 3 + (k + 2) ^ 2) ∧ p % 2 ≠ 0 }.Infinite

theorem main : H1 → H2 →
    type_of% @OMA.S_oeis_a188269.main := by
  intro h1 h2
  exact h1.mono (by intro x hx; exact hx.1)

end OMA.R_oeis_a188269_R1
