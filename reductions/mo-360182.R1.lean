import OMAStatements.S_mo_360182

-- Reduction mo-360182.R1 of Are there infinitely many primes of the form $x^2+(x+y)y^2$?
-- Credit: @adavidzh

namespace OMA.R_mo_360182_R1
open OMA.S_mo_360182

/-- First half. -/
def H1 : Prop :=
  { p : ℕ | (p.Prime ∧ ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ p = x ^ 2 + (x + y) * y ^ 2) ∧ p % 2 = 0 }.Infinite

/-- Second half. -/
def H2 : Prop :=
  { p : ℕ | (p.Prime ∧ ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ p = x ^ 2 + (x + y) * y ^ 2) ∧ p % 2 ≠ 0 }.Infinite

theorem main : H1 → H2 →
    type_of% @OMA.S_mo_360182.main := by
  intro h1 h2
  exact h1.mono (by intro x hx; exact hx.1)

end OMA.R_mo_360182_R1
