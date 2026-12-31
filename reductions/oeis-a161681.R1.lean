import OMAStatements.S_oeis_a161681

-- Reduction oeis-a161681.R1 of A161681: Primes that are the difference between a cube and a square (conjectured values).
-- Credit: @adavidzh

namespace OMA.R_oeis_a161681_R1
open OMA.S_oeis_a161681

/-- First half. -/
def H1 : Prop :=
  { p : ℕ | (Nat.Prime p ∧ ∃ x y : ℕ, p = x ^ 3 - y ^ 2) ∧ p % 2 = 0 }.Infinite

/-- Second half. -/
def H2 : Prop :=
  { p : ℕ | (Nat.Prime p ∧ ∃ x y : ℕ, p = x ^ 3 - y ^ 2) ∧ p % 2 ≠ 0 }.Infinite

theorem main : H1 → H2 →
    type_of% @OMA.S_oeis_a161681.main := by
  intro h1 h2
  exact h1.mono (by intro x hx; exact hx.1)

end OMA.R_oeis_a161681_R1
