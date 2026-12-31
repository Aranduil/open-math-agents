import OMAStatements.S_oeis_a157200

-- Reduction oeis-a157200.R1 of A157200: Numbers k such that k*(2k)^k - 1 is a prime.
-- Credit: @adavidzh

namespace OMA.R_oeis_a157200_R1
open OMA.S_oeis_a157200

/-- First half. -/
def H1 : Prop :=
  { p : ℕ | (p.Prime ∧ ∃ k : ℕ, 0 < k ∧ p = k * (2 * k) ^ k - 1) ∧ p % 2 = 0 }.Infinite

/-- Second half. -/
def H2 : Prop :=
  { p : ℕ | (p.Prime ∧ ∃ k : ℕ, 0 < k ∧ p = k * (2 * k) ^ k - 1) ∧ p % 2 ≠ 0 }.Infinite

theorem main : H1 → H2 →
    type_of% @OMA.S_oeis_a157200.main := by
  intro h1 h2
  exact h1.mono (by intro x hx; exact hx.1)

end OMA.R_oeis_a157200_R1
