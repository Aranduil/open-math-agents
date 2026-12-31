import OMAStatements.S_oeis_a234310

-- Reduction oeis-a234310.R1 of A234310: Primes of the form 4^k + 4^m - 1, where k and m are positive integers.
-- Credit: @adavidzh

namespace OMA.R_oeis_a234310_R1
open OMA.S_oeis_a234310

/-- First half. -/
def H1 : Prop :=
  { p : ℕ | (p.Prime ∧ ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ p = 4 ^ k + 4 ^ m - 1) ∧ p % 2 = 0 }.Infinite

/-- Second half. -/
def H2 : Prop :=
  { p : ℕ | (p.Prime ∧ ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ p = 4 ^ k + 4 ^ m - 1) ∧ p % 2 ≠ 0 }.Infinite

theorem main : H1 → H2 →
    type_of% @OMA.S_oeis_a234310.main := by
  intro h1 h2
  exact h1.mono (by intro x hx; exact hx.1)

end OMA.R_oeis_a234310_R1
