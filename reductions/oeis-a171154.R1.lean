import OMAStatements.S_oeis_a171154

-- Reduction oeis-a171154.R1 of A171154: Smallest prime whose decimal expansion begins with concatenation of first n primes in descending order.
-- Credit: @adavidzh

namespace OMA.R_oeis_a171154_R1
open OMA.S_oeis_a171154

/-- First half. -/
def H1 : Prop :=
  { n : ℕ | (1 ≤ n ∧ a n = 10 * C n + 1) ∧ n % 2 = 0 }.Infinite

/-- Second half. -/
def H2 : Prop :=
  { n : ℕ | (1 ≤ n ∧ a n = 10 * C n + 1) ∧ n % 2 ≠ 0 }.Infinite

theorem main : H1 → H2 →
    type_of% @OMA.S_oeis_a171154.main := by
  intro h1 h2
  exact h1.mono (by intro x hx; exact hx.1)

end OMA.R_oeis_a171154_R1
