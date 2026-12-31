import OMAStatements.S_oeis_a030469

-- Reduction oeis-a030469.R1 of A030469: Primes which are concatenations of three consecutive primes.
-- Credit: @adavidzh

namespace OMA.R_oeis_a030469_R1
open OMA.S_oeis_a030469

/-- First half. -/
def H1 : Prop :=
  { n : ℕ | (n.Prime ∧ ∃ k : ℕ, n = concatenation k) ∧ n % 2 = 0 }.Infinite

/-- Second half. -/
def H2 : Prop :=
  { n : ℕ | (n.Prime ∧ ∃ k : ℕ, n = concatenation k) ∧ n % 2 ≠ 0 }.Infinite

theorem main : H1 → H2 →
    type_of% @OMA.S_oeis_a030469.main := by
  intro h1 h2
  exact h1.mono (by intro x hx; exact hx.1)

end OMA.R_oeis_a030469_R1
