import OMAStatements.S_oeis_a375217_c2

-- Reduction oeis-a375217-c2.R1 of A375217: Primes p such that p^64 + 2^64 is prime.
-- Credit: @adavidzh

namespace OMA.R_oeis_a375217_c2_R1
open OMA.S_oeis_a375217_c2

/-- First half. -/
def H1 : Prop :=
  { p : ℕ | (p.Prime ∧ (p ^ 64 + 2 ^ 64).Prime) ∧ p % 2 = 0 }.Infinite

/-- Second half. -/
def H2 : Prop :=
  { p : ℕ | (p.Prime ∧ (p ^ 64 + 2 ^ 64).Prime) ∧ p % 2 ≠ 0 }.Infinite

theorem main : H1 → H2 →
    type_of% @OMA.S_oeis_a375217_c2.main := by
  intro h1 h2
  exact h1.mono (by intro x hx; exact hx.1)

end OMA.R_oeis_a375217_c2_R1
