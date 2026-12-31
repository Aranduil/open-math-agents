import OMAStatements.S_oeis_a245206

-- Reduction oeis-a245206.R1 of A245206: Odd primes p with E{p-3}(1/4) == 0 (mod p), where En(x) denotes the Euler polynomial of degree n.
-- Credit: @adavidzh

namespace OMA.R_oeis_a245206_R1
open OMA.S_oeis_a245206

/-- First half. -/
def H1 : Prop :=
  { p : ℕ | (p.Prime ∧ Odd p ∧ (p : ℤ) ∣ (eulerAtQuarter (p - 3)).num) ∧ p % 2 = 0 }.Infinite

/-- Second half. -/
def H2 : Prop :=
  { p : ℕ | (p.Prime ∧ Odd p ∧ (p : ℤ) ∣ (eulerAtQuarter (p - 3)).num) ∧ p % 2 ≠ 0 }.Infinite

theorem main : H1 → H2 →
    type_of% @OMA.S_oeis_a245206.main := by
  intro h1 h2
  exact h1.mono (by intro x hx; exact hx.1)

end OMA.R_oeis_a245206_R1
