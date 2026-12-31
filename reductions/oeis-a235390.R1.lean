import OMAStatements.S_oeis_a235390

-- Reduction oeis-a235390.R1 of A235390: Numbers k such that k^(2^i)+1 are primes for i=0...5.
-- Credit: @adavidzh

namespace OMA.R_oeis_a235390_R1
open OMA.S_oeis_a235390

/-- First half. -/
def H1 : Prop :=
  { k : ℕ | (∀ i : ℕ, i ≤ 5 → (k ^ (2 ^ i) + 1).Prime) ∧ k % 2 = 0 }.Infinite

/-- Second half. -/
def H2 : Prop :=
  { k : ℕ | (∀ i : ℕ, i ≤ 5 → (k ^ (2 ^ i) + 1).Prime) ∧ k % 2 ≠ 0 }.Infinite

theorem main : H1 → H2 →
    type_of% @OMA.S_oeis_a235390.main := by
  intro h1 h2
  exact h1.mono (by intro x hx; exact hx.1)

end OMA.R_oeis_a235390_R1
