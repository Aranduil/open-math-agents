import OMAStatements.S_oeis_a235592

-- Reduction oeis-a235592.R1 of A235592: Numbers k such that k*(k+1) - prime(k) is prime.
-- Credit: @adavidzh

namespace OMA.R_oeis_a235592_R1
open OMA.S_oeis_a235592

/-- First half. -/
def H1 : Prop :=
  { k : ℕ | (k.Prime ∧ (k * (k + 1) - Nat.nth Nat.Prime (k - 1)).Prime) ∧ k % 2 = 0 }.Infinite

/-- Second half. -/
def H2 : Prop :=
  { k : ℕ | (k.Prime ∧ (k * (k + 1) - Nat.nth Nat.Prime (k - 1)).Prime) ∧ k % 2 ≠ 0 }.Infinite

theorem main : H1 → H2 →
    type_of% @OMA.S_oeis_a235592.main := by
  intro h1 h2
  exact h1.mono (by intro x hx; exact hx.1)

end OMA.R_oeis_a235592_R1
