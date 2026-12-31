import OMAStatements.S_oeis_a234798

-- Reduction oeis-a234798.R1 of A234798: Numbers k such that (k^i)+7 for 1<=i<=7 are seven prime numbers.
-- Credit: @adavidzh

namespace OMA.R_oeis_a234798_R1
open OMA.S_oeis_a234798

/-- First half. -/
def H1 : Prop :=
  { k : ℕ | (∀ i : ℕ, 1 ≤ i → i ≤ 7 → (k ^ i + 7).Prime) ∧ k % 2 = 0 }.Infinite

/-- Second half. -/
def H2 : Prop :=
  { k : ℕ | (∀ i : ℕ, 1 ≤ i → i ≤ 7 → (k ^ i + 7).Prime) ∧ k % 2 ≠ 0 }.Infinite

theorem main : H1 → H2 →
    type_of% @OMA.S_oeis_a234798.main := by
  intro h1 h2
  exact h1.mono (by intro x hx; exact hx.1)

end OMA.R_oeis_a234798_R1
