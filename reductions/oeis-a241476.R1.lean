import OMAStatements.S_oeis_a241476

-- Reduction oeis-a241476.R1 of A241476: Least positive primitive root g < prime(n) modulo prime(n) with g - 1 a square, or 0 if such a number g does not exist.
-- Credit: @adavidzh

namespace OMA.R_oeis_a241476_R1
open OMA.S_oeis_a241476

/-- First half. -/
def H1 : Prop :=
  ∀ (p : ℕ), p % 2 = 0 → Nat.Prime p → ∃ k : ℕ, k ^ 2 + 1 < p ∧ IsPrimitiveRootMod (k ^ 2 + 1) p

/-- Second half. -/
def H2 : Prop :=
  ∀ (p : ℕ), p % 2 ≠ 0 → Nat.Prime p → ∃ k : ℕ, k ^ 2 + 1 < p ∧ IsPrimitiveRootMod (k ^ 2 + 1) p

theorem main : H1 → H2 →
    type_of% @OMA.S_oeis_a241476.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro p
  by_cases hc : p % 2 = 0
  · exact @h1 p hc
  · exact @h2 p hc

end OMA.R_oeis_a241476_R1
