import OMAStatements.S_oeis_a173634

-- Reduction oeis-a173634.R1 of A173634: Even numbers that are not the sum of 2 Ramanujan primes (A104272).
-- Credit: @adavidzh

namespace OMA.R_oeis_a173634_R1
open OMA.S_oeis_a173634

/-- First half. -/
def H1 : Prop :=
  ∀ (k : ℕ), k % 2 = 0 → 1313 ≤ k →
      ∃ r1 r2 : ℕ, isRamanujanPrime r1 ∧ isRamanujanPrime r2 ∧
        r1 + r2 = 2 * k

/-- Second half. -/
def H2 : Prop :=
  ∀ (k : ℕ), k % 2 ≠ 0 → 1313 ≤ k →
      ∃ r1 r2 : ℕ, isRamanujanPrime r1 ∧ isRamanujanPrime r2 ∧
        r1 + r2 = 2 * k

theorem main : H1 → H2 →
    type_of% @OMA.S_oeis_a173634.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro k
  by_cases hc : k % 2 = 0
  · exact @h1 k hc
  · exact @h2 k hc

end OMA.R_oeis_a173634_R1
