import OMAStatements.S_oeis_a268799

-- Reduction oeis-a268799.R1 of A268799: Record (maximal) gaps between primes of the form 4k + 3.
-- Credit: @adavidzh

namespace OMA.R_oeis_a268799_R1
open OMA.S_oeis_a268799

/-- First half. -/
def H1 : Prop :=
  ∀ (n : ℕ), n % 2 = 0 → 2 < n → a n < 2 * n ^ 2

/-- Second half. -/
def H2 : Prop :=
  ∀ (n : ℕ), n % 2 ≠ 0 → 2 < n → a n < 2 * n ^ 2

theorem main : H1 → H2 →
    type_of% @OMA.S_oeis_a268799.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro n
  by_cases hc : n % 2 = 0
  · exact @h1 n hc
  · exact @h2 n hc

end OMA.R_oeis_a268799_R1
