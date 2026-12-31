import OMAStatements.S_oeis_a383877

-- Reduction oeis-a383877.R1 of A383877: a(n) is the smallest integer k such that the Diophantine equation x^3 + y^3 + z^3 + w^3 = k^3, where 0 < x < y < z < w has exactly
-- Credit: @adavidzh

namespace OMA.R_oeis_a383877_R1
open OMA.S_oeis_a383877

/-- First half. -/
def H1 : Prop :=
  ∀ (n : ℕ), n % 2 = 0 → 1 ≤ n → a n ≠ 0

/-- Second half. -/
def H2 : Prop :=
  ∀ (n : ℕ), n % 2 ≠ 0 → 1 ≤ n → a n ≠ 0

theorem main : H1 → H2 →
    type_of% @OMA.S_oeis_a383877.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro n
  by_cases hc : n % 2 = 0
  · exact @h1 n hc
  · exact @h2 n hc

end OMA.R_oeis_a383877_R1
