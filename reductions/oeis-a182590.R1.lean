import OMAStatements.S_oeis_a182590

-- Reduction oeis-a182590.R1 of A182590: Number of distinct prime factors of 2^n - 1 of the form k*n + 1.
-- Credit: @adavidzh

namespace OMA.R_oeis_a182590_R1
open OMA.S_oeis_a182590

/-- First half. -/
def H1 : Prop :=
  ∀ (n : ℕ), n % 2 = 0 → 1 < n → a n = (2 ^ n - 1).primeFactors.card → n.Prime

/-- Second half. -/
def H2 : Prop :=
  ∀ (n : ℕ), n % 2 ≠ 0 → 1 < n → a n = (2 ^ n - 1).primeFactors.card → n.Prime

theorem main : H1 → H2 →
    type_of% @OMA.S_oeis_a182590.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro n
  by_cases hc : n % 2 = 0
  · exact @h1 n hc
  · exact @h2 n hc

end OMA.R_oeis_a182590_R1
