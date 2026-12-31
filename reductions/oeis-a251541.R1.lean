import OMAStatements.S_oeis_a251541

-- Reduction oeis-a251541.R1 of A251541: Index of first term in A098550 that is divisible by the n-th prime.
-- Credit: @adavidzh

namespace OMA.R_oeis_a251541_R1
open OMA.S_oeis_a251541

/-- First half. -/
def H1 : Prop :=
  ∀ (n : ℕ), n % 2 = 0 → 4 < n → a n + 2 = b n

/-- Second half. -/
def H2 : Prop :=
  ∀ (n : ℕ), n % 2 ≠ 0 → 4 < n → a n + 2 = b n

theorem main : H1 → H2 →
    type_of% @OMA.S_oeis_a251541.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro n
  by_cases hc : n % 2 = 0
  · exact @h1 n hc
  · exact @h2 n hc

end OMA.R_oeis_a251541_R1
