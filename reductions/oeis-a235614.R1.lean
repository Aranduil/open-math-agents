import OMAStatements.S_oeis_a235614

-- Reduction oeis-a235614.R1 of A235614: Number of ordered ways to write n = k + m with k a term of A235592 and m a positive triangular number.
-- Credit: @adavidzh

namespace OMA.R_oeis_a235614_R1
open OMA.S_oeis_a235614

/-- First half. -/
def H1 : Prop :=
  ∀ (n : ℕ), n % 2 = 0 → 2 < n → 0 < a n

/-- Second half. -/
def H2 : Prop :=
  ∀ (n : ℕ), n % 2 ≠ 0 → 2 < n → 0 < a n

theorem main : H1 → H2 →
    type_of% @OMA.S_oeis_a235614.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro n
  by_cases hc : n % 2 = 0
  · exact @h1 n hc
  · exact @h2 n hc

end OMA.R_oeis_a235614_R1
