import OMAStatements.S_oeis_a071823

-- Reduction oeis-a071823.R1 of A071823: Number of numbers x <= n with largest prime factor of the form 4k+3.
-- Credit: @adavidzh

namespace OMA.R_oeis_a071823_R1
open OMA.S_oeis_a071823

/-- First half. -/
def H1 : Prop :=
  ∀ (n : ℕ), n % 2 = 0 → 1000 < n → (a n : ℝ) - (n : ℝ) / 2 > Real.sqrt (n : ℝ)

/-- Second half. -/
def H2 : Prop :=
  ∀ (n : ℕ), n % 2 ≠ 0 → 1000 < n → (a n : ℝ) - (n : ℝ) / 2 > Real.sqrt (n : ℝ)

theorem main : H1 → H2 →
    type_of% @OMA.S_oeis_a071823.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro n
  by_cases hc : n % 2 = 0
  · exact @h1 n hc
  · exact @h2 n hc

end OMA.R_oeis_a071823_R1
