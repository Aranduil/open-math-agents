import OMAStatements.S_bb25_chaotic_3ra

-- Reduction bb25-chaotic-3ra.R1 of BB(2,5): does a chaotic five-symbol machine (3RA version) ever halt?
-- Credit: @adavidzh

namespace OMA.R_bb25_chaotic_3ra_R1
open OMA.S_bb25_chaotic_3ra

/-- First half. -/
def H1 : Prop :=
  ∀ (n : ℕ), n % 2 = 0 → run n ≠ none

/-- Second half. -/
def H2 : Prop :=
  ∀ (n : ℕ), n % 2 ≠ 0 → run n ≠ none

theorem main : H1 → H2 →
    type_of% @OMA.S_bb25_chaotic_3ra.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro n
  by_cases hc : n % 2 = 0
  · exact @h1 n hc
  · exact @h2 n hc

end OMA.R_bb25_chaotic_3ra_R1
