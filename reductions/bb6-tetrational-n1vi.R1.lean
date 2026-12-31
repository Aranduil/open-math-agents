import OMAStatements.S_bb6_tetrational_n1vi

-- Reduction bb6-tetrational-n1vi.R1 of A 6-state machine expected to halt after a tower of powers (1RF1RA version)
-- Credit: @adavidzh

namespace OMA.R_bb6_tetrational_n1vi_R1
open OMA.S_bb6_tetrational_n1vi

/-- First half. -/
def H1 : Prop :=
  ∀ (n : ℕ), n % 2 = 0 → run n ≠ none

/-- Second half. -/
def H2 : Prop :=
  ∀ (n : ℕ), n % 2 ≠ 0 → run n ≠ none

theorem main : H1 → H2 →
    type_of% @OMA.S_bb6_tetrational_n1vi.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro n
  by_cases hc : n % 2 = 0
  · exact @h1 n hc
  · exact @h2 n hc

end OMA.R_bb6_tetrational_n1vi_R1
