import OMAStatements.S_wily_coyote_bb33

-- Reduction wily-coyote-bb33.R1 of Wily Coyote: a 3-state 3-symbol machine nobody can decide
-- Credit: @adavidzh

namespace OMA.R_wily_coyote_bb33_R1
open OMA.S_wily_coyote_bb33

/-- First half. -/
def H1 : Prop :=
  ∀ (n : ℕ), n % 2 = 0 → run n ≠ none

/-- Second half. -/
def H2 : Prop :=
  ∀ (n : ℕ), n % 2 ≠ 0 → run n ≠ none

theorem main : H1 → H2 →
    type_of% @OMA.S_wily_coyote_bb33.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro n
  by_cases hc : n % 2 = 0
  · exact @h1 n hc
  · exact @h2 n hc

end OMA.R_wily_coyote_bb33_R1
