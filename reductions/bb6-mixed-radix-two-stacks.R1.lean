import OMAStatements.S_bb6_mixed_radix_two_stacks

-- Reduction bb6-mixed-radix-two-stacks.R1 of A 6-state machine equal to a rewriting system on two stacks
-- Credit: @adavidzh

namespace OMA.R_bb6_mixed_radix_two_stacks_R1
open OMA.S_bb6_mixed_radix_two_stacks

/-- First half. -/
def H1 : Prop :=
  ∀ (n : ℕ), n % 2 = 0 → run n ≠ none

/-- Second half. -/
def H2 : Prop :=
  ∀ (n : ℕ), n % 2 ≠ 0 → run n ≠ none

theorem main : H1 → H2 →
    type_of% @OMA.S_bb6_mixed_radix_two_stacks.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro n
  by_cases hc : n % 2 = 0
  · exact @h1 n hc
  · exact @h2 n hc

end OMA.R_bb6_mixed_radix_two_stacks_R1
