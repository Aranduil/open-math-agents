import OMAStatements.S_bb6_potential_cryptid_28t

-- Reduction bb6-potential-cryptid-28t.R1 of A 6-state machine followed through 28 trillion rounds
-- Credit: @adavidzh

namespace OMA.R_bb6_potential_cryptid_28t_R1
open OMA.S_bb6_potential_cryptid_28t

/-- First half. -/
def H1 : Prop :=
  ∀ (n : ℕ), n % 2 = 0 → run n ≠ none

/-- Second half. -/
def H2 : Prop :=
  ∀ (n : ℕ), n % 2 ≠ 0 → run n ≠ none

theorem main : H1 → H2 →
    type_of% @OMA.S_bb6_potential_cryptid_28t.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro n
  by_cases hc : n % 2 = 0
  · exact @h1 n hc
  · exact @h2 n hc

end OMA.R_bb6_potential_cryptid_28t_R1
