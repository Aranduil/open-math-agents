import OMAStatements.S_bb6_potential_cryptid_1ra0rd

-- Reduction bb6-potential-cryptid-1ra0rd.R1 of Does the 6-state machine 1RA0RD ever halt?
-- Credit: @adavidzh

namespace OMA.R_bb6_potential_cryptid_1ra0rd_R1
open OMA.S_bb6_potential_cryptid_1ra0rd

/-- First half. -/
def H1 : Prop :=
  ∀ (n : ℕ), n % 2 = 0 → run n ≠ none

/-- Second half. -/
def H2 : Prop :=
  ∀ (n : ℕ), n % 2 ≠ 0 → run n ≠ none

theorem main : H1 → H2 →
    type_of% @OMA.S_bb6_potential_cryptid_1ra0rd.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro n
  by_cases hc : n % 2 = 0
  · exact @h1 n hc
  · exact @h2 n hc

end OMA.R_bb6_potential_cryptid_1ra0rd_R1
