import OMAStatements.S_patroclus_register_machine_8

-- Reduction patroclus-register-machine-8.R1 of Patroclus: an 8-instruction register machine nobody can decide
-- Credit: @adavidzh

namespace OMA.R_patroclus_register_machine_8_R1
open OMA.S_patroclus_register_machine_8

/-- First half. -/
def H1 : Prop :=
  ∀ (n : ℕ), n % 2 = 0 → run n ≠ none

/-- Second half. -/
def H2 : Prop :=
  ∀ (n : ℕ), n % 2 ≠ 0 → run n ≠ none

theorem main : H1 → H2 →
    type_of% @OMA.S_patroclus_register_machine_8.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro n
  by_cases hc : n % 2 = 0
  · exact @h1 n hc
  · exact @h2 n hc

end OMA.R_patroclus_register_machine_8_R1
