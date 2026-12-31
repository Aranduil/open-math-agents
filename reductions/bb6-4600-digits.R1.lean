import OMAStatements.S_bb6_4600_digits

-- Reduction bb6-4600-digits.R1 of A 6-state bell machine followed for 10^4600 steps without a halt
-- Credit: @adavidzh

namespace OMA.R_bb6_4600_digits_R1
open OMA.S_bb6_4600_digits

/-- First half. -/
def H1 : Prop :=
  ¬ ∃ (n : ℕ), n % 2 = 0 ∧ run n = none

/-- Second half. -/
def H2 : Prop :=
  ¬ ∃ (n : ℕ), n % 2 ≠ 0 ∧ run n = none

theorem main : H1 → H2 →
    type_of% @OMA.S_bb6_4600_digits.main := by
  intro h1 h2 h
  dsimp only [H1, H2] at h1 h2
  rcases h with ⟨n, hrest⟩
  by_cases hc : n % 2 = 0
  · exact h1 ⟨n, hc, hrest⟩
  · exact h2 ⟨n, hc, hrest⟩

end OMA.R_bb6_4600_digits_R1
