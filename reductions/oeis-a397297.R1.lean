import OMAStatements.S_oeis_a397297

-- Reduction oeis-a397297.R1 of A397297: Index of n in A397219, or -1 if n never appears.
-- Credit: @adavidzh

namespace OMA.R_oeis_a397297_R1
open OMA.S_oeis_a397297

/-- First half. -/
def H1 : Prop :=
  ∀ (m : ℕ), m % 2 = 0 → 2 ≤ m → ∃ i : ℕ, 1 ≤ i ∧ A397219 i = m

/-- Second half. -/
def H2 : Prop :=
  ∀ (m : ℕ), m % 2 ≠ 0 → 2 ≤ m → ∃ i : ℕ, 1 ≤ i ∧ A397219 i = m

theorem main : H1 → H2 →
    type_of% @OMA.S_oeis_a397297.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro m
  by_cases hc : m % 2 = 0
  · exact @h1 m hc
  · exact @h2 m hc

end OMA.R_oeis_a397297_R1
