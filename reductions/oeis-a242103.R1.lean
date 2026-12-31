import OMAStatements.S_oeis_a242103

-- Reduction oeis-a242103.R1 of A242103: Numbers m such that m^2 - 1 is the product of three distinct Fibonacci numbers > 1.
-- Credit: @adavidzh

namespace OMA.R_oeis_a242103_R1
open OMA.S_oeis_a242103

/-- First half. -/
def H1 : Prop :=
  ∀ (m : ℕ), m % 2 = 0 → IsTerm m →
    m ∉ ({9, 14, 121, 329, 659, 4523, 7307, 212533} : Finset ℕ) → ∃ k : ℕ, m = lucas k

/-- Second half. -/
def H2 : Prop :=
  ∀ (m : ℕ), m % 2 ≠ 0 → IsTerm m →
    m ∉ ({9, 14, 121, 329, 659, 4523, 7307, 212533} : Finset ℕ) → ∃ k : ℕ, m = lucas k

theorem main : H1 → H2 →
    type_of% @OMA.S_oeis_a242103.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro m
  by_cases hc : m % 2 = 0
  · exact @h1 m hc
  · exact @h2 m hc

end OMA.R_oeis_a242103_R1
