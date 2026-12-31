import OMAStatements.S_oeis_a094340

-- Reduction oeis-a094340.R1 of A094340: a(n) = n-th partial sum of A094339 divided by A094339(n+1).
-- Credit: @adavidzh

namespace OMA.R_oeis_a094340_R1
open OMA.S_oeis_a094340

/-- First half. -/
def H1 : Prop :=
  ∀ (m : ℕ), m % 2 = 0 → 1 ≤ m → ∃ n : ℕ, 1 ≤ n ∧ a n = m

/-- Second half. -/
def H2 : Prop :=
  ∀ (m : ℕ), m % 2 ≠ 0 → 1 ≤ m → ∃ n : ℕ, 1 ≤ n ∧ a n = m

theorem main : H1 → H2 →
    type_of% @OMA.S_oeis_a094340.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro m
  by_cases hc : m % 2 = 0
  · exact @h1 m hc
  · exact @h2 m hc

end OMA.R_oeis_a094340_R1
