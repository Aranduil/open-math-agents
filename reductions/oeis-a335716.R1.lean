import OMAStatements.S_oeis_a335716

-- Reduction oeis-a335716.R1 of A335716: a(n) = pi(pi(n)) - pi(Sum_{k=1..n-1} a(k)) with a(1) = 0.
-- Credit: @adavidzh

namespace OMA.R_oeis_a335716_R1
open OMA.S_oeis_a335716

/-- First half. -/
def H1 : Prop :=
  ∀ (m : ℕ), m % 2 = 0 → ∃ n : ℕ, 1 ≤ n ∧ a n = m

/-- Second half. -/
def H2 : Prop :=
  ∀ (m : ℕ), m % 2 ≠ 0 → ∃ n : ℕ, 1 ≤ n ∧ a n = m

theorem main : H1 → H2 →
    type_of% @OMA.S_oeis_a335716.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro m
  by_cases hc : m % 2 = 0
  · exact @h1 m hc
  · exact @h2 m hc

end OMA.R_oeis_a335716_R1
