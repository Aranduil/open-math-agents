import OMAStatements.S_oeis_a334126

-- Reduction oeis-a334126.R1 of A334126: a(n) is the smallest positive integer not already in the sequence such that Sum_{i=k..n} a(i) is not a perfect power for 0 < k < n
-- Credit: @adavidzh

namespace OMA.R_oeis_a334126_R1
open OMA.S_oeis_a334126

/-- First half. -/
def H1 : Prop :=
  ∀ (m : ℕ), m % 2 = 0 → 1 ≤ m → ∃ n : ℕ, 1 ≤ n ∧ a n = m

/-- Second half. -/
def H2 : Prop :=
  ∀ (m : ℕ), m % 2 ≠ 0 → 1 ≤ m → ∃ n : ℕ, 1 ≤ n ∧ a n = m

theorem main : H1 → H2 →
    type_of% @OMA.S_oeis_a334126.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro m
  by_cases hc : m % 2 = 0
  · exact @h1 m hc
  · exact @h2 m hc

end OMA.R_oeis_a334126_R1
