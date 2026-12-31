import OMAStatements.S_oeis_a339640

-- Reduction oeis-a339640.R1 of A339640: a(n) = (A062772(n) + A054270(n)) / 2 - A001248(n).
-- Credit: @adavidzh

namespace OMA.R_oeis_a339640_R1
open OMA.S_oeis_a339640

/-- First half. -/
def H1 : Prop :=
  ∀ (N : ℕ), N % 2 = 0 → 0 ≤ ∑ n ∈ Finset.Icc 1 N, a n

/-- Second half. -/
def H2 : Prop :=
  ∀ (N : ℕ), N % 2 ≠ 0 → 0 ≤ ∑ n ∈ Finset.Icc 1 N, a n

theorem main : H1 → H2 →
    type_of% @OMA.S_oeis_a339640.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro N
  by_cases hc : N % 2 = 0
  · exact @h1 N hc
  · exact @h2 N hc

end OMA.R_oeis_a339640_R1
