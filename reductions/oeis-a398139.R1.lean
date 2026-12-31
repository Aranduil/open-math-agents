import OMAStatements.S_oeis_a398139

-- Reduction oeis-a398139.R1 of A398139: Numbers m such that the distinct prime factors of the product m*(m+1)*(m+2) are consecutive primes beginning with 2 (that is, the 
-- Credit: @adavidzh

namespace OMA.R_oeis_a398139_R1
open OMA.S_oeis_a398139

/-- First half. -/
def H1 : Prop :=
  ∀ (m : ℕ), m % 2 = 0 → 0 < m → PC (m * (m + 1) * (m + 2)) → m ≤ 440

/-- Second half. -/
def H2 : Prop :=
  ∀ (m : ℕ), m % 2 ≠ 0 → 0 < m → PC (m * (m + 1) * (m + 2)) → m ≤ 440

theorem main : H1 → H2 →
    type_of% @OMA.S_oeis_a398139.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro m
  by_cases hc : m % 2 = 0
  · exact @h1 m hc
  · exact @h2 m hc

end OMA.R_oeis_a398139_R1
