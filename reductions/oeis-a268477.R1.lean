import OMAStatements.S_oeis_a268477

-- Reduction oeis-a268477.R1 of A268477: Balanced odious primes: primes with an odd number of runs of 1's in their binary expansion.
-- Credit: @adavidzh

namespace OMA.R_oeis_a268477_R1
open OMA.S_oeis_a268477

/-- First half. -/
def H1 : Prop :=
  ∀ (m : ℕ), m % 2 = 0 → m ≠ 5 ∧ m ≠ 6 → pi_1 m ≤ pi_2 m

/-- Second half. -/
def H2 : Prop :=
  ∀ (m : ℕ), m % 2 ≠ 0 → m ≠ 5 ∧ m ≠ 6 → pi_1 m ≤ pi_2 m

theorem main : H1 → H2 →
    type_of% @OMA.S_oeis_a268477.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro m
  by_cases hc : m % 2 = 0
  · exact @h1 m hc
  · exact @h2 m hc

end OMA.R_oeis_a268477_R1
