import OMAStatements.S_oeis_a071089

-- Reduction oeis-a071089.R1 of A071089: Remainder when sum of first n primes is divided by n-th prime.
-- Credit: @adavidzh

namespace OMA.R_oeis_a071089_R1
open OMA.S_oeis_a071089

/-- First half. -/
def H1 : Prop :=
  ∀ (t : ℕ), t % 2 = 0 → {n : ℕ | 1 ≤ n ∧ a n = t}.Finite

/-- Second half. -/
def H2 : Prop :=
  ∀ (t : ℕ), t % 2 ≠ 0 → {n : ℕ | 1 ≤ n ∧ a n = t}.Finite

theorem main : H1 → H2 →
    type_of% @OMA.S_oeis_a071089.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro t
  by_cases hc : t % 2 = 0
  · exact @h1 t hc
  · exact @h2 t hc

end OMA.R_oeis_a071089_R1
