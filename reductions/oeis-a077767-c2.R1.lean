import OMAStatements.S_oeis_a077767_c2

-- Reduction oeis-a077767-c2.R1 of A077767: Number of primes of form 4k+3 between n^2 and (n+1)^2.
-- Credit: @adavidzh

namespace OMA.R_oeis_a077767_c2_R1
open OMA.S_oeis_a077767_c2

/-- First half. -/
def H1 : Prop :=
  ∀ (n : ℕ), n % 2 = 0 → 0 < n →
    ∃ p : ℕ, p.Prime ∧ p % 4 = 3 ∧ n ^ 2 < p ∧ p < (n + 1) ^ 2

/-- Second half. -/
def H2 : Prop :=
  ∀ (n : ℕ), n % 2 ≠ 0 → 0 < n →
    ∃ p : ℕ, p.Prime ∧ p % 4 = 3 ∧ n ^ 2 < p ∧ p < (n + 1) ^ 2

theorem main : H1 → H2 →
    type_of% @OMA.S_oeis_a077767_c2.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro n
  by_cases hc : n % 2 = 0
  · exact @h1 n hc
  · exact @h2 n hc

end OMA.R_oeis_a077767_c2_R1
