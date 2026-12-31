import OMAStatements.S_oeis_a309498

-- Reduction oeis-a309498.R1 of A309498: Least number k > 0 such that 4*p^2*k^2 + 1 is prime, where p = prime(n) is the n-th prime.
-- Credit: @adavidzh

namespace OMA.R_oeis_a309498_R1
open OMA.S_oeis_a309498

/-- First half. -/
def H1 : Prop :=
  ∀ (k : ℕ), k % 2 = 0 → 1 ≤ k →
      {p : ℕ | p.Prime ∧ (4 * p ^ 2 * k ^ 2 + 1).Prime ∧
        ∀ j : ℕ, 1 ≤ j → j < k → ¬ (4 * p ^ 2 * j ^ 2 + 1).Prime}.Infinite

/-- Second half. -/
def H2 : Prop :=
  ∀ (k : ℕ), k % 2 ≠ 0 → 1 ≤ k →
      {p : ℕ | p.Prime ∧ (4 * p ^ 2 * k ^ 2 + 1).Prime ∧
        ∀ j : ℕ, 1 ≤ j → j < k → ¬ (4 * p ^ 2 * j ^ 2 + 1).Prime}.Infinite

theorem main : H1 → H2 →
    type_of% @OMA.S_oeis_a309498.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro k
  by_cases hc : k % 2 = 0
  · exact @h1 k hc
  · exact @h2 k hc

end OMA.R_oeis_a309498_R1
