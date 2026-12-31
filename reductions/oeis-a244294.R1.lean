import OMAStatements.S_oeis_a244294

-- Reduction oeis-a244294.R1 of A244294: Positive integers n such that (prime(n+i+1) - prime(n+i))/2 is prime for every i = 0, ..., 12.
-- Credit: @adavidzh

namespace OMA.R_oeis_a244294_R1
open OMA.S_oeis_a244294

/-- First half. -/
def H1 : Prop :=
  ∀ (m : ℕ), m % 2 = 0 → 0 < m →
    Set.Infinite {n : ℕ | 0 < n ∧
      ∀ i < m, ∃ p : ℕ, p.Prime ∧ primeGapAt (n + i) = 2 * p}

/-- Second half. -/
def H2 : Prop :=
  ∀ (m : ℕ), m % 2 ≠ 0 → 0 < m →
    Set.Infinite {n : ℕ | 0 < n ∧
      ∀ i < m, ∃ p : ℕ, p.Prime ∧ primeGapAt (n + i) = 2 * p}

theorem main : H1 → H2 →
    type_of% @OMA.S_oeis_a244294.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro m
  by_cases hc : m % 2 = 0
  · exact @h1 m hc
  · exact @h2 m hc

end OMA.R_oeis_a244294_R1
