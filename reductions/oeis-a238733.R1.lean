import OMAStatements.S_oeis_a238733

-- Reduction oeis-a238733.R1 of A238733: Number of primes p < n such that floor((n-p)/3) = (q-1)*(q-3)/8 for some prime q.
-- Credit: @adavidzh

namespace OMA.R_oeis_a238733_R1
open OMA.S_oeis_a238733

/-- First half. -/
def H1 : Prop :=
  ∀ (m n : ℕ), m % 2 = 0 → 2 < m → 2 < n →
      ∃ p q : ℕ, p.Prime ∧ p < n ∧ q.Prime ∧ Odd q ∧ (n - p) / m = (q - 1) * (q - 3) / 8

/-- Second half. -/
def H2 : Prop :=
  ∀ (m n : ℕ), m % 2 ≠ 0 → 2 < m → 2 < n →
      ∃ p q : ℕ, p.Prime ∧ p < n ∧ q.Prime ∧ Odd q ∧ (n - p) / m = (q - 1) * (q - 3) / 8

theorem main : H1 → H2 →
    type_of% @OMA.S_oeis_a238733.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro m n
  by_cases hc : m % 2 = 0
  · exact @h1 m n hc
  · exact @h2 m n hc

end OMA.R_oeis_a238733_R1
