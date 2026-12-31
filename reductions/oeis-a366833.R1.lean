import OMAStatements.S_oeis_a366833

-- Reduction oeis-a366833.R1 of A366833: Number of times n appears in A362965 (number of primes <= the n-th prime power).
-- Credit: @adavidzh

namespace OMA.R_oeis_a366833_R1
open OMA.S_oeis_a366833

/-- First half. -/
def H1 : Prop :=
  ∀ (n : ℕ), n % 2 = 0 → 0 < n →
    Set.ncard {q : ℕ | IsPrimePow q ∧ Nat.primeCounting q = n} ∈ ({1, 2, 3} : Finset ℕ)

/-- Second half. -/
def H2 : Prop :=
  ∀ (n : ℕ), n % 2 ≠ 0 → 0 < n →
    Set.ncard {q : ℕ | IsPrimePow q ∧ Nat.primeCounting q = n} ∈ ({1, 2, 3} : Finset ℕ)

theorem main : H1 → H2 →
    type_of% @OMA.S_oeis_a366833.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro n
  by_cases hc : n % 2 = 0
  · exact @h1 n hc
  · exact @h2 n hc

end OMA.R_oeis_a366833_R1
