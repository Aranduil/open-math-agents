import OMAStatements.S_oeis_a078902

-- Reduction oeis-a078902.R1 of A078902: Generalized Fermat primes of the form (k+1)^2^m + k^2^m, with m>1.
-- Credit: @adavidzh

namespace OMA.R_oeis_a078902_R1
open OMA.S_oeis_a078902

/-- First half. -/
def H1 : Prop :=
  ∀ (k : ℕ), k % 2 = 0 → 1 ≤ k → {m : ℕ | 1 < m ∧ ((k + 1) ^ (2 ^ m) + k ^ (2 ^ m)).Prime}.Finite

/-- Second half. -/
def H2 : Prop :=
  ∀ (k : ℕ), k % 2 ≠ 0 → 1 ≤ k → {m : ℕ | 1 < m ∧ ((k + 1) ^ (2 ^ m) + k ^ (2 ^ m)).Prime}.Finite

theorem main : H1 → H2 →
    type_of% @OMA.S_oeis_a078902.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro k
  by_cases hc : k % 2 = 0
  · exact @h1 k hc
  · exact @h2 k hc

end OMA.R_oeis_a078902_R1
