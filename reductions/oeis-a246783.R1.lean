import OMAStatements.S_oeis_a246783

-- Reduction oeis-a246783.R1 of A246783: Smallest number m such that all the n numbers np(m+k-1), 0 < k < n+1 are equal, where np(t) is number of primes p with prime(t) < 
-- Credit: @adavidzh

namespace OMA.R_oeis_a246783_R1
open OMA.S_oeis_a246783

/-- First half. -/
def H1 : Prop :=
  ∀ (n : ℕ), n % 2 = 0 → 1 ≤ n → ∃ m : ℕ, 1 ≤ m ∧ AllEq n m

/-- Second half. -/
def H2 : Prop :=
  ∀ (n : ℕ), n % 2 ≠ 0 → 1 ≤ n → ∃ m : ℕ, 1 ≤ m ∧ AllEq n m

theorem main : H1 → H2 →
    type_of% @OMA.S_oeis_a246783.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro n
  by_cases hc : n % 2 = 0
  · exact @h1 n hc
  · exact @h2 n hc

end OMA.R_oeis_a246783_R1
