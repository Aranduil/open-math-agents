import OMAStatements.S_oeis_a069160_c2

-- Reduction oeis-a069160-c2.R1 of A069160: Number of primes p such that n^2 < p < n^2 + pi(n), where pi(n) is the number of primes less than n.
-- Credit: @adavidzh

namespace OMA.R_oeis_a069160_c2_R1
open OMA.S_oeis_a069160_c2

/-- First half. -/
def H1 : Prop :=
  ∃ (N : ℕ), N % 2 = 0 ∧ ∀ n : ℕ, N ≤ n →
      ∃ p : ℕ, Nat.Prime p ∧ n ^ 2 < p ∧ p < n ^ 2 + primesBelow n

/-- Second half. -/
def H2 : Prop :=
  ∃ (N : ℕ), N % 2 ≠ 0 ∧ ∀ n : ℕ, N ≤ n →
      ∃ p : ℕ, Nat.Prime p ∧ n ^ 2 < p ∧ p < n ^ 2 + primesBelow n

theorem main : H1 → H2 →
    type_of% @OMA.S_oeis_a069160_c2.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  rcases h1 with ⟨N, _hc, hrest⟩
  exact ⟨N, hrest⟩

end OMA.R_oeis_a069160_c2_R1
