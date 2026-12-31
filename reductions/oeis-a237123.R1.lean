import OMAStatements.S_oeis_a237123

-- Reduction oeis-a237123.R1 of A237123: Number of ways to write n = i + j + k with 0 < i < j < k such that phi(i), phi(j) and phi(k) are all cubes, where phi(.) is Euler'
-- Credit: @adavidzh

namespace OMA.R_oeis_a237123_R1
open OMA.S_oeis_a237123

/-- First half. -/
def H1 : Prop :=
  ∀ (k : ℕ), k % 2 = 0 → 2 ≤ k → ∃ s : ℕ, 0 < s ∧ ∀ n : ℕ, s ≤ n → ∃ x : Fin k → ℕ, StrictMono x ∧
    (∀ i, 0 < x i) ∧ ∑ i, x i = n ∧ ∀ i, ∃ t : ℕ, Nat.totient (x i) = t ^ k

/-- Second half. -/
def H2 : Prop :=
  ∀ (k : ℕ), k % 2 ≠ 0 → 2 ≤ k → ∃ s : ℕ, 0 < s ∧ ∀ n : ℕ, s ≤ n → ∃ x : Fin k → ℕ, StrictMono x ∧
    (∀ i, 0 < x i) ∧ ∑ i, x i = n ∧ ∀ i, ∃ t : ℕ, Nat.totient (x i) = t ^ k

theorem main : H1 → H2 →
    type_of% @OMA.S_oeis_a237123.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro k
  by_cases hc : k % 2 = 0
  · exact @h1 k hc
  · exact @h2 k hc

end OMA.R_oeis_a237123_R1
