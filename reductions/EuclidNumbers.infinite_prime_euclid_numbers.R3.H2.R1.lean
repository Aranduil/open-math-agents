import OMAReductions.R_EuclidNumbers_infinite_prime_euclid_numbers_R3

-- Reduction EuclidNumbers.infinite_prime_euclid_numbers.R3.H2.R1 of step EuclidNumbers.infinite_prime_euclid_numbers.R3.H2
-- Credit: @adavidzh


namespace OMA.R_EuclidNumbers_infinite_prime_euclid_numbers_R3_H2_R1

open Finset EuclidNumbers
open OMA.R_EuclidNumbers_infinite_prime_euclid_numbers_R3

/-- First half. -/
def H1 : Prop :=
  ∃ (B : ℕ), B % 2 = 0 ∧ ∀ n k : ℕ, B ≤ n → k ≤ n →
    let F := ∏ i ∈ range k, Nat.nth Nat.Prime i
    let G := ∏ i ∈ Ico k n, Nat.nth Nat.Prime i
    F ≤ G → G < F ^ 2 → ∀ z : ℕ, (G % F) ^ 2 ≠ 4 * (G / F) + z ^ 2

/-- Second half. -/
def H2 : Prop :=
  ∃ (B : ℕ), B % 2 ≠ 0 ∧ ∀ n k : ℕ, B ≤ n → k ≤ n →
    let F := ∏ i ∈ range k, Nat.nth Nat.Prime i
    let G := ∏ i ∈ Ico k n, Nat.nth Nat.Prime i
    F ≤ G → G < F ^ 2 → ∀ z : ℕ, (G % F) ^ 2 ≠ 4 * (G / F) + z ^ 2

theorem main : H1 → H2 →
    OMA.R_EuclidNumbers_infinite_prime_euclid_numbers_R3.H2 := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  rcases h1 with ⟨B, _hc, hrest⟩
  exact ⟨B, hrest⟩

end OMA.R_EuclidNumbers_infinite_prime_euclid_numbers_R3_H2_R1
