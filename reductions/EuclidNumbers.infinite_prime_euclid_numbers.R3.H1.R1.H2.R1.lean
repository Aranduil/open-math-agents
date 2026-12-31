import OMAReductions.R_EuclidNumbers_infinite_prime_euclid_numbers_R3_H1_R1

-- Reduction EuclidNumbers.infinite_prime_euclid_numbers.R3.H1.R1.H2.R1 of step EuclidNumbers.infinite_prime_euclid_numbers.R3.H1.R1.H2
-- Credit: @adavidzh


namespace OMA.R_EuclidNumbers_infinite_prime_euclid_numbers_R3_H1_R1_H2_R1

open Finset EuclidNumbers

/-- First half. -/
def H1 : Prop :=
  ∀ (L : ℕ), L % 2 = 0 → Odd L → ∃ n k : ℕ, L ≤ n ∧ k ≤ n ∧
    let F := ∏ i ∈ range k, Nat.nth Nat.Prime i
    let G := ∏ i ∈ Ico k n, Nat.nth Nat.Prime i
    F ≤ G ∧ G < F ^ 2 ∧
    ∀ i < k, ∃ x : ZMod (Euclid n), x ^ Nat.nth Nat.Prime i = 1 ∧ IsUnit (x - 1)

/-- Second half. -/
def H2 : Prop :=
  ∀ (L : ℕ), L % 2 ≠ 0 → Odd L → ∃ n k : ℕ, L ≤ n ∧ k ≤ n ∧
    let F := ∏ i ∈ range k, Nat.nth Nat.Prime i
    let G := ∏ i ∈ Ico k n, Nat.nth Nat.Prime i
    F ≤ G ∧ G < F ^ 2 ∧
    ∀ i < k, ∃ x : ZMod (Euclid n), x ^ Nat.nth Nat.Prime i = 1 ∧ IsUnit (x - 1)

theorem main : H1 → H2 →
    OMA.R_EuclidNumbers_infinite_prime_euclid_numbers_R3_H1_R1.H2 := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro L
  by_cases hc : L % 2 = 0
  · exact @h1 L hc
  · exact @h2 L hc

end OMA.R_EuclidNumbers_infinite_prime_euclid_numbers_R3_H1_R1_H2_R1
