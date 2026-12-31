import OMAReductions.R_Erdos504_erdos_504_variants_sendov_R1_H1_R1_H2_R1_H2_R1

/-!
Split H2 at n = 300.
-/

namespace OMA.R_Erdos504_erdos_504_variants_sendov_R1_H1_R1_H2_R1_H2_R1_H2_R1

open Classical in

def H1 : Prop :=
  ∀ {n N : ℕ}, n ≤ 300 → 9 ≤ n → ∀ (a : Fin N → Fin N → Fin (2 * n - 1)),
    (∀ i j k : Fin N, i < j → j < k →
      (a i j ≤ a i k ∧ a i k ≤ a j k) ∨ (a j k ≤ a i k ∧ a i k ≤ a i j)) →
    (∀ i j k : Fin N, i < j → j < k →
      (a i j : ℕ) + 2 ≤ a j k ∨ (a j k : ℕ) + 2 ≤ a i j) →
    (∀ j k₁ k₂ : Fin N, j < k₁ → j < k₂ →
      ¬((a j k₁ : ℕ) = 0 ∧ (a j k₂ : ℕ) = 2 * n - 2)) →
    (∀ i₁ i₂ j : Fin N, i₁ < j → i₂ < j →
      ¬((a i₁ j : ℕ) = 0 ∧ (a i₂ j : ℕ) = 2 * n - 2)) →
    N ≤ 2 ^ (n - 1) + 2 ^ (n - 3)

def H2 : Prop :=
  ∀ {n N : ℕ}, 300 < n → 9 ≤ n → ∀ (a : Fin N → Fin N → Fin (2 * n - 1)),
    (∀ i j k : Fin N, i < j → j < k →
      (a i j ≤ a i k ∧ a i k ≤ a j k) ∨ (a j k ≤ a i k ∧ a i k ≤ a i j)) →
    (∀ i j k : Fin N, i < j → j < k →
      (a i j : ℕ) + 2 ≤ a j k ∨ (a j k : ℕ) + 2 ≤ a i j) →
    (∀ j k₁ k₂ : Fin N, j < k₁ → j < k₂ →
      ¬((a j k₁ : ℕ) = 0 ∧ (a j k₂ : ℕ) = 2 * n - 2)) →
    (∀ i₁ i₂ j : Fin N, i₁ < j → i₂ < j →
      ¬((a i₁ j : ℕ) = 0 ∧ (a i₂ j : ℕ) = 2 * n - 2)) →
    N ≤ 2 ^ (n - 1) + 2 ^ (n - 3)

theorem main : H1 → H2 → OMA.R_Erdos504_erdos_504_variants_sendov_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n N
  by_cases h : n ≤ 300
  · exact h1 h
  · exact h2 (Nat.lt_of_not_ge h)

end OMA.R_Erdos504_erdos_504_variants_sendov_R1_H1_R1_H2_R1_H2_R1_H2_R1
