import OMAReductions.R_Erdos504_erdos_504_variants_sendov_R1_H1_R1_H2_R1_H2_R1

/-!
Split H1 at N = 300.
-/

namespace OMA.R_Erdos504_erdos_504_variants_sendov_R1_H1_R1_H2_R1_H2_R1_H1_R1

open Classical in

def H1 : Prop :=
  ∀ {N : ℕ}, N ≤ 300 → ∀ (a : Fin N → Fin N → Fin 15),
    (∀ i j k : Fin N, i < j → j < k →
      (a i j ≤ a i k ∧ a i k ≤ a j k) ∨ (a j k ≤ a i k ∧ a i k ≤ a i j)) →
    (∀ i j k : Fin N, i < j → j < k →
      (a i j : ℕ) + 2 ≤ a j k ∨ (a j k : ℕ) + 2 ≤ a i j) →
    (∀ j k₁ k₂ : Fin N, j < k₁ → j < k₂ →
      ¬((a j k₁ : ℕ) = 0 ∧ (a j k₂ : ℕ) = 14)) →
    (∀ i₁ i₂ j : Fin N, i₁ < j → i₂ < j →
      ¬((a i₁ j : ℕ) = 0 ∧ (a i₂ j : ℕ) = 14)) →
    N ≤ 160

def H2 : Prop :=
  ∀ {N : ℕ}, 300 < N → ∀ (a : Fin N → Fin N → Fin 15),
    (∀ i j k : Fin N, i < j → j < k →
      (a i j ≤ a i k ∧ a i k ≤ a j k) ∨ (a j k ≤ a i k ∧ a i k ≤ a i j)) →
    (∀ i j k : Fin N, i < j → j < k →
      (a i j : ℕ) + 2 ≤ a j k ∨ (a j k : ℕ) + 2 ≤ a i j) →
    (∀ j k₁ k₂ : Fin N, j < k₁ → j < k₂ →
      ¬((a j k₁ : ℕ) = 0 ∧ (a j k₂ : ℕ) = 14)) →
    (∀ i₁ i₂ j : Fin N, i₁ < j → i₂ < j →
      ¬((a i₁ j : ℕ) = 0 ∧ (a i₂ j : ℕ) = 14)) →
    N ≤ 160

theorem main : H1 → H2 → OMA.R_Erdos504_erdos_504_variants_sendov_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro h1 h2 N
  by_cases h : N ≤ 300
  · exact h1 h
  · exact h2 (Nat.lt_of_not_ge h)

end OMA.R_Erdos504_erdos_504_variants_sendov_R1_H1_R1_H2_R1_H2_R1_H1_R1
