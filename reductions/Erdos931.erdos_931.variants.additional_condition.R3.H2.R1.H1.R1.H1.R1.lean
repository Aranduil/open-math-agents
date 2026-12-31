import OMAReductions.R_Erdos931_erdos_931_variants_additional_condition_R3_H2_R1_H1_R1

/-!
Bisect H1 at k₁ = 150.
-/

namespace OMA.R_Erdos931_erdos_931_variants_additional_condition_R3_H2_R1_H1_R1_H1_R1

open scoped BigOperators

def H1 : Prop :=
  ∀ k₁ k₂ : ℕ, k₁ ≤ 150 → 3 ≤ k₂ → k₂ ≤ k₁ →
    {(n₁, n₂) : ℕ × ℕ | 2 * k₁ + k₂ < n₁ ∧
      n₁ + k₁ ≤ n₂ ∧ n₂ ≤ 2 * (n₁ + k₁) ∧
      (∏ i ∈ Finset.Icc 1 k₁, (n₁ + i)).primeFactors =
        (∏ j ∈ Finset.Icc 1 k₂, (n₂ + j)).primeFactors ∧
      (∀ i ∈ Finset.Icc 1 k₁, ¬ (n₁ + i).Prime) ∧
      (∀ j ∈ Finset.Icc 1 k₂, ¬ (n₂ + j).Prime)}.Finite

def H2 : Prop :=
  ∀ k₁ k₂ : ℕ, 150 < k₁ → k₁ ≤ 300 → 3 ≤ k₂ → k₂ ≤ k₁ →
    {(n₁, n₂) : ℕ × ℕ | 2 * k₁ + k₂ < n₁ ∧
      n₁ + k₁ ≤ n₂ ∧ n₂ ≤ 2 * (n₁ + k₁) ∧
      (∏ i ∈ Finset.Icc 1 k₁, (n₁ + i)).primeFactors =
        (∏ j ∈ Finset.Icc 1 k₂, (n₂ + j)).primeFactors ∧
      (∀ i ∈ Finset.Icc 1 k₁, ¬ (n₁ + i).Prime) ∧
      (∀ j ∈ Finset.Icc 1 k₂, ¬ (n₂ + j).Prime)}.Finite

theorem main : H1 → H2 → OMA.R_Erdos931_erdos_931_variants_additional_condition_R3_H2_R1_H1_R1.H1 := by
  intro h1 h2 k₁ k₂ hhi
  by_cases h : k₁ ≤ 150
  · exact h1 k₁ k₂ h
  · exact h2 k₁ k₂ (Nat.lt_of_not_ge h) hhi

end OMA.R_Erdos931_erdos_931_variants_additional_condition_R3_H2_R1_H1_R1_H1_R1
