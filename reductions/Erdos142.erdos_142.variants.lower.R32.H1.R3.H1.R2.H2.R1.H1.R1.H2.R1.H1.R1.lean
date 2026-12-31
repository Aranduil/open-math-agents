import OMAReductions.R_Erdos142_erdos_142_variants_lower_R32_H1_R3_H1_R2_H2_R1_H1_R1_H2_R1

/-!
Bisect H1 band (303, 606] at k = 454.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R32_H1_R3_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1

open Filter Real

def H1 : Prop :=
  ∀ k : ℕ, 303 < k → k ≤ 454 → 5 ∣ k → ∃ γ : ℝ, 0 < γ ∧ ∀ᶠ N : ℕ in atTop,
    ∀ A : Finset ℕ, A ⊆ Finset.Icc 1 N →
      (N : ℝ) / exp (log (N : ℝ) ^ γ) < A.card →
        ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ A

def H2 : Prop :=
  ∀ k : ℕ, 454 < k → k ≤ 606 → 5 ∣ k → ∃ γ : ℝ, 0 < γ ∧ ∀ᶠ N : ℕ in atTop,
    ∀ A : Finset ℕ, A ⊆ Finset.Icc 1 N →
      (N : ℝ) / exp (log (N : ℝ) ^ γ) < A.card →
        ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ A

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R32_H1_R3_H1_R2_H2_R1_H1_R1_H2_R1.H1 := by
  intro h1 h2 k hlo hhi
  by_cases h : k ≤ 454
  · exact h1 k hlo h
  · exact h2 k (Nat.lt_of_not_ge h) hhi

end OMA.R_Erdos142_erdos_142_variants_lower_R32_H1_R3_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1
