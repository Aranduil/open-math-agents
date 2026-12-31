import OMAReductions.R_Erdos142_erdos_142_variants_lower_R6_H2_R2_H2_R2_H1_R1_H1_R1_H2_R1

/-!
Refine H2 at k = 1220.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R6_H2_R2_H2_R2_H1_R1_H1_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ k : ℕ, 610 < k → k ≤ 1220 → ∃ C B : ℝ, 1 ≤ C ∧ 1 ≤ B ∧
    ∀ x : ℝ, 2 ≤ x → ∃ M : ℕ, 0 < M ∧
      2 * x * (M : ℝ) ^ 2 ≤ Real.exp (C * Real.log x ^ B) ∧
      ∀ A : Finset ℕ, A ⊆ Finset.range M → (M : ℝ) ≤ x * A.card →
        ∃ a d : ℕ, 0 < d ∧ ∀ i ∈ Finset.range k, a + i * d ∈ A

def H2 : Prop :=
  ∀ k : ℕ, 1220 < k → ∃ C B : ℝ, 1 ≤ C ∧ 1 ≤ B ∧
    ∀ x : ℝ, 2 ≤ x → ∃ M : ℕ, 0 < M ∧
      2 * x * (M : ℝ) ^ 2 ≤ Real.exp (C * Real.log x ^ B) ∧
      ∀ A : Finset ℕ, A ⊆ Finset.range M → (M : ℝ) ≤ x * A.card →
        ∃ a d : ℕ, 0 < d ∧ ∀ i ∈ Finset.range k, a + i * d ∈ A

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R6_H2_R2_H2_R2_H1_R1_H1_R1_H2_R1.H2 := by
  intro h1 h2 k hlo
  by_cases h : k ≤ 1220
  · exact h1 k hlo h
  · exact h2 k (Nat.lt_of_not_ge h)

end OMA.R_Erdos142_erdos_142_variants_lower_R6_H2_R2_H2_R2_H1_R1_H1_R1_H2_R1_H2_R1
