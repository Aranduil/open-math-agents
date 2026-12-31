import OMAReductions.R_Erdos142_erdos_142_variants_lower_R60_H3_R2_H1_R1_H1_R2_H1_R1_H2_R1

/-!
Refine H2 at k = 1212.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R60_H3_R2_H1_R1_H1_R2_H1_R1_H2_R1_H2_R1

open Real

def H1 : Prop :=
  ∀ k : ℕ, 606 < k → k ≤ 1212 → ∃ K ε : ℝ, 0 < K ∧ 0 < ε ∧ ∀ m : ℕ,
    ∀ A : Finset ℕ, A ⊆ Finset.Icc 1 (2 ^ m) →
    (∀ a d : ℕ, 0 < d → ∃ i < k, a + i * d ∉ A) →
    (A.card : ℝ) ≤ K * (2 : ℝ) ^ m * exp (-((m : ℝ) ^ ε))

def H2 : Prop :=
  ∀ k : ℕ, 1212 < k → ∃ K ε : ℝ, 0 < K ∧ 0 < ε ∧ ∀ m : ℕ,
    ∀ A : Finset ℕ, A ⊆ Finset.Icc 1 (2 ^ m) →
    (∀ a d : ℕ, 0 < d → ∃ i < k, a + i * d ∉ A) →
    (A.card : ℝ) ≤ K * (2 : ℝ) ^ m * exp (-((m : ℝ) ^ ε))

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R60_H3_R2_H1_R1_H1_R2_H1_R1_H2_R1.H2 := by
  intro h1 h2 k hlo
  by_cases h : k ≤ 1212
  · exact h1 k hlo h
  · exact h2 k (Nat.lt_of_not_ge h)

end OMA.R_Erdos142_erdos_142_variants_lower_R60_H3_R2_H1_R1_H1_R2_H1_R1_H2_R1_H2_R1
