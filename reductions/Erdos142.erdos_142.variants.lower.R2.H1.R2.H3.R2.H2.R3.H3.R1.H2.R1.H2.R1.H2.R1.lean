import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R2_H3_R2_H2_R3_H3_R1_H2_R1_H2_R1

/-!
Refine H2 at k = 1228.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R2_H3_R2_H2_R3_H3_R1_H2_R1_H2_R1_H2_R1

open Filter Real Finset
open scoped BigOperators

def H1 : Prop :=
  ∀ k : ℕ, 614 < k → k ≤ 1228 → ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop,
    ∀ S : Finset ℕ, (∀ x ∈ S, x < N) →
      (¬ ∃ a d : ℕ, d ≠ 0 ∧ ∀ i : ℕ, i < k → a + i * d ∈ S) →
      (S.card : ℝ) ≤ C * (N : ℝ) / Real.log (N : ℝ) ^ 5

def H2 : Prop :=
  ∀ k : ℕ, 1228 < k → ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop,
    ∀ S : Finset ℕ, (∀ x ∈ S, x < N) →
      (¬ ∃ a d : ℕ, d ≠ 0 ∧ ∀ i : ℕ, i < k → a + i * d ∈ S) →
      (S.card : ℝ) ≤ C * (N : ℝ) / Real.log (N : ℝ) ^ 5

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R2_H3_R2_H2_R3_H3_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 k hlo
  by_cases h : k ≤ 1228
  · exact h1 k hlo h
  · exact h2 k (Nat.lt_of_not_ge h)

end OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R2_H3_R2_H2_R3_H3_R1_H2_R1_H2_R1_H2_R1
