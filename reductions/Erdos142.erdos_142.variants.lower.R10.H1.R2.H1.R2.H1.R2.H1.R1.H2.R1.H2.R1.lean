import OMAReductions.R_Erdos142_erdos_142_variants_lower_R10_H1_R2_H1_R2_H1_R2_H1_R1_H2_R1

/-!
Refine H2 at k = 1216.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R10_H1_R2_H1_R2_H1_R2_H1_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ k : ℕ, 608 < k → k ≤ 1216 → k % 2 = 0 → ∃ c : ℝ, 0 < c ∧
    ∀ m r : ℕ, (r : ℝ) < c * ((m : ℝ) + 1) ^ 5 →
    ∀ col : ℕ → ℕ, (∀ x < 2 ^ m, col x < r) →
    ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d < 2 ^ m ∧ col (a + i * d) = col a

def H2 : Prop :=
  ∀ k : ℕ, 1216 < k → k % 2 = 0 → ∃ c : ℝ, 0 < c ∧
    ∀ m r : ℕ, (r : ℝ) < c * ((m : ℝ) + 1) ^ 5 →
    ∀ col : ℕ → ℕ, (∀ x < 2 ^ m, col x < r) →
    ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d < 2 ^ m ∧ col (a + i * d) = col a

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R10_H1_R2_H1_R2_H1_R2_H1_R1_H2_R1.H2 := by
  intro h1 h2 k hlo
  by_cases h : k ≤ 1216
  · exact h1 k hlo h
  · exact h2 k (Nat.lt_of_not_ge h)

end OMA.R_Erdos142_erdos_142_variants_lower_R10_H1_R2_H1_R2_H1_R2_H1_R1_H2_R1_H2_R1
