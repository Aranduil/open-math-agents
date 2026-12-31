import OMAReductions.R_Erdos142_erdos_142_variants_lower_R10_H1_R2_H1_R2_H1_R1_H2_R1_H2_R1

/-!
Bisect H1 band (304, 608] at k = 456.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R10_H1_R2_H1_R2_H1_R1_H2_R1_H2_R1_H1_R1

def H1 : Prop :=
  ∀ k : ℕ, 304 < k → k ≤ 456 → k % 2 = 0 → ∃ B : ℝ, 0 < B ∧
    ∀ (m r : ℕ) (c : ℕ → Fin r), B * r < ((m : ℝ) + 1) ^ 5 →
      ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i*d < 2 ^ m ∧ c (a + i*d) = c a

def H2 : Prop :=
  ∀ k : ℕ, 456 < k → k ≤ 608 → k % 2 = 0 → ∃ B : ℝ, 0 < B ∧
    ∀ (m r : ℕ) (c : ℕ → Fin r), B * r < ((m : ℝ) + 1) ^ 5 →
      ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i*d < 2 ^ m ∧ c (a + i*d) = c a

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R10_H1_R2_H1_R2_H1_R1_H2_R1_H2_R1.H1 := by
  intro h1 h2 k hlo hhi
  by_cases h : k ≤ 456
  · exact h1 k hlo h
  · exact h2 k (Nat.lt_of_not_ge h) hhi

end OMA.R_Erdos142_erdos_142_variants_lower_R10_H1_R2_H1_R2_H1_R1_H2_R1_H2_R1_H1_R1
