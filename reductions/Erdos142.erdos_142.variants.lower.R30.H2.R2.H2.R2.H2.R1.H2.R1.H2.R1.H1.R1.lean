import OMAReductions.R_Erdos142_erdos_142_variants_lower_R30_H2_R2_H2_R2_H2_R1_H2_R1_H2_R1

/-!
Bisect H1 band (304, 608] at k = 456.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R30_H2_R2_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1

open Filter Real

def H1 : Prop :=
  ∀ k : ℕ, 304 < k → k ≤ 456 → (k % 3 = 1 ∨ k % 3 = 2) →
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop,
      ∀ A : Finset ℕ, A ⊆ Finset.range N →
        C * (N : ℝ) < (A.card : ℝ) * log (N : ℝ) ^ 3 →
        ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ A

def H2 : Prop :=
  ∀ k : ℕ, 456 < k → k ≤ 608 → (k % 3 = 1 ∨ k % 3 = 2) →
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop,
      ∀ A : Finset ℕ, A ⊆ Finset.range N →
        C * (N : ℝ) < (A.card : ℝ) * log (N : ℝ) ^ 3 →
        ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ A

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R30_H2_R2_H2_R2_H2_R1_H2_R1_H2_R1.H1 := by
  intro h1 h2 k hlo hhi
  by_cases h : k ≤ 456
  · exact h1 k hlo h
  · exact h2 k (Nat.lt_of_not_ge h) hhi

end OMA.R_Erdos142_erdos_142_variants_lower_R30_H2_R2_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1
