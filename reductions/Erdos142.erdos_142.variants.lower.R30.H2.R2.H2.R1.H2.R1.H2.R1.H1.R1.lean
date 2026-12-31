import OMAReductions.R_Erdos142_erdos_142_variants_lower_R30_H2_R2_H2_R1_H2_R1_H2_R1

/-!
Bisect H1 band (304, 608] at k = 456.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R30_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1

open Erdos142 Filter Real

def H1 : Prop :=
  ∀ k : ℕ, 304 < k → k ≤ 456 → (k % 3 = 1 ∨ k % 3 = 2) →
    ∃ b : ℝ, 0 < b ∧ ∀ᶠ N : ℕ in atTop,
      ∀ q : ℕ, (q : ℝ) < b * log (N : ℝ) ^ 3 → ∀ f : ℕ → Fin q,
        ∃ a d : ℕ, 0 < d ∧ a + (k - 1) * d < N ∧
          ∀ i < k, f (a + i * d) = f a

def H2 : Prop :=
  ∀ k : ℕ, 456 < k → k ≤ 608 → (k % 3 = 1 ∨ k % 3 = 2) →
    ∃ b : ℝ, 0 < b ∧ ∀ᶠ N : ℕ in atTop,
      ∀ q : ℕ, (q : ℝ) < b * log (N : ℝ) ^ 3 → ∀ f : ℕ → Fin q,
        ∃ a d : ℕ, 0 < d ∧ a + (k - 1) * d < N ∧
          ∀ i < k, f (a + i * d) = f a

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R30_H2_R2_H2_R1_H2_R1_H2_R1.H1 := by
  intro h1 h2 k hlo hhi
  by_cases h : k ≤ 456
  · exact h1 k hlo h
  · exact h2 k (Nat.lt_of_not_ge h) hhi

end OMA.R_Erdos142_erdos_142_variants_lower_R30_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1
