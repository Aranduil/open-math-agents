import OMAReductions.R_Erdos142_erdos_142_variants_lower_R48_H1_R2_H1_R1_H1_R1_H1_R1_H2_R1

/-!
Refine H2 at k = 1212.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R48_H1_R2_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1

open Filter Real

def H1 : Prop :=
  ∀ k : ℕ, 606 < k → k ≤ 1212 → ∀ᶠ j : ℕ in atTop, ∀ A ⊆ Finset.range (2 ^ j),
    (∀ a d : ℕ, 0 < d → ¬ ∀ i : Fin k, a + i.val * d ∈ A) →
    (A.card : ℝ) * (3 * (log ((2 : ℝ) ^ (j + 1))) ^ 4) < (2 : ℝ) ^ j

def H2 : Prop :=
  ∀ k : ℕ, 1212 < k → ∀ᶠ j : ℕ in atTop, ∀ A ⊆ Finset.range (2 ^ j),
    (∀ a d : ℕ, 0 < d → ¬ ∀ i : Fin k, a + i.val * d ∈ A) →
    (A.card : ℝ) * (3 * (log ((2 : ℝ) ^ (j + 1))) ^ 4) < (2 : ℝ) ^ j

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R48_H1_R2_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
  intro h1 h2 k hlo
  by_cases h : k ≤ 1212
  · exact h1 k hlo h
  · exact h2 k (Nat.lt_of_not_ge h)

end OMA.R_Erdos142_erdos_142_variants_lower_R48_H1_R2_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
