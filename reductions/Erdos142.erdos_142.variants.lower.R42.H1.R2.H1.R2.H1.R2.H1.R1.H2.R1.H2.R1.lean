import OMAReductions.R_Erdos142_erdos_142_variants_lower_R42_H1_R2_H1_R2_H1_R2_H1_R1_H2_R1

/-!
Refine H2 at k = 1212.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R42_H1_R2_H1_R2_H1_R2_H1_R1_H2_R1_H2_R1

open Erdos142 OMA.R_Erdos142_erdos_142_variants_lower_R42

def H1 : Prop :=
  ∀ k : ℕ, 606 < k → k ≤ 1212 → k % 2 = 1 → ∃ B : ℝ, ∀ (j : ℕ) (P : Finset ℕ),
    (∀ p ∈ P, p.Prime ∧ p ≤ 4 * 2 ^ j) → (P : Set ℕ).IsAPOfLengthFree k →
    (P.card : ℝ) * ((j : ℝ) + 1) ^ 3 ≤ B * (2 : ℝ) ^ j

def H2 : Prop :=
  ∀ k : ℕ, 1212 < k → k % 2 = 1 → ∃ B : ℝ, ∀ (j : ℕ) (P : Finset ℕ),
    (∀ p ∈ P, p.Prime ∧ p ≤ 4 * 2 ^ j) → (P : Set ℕ).IsAPOfLengthFree k →
    (P.card : ℝ) * ((j : ℝ) + 1) ^ 3 ≤ B * (2 : ℝ) ^ j

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R42_H1_R2_H1_R2_H1_R2_H1_R1_H2_R1.H2 := by
  intro h1 h2 k hlo
  by_cases h : k ≤ 1212
  · exact h1 k hlo h
  · exact h2 k (Nat.lt_of_not_ge h)

end OMA.R_Erdos142_erdos_142_variants_lower_R42_H1_R2_H1_R2_H1_R2_H1_R1_H2_R1_H2_R1
