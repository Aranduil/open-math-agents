import OMAReductions.R_Erdos142_erdos_142_variants_lower_R31_H2_R2_H1_R1_H1_R1_H1_R1_H2_R1

/-!
Refine H2 at k = 1212.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R31_H2_R2_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ k : ℕ, 606 < k → k ≤ 1212 → k % 2 = 1 →
    ∃ C c ε : ℝ, 0 ≤ C ∧ 0 < c ∧ 0 < ε ∧
      ∀ (j : ℕ) (A : Finset ℕ), A ⊆ Finset.range (2 ^ (j + 1)) →
        (A : Set ℕ).IsAPOfLengthFree k →
        (A.card : ℝ) ≤ C * (2 : ℝ) ^ j * Real.exp (-c * (j : ℝ) ^ ε)

def H2 : Prop :=
  ∀ k : ℕ, 1212 < k → k % 2 = 1 →
    ∃ C c ε : ℝ, 0 ≤ C ∧ 0 < c ∧ 0 < ε ∧
      ∀ (j : ℕ) (A : Finset ℕ), A ⊆ Finset.range (2 ^ (j + 1)) →
        (A : Set ℕ).IsAPOfLengthFree k →
        (A.card : ℝ) ≤ C * (2 : ℝ) ^ j * Real.exp (-c * (j : ℝ) ^ ε)

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R31_H2_R2_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
  intro h1 h2 k hlo
  by_cases h : k ≤ 1212
  · exact h1 k hlo h
  · exact h2 k (Nat.lt_of_not_ge h)

end OMA.R_Erdos142_erdos_142_variants_lower_R31_H2_R2_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
