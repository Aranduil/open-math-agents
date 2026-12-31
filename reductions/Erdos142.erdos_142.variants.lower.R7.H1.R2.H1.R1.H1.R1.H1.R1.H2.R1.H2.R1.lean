import OMAReductions.R_Erdos142_erdos_142_variants_lower_R7_H1_R2_H1_R1_H1_R1_H1_R1_H2_R1

/-!
Refine H2 at k = 1212.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R7_H1_R2_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1

open Erdos142 Real

def H1 : Prop :=
  ∀ k : ℕ, 606 < k → k ≤ 1212 → ∃ B b : ℝ, 0 < B ∧ 1 < b ∧ ∀ m J : ℕ,
    (∑ j ∈ Finset.range (J + 1), (r k (2 ^ j) : ℝ) / (2 : ℝ) ^ j *
      exp ((m : ℝ) * log (j + 1 : ℝ))) ≤ exp (B * (m + 1 : ℝ) ^ b)

def H2 : Prop :=
  ∀ k : ℕ, 1212 < k → ∃ B b : ℝ, 0 < B ∧ 1 < b ∧ ∀ m J : ℕ,
    (∑ j ∈ Finset.range (J + 1), (r k (2 ^ j) : ℝ) / (2 : ℝ) ^ j *
      exp ((m : ℝ) * log (j + 1 : ℝ))) ≤ exp (B * (m + 1 : ℝ) ^ b)

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R7_H1_R2_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
  intro h1 h2 k hlo
  by_cases h : k ≤ 1212
  · exact h1 k hlo h
  · exact h2 k (Nat.lt_of_not_ge h)

end OMA.R_Erdos142_erdos_142_variants_lower_R7_H1_R2_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
