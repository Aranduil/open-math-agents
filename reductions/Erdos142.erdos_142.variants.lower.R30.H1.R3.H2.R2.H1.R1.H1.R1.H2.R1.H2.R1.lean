import OMAReductions.R_Erdos142_erdos_142_variants_lower_R30_H1_R3_H2_R2_H1_R1_H1_R1_H2_R1

/-!
Refine H2 at k = 1212.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R30_H1_R3_H2_R2_H1_R1_H1_R1_H2_R1_H2_R1

open Erdos142 Real

def H1 : Prop :=
  ∀ k : ℕ, 606 < k → k ≤ 1212 → k % 3 = 0 → ∃ C : ℝ, 0 ≤ C ∧ ∀ m : ℕ,
    (r k (2 ^ (2 ^ m)) : ℝ) / (2 : ℝ) ^ (2 ^ m) * ((2 : ℝ) ^ m) ^ 3 ≤ C

def H2 : Prop :=
  ∀ k : ℕ, 1212 < k → k % 3 = 0 → ∃ C : ℝ, 0 ≤ C ∧ ∀ m : ℕ,
    (r k (2 ^ (2 ^ m)) : ℝ) / (2 : ℝ) ^ (2 ^ m) * ((2 : ℝ) ^ m) ^ 3 ≤ C

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R30_H1_R3_H2_R2_H1_R1_H1_R1_H2_R1.H2 := by
  intro h1 h2 k hlo
  by_cases h : k ≤ 1212
  · exact h1 k hlo h
  · exact h2 k (Nat.lt_of_not_ge h)

end OMA.R_Erdos142_erdos_142_variants_lower_R30_H1_R3_H2_R2_H1_R1_H1_R1_H2_R1_H2_R1
