import OMAReductions.R_Erdos142_erdos_142_variants_lower_R3_H2_R15_H2_R1_H2_R1_H1_R1_H2_R1

/-!
Bisect H1 band [4, 304] at k = 154.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R15_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1

open Erdos142 Filter Finset Real

def H1 : Prop :=
  ∀ k : ℕ, 4 ≤ k → k ≤ 154 → ∃ C : ℝ, 0 < C ∧ ∀ᶠ j : ℕ in Filter.atTop,
    (Erdos142.r k (2 ^ (2 ^ j)) : ℝ) * ((2 : ℝ) ^ j) ^ 2 ≤ C * ((2 ^ (2 ^ j) : ℕ) : ℝ)

def H2 : Prop :=
  ∀ k : ℕ, 154 < k → k ≤ 304 → ∃ C : ℝ, 0 < C ∧ ∀ᶠ j : ℕ in Filter.atTop,
    (Erdos142.r k (2 ^ (2 ^ j)) : ℝ) * ((2 : ℝ) ^ j) ^ 2 ≤ C * ((2 ^ (2 ^ j) : ℕ) : ℝ)

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R15_H2_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro h1 h2 k hlo hhi
  by_cases h : k ≤ 154
  · exact h1 k hlo h
  · exact h2 k (Nat.lt_of_not_ge h) hhi

end OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R15_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1
