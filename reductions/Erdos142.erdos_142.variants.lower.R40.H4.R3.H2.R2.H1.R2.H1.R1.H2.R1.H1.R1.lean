import OMAReductions.R_Erdos142_erdos_142_variants_lower_R40_H4_R3_H2_R2_H1_R2_H1_R1_H2_R1

/-!
Bisect H1 band (306, 612] at k = 459.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R40_H4_R3_H2_R2_H1_R2_H1_R1_H2_R1_H1_R1

open Erdos142 Filter OMA.R_Erdos142_erdos_142_variants_lower_R40

def H1 : Prop :=
  ∀ k : ℕ, 306 < k → k ≤ 459 → ∃ a : ℝ, 0 < a ∧ ∀ᶠ j : ℕ in atTop,
    ∀ t : ℕ → ℕ, (((Finset.Icc 1 (4 ^ j)).image t).card : ℝ) ≤
      Real.exp ((j : ℝ) ^ a) →
      ∃ c : ℕ, ¬ ((↑((Finset.Icc 1 (4 ^ j)).filter fun x => t x = c) :
        Set ℕ).IsAPOfLengthFree k)

def H2 : Prop :=
  ∀ k : ℕ, 459 < k → k ≤ 612 → ∃ a : ℝ, 0 < a ∧ ∀ᶠ j : ℕ in atTop,
    ∀ t : ℕ → ℕ, (((Finset.Icc 1 (4 ^ j)).image t).card : ℝ) ≤
      Real.exp ((j : ℝ) ^ a) →
      ∃ c : ℕ, ¬ ((↑((Finset.Icc 1 (4 ^ j)).filter fun x => t x = c) :
        Set ℕ).IsAPOfLengthFree k)

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R40_H4_R3_H2_R2_H1_R2_H1_R1_H2_R1.H1 := by
  intro h1 h2 k hlo hhi
  by_cases h : k ≤ 459
  · exact h1 k hlo h
  · exact h2 k (Nat.lt_of_not_ge h) hhi

end OMA.R_Erdos142_erdos_142_variants_lower_R40_H4_R3_H2_R2_H1_R2_H1_R1_H2_R1_H1_R1
