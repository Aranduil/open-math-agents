import OMAReductions.R_Erdos142_erdos_142_variants_lower_R31_H1_R2_H1_R1_H1_R1_H1_R1_H2_R1

/-!
Bisect H1 band (303, 606] at k = 454.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R31_H1_R2_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1

open Finset

def H1 : Prop :=
  ∀ k : ℕ, 303 < k → k ≤ 454 → k % 2 = 0 → ∃ D : ℝ, 0 ≤ D ∧
    ∀ (m : ℕ) (B : Finset (ZMod (2 ^ m))), (B : Set (ZMod (2 ^ m))).IsAPOfLengthFree k →
      (B.card : ℝ) * (m : ℝ) ^ 2 ≤ D * (2 : ℝ) ^ m

def H2 : Prop :=
  ∀ k : ℕ, 454 < k → k ≤ 606 → k % 2 = 0 → ∃ D : ℝ, 0 ≤ D ∧
    ∀ (m : ℕ) (B : Finset (ZMod (2 ^ m))), (B : Set (ZMod (2 ^ m))).IsAPOfLengthFree k →
      (B.card : ℝ) * (m : ℝ) ^ 2 ≤ D * (2 : ℝ) ^ m

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R31_H1_R2_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
  intro h1 h2 k hlo hhi
  by_cases h : k ≤ 454
  · exact h1 k hlo h
  · exact h2 k (Nat.lt_of_not_ge h) hhi

end OMA.R_Erdos142_erdos_142_variants_lower_R31_H1_R2_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
