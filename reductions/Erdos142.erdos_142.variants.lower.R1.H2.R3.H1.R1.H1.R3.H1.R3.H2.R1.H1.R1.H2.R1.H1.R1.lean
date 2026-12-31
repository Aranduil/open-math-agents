import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R3_H1_R3_H2_R1_H1_R1_H2_R1

/-!
Bisect H1 band [4, 304] at k = 154.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R3_H1_R3_H2_R1_H1_R1_H2_R1_H1_R1

open Erdos142 Real Filter

def H1 : Prop :=
  ∀ k : ℕ, 4 ≤ k → k ≤ 154 → ∃ C c ε : ℝ, 0 < C ∧ 0 < c ∧ 0 < ε ∧
    ∀ᶠ m : ℕ in atTop,
      (r k (2 ^ m) : ℝ) ≤ C * (2 : ℝ) ^ m * Real.exp (-c * (m : ℝ) ^ ε)

def H2 : Prop :=
  ∀ k : ℕ, 154 < k → k ≤ 304 → ∃ C c ε : ℝ, 0 < C ∧ 0 < c ∧ 0 < ε ∧
    ∀ᶠ m : ℕ in atTop,
      (r k (2 ^ m) : ℝ) ≤ C * (2 : ℝ) ^ m * Real.exp (-c * (m : ℝ) ^ ε)

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R3_H1_R3_H2_R1_H1_R1_H2_R1.H1 := by
  intro h1 h2 k hlo hhi
  by_cases h : k ≤ 154
  · exact h1 k hlo h
  · exact h2 k (Nat.lt_of_not_ge h) hhi

end OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R3_H1_R3_H2_R1_H1_R1_H2_R1_H1_R1
