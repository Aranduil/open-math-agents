import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R2_H2_R1_H2_R3_H2_R1_H2_R1

/-!
Bisect H1 band (305, 610] at k = 457.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R2_H2_R1_H2_R3_H2_R1_H2_R1_H1_R1

open Erdos142 Real

def H1 : Prop :=
  ∀ k : ℕ, 305 < k → k ≤ 457 → ∃ (C c : ℝ) (D : ℕ), 0 < C ∧ 0 < c ∧ 0 < D ∧
    ∀ m : ℕ, 1 ≤ m →
      (r k (3 ^ m) : ℝ) ≤ C * ((3 ^ m : ℕ) : ℝ) * Real.exp (-c * (m : ℝ) ^ (1 / (D : ℝ)))

def H2 : Prop :=
  ∀ k : ℕ, 457 < k → k ≤ 610 → ∃ (C c : ℝ) (D : ℕ), 0 < C ∧ 0 < c ∧ 0 < D ∧
    ∀ m : ℕ, 1 ≤ m →
      (r k (3 ^ m) : ℝ) ≤ C * ((3 ^ m : ℕ) : ℝ) * Real.exp (-c * (m : ℝ) ^ (1 / (D : ℝ)))

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R2_H2_R1_H2_R3_H2_R1_H2_R1.H1 := by
  intro h1 h2 k hlo hhi
  by_cases h : k ≤ 457
  · exact h1 k hlo h
  · exact h2 k (Nat.lt_of_not_ge h) hhi

end OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R2_H2_R1_H2_R3_H2_R1_H2_R1_H1_R1
