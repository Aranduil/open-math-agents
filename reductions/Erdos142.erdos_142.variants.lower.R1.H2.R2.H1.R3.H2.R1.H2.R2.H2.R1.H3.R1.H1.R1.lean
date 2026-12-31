import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R2_H1_R3_H2_R1_H2_R2_H2_R1_H3_R1

/-!
Bisect H1 band [7, 307] at k = 157.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R2_H1_R3_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1

open Filter Real Finset

def H1 : Prop :=
  ∀ k : ℕ, 7 ≤ k → k ≤ 157 → ∃ C c ε : ℝ, 0 < C ∧ 0 < c ∧ 0 < ε ∧ ε < 1 ∧ ∀ᶠ N : ℕ in Filter.atTop,
    (Erdos142.r k N : ℝ) ≤ C * (N : ℝ) * Real.exp (-c * Real.log (N : ℝ) ^ ε)

def H2 : Prop :=
  ∀ k : ℕ, 157 < k → k ≤ 307 → ∃ C c ε : ℝ, 0 < C ∧ 0 < c ∧ 0 < ε ∧ ε < 1 ∧ ∀ᶠ N : ℕ in Filter.atTop,
    (Erdos142.r k N : ℝ) ≤ C * (N : ℝ) * Real.exp (-c * Real.log (N : ℝ) ^ ε)

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R2_H1_R3_H2_R1_H2_R2_H2_R1_H3_R1.H1 := by
  intro h1 h2 k hlo hhi
  by_cases h : k ≤ 157
  · exact h1 k hlo h
  · exact h2 k (Nat.lt_of_not_ge h) hhi

end OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R2_H1_R3_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1
