import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R3_H2_R3_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1

/-!
Refine H2 at K = 300.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R3_H2_R3_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1

open Erdos142 Filter Real

def H1 : Prop :=
  ∀ K : ℕ, 150 < K → K ≤ 300 → K ≤ 300 → ∃ k : ℕ, K ≤ k ∧ ∃ C : ℝ, 0 < C ∧ ∀ᶠ m : ℕ in atTop,
    r k (3 ^ m) ≤ ⌊C * (3 : ℝ) ^ m / ((m : ℝ) * log (m : ℝ) ^ 2)⌋₊

def H2 : Prop :=
  ∀ K : ℕ, 300 < K → K ≤ 300 → ∃ k : ℕ, K ≤ k ∧ ∃ C : ℝ, 0 < C ∧ ∀ᶠ m : ℕ in atTop,
    r k (3 ^ m) ≤ ⌊C * (3 : ℝ) ^ m / ((m : ℝ) * log (m : ℝ) ^ 2)⌋₊

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R3_H2_R3_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.H2 := by
  intro h1 h2 K hlo
  by_cases h : K ≤ 300
  · exact h1 K hlo h
  · exact h2 K (Nat.lt_of_not_ge h)

end OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R3_H2_R3_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1
