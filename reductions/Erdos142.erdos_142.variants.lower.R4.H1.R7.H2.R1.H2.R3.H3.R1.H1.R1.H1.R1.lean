import OMAReductions.R_Erdos142_erdos_142_variants_lower_R4_H1_R7_H2_R1_H2_R3_H3_R1_H1_R1

/-!
Bisect H1 at K = 75.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R4_H1_R7_H2_R1_H2_R3_H3_R1_H1_R1_H1_R1

open Erdos142 Filter Real

def H1 : Prop :=
  ∀ K : ℕ, K ≤ 75 → ∃ k : ℕ, K ≤ k ∧ ∃ C c A : ℝ, 0 < C ∧ 0 < c ∧ 1 < A ∧
    ∀ᶠ N : ℕ in atTop,
      (r k N : ℝ) / (N : ℝ) ≤ C * Real.exp (-c * Real.log (Real.log (N : ℝ)) ^ A)

def H2 : Prop :=
  ∀ K : ℕ, 75 < K → K ≤ 150 → ∃ k : ℕ, K ≤ k ∧ ∃ C c A : ℝ, 0 < C ∧ 0 < c ∧ 1 < A ∧
    ∀ᶠ N : ℕ in atTop,
      (r k N : ℝ) / (N : ℝ) ≤ C * Real.exp (-c * Real.log (Real.log (N : ℝ)) ^ A)

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R4_H1_R7_H2_R1_H2_R3_H3_R1_H1_R1.H1 := by
  intro h1 h2 K hhi
  by_cases h : K ≤ 75
  · exact h1 K h
  · exact h2 K (Nat.lt_of_not_ge h) hhi

end OMA.R_Erdos142_erdos_142_variants_lower_R4_H1_R7_H2_R1_H2_R3_H3_R1_H1_R1_H1_R1
