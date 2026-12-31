import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R3_H2_R3_H2_R1_H2_R2_H3_R1_H2_R1_H2_R1

/-!
Bisect H1 band (307, 614] at k = 460.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R3_H2_R3_H2_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1

open Filter Real Finset Erdos142
open OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R3_H2_R3_H2_R1_H2_R2 (apFree_iff)

def H1 : Prop :=
  ∀ k : ℕ, 307 < k → k ≤ 460 → ∃ C c η : ℝ, 0 < C ∧ 0 < c ∧ 0 < η ∧
    ∀ᶠ N : ℕ in atTop,
      (r k N : ℝ) ≤ C * (N : ℝ) * Real.exp (-c * Real.log (Real.log (N : ℝ)) ^ (1 + η))

def H2 : Prop :=
  ∀ k : ℕ, 460 < k → k ≤ 614 → ∃ C c η : ℝ, 0 < C ∧ 0 < c ∧ 0 < η ∧
    ∀ᶠ N : ℕ in atTop,
      (r k N : ℝ) ≤ C * (N : ℝ) * Real.exp (-c * Real.log (Real.log (N : ℝ)) ^ (1 + η))

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R3_H2_R3_H2_R1_H2_R2_H3_R1_H2_R1_H2_R1.H1 := by
  intro h1 h2 k hlo hhi
  by_cases h : k ≤ 460
  · exact h1 k hlo h
  · exact h2 k (Nat.lt_of_not_ge h) hhi

end OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R3_H2_R3_H2_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1
