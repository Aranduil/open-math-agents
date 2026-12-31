import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R3_H2_R2_H2_R1_H4_R1_H2_R1_H2_R1

/-!
Refine H2 at k = 1228.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R3_H2_R2_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1

open Filter Real Finset Erdos142
open OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R3_H2_R2_H2_R1 (apFree_iff)

def H1 : Prop :=
  ∀ k : ℕ, 614 < k → k ≤ 1228 → ∃ B : ℝ, 1 < B ∧
    ∀ s : ℝ, 0 < s → s ≤ 1 → ∀ᶠ N : ℕ in atTop,
      (r k N : ℝ) ≤ (N : ℝ) * exp (-(log (log (N : ℝ)) ^ (1 + s))) →
      (r (k + 1) N : ℝ) ≤ (N : ℝ) * exp (-(log (log (N : ℝ)) ^ (1 + s / B)))

def H2 : Prop :=
  ∀ k : ℕ, 1228 < k → ∃ B : ℝ, 1 < B ∧
    ∀ s : ℝ, 0 < s → s ≤ 1 → ∀ᶠ N : ℕ in atTop,
      (r k N : ℝ) ≤ (N : ℝ) * exp (-(log (log (N : ℝ)) ^ (1 + s))) →
      (r (k + 1) N : ℝ) ≤ (N : ℝ) * exp (-(log (log (N : ℝ)) ^ (1 + s / B)))

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R3_H2_R2_H2_R1_H4_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 k hlo
  by_cases h : k ≤ 1228
  · exact h1 k hlo h
  · exact h2 k (Nat.lt_of_not_ge h)

end OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R3_H2_R2_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1
