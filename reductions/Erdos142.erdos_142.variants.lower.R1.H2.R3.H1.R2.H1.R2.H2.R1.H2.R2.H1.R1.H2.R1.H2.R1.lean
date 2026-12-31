import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2_H1_R2_H2_R1_H2_R2_H1_R1_H2_R1

/-!
Refine H2 at k = 1224.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2_H1_R2_H2_R1_H2_R2_H1_R1_H2_R1_H2_R1

open Erdos142 Filter Real

def H1 : Prop :=
  ∀ k : ℕ, 612 < k → k ≤ 1224 → ∃ c ε : ℝ, 0 < c ∧ 0 < ε ∧ ∀ᶠ N : ℕ in atTop,
    (r k N : ℝ) * exp (c * log (N : ℝ) ^ ε) ≤ (N : ℝ)

def H2 : Prop :=
  ∀ k : ℕ, 1224 < k → ∃ c ε : ℝ, 0 < c ∧ 0 < ε ∧ ∀ᶠ N : ℕ in atTop,
    (r k N : ℝ) * exp (c * log (N : ℝ) ^ ε) ≤ (N : ℝ)

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2_H1_R2_H2_R1_H2_R2_H1_R1_H2_R1.H2 := by
  intro h1 h2 k hlo
  by_cases h : k ≤ 1224
  · exact h1 k hlo h
  · exact h2 k (Nat.lt_of_not_ge h)

end OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2_H1_R2_H2_R1_H2_R2_H1_R1_H2_R1_H2_R1
