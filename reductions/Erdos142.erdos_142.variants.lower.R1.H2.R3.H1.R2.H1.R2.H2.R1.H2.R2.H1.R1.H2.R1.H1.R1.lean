import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2_H1_R2_H2_R1_H2_R2_H1_R1_H2_R1

/-!
Bisect H1 band (306, 612] at k = 459.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2_H1_R2_H2_R1_H2_R2_H1_R1_H2_R1_H1_R1

open Erdos142 Filter Real

def H1 : Prop :=
  ∀ k : ℕ, 306 < k → k ≤ 459 → ∃ c ε : ℝ, 0 < c ∧ 0 < ε ∧ ∀ᶠ N : ℕ in atTop,
    (r k N : ℝ) * exp (c * log (N : ℝ) ^ ε) ≤ (N : ℝ)

def H2 : Prop :=
  ∀ k : ℕ, 459 < k → k ≤ 612 → ∃ c ε : ℝ, 0 < c ∧ 0 < ε ∧ ∀ᶠ N : ℕ in atTop,
    (r k N : ℝ) * exp (c * log (N : ℝ) ^ ε) ≤ (N : ℝ)

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2_H1_R2_H2_R1_H2_R2_H1_R1_H2_R1.H1 := by
  intro h1 h2 k hlo hhi
  by_cases h : k ≤ 459
  · exact h1 k hlo h
  · exact h2 k (Nat.lt_of_not_ge h) hhi

end OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2_H1_R2_H2_R1_H2_R2_H1_R1_H2_R1_H1_R1
