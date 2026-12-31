import OMAReductions.R_Erdos142_erdos_142_variants_lower_R12_H1_R1_H4_R1_H2_R1_H1_R1

/-!
Bisect H1 at k = 75.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R12_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1

open Erdos142 Filter Real

def H1 : Prop :=
  ∀ k : ℕ, k ≤ 75 → Nat.Prime k → 5 ≤ k → ∃ C₀ A c : ℝ, 0 < C₀ ∧ 1 < A ∧ 0 < c ∧
    ∀ N : ℕ, 3 ≤ N →
      (Erdos142.r k N : ℝ) ≤ C₀ * (N : ℝ) * Real.exp (-c * Real.log (Real.log (N : ℝ)) ^ A)

def H2 : Prop :=
  ∀ k : ℕ, 75 < k → k ≤ 150 → Nat.Prime k → 5 ≤ k → ∃ C₀ A c : ℝ, 0 < C₀ ∧ 1 < A ∧ 0 < c ∧
    ∀ N : ℕ, 3 ≤ N →
      (Erdos142.r k N : ℝ) ≤ C₀ * (N : ℝ) * Real.exp (-c * Real.log (Real.log (N : ℝ)) ^ A)

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R12_H1_R1_H4_R1_H2_R1_H1_R1.H1 := by
  intro h1 h2 k hhi
  by_cases h : k ≤ 75
  · exact h1 k h
  · exact h2 k (Nat.lt_of_not_ge h) hhi

end OMA.R_Erdos142_erdos_142_variants_lower_R12_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1
