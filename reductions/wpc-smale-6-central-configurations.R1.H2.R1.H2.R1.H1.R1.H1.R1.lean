import OMAReductions.R_wpc_smale_6_central_configurations_R1_H2_R1_H2_R1_H1_R1

/-!
Bisect H1 at k = 150.
-/

namespace OMA.R_wpc_smale_6_central_configurations_R1_H2_R1_H2_R1_H1_R1_H1_R1

open Finset
open OMA.S_wpc_smale_6_central_configurations (IsCentralConfiguration centreOfMass)

def H1 : Prop :=
  ∀ k : ℕ, k ≤ 150 → k = 1 ∨ k = 2 → ∀ (m : Fin (k + 3) → ℝ),
    (∀ i, 0 < m i) → (∑ i, m i = 1) →
    ∃ T : Finset (Fin (k + 3) → ℂ), ∀ p, IsCentralConfiguration m p →
      p 0 = 0 → p 1 = 1 → (∃ i, (p i).im ≠ 0) → p ∈ T

def H2 : Prop :=
  ∀ k : ℕ, 150 < k → k ≤ 300 → k = 1 ∨ k = 2 → ∀ (m : Fin (k + 3) → ℝ),
    (∀ i, 0 < m i) → (∑ i, m i = 1) →
    ∃ T : Finset (Fin (k + 3) → ℂ), ∀ p, IsCentralConfiguration m p →
      p 0 = 0 → p 1 = 1 → (∃ i, (p i).im ≠ 0) → p ∈ T

theorem main : H1 → H2 → OMA.R_wpc_smale_6_central_configurations_R1_H2_R1_H2_R1_H1_R1.H1 := by
  intro h1 h2 k hhi
  by_cases h : k ≤ 150
  · exact h1 k h
  · exact h2 k (Nat.lt_of_not_ge h) hhi

end OMA.R_wpc_smale_6_central_configurations_R1_H2_R1_H2_R1_H1_R1_H1_R1
