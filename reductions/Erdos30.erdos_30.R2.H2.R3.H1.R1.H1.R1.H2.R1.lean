import OMAReductions.R_Erdos30_erdos_30_R2_H2_R3_H1_R1_H1_R1

-- Reduction Erdos30.erdos_30.R2.H2.R3.H1.R1.H1.R1.H2.R1 of step Erdos30.erdos_30.R2.H2.R3.H1.R1.H1.R1.H2
-- Credit: @adavidzh


namespace OMA.R_Erdos30_erdos_30_R2_H2_R3_H1_R1_H1_R1_H2_R1

open Filter
open scoped LinearAlgebra.Projectivization
open Submodule

/-- First half. -/
def H1 : Prop :=
  ∀ (η : ℝ), η < 0 → 0 < η → 0 < η → η < 21 / 40 → ∃ K : ℕ, ∀ n ≥ K,
    ∃ q : ℕ, IsPrimePow q ∧ q ≤ n ∧ (n : ℝ) - (n : ℝ) ^ η ≤ q

/-- Second half. -/
def H2 : Prop :=
  ∀ (η : ℝ), ¬ (η < 0) → 0 < η → 0 < η → η < 21 / 40 → ∃ K : ℕ, ∀ n ≥ K,
    ∃ q : ℕ, IsPrimePow q ∧ q ≤ n ∧ (n : ℝ) - (n : ℝ) ^ η ≤ q

theorem main : H1 → H2 →
    OMA.R_Erdos30_erdos_30_R2_H2_R3_H1_R1_H1_R1.H2 := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro η
  by_cases hc : η < 0
  · exact @h1 η hc
  · exact @h2 η hc

end OMA.R_Erdos30_erdos_30_R2_H2_R3_H1_R1_H1_R1_H2_R1
