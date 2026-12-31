import OMAReductions.R_Erdos30_erdos_30_R3_H1_R3

-- Reduction Erdos30.erdos_30.R3.H1.R3.H3.R1 of step Erdos30.erdos_30.R3.H1.R3.H3
-- Credit: @adavidzh


namespace OMA.R_Erdos30_erdos_30_R3_H1_R3_H3_R1

open Finset Filter
open OMA.R_Erdos30_erdos_30_R3_H1_R3

/-- First half. -/
def H1 : Prop :=
  ∀ (η : ℝ), η < 0 → 0 < η → η < (1 : ℝ) / 2 → ∃ K : ℕ, ∀ m : ℕ, K ≤ m →
    (Erdos30.h (m ^ 2) : ℝ) ≤ (m : ℝ) + (m : ℝ) ^ η

/-- Second half. -/
def H2 : Prop :=
  ∀ (η : ℝ), ¬ (η < 0) → 0 < η → η < (1 : ℝ) / 2 → ∃ K : ℕ, ∀ m : ℕ, K ≤ m →
    (Erdos30.h (m ^ 2) : ℝ) ≤ (m : ℝ) + (m : ℝ) ^ η

theorem main : H1 → H2 →
    OMA.R_Erdos30_erdos_30_R3_H1_R3.H3 := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro η
  by_cases hc : η < 0
  · exact @h1 η hc
  · exact @h2 η hc

end OMA.R_Erdos30_erdos_30_R3_H1_R3_H3_R1
