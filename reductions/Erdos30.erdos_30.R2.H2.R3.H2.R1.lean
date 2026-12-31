import OMAReductions.R_Erdos30_erdos_30_R2_H2_R3

-- Reduction Erdos30.erdos_30.R2.H2.R3.H2.R1 of step Erdos30.erdos_30.R2.H2.R3.H2
-- Credit: @adavidzh


namespace OMA.R_Erdos30_erdos_30_R2_H2_R3_H2_R1

open Filter
open OMA.R_Erdos30_erdos_30_R2_H2_R3

/-- First half. -/
def H1 : Prop :=
  ∀ (η : ℝ), η < 0 → 0 < η → ∃ K : ℕ, ∀ s t : ℕ, K ≤ s → s ≤ t → t ≤ 2*s →
    2*(Erdos30.h ((s+t)^2) : ℝ) ≤
      Erdos30.h (s^2) + (Erdos30.h ((s+2*t)^2) : ℝ) + (s : ℝ)^η

/-- Second half. -/
def H2 : Prop :=
  ∀ (η : ℝ), ¬ (η < 0) → 0 < η → ∃ K : ℕ, ∀ s t : ℕ, K ≤ s → s ≤ t → t ≤ 2*s →
    2*(Erdos30.h ((s+t)^2) : ℝ) ≤
      Erdos30.h (s^2) + (Erdos30.h ((s+2*t)^2) : ℝ) + (s : ℝ)^η

theorem main : H1 → H2 →
    OMA.R_Erdos30_erdos_30_R2_H2_R3.H2 := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro η
  by_cases hc : η < 0
  · exact @h1 η hc
  · exact @h2 η hc

end OMA.R_Erdos30_erdos_30_R2_H2_R3_H2_R1
