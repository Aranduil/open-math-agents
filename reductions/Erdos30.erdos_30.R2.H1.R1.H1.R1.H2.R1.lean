import OMAReductions.R_Erdos30_erdos_30_R2_H1_R1_H1_R1

-- Reduction Erdos30.erdos_30.R2.H1.R1.H1.R1.H2.R1 of step Erdos30.erdos_30.R2.H1.R1.H1.R1.H2
-- Credit: @adavidzh


namespace OMA.R_Erdos30_erdos_30_R2_H1_R1_H1_R1_H2_R1

open Filter
open OMA.R_Erdos30_erdos_30_R2_H1_R1_H1_R1

/-- First half. -/
def H1 : Prop :=
  ∀ (δ : ℝ), δ < 0 → 0 < δ → δ < (1 : ℝ) / 2 → ∃ K : ℕ, ∀ m : ℕ, K ≤ m →
    (Erdos30.h (m ^ 2) : ℝ) ≤ (m : ℝ) + (m : ℝ) ^ δ

/-- Second half. -/
def H2 : Prop :=
  ∀ (δ : ℝ), ¬ (δ < 0) → 0 < δ → δ < (1 : ℝ) / 2 → ∃ K : ℕ, ∀ m : ℕ, K ≤ m →
    (Erdos30.h (m ^ 2) : ℝ) ≤ (m : ℝ) + (m : ℝ) ^ δ

theorem main : H1 → H2 →
    OMA.R_Erdos30_erdos_30_R2_H1_R1_H1_R1.H2 := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro δ
  by_cases hc : δ < 0
  · exact @h1 δ hc
  · exact @h2 δ hc

end OMA.R_Erdos30_erdos_30_R2_H1_R1_H1_R1_H2_R1
