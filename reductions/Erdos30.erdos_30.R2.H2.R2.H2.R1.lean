import OMAReductions.R_Erdos30_erdos_30_R2_H2_R2

-- Reduction Erdos30.erdos_30.R2.H2.R2.H2.R1 of step Erdos30.erdos_30.R2.H2.R2.H2
-- Credit: @adavidzh


namespace OMA.R_Erdos30_erdos_30_R2_H2_R2_H2_R1

open Filter
open OMA.R_Erdos30_erdos_30_R2_H2_R2

/-- First half. -/
def H1 : Prop :=
  ∀ (δ : ℝ), δ < 0 → 0 < δ → δ ≤ (21 : ℝ) / 40 → ∃ K : ℕ, ∀ a b : ℕ, K ≤ a → a ≤ b → b ≤ 2 * a →
    (Erdos30.h ((a + b) ^ 2) : ℝ) ≤
      Erdos30.h (a ^ 2) + (Erdos30.h (b ^ 2) : ℝ) + (a : ℝ) ^ δ

/-- Second half. -/
def H2 : Prop :=
  ∀ (δ : ℝ), ¬ (δ < 0) → 0 < δ → δ ≤ (21 : ℝ) / 40 → ∃ K : ℕ, ∀ a b : ℕ, K ≤ a → a ≤ b → b ≤ 2 * a →
    (Erdos30.h ((a + b) ^ 2) : ℝ) ≤
      Erdos30.h (a ^ 2) + (Erdos30.h (b ^ 2) : ℝ) + (a : ℝ) ^ δ

theorem main : H1 → H2 →
    OMA.R_Erdos30_erdos_30_R2_H2_R2.H2 := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro δ
  by_cases hc : δ < 0
  · exact @h1 δ hc
  · exact @h2 δ hc

end OMA.R_Erdos30_erdos_30_R2_H2_R2_H2_R1
