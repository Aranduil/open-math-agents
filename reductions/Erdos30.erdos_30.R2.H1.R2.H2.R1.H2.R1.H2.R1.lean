import OMAReductions.R_Erdos30_erdos_30_R2_H1_R2_H2_R1_H2_R1

-- Reduction Erdos30.erdos_30.R2.H1.R2.H2.R1.H2.R1.H2.R1 of step Erdos30.erdos_30.R2.H1.R2.H2.R1.H2.R1.H2
-- Credit: @adavidzh


namespace OMA.R_Erdos30_erdos_30_R2_H1_R2_H2_R1_H2_R1_H2_R1

open Filter
open OMA.R_Erdos30_erdos_30_R2

/-- First half. -/
def H1 : Prop :=
  ∀ (e : ℝ), e < 0 → 0 < e → 0 < e → e ≤ 1 / 2 → ∀ᶠ n : ℕ in atTop,
    (∀ j < n, (j : ℝ) - (Erdos30.h (j ^ 2) : ℝ) < (n : ℝ) - (Erdos30.h (n ^ 2) : ℝ)) →
    ∃ u p : ℕ, p.Prime ∧ n < p ∧ u + p = 2 * n ∧
      (Erdos30.h (u ^ 2) : ℝ) + (Erdos30.h (p ^ 2) : ℝ) ≤ 2 * (Erdos30.h (n ^ 2) : ℝ) + (n : ℝ) ^ e

/-- Second half. -/
def H2 : Prop :=
  ∀ (e : ℝ), ¬ (e < 0) → 0 < e → 0 < e → e ≤ 1 / 2 → ∀ᶠ n : ℕ in atTop,
    (∀ j < n, (j : ℝ) - (Erdos30.h (j ^ 2) : ℝ) < (n : ℝ) - (Erdos30.h (n ^ 2) : ℝ)) →
    ∃ u p : ℕ, p.Prime ∧ n < p ∧ u + p = 2 * n ∧
      (Erdos30.h (u ^ 2) : ℝ) + (Erdos30.h (p ^ 2) : ℝ) ≤ 2 * (Erdos30.h (n ^ 2) : ℝ) + (n : ℝ) ^ e

theorem main : H1 → H2 →
    OMA.R_Erdos30_erdos_30_R2_H1_R2_H2_R1_H2_R1.H2 := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro e
  by_cases hc : e < 0
  · exact @h1 e hc
  · exact @h2 e hc

end OMA.R_Erdos30_erdos_30_R2_H1_R2_H2_R1_H2_R1_H2_R1
