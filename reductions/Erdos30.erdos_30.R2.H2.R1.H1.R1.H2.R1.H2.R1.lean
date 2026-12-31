import OMAReductions.R_Erdos30_erdos_30_R2_H2_R1_H1_R1_H2_R1

-- Reduction Erdos30.erdos_30.R2.H2.R1.H1.R1.H2.R1.H2.R1 of step Erdos30.erdos_30.R2.H2.R1.H1.R1.H2.R1.H2
-- Credit: @adavidzh


namespace OMA.R_Erdos30_erdos_30_R2_H2_R1_H1_R1_H2_R1_H2_R1

open Filter
open OMA.R_Erdos30_erdos_30_R2_H2_R1_H1_R1_H2_R1

/-- First half. -/
def H1 : Prop :=
  ∀ (δ : ℝ), δ < 0 → (1 : ℝ) / 2 < δ → δ ≤ (21 : ℝ) / 40 → ∃ K : ℕ, ∀ n : ℕ, K ≤ n →
    (n : ℝ) ^ δ / 16 ≤ Chebyshev.psi (n : ℝ) - Chebyshev.psi ((n : ℝ) - (n : ℝ) ^ δ / 8)

/-- Second half. -/
def H2 : Prop :=
  ∀ (δ : ℝ), ¬ (δ < 0) → (1 : ℝ) / 2 < δ → δ ≤ (21 : ℝ) / 40 → ∃ K : ℕ, ∀ n : ℕ, K ≤ n →
    (n : ℝ) ^ δ / 16 ≤ Chebyshev.psi (n : ℝ) - Chebyshev.psi ((n : ℝ) - (n : ℝ) ^ δ / 8)

theorem main : H1 → H2 →
    OMA.R_Erdos30_erdos_30_R2_H2_R1_H1_R1_H2_R1.H2 := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro δ
  by_cases hc : δ < 0
  · exact @h1 δ hc
  · exact @h2 δ hc

end OMA.R_Erdos30_erdos_30_R2_H2_R1_H1_R1_H2_R1_H2_R1
