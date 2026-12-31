import OMAReductions.R_Erdos30_erdos_30_R2_H2_R1_H1_R2_H3_R1_H2_R1

-- Reduction Erdos30.erdos_30.R2.H2.R1.H1.R2.H3.R1.H2.R1.H2.R1 of step Erdos30.erdos_30.R2.H2.R1.H1.R2.H3.R1.H2.R1.H2
-- Credit: @adavidzh


namespace OMA.R_Erdos30_erdos_30_R2_H2_R1_H1_R2_H3_R1_H2_R1_H2_R1

open Complex MeasureTheory FourierTransform SchwartzMap
open scoped ContDiff ComplexConjugate
open Complex hiding log
open Real MeasureTheory Filter Set FourierTransform LSeries SchwartzMap
open scoped Topology ArithmeticFunction.vonMangoldt
open Filter

/-- First half. -/
def H1 : Prop :=
  ∀ (η : ℝ), η < 0 → ¬ (η < 0) → 0 < η → 0 < η → η < (1 : ℝ) / 2 → ∀ᶠ n : ℕ in Filter.atTop,
    Chebyshev.theta ((n : ℝ) - (n : ℝ) ^ η) < Chebyshev.theta (n : ℝ)

/-- Second half. -/
def H2 : Prop :=
  ∀ (η : ℝ), ¬ (η < 0) → ¬ (η < 0) → 0 < η → 0 < η → η < (1 : ℝ) / 2 → ∀ᶠ n : ℕ in Filter.atTop,
    Chebyshev.theta ((n : ℝ) - (n : ℝ) ^ η) < Chebyshev.theta (n : ℝ)

theorem main : H1 → H2 →
    OMA.R_Erdos30_erdos_30_R2_H2_R1_H1_R2_H3_R1_H2_R1.H2 := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro η
  by_cases hc : η < 0
  · exact @h1 η hc
  · exact @h2 η hc

end OMA.R_Erdos30_erdos_30_R2_H2_R1_H1_R2_H3_R1_H2_R1_H2_R1
