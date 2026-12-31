import OMAReductions.R_Erdos30_erdos_30_R1_H1_R3_H2_R1

-- Reduction Erdos30.erdos_30.R1.H1.R3.H2.R1.H2.R1 of step Erdos30.erdos_30.R1.H1.R3.H2.R1.H2
-- Credit: @adavidzh


namespace OMA.R_Erdos30_erdos_30_R1_H1_R3_H2_R1_H2_R1

open Complex MeasureTheory FourierTransform SchwartzMap
open scoped ContDiff ComplexConjugate
open Complex hiding log
open Real MeasureTheory Filter Set FourierTransform LSeries SchwartzMap
open scoped Topology ArithmeticFunction.vonMangoldt
open Filter

/-- First half. -/
def H1 : Prop :=
  ∀ (ε : ℝ), ε < 0 → 0 < ε → (1 : ℝ) / 2 < ε → ε < (21 : ℝ) / 40 → ∀ᶠ n : ℕ in Filter.atTop,
    (n : ℝ) ^ ε / 2 ≤ Chebyshev.psi (n : ℝ) - Chebyshev.psi ((n : ℝ) - (n : ℝ) ^ ε)

/-- Second half. -/
def H2 : Prop :=
  ∀ (ε : ℝ), ¬ (ε < 0) → 0 < ε → (1 : ℝ) / 2 < ε → ε < (21 : ℝ) / 40 → ∀ᶠ n : ℕ in Filter.atTop,
    (n : ℝ) ^ ε / 2 ≤ Chebyshev.psi (n : ℝ) - Chebyshev.psi ((n : ℝ) - (n : ℝ) ^ ε)

theorem main : H1 → H2 →
    OMA.R_Erdos30_erdos_30_R1_H1_R3_H2_R1.H2 := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro ε
  by_cases hc : ε < 0
  · exact @h1 ε hc
  · exact @h2 ε hc

end OMA.R_Erdos30_erdos_30_R1_H1_R3_H2_R1_H2_R1
