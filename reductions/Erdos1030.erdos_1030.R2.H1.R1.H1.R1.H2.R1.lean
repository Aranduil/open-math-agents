import OMAReductions.R_Erdos1030_erdos_1030_R2_H1_R1_H1_R1

-- Reduction Erdos1030.erdos_1030.R2.H1.R1.H1.R1.H2.R1 of step Erdos1030.erdos_1030.R2.H1.R1.H1.R1.H2
-- Credit: @adavidzh


namespace OMA.R_Erdos1030_erdos_1030_R2_H1_R1_H1_R1_H2_R1

open Filter SimpleGraph
open scoped Topology

/-- First half. -/
def H1 : Prop :=
  ∀ (ε : ℝ), ε < 0 → 0 < ε → 0 < ε → ∀ᶠ k : ℕ in atTop,
    (1 - ε) * (SimpleGraph.classicalRamsey (k + 1) k : ℝ) ^ 2 ≤
      (SimpleGraph.classicalRamsey (k + 1) (k + 1) : ℝ) * (SimpleGraph.classicalRamsey k k : ℝ)

/-- Second half. -/
def H2 : Prop :=
  ∀ (ε : ℝ), ¬ (ε < 0) → 0 < ε → 0 < ε → ∀ᶠ k : ℕ in atTop,
    (1 - ε) * (SimpleGraph.classicalRamsey (k + 1) k : ℝ) ^ 2 ≤
      (SimpleGraph.classicalRamsey (k + 1) (k + 1) : ℝ) * (SimpleGraph.classicalRamsey k k : ℝ)

theorem main : H1 → H2 →
    OMA.R_Erdos1030_erdos_1030_R2_H1_R1_H1_R1.H2 := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro ε
  by_cases hc : ε < 0
  · exact @h1 ε hc
  · exact @h2 ε hc

end OMA.R_Erdos1030_erdos_1030_R2_H1_R1_H1_R1_H2_R1
