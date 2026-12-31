import OMAReductions.R_Erdos1030_erdos_1030_R2_H2_R1_H2_R1_H2_R1

-- Reduction Erdos1030.erdos_1030.R2.H2.R1.H2.R1.H2.R1.H2.R1 of step Erdos1030.erdos_1030.R2.H2.R1.H2.R1.H2.R1.H2
-- Credit: @adavidzh


namespace OMA.R_Erdos1030_erdos_1030_R2_H2_R1_H2_R1_H2_R1_H2_R1

open OMA.R_Erdos1030_erdos_1030_R2_H2_R1_H2_R1_H2_R1

/-- First half. -/
def H1 : Prop :=
  ∀ (r : ℕ), r % 2 = 0 → 1 ≤ r → ∃ K : ℕ, ∀ k m : ℕ, K ≤ k → k < m →
    2 ^ r * (SimpleGraph.classicalRamsey (m + 1) (m + 1) * SimpleGraph.classicalRamsey k k) ≤
      2 ^ r * (SimpleGraph.classicalRamsey (k + 1) (k + 1) * SimpleGraph.classicalRamsey m m) +
        SimpleGraph.classicalRamsey m m * SimpleGraph.classicalRamsey k k

/-- Second half. -/
def H2 : Prop :=
  ∀ (r : ℕ), r % 2 ≠ 0 → 1 ≤ r → ∃ K : ℕ, ∀ k m : ℕ, K ≤ k → k < m →
    2 ^ r * (SimpleGraph.classicalRamsey (m + 1) (m + 1) * SimpleGraph.classicalRamsey k k) ≤
      2 ^ r * (SimpleGraph.classicalRamsey (k + 1) (k + 1) * SimpleGraph.classicalRamsey m m) +
        SimpleGraph.classicalRamsey m m * SimpleGraph.classicalRamsey k k

theorem main : H1 → H2 →
    OMA.R_Erdos1030_erdos_1030_R2_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro r
  by_cases hc : r % 2 = 0
  · exact @h1 r hc
  · exact @h2 r hc

end OMA.R_Erdos1030_erdos_1030_R2_H2_R1_H2_R1_H2_R1_H2_R1
