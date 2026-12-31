import OMAReductions.R_Erdos1030_erdos_1030_R1_H1_R1_H2_R1_H2_R1

-- Reduction Erdos1030.erdos_1030.R1.H1.R1.H2.R1.H2.R1.H1.R1 of step Erdos1030.erdos_1030.R1.H1.R1.H2.R1.H2.R1.H1
-- Credit: @adavidzh


namespace OMA.R_Erdos1030_erdos_1030_R1_H1_R1_H2_R1_H2_R1_H1_R1

open SimpleGraph

/-- First half. -/
def H1 : Prop :=
  ∀ (q : ℕ), q % 2 = 0 → 1 ≤ q → q ≤ 301 → ∃ K : ℕ, ∀ k m : ℕ, K ≤ k → k ≤ m →
    q * (SimpleGraph.classicalRamsey (m + 1) m * SimpleGraph.classicalRamsey k k) ≤
      q * (SimpleGraph.classicalRamsey (k + 1) k * SimpleGraph.classicalRamsey m m) +
        SimpleGraph.classicalRamsey m m * SimpleGraph.classicalRamsey k k

/-- Second half. -/
def H2 : Prop :=
  ∀ (q : ℕ), q % 2 ≠ 0 → 1 ≤ q → q ≤ 301 → ∃ K : ℕ, ∀ k m : ℕ, K ≤ k → k ≤ m →
    q * (SimpleGraph.classicalRamsey (m + 1) m * SimpleGraph.classicalRamsey k k) ≤
      q * (SimpleGraph.classicalRamsey (k + 1) k * SimpleGraph.classicalRamsey m m) +
        SimpleGraph.classicalRamsey m m * SimpleGraph.classicalRamsey k k

theorem main : H1 → H2 →
    OMA.R_Erdos1030_erdos_1030_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro q
  by_cases hc : q % 2 = 0
  · exact @h1 q hc
  · exact @h2 q hc

end OMA.R_Erdos1030_erdos_1030_R1_H1_R1_H2_R1_H2_R1_H1_R1
