import OMAReductions.R_Erdos1030_erdos_1030_R2_H2_R2

-- Reduction Erdos1030.erdos_1030.R2.H2.R2.H3.R1 of step Erdos1030.erdos_1030.R2.H2.R2.H3
-- Credit: @adavidzh


namespace OMA.R_Erdos1030_erdos_1030_R2_H2_R2_H3_R1

open Filter SimpleGraph
open scoped Topology
open OMA.R_Erdos1030_erdos_1030_R2_H2_R2

/-- First half. -/
def H1 : Prop :=
  ∀ (ε : ℝ), ε < 0 → 0 < ε → ∃ d : ℕ, 0 < d ∧ ∀ᶠ n : ℕ in atTop,
    ∀ m : ℕ, n ≤ m → d * (m - n) ≤ n →
      Real.log (classicalRamsey (n + 1) (n + 1) : ℝ) -
        Real.log (classicalRamsey n n : ℝ) ≤
      Real.log (classicalRamsey (m + 1) (m + 1) : ℝ) -
        Real.log (classicalRamsey m m : ℝ) + ε

/-- Second half. -/
def H2 : Prop :=
  ∀ (ε : ℝ), ¬ (ε < 0) → 0 < ε → ∃ d : ℕ, 0 < d ∧ ∀ᶠ n : ℕ in atTop,
    ∀ m : ℕ, n ≤ m → d * (m - n) ≤ n →
      Real.log (classicalRamsey (n + 1) (n + 1) : ℝ) -
        Real.log (classicalRamsey n n : ℝ) ≤
      Real.log (classicalRamsey (m + 1) (m + 1) : ℝ) -
        Real.log (classicalRamsey m m : ℝ) + ε

theorem main : H1 → H2 →
    OMA.R_Erdos1030_erdos_1030_R2_H2_R2.H3 := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro ε
  by_cases hc : ε < 0
  · exact @h1 ε hc
  · exact @h2 ε hc

end OMA.R_Erdos1030_erdos_1030_R2_H2_R2_H3_R1
