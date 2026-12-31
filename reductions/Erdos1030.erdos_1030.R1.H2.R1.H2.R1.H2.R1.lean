import OMAReductions.R_Erdos1030_erdos_1030_R1_H2_R1_H2_R1

-- Reduction Erdos1030.erdos_1030.R1.H2.R1.H2.R1.H2.R1 of step Erdos1030.erdos_1030.R1.H2.R1.H2.R1.H2
-- Credit: @adavidzh


namespace OMA.R_Erdos1030_erdos_1030_R1_H2_R1_H2_R1_H2_R1

open Filter Finset SimpleGraph
open scoped Classical
open OMA.R_Erdos1030_erdos_1030_R1_H2_R1_H2_R1

/-- First half. -/
def H1 : Prop :=
  ∃ (c : ℝ), c ≤ 1 ∧ 0 < c ∧ ∀ᶠ k : ℕ in atTop,
    (2+c) * (classicalRamsey k k : ℝ) ≤ (classicalRamsey (k+1) (k+1) : ℝ)

/-- Second half. -/
def H2 : Prop :=
  ∃ (c : ℝ), ¬ c ≤ 1 ∧ 0 < c ∧ ∀ᶠ k : ℕ in atTop,
    (2+c) * (classicalRamsey k k : ℝ) ≤ (classicalRamsey (k+1) (k+1) : ℝ)

theorem main : H1 → H2 →
    OMA.R_Erdos1030_erdos_1030_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  rcases h1 with ⟨c, _hc, hrest⟩
  exact ⟨c, hrest⟩

end OMA.R_Erdos1030_erdos_1030_R1_H2_R1_H2_R1_H2_R1
