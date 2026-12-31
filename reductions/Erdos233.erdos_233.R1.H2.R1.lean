import OMAReductions.R_Erdos233_erdos_233_R1

-- Reduction Erdos233.erdos_233.R1.H2.R1 of step Erdos233.erdos_233.R1.H2
-- Credit: @adavidzh


namespace OMA.R_Erdos233_erdos_233_R1_H2_R1

open Filter Asymptotics
open scoped Classical

/-- First half. -/
def H1 : Prop :=
  ∃ (C : ℝ), C ≤ 1 ∧ 0 < C ∧ ∀ k : ℕ, 1 ≤ k →
    ((∑ n ∈ Finset.Ico (2 ^ k) (2 ^ (k + 1)), (primeGap n) ^ 2 : ℕ) : ℝ) ≤
      C * (2 ^ k : ℝ) * (k : ℝ) ^ 2

/-- Second half. -/
def H2 : Prop :=
  ∃ (C : ℝ), ¬ C ≤ 1 ∧ 0 < C ∧ ∀ k : ℕ, 1 ≤ k →
    ((∑ n ∈ Finset.Ico (2 ^ k) (2 ^ (k + 1)), (primeGap n) ^ 2 : ℕ) : ℝ) ≤
      C * (2 ^ k : ℝ) * (k : ℝ) ^ 2

theorem main : H1 → H2 →
    OMA.R_Erdos233_erdos_233_R1.H2 := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  rcases h1 with ⟨C, _hc, hrest⟩
  exact ⟨C, hrest⟩

end OMA.R_Erdos233_erdos_233_R1_H2_R1
