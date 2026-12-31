import OMAReductions.R_Erdos942_erdos_942_R2

-- Reduction Erdos942.erdos_942.R2.H2.R1 of step Erdos942.erdos_942.R2.H2
-- Credit: @adavidzh

open Erdos942

namespace OMA.R_Erdos942_erdos_942_R2_H2_R1

open scoped Asymptotics

/-- First half. -/
def H1 : Prop :=
  ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧ ∀ k : ℕ,
    (∀ᶠ n in Filter.atTop,
      (erdos_942.h n : ℝ) < (Real.log n) ^ (c + 1 / ((k : ℝ) + 1))) ∧
    {n : ℕ | (erdos_942.h n : ℝ) > (Real.log n) ^ (c - 1 / ((k : ℝ) + 1))}.Infinite

/-- Second half. -/
def H2 : Prop :=
  ∃ c : ℝ, 0 < c ∧ ¬ c ≤ 1 ∧ ∀ k : ℕ,
    (∀ᶠ n in Filter.atTop,
      (erdos_942.h n : ℝ) < (Real.log n) ^ (c + 1 / ((k : ℝ) + 1))) ∧
    {n : ℕ | (erdos_942.h n : ℝ) > (Real.log n) ^ (c - 1 / ((k : ℝ) + 1))}.Infinite

theorem main : H1 → H2 →
    OMA.R_Erdos942_erdos_942_R2.H2 := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  rcases h1 with ⟨c, _hpos, _hle, hrest⟩
  exact ⟨c, _hpos, hrest⟩

end OMA.R_Erdos942_erdos_942_R2_H2_R1
