import OMAReductions.R_Erdos554_erdos_554_R3

-- Reduction Erdos554.erdos_554.R3.H1.R1 of step Erdos554.erdos_554.R3.H1
-- Credit: @adavidzh


namespace OMA.R_Erdos554_erdos_554_R3_H1_R1

open Finset Filter SimpleGraph
open scoped Topology
open OMA.R_Erdos554_erdos_554_R3

/-- First half. -/
def H1 : Prop :=
  ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧ ∀ᶠ k : ℕ in atTop,
    (c * (k : ℝ) ^ (1 / 3 : ℝ) / Real.log k) ^ k ≤
      (multicolourGraphRamsey k (completeGraph (Fin 3)) : ℝ)

/-- Second half. -/
def H2 : Prop :=
  ∃ c : ℝ, 0 < c ∧ ¬ c ≤ 1 ∧ ∀ᶠ k : ℕ in atTop,
    (c * (k : ℝ) ^ (1 / 3 : ℝ) / Real.log k) ^ k ≤
      (multicolourGraphRamsey k (completeGraph (Fin 3)) : ℝ)

theorem main : H1 → H2 →
    OMA.R_Erdos554_erdos_554_R3.H1 := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  rcases h1 with ⟨c, _hpos, _hle, hrest⟩
  exact ⟨c, _hpos, hrest⟩

end OMA.R_Erdos554_erdos_554_R3_H1_R1
