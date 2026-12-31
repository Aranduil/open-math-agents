import OMAReductions.R_Erdos162_erdos_162_R1_H2_R2

-- Reduction Erdos162.erdos_162.R1.H2.R2.H2.R1 of step Erdos162.erdos_162.R1.H2.R2.H2
-- Credit: @adavidzh


namespace OMA.R_Erdos162_erdos_162_R1_H2_R2_H2_R1

open Filter Topology Erdos162
open OMA.R_Erdos162_erdos_162_R1_H2_R2

/-- First half. -/
def H1 : Prop :=
  ∀ (α : ℝ), α < 0 → 0 ≤ α → α < 1 / 2 → ∀ ε : ℝ, 0 < ε →
    ∀ᶠ m : ℕ in atTop, ∃ C : ℝ, ∀ k : ℕ,
      (F (m ^ k) α : ℝ) ≤ k * ((F m α : ℝ) + ε * Real.log m) + C

/-- Second half. -/
def H2 : Prop :=
  ∀ (α : ℝ), ¬ (α < 0) → 0 ≤ α → α < 1 / 2 → ∀ ε : ℝ, 0 < ε →
    ∀ᶠ m : ℕ in atTop, ∃ C : ℝ, ∀ k : ℕ,
      (F (m ^ k) α : ℝ) ≤ k * ((F m α : ℝ) + ε * Real.log m) + C

theorem main : H1 → H2 →
    OMA.R_Erdos162_erdos_162_R1_H2_R2.H2 := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro α
  by_cases hc : α < 0
  · exact @h1 α hc
  · exact @h2 α hc

end OMA.R_Erdos162_erdos_162_R1_H2_R2_H2_R1
