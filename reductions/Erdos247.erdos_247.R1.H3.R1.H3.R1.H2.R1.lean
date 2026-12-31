import OMAReductions.R_Erdos247_erdos_247_R1_H3_R1_H3_R1

-- Reduction Erdos247.erdos_247.R1.H3.R1.H3.R1.H2.R1 of step Erdos247.erdos_247.R1.H3.R1.H3.R1.H2
-- Credit: @adavidzh

open Filter Finset Real
open OMA.R_Erdos247_erdos_247_R1

namespace OMA.R_Erdos247_erdos_247_R1_H3_R1_H3_R1_H2_R1

open OMA.R_Erdos247_erdos_247_R1_H3_R1

/-- First half. -/
def H1 : Prop :=
  ∀ (x : ℝ), x < 0 → ¬ (x < 0) → Irrational x → IsAlgebraic ℚ x →
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ N : ℕ in atTop,
      c * N ≤ ∑ j ∈ range N, (1 - cos (2 * π * Int.fract (2 ^ j * x)))

/-- Second half. -/
def H2 : Prop :=
  ∀ (x : ℝ), ¬ (x < 0) → ¬ (x < 0) → Irrational x → IsAlgebraic ℚ x →
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ N : ℕ in atTop,
      c * N ≤ ∑ j ∈ range N, (1 - cos (2 * π * Int.fract (2 ^ j * x)))

theorem main : H1 → H2 →
    OMA.R_Erdos247_erdos_247_R1_H3_R1_H3_R1.H2 := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro x
  by_cases hc : x < 0
  · exact @h1 x hc
  · exact @h2 x hc

end OMA.R_Erdos247_erdos_247_R1_H3_R1_H3_R1_H2_R1
