import OMAReductions.R_Erdos572_erdos_572_R3_H2_R1

-- Reduction Erdos572.erdos_572.R3.H2.R1.H2.R1 of step Erdos572.erdos_572.R3.H2.R1.H2
-- Credit: @adavidzh


namespace OMA.R_Erdos572_erdos_572_R3_H2_R1_H2_R1

open Erdos572
open Filter

/-- First half. -/
def H1 : Prop :=
  ∀ (k : ℕ) (hk : 3 ≤ k), k % 2 = 0 → k % 2 ≠ 0 → k % 2 ≠ 0 → ∃ c > (0 : ℝ), ∀ᶠ (n : ℕ) in atTop,
      c * (n : ℝ) ^ (1 + 1 / (k : ℝ)) ≤
        (SimpleGraph.extremalNumber n (SimpleGraph.cycleGraph (2 * k)) : ℝ)

/-- Second half. -/
def H2 : Prop :=
  ∀ (k : ℕ) (hk : 3 ≤ k), k % 2 ≠ 0 → k % 2 ≠ 0 → k % 2 ≠ 0 → ∃ c > (0 : ℝ), ∀ᶠ (n : ℕ) in atTop,
      c * (n : ℝ) ^ (1 + 1 / (k : ℝ)) ≤
        (SimpleGraph.extremalNumber n (SimpleGraph.cycleGraph (2 * k)) : ℝ)

theorem main : H1 → H2 →
    OMA.R_Erdos572_erdos_572_R3_H2_R1.H2 := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro k hk
  by_cases hc : k % 2 = 0
  · exact @h1 k hk hc
  · exact @h2 k hk hc

end OMA.R_Erdos572_erdos_572_R3_H2_R1_H2_R1
