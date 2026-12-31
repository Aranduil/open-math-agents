import OMAReductions.R_LonelyRunnerConjecture_lonely_runner_conjecture_R2_H3_R1_H1_R1_H4_R2_H2_R1_H2_R1_H2_R1

-- Reduction LonelyRunnerConjecture.lonely_runner_conjecture.R2.H3.R1.H1.R1.H4.R2.H2.R1.H2.R1.H2.R1.H2.R1 of step LonelyRunnerConjecture.lonely_runner_conjecture.R2.H3.R1.H1.R1.H4.R2.H2.R1.H2.R1.H2.R1.H2
-- Credit: @adavidzh


namespace OMA.R_LonelyRunnerConjecture_lonely_runner_conjecture_R2_H3_R1_H1_R1_H4_R2_H2_R1_H2_R1_H2_R1_H2_R1

open Finset

/-- First half. -/
def H1 : Prop :=
  ∀ (m a b c d : ℕ), m % 2 = 0 → 600 < m → 1018 ≤ m → 0 < a → 0 < b → 0 < c → 0 < d →
    2 * (a * b * c * d) ≤ 25 * (b * c * d + a * c * d + a * b * d + a * b * c) →
    ∃ t : ℝ, 0 ≤ t ∧ ∀ v ∈ List.range' m 14 ++ [a, b, c, d],
      1 / 19 ≤ dist ((t * (v : ℝ) : ℝ) : UnitAddCircle) 0

/-- Second half. -/
def H2 : Prop :=
  ∀ (m a b c d : ℕ), m % 2 ≠ 0 → 600 < m → 1018 ≤ m → 0 < a → 0 < b → 0 < c → 0 < d →
    2 * (a * b * c * d) ≤ 25 * (b * c * d + a * c * d + a * b * d + a * b * c) →
    ∃ t : ℝ, 0 ≤ t ∧ ∀ v ∈ List.range' m 14 ++ [a, b, c, d],
      1 / 19 ≤ dist ((t * (v : ℝ) : ℝ) : UnitAddCircle) 0

theorem main : H1 → H2 →
    OMA.R_LonelyRunnerConjecture_lonely_runner_conjecture_R2_H3_R1_H1_R1_H4_R2_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro m a b c d
  by_cases hc : m % 2 = 0
  · exact @h1 m a b c d hc
  · exact @h2 m a b c d hc

end OMA.R_LonelyRunnerConjecture_lonely_runner_conjecture_R2_H3_R1_H1_R1_H4_R2_H2_R1_H2_R1_H2_R1_H2_R1
