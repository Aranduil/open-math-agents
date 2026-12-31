import OMAReductions.R_GaussCircleProblem_error_isBigO_R1

-- Reduction GaussCircleProblem.error_isBigO.R1.H2.R1 of step GaussCircleProblem.error_isBigO.R1.H2
-- Credit: @adavidzh


namespace OMA.R_GaussCircleProblem_error_isBigO_R1_H2_R1

open Filter Topology

/-- First half. -/
def H1 : Prop :=
  ∀ (k : ℕ), k % 2 = 0 → ∃ T₀ : ℝ, ∀ r ≥ T₀,
    |GaussCircleProblem.E r| ≤ r ^ ((1 : ℝ) / 2 + 1 / ((k : ℝ) + 1))

/-- Second half. -/
def H2 : Prop :=
  ∀ (k : ℕ), k % 2 ≠ 0 → ∃ T₀ : ℝ, ∀ r ≥ T₀,
    |GaussCircleProblem.E r| ≤ r ^ ((1 : ℝ) / 2 + 1 / ((k : ℝ) + 1))

theorem main : H1 → H2 →
    OMA.R_GaussCircleProblem_error_isBigO_R1.H2 := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro k
  by_cases hc : k % 2 = 0
  · exact @h1 k hc
  · exact @h2 k hc

end OMA.R_GaussCircleProblem_error_isBigO_R1_H2_R1
