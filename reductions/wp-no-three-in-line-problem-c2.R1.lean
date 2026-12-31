import OMAStatements.S_wp_no_three_in_line_problem_c2

-- Reduction wp-no-three-in-line-problem-c2.R1 of No-three-in-line problem
-- Credit: @adavidzh

namespace OMA.R_wp_no_three_in_line_problem_c2_R1
open OMA.S_wp_no_three_in_line_problem_c2

/-- First half. -/
def H1 : Prop :=
  ∀ (ε : ℝ), ε < 0 → 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    ∀ S : Finset (Fin n × Fin n), NoThreeInLine S →
      (S.card : ℝ) ≤ (Real.pi / Real.sqrt 3 + ε) * (n : ℝ)

/-- Second half. -/
def H2 : Prop :=
  ∀ (ε : ℝ), ¬ (ε < 0) → 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    ∀ S : Finset (Fin n × Fin n), NoThreeInLine S →
      (S.card : ℝ) ≤ (Real.pi / Real.sqrt 3 + ε) * (n : ℝ)

theorem main : H1 → H2 →
    type_of% @OMA.S_wp_no_three_in_line_problem_c2.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro ε
  by_cases hc : ε < 0
  · exact @h1 ε hc
  · exact @h2 ε hc

end OMA.R_wp_no_three_in_line_problem_c2_R1
