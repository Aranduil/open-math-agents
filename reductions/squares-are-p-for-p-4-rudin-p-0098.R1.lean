import OMAStatements.S_squares_are_p_for_p_4_rudin_p_0098

-- Reduction squares-are-p-for-p-4-rudin-p-0098.R1 of Squares are Λ(p) for p < 4 (Rudin)
-- Credit: @adavidzh

namespace OMA.R_squares_are_p_for_p_4_rudin_p_0098_R1
open OMA.S_squares_are_p_for_p_4_rudin_p_0098

/-- First half. -/
def H1 : Prop :=
  ∀ (p : ℝ), p < 0 → 2 < p → p < 4 → ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 1 ≤ N → ∀ a : ℕ → ℂ,
    (∫ t in (0 : ℝ)..1, ‖F N a t‖ ^ p) ^ (1 / p) ≤
      C * Real.sqrt (∑ n ∈ Finset.Icc 1 N, ‖a n‖ ^ 2)

/-- Second half. -/
def H2 : Prop :=
  ∀ (p : ℝ), ¬ (p < 0) → 2 < p → p < 4 → ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 1 ≤ N → ∀ a : ℕ → ℂ,
    (∫ t in (0 : ℝ)..1, ‖F N a t‖ ^ p) ^ (1 / p) ≤
      C * Real.sqrt (∑ n ∈ Finset.Icc 1 N, ‖a n‖ ^ 2)

theorem main : H1 → H2 →
    type_of% @OMA.S_squares_are_p_for_p_4_rudin_p_0098.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro p
  by_cases hc : p < 0
  · exact @h1 p hc
  · exact @h2 p hc

end OMA.R_squares_are_p_for_p_4_rudin_p_0098_R1
