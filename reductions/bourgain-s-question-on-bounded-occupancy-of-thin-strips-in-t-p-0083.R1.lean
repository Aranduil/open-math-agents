import OMAStatements.S_bourgain_s_question_on_bounded_occupancy_of_thin_strips_in_t_p_0083

-- Reduction bourgain-s-question-on-bounded-occupancy-of-thin-strips-in-t-p-0083.R1 of Bourgain’s question on bounded occupancy of thin strips in the unit square
-- Credit: @adavidzh

namespace OMA.R_bourgain_s_question_on_bounded_occupancy_of_thin_strips_in_t_p_0083_R1
open OMA.S_bourgain_s_question_on_bounded_occupancy_of_thin_strips_in_t_p_0083

/-- First half. -/
def H1 : Prop :=
  ∃ (C : ℕ), C % 2 = 0 ∧ 1 ≤ C ∧ ∀ n : ℕ, 1 ≤ n →
    ∃ S : Finset (ℝ × ℝ), S.card = n ∧
      (∀ p ∈ S, p.1 ∈ Set.Icc (0 : ℝ) 1 ∧ p.2 ∈ Set.Icc (0 : ℝ) 1) ∧
      ∀ a b c : ℝ, a ^ 2 + b ^ 2 = 1 →
        Set.ncard {p : ℝ × ℝ | p ∈ S ∧ |a * p.1 + b * p.2 - c| ≤ 1 / (n : ℝ)} ≤ C

/-- Second half. -/
def H2 : Prop :=
  ∃ (C : ℕ), C % 2 ≠ 0 ∧ 1 ≤ C ∧ ∀ n : ℕ, 1 ≤ n →
    ∃ S : Finset (ℝ × ℝ), S.card = n ∧
      (∀ p ∈ S, p.1 ∈ Set.Icc (0 : ℝ) 1 ∧ p.2 ∈ Set.Icc (0 : ℝ) 1) ∧
      ∀ a b c : ℝ, a ^ 2 + b ^ 2 = 1 →
        Set.ncard {p : ℝ × ℝ | p ∈ S ∧ |a * p.1 + b * p.2 - c| ≤ 1 / (n : ℝ)} ≤ C

theorem main : H1 → H2 →
    type_of% @OMA.S_bourgain_s_question_on_bounded_occupancy_of_thin_strips_in_t_p_0083.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  rcases h1 with ⟨C, _hc, hrest⟩
  exact ⟨C, hrest⟩

end OMA.R_bourgain_s_question_on_bounded_occupancy_of_thin_strips_in_t_p_0083_R1
