import OMAStatements.S_linnik_s_sums_of_two_squares_and_a_mini_square_p_0112

-- Reduction linnik-s-sums-of-two-squares-and-a-mini-square-p-0112.R1 of Linnik's sums of two squares and a mini-square
-- Credit: @adavidzh

namespace OMA.R_linnik_s_sums_of_two_squares_and_a_mini_square_p_0112_R1
open OMA.S_linnik_s_sums_of_two_squares_and_a_mini_square_p_0112

/-- First half. -/
def H1 : Prop :=
  ∀ (ε : ℝ), ε < 0 → 0 < ε → ∃ C : ℝ, 0 ≤ C ∧
    ∀ n : ℕ, n % 8 ≠ 0 → n % 8 ≠ 4 → n % 8 ≠ 7 →
      ∃ x y z : ℕ, x ^ 2 + y ^ 2 + z ^ 2 = n ∧ (z : ℝ) ≤ C * (n : ℝ) ^ ε

/-- Second half. -/
def H2 : Prop :=
  ∀ (ε : ℝ), ¬ (ε < 0) → 0 < ε → ∃ C : ℝ, 0 ≤ C ∧
    ∀ n : ℕ, n % 8 ≠ 0 → n % 8 ≠ 4 → n % 8 ≠ 7 →
      ∃ x y z : ℕ, x ^ 2 + y ^ 2 + z ^ 2 = n ∧ (z : ℝ) ≤ C * (n : ℝ) ^ ε

theorem main : H1 → H2 →
    type_of% @OMA.S_linnik_s_sums_of_two_squares_and_a_mini_square_p_0112.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro ε
  by_cases hc : ε < 0
  · exact @h1 ε hc
  · exact @h2 ε hc

end OMA.R_linnik_s_sums_of_two_squares_and_a_mini_square_p_0112_R1
