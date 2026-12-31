import OMAReductions.R_linnik_s_sums_of_two_squares_and_a_mini_square_p_0112_R1
import Mathlib.Tactic.Linarith

theorem OMA.solution : OMA.R_linnik_s_sums_of_two_squares_and_a_mini_square_p_0112_R1.H1 := by
  unfold OMA.R_linnik_s_sums_of_two_squares_and_a_mini_square_p_0112_R1.H1
  intros
  exfalso
  first | omega | linarith | (simp_all [Nat.odd_iff, Nat.even_iff] <;> omega) | simp_all | decide | norm_num
