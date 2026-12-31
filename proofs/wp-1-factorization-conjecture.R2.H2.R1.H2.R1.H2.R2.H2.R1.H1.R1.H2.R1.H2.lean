import OMAReductions.R_wp_1_factorization_conjecture_R2_H2_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1
import Mathlib.Tactic.Linarith

theorem OMA.solution : OMA.R_wp_1_factorization_conjecture_R2_H2_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1.H2 := by
  unfold OMA.R_wp_1_factorization_conjecture_R2_H2_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1.H2
  intros
  exfalso
  first | omega | linarith | (simp_all [Nat.odd_iff, Nat.even_iff] <;> omega) | simp_all | decide | norm_num
