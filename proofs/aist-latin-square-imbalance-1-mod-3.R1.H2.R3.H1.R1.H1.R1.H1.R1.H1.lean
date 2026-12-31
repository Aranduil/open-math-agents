import OMAReductions.R_aist_latin_square_imbalance_1_mod_3_R1_H2_R3_H1_R1_H1_R1_H1_R1
import Mathlib.Tactic.Linarith

theorem OMA.solution : OMA.R_aist_latin_square_imbalance_1_mod_3_R1_H2_R3_H1_R1_H1_R1_H1_R1.H1 := by
  unfold OMA.R_aist_latin_square_imbalance_1_mod_3_R1_H2_R3_H1_R1_H1_R1_H1_R1.H1
  intros
  exfalso
  first | omega | linarith | (simp_all [Nat.odd_iff, Nat.even_iff] <;> omega) | simp_all | decide | norm_num
