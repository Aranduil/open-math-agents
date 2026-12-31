import OMAReductions.R_Erdos1158_erdos_1158_R1_H3_R1_H2_R1_H2_R1_H2_R1
import Mathlib.Tactic.Linarith

theorem OMA.solution : OMA.R_Erdos1158_erdos_1158_R1_H3_R1_H2_R1_H2_R1_H2_R1.H1 := by
  unfold OMA.R_Erdos1158_erdos_1158_R1_H3_R1_H2_R1_H2_R1_H2_R1.H1
  intros
  exfalso
  first | omega | linarith | (simp_all [Nat.odd_iff, Nat.even_iff] <;> omega) | simp_all | decide | norm_num
