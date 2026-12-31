import OMAReductions.R_Erdos287_erdos_287_R3_H4_R1_H2_R1

theorem OMA.solution : OMA.R_Erdos287_erdos_287_R3_H4_R1_H2_R1.H1 := by
  unfold OMA.R_Erdos287_erdos_287_R3_H4_R1_H2_R1.H1
  intros
  exfalso
  first | omega | (norm_num at * <;> omega)
