import OMAReductions.R_Erdos962_erdos_962_R2_H2_R1

theorem OMA.solution : OMA.R_Erdos962_erdos_962_R2_H2_R1.H1 := by
  unfold OMA.R_Erdos962_erdos_962_R2_H2_R1.H1
  intros
  exfalso
  first | omega | linarith
