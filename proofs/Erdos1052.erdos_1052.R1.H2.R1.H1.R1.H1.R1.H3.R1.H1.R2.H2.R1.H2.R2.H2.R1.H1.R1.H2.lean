import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R2_H2_R1_H1_R1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R2_H2_R1_H1_R1.H2 := by
  intro E _ hE
  refine ⟨0, fun n _ _ hgt _ _ _ _ hle => ?_⟩
  exfalso
  omega
