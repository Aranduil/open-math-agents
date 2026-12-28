import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R3_H2_R2_H1_R2

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R3_H2_R2_H1_R2.H3 := by
  intro n
  have := @OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_eq_prod n
  have := @OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_eq_sum_proper_add n
  show _ ∧ _ → _
  omega
