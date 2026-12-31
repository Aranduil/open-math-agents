import OMAReductions.R_Erdos1158_erdos_1158_R1_H3_R2_H2_R1_H2_R1

-- Step Erdos1158.erdos_1158.R1.H3.R2.H2.R1.H2.R1.H1: hypothesis H1 of reduction reductions/Erdos1158.erdos_1158.R1.H3.R2.H2.R1.H2.R1
-- Credit: @xterLeVrai

theorem OMA.solution : OMA.R_Erdos1158_erdos_1158_R1_H3_R2_H2_R1_H2_R1.H1 := by
  unfold OMA.R_Erdos1158_erdos_1158_R1_H3_R2_H2_R1_H2_R1.H1
  intro z0 z1 hh0 hh1 hh2 hh3
  exfalso
  exact hh1 hh0
