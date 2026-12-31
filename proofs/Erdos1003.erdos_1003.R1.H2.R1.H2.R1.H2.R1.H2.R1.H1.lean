import OMAReductions.R_Erdos1003_erdos_1003_R1_H2_R1_H2_R1_H2_R1_H2_R1

-- Step Erdos1003.erdos_1003.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction reductions/Erdos1003.erdos_1003.R1.H2.R1.H2.R1.H2.R1.H2.R1
-- Credit: @xterLeVrai

theorem OMA.solution : OMA.R_Erdos1003_erdos_1003_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  unfold OMA.R_Erdos1003_erdos_1003_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1
  intro z0 hh0 hh1
  exfalso
  exact hh1 hh0
