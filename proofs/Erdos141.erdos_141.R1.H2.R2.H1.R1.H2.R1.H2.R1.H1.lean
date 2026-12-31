import OMAReductions.R_Erdos141_erdos_141_R1_H2_R2_H1_R1_H2_R1_H2_R1

-- Step Erdos141.erdos_141.R1.H2.R2.H1.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction reductions/Erdos141.erdos_141.R1.H2.R2.H1.R1.H2.R1.H2.R1
-- Credit: @xterLeVrai

theorem OMA.solution : OMA.R_Erdos141_erdos_141_R1_H2_R2_H1_R1_H2_R1_H2_R1.H1 := by
  unfold OMA.R_Erdos141_erdos_141_R1_H2_R2_H1_R1_H2_R1_H2_R1.H1
  intro z0 z1 z2 hh0 hh1 hh2 hh3 hh4 hh5
  exfalso
  exact hh1 hh0
