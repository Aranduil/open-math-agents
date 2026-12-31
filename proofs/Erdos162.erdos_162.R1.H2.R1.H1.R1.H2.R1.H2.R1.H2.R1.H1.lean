import OMAReductions.R_Erdos162_erdos_162_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1

-- Step Erdos162.erdos_162.R1.H2.R1.H1.R1.H2.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction reductions/Erdos162.erdos_162.R1.H2.R1.H1.R1.H2.R1.H2.R1.H2.R1
-- Credit: @xterLeVrai

theorem OMA.solution : OMA.R_Erdos162_erdos_162_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
  unfold OMA.R_Erdos162_erdos_162_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.H1
  intro z0 hh0 hh1 hh2
  exfalso
  exact hh1 hh0
