import OMAReductions.R_Erdos30_erdos_30_R2_H1_R3_H2_R1_H2_R1

-- Step Erdos30.erdos_30.R2.H1.R3.H2.R1.H2.R1.H1: hypothesis H1 of reduction Erdos30.erdos_30.R2.H1.R3.H2.R1.H2.R1
-- Credit: @huurou

theorem OMA.solution : OMA.R_Erdos30_erdos_30_R2_H1_R3_H2_R1_H2_R1.H1 := by
  intro δ hneg hnneg
  exact False.elim (hnneg hneg)
