import OMAReductions.R_Erdos64_erdos_64_R4_H1_R1_H2_R1_H2_R1

-- Step Erdos64.erdos_64.R4.H1.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction reductions/Erdos64.erdos_64.R4.H1.R1.H2.R1.H2.R1
-- Credit: @xterLeVrai

theorem OMA.solution : OMA.R_Erdos64_erdos_64_R4_H1_R1_H2_R1_H2_R1.H1 := by
  unfold OMA.R_Erdos64_erdos_64_R4_H1_R1_H2_R1_H2_R1.H1
  intro z0 z1 z2 z3 hh0 hh1 hh2 hh3 hh4 hh5 hh6 hh7 hh8 hh9 hh10 hh11
  exfalso
  linarith
