import OMAReductions.R_Erdos236_erdos_236_R1_H2_R1_H2_R1_H2_R1_H2_R1

-- Step Erdos236.erdos_236.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction reductions/Erdos236.erdos_236.R1.H2.R1.H2.R1.H2.R1.H2.R1
-- Credit: @xterLeVrai

theorem OMA.solution : OMA.R_Erdos236_erdos_236_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro d h1 h2
  exact absurd h1 h2
