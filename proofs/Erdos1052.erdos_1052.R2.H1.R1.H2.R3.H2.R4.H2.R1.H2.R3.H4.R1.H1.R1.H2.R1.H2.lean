import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R3_H2_R4_H2_R1_H2_R3_H4_R1_H1_R1_H2_R1

-- Step Erdos1052.erdos_1052.R2.H1.R1.H2.R3.H2.R4.H2.R1.H2.R3.H4.R1.H1.R1.H2.R1.H2: contradictory hypotheses (linear_bounds)
-- Credit: @xterLeVrai

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R3_H2_R4_H2_R1_H2_R3_H4_R1_H1_R1_H2_R1.H2 := by
  intro x0 h0 h1
  exfalso
  omega
