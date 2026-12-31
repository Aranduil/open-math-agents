import OMAReductions.R_Erdos396_erdos_396_R1_H2_R3_H2_R2_H2_R1_H3_R3_H3_R2_H1_R1_H1_R1_H2_R1

-- Step Erdos396.erdos_396.R1.H2.R3.H2.R2.H2.R1.H3.R3.H3.R2.H1.R1.H1.R1.H2.R1.H2: contradictory hypotheses (linear_bounds)
-- Credit: @xterLeVrai

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R3_H2_R2_H2_R1_H3_R3_H3_R2_H1_R1_H1_R1_H2_R1.H2 := by
  intro x0 h0 h1
  exfalso
  omega
