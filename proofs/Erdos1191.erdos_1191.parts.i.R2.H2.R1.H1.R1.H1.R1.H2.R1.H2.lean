import OMAReductions.R_Erdos1191_erdos_1191_parts_i_R2_H2_R1_H1_R1_H1_R1_H2_R1

-- Step Erdos1191.erdos_1191.parts.i.R2.H2.R1.H1.R1.H1.R1.H2.R1.H2: contradictory hypotheses (linear_bounds)
-- Credit: @xterLeVrai

theorem OMA.solution : OMA.R_Erdos1191_erdos_1191_parts_i_R2_H2_R1_H1_R1_H1_R1_H2_R1.H2 := by
  intro x0 h0 h1
  exfalso
  omega
