import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R2_H1_R3_H3_R1_H2_R1_H1_R1_H1_R1

-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R2.H1.R3.H3.R1.H2.R1.H1.R1.H1.R1.H2: hypothesis H2 of reduction reductions/Erdos1052.erdos_1052.R1.H2.R1.H1.R2.H1.R3.H3.R1.H2.R1.H1.R1.H1.R1
-- Credit: @xterLeVrai

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R2_H1_R3_H3_R1_H2_R1_H1_R1_H1_R1.H2 := by
  intro q h150 h300
  refine ⟨0, ?_⟩
  intro n h1 h2 h3 h4 S hS h128 hmem
  omega
