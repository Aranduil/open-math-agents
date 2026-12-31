import OMAReductions.R_Erdos1137_erdos_1137_R1_H2_R1_H2_R1_H1_R1_H1_R2_H2_R1

-- Step Erdos1137.erdos_1137.R1.H2.R1.H2.R1.H1.R1.H1.R2.H2.R1.H2: hypothesis H2 of reduction Erdos1137.erdos_1137.R1.H2.R1.H2.R1.H1.R1.H1.R2.H2.R1
-- Credit: @xterLeVrai

theorem OMA.solution : OMA.R_Erdos1137_erdos_1137_R1_H2_R1_H2_R1_H1_R1_H1_R2_H2_R1.H2 := by
  unfold OMA.R_Erdos1137_erdos_1137_R1_H2_R1_H2_R1_H1_R1_H1_R2_H2_R1.H2
  intro K h1 h2 h3 h4 hEven
  rcases hEven with ⟨k, hk⟩
  omega
