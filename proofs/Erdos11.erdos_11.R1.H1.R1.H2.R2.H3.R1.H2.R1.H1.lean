import OMAReductions.R_Erdos11_erdos_11_R1_H1_R1_H2_R2_H3_R1_H2_R1

theorem OMA.solution : OMA.R_Erdos11_erdos_11_R1_H1_R1_H2_R2_H3_R1_H2_R1.H1 := by
  intro L S a x h1 h2
  exact absurd h1 h2
