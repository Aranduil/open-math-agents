import OMAReductions.R_Erdos1029_erdos_1029_R2_H1_R2_H2_R1_H2_R1_H2_R1

theorem OMA.solution : OMA.R_Erdos1029_erdos_1029_R2_H1_R2_H2_R1_H2_R1_H2_R1.H1 := by
  unfold OMA.R_Erdos1029_erdos_1029_R2_H1_R2_H2_R1_H2_R1_H2_R1.H1
  intro a K h1 h2
  exact absurd h1 h2
