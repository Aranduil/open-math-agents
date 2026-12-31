import OMAReductions.R_Erdos667_erdos_667_R2_H2_R1_H2_R1

theorem OMA.solution : OMA.R_Erdos667_erdos_667_R2_H2_R1_H2_R1.H1 := by
  unfold OMA.R_Erdos667_erdos_667_R2_H2_R1_H2_R1.H1
  intro p h1 h2
  exact absurd h1 h2
