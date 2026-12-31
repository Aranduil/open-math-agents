import OMAReductions.R_Erdos200_erdos_200_R1_H2_R1_H2_R3_H2_R1_H2_R1

theorem OMA.solution : OMA.R_Erdos200_erdos_200_R1_H2_R1_H2_R3_H2_R1_H2_R1.H1 := by
  intro _ h1 h2
  exact absurd h1 h2
