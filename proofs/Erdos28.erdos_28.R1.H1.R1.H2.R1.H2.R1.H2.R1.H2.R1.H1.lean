import OMAReductions.R_Erdos28_erdos_28_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1

theorem OMA.solution : OMA.R_Erdos28_erdos_28_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro r h1 h2
  exact absurd h1 h2
