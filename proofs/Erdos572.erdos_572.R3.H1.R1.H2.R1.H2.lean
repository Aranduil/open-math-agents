import OMAReductions.R_Erdos572_erdos_572_R3_H1_R1_H2_R1

theorem OMA.solution : OMA.R_Erdos572_erdos_572_R3_H1_R1_H2_R1.H2 := by
  intro _ h1 _ h2
  exact absurd h2 h1
