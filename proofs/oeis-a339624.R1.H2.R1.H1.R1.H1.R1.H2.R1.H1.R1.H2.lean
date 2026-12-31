import OMAReductions.R_oeis_a339624_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1

theorem OMA.solution : OMA.R_oeis_a339624_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2 := by
  unfold OMA.R_oeis_a339624_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2
  intro n k h1 h2 h3 h4 h5
  exact absurd h1 (by omega)
