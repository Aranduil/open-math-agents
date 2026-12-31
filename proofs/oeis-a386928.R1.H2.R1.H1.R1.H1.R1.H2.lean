import OMAReductions.R_oeis_a386928_R1_H2_R1_H1_R1_H1_R1

theorem OMA.solution : OMA.R_oeis_a386928_R1_H2_R1_H1_R1_H1_R1.H2 := by
  unfold OMA.R_oeis_a386928_R1_H2_R1_H1_R1_H1_R1.H2
  intro n h1 h2 h3 _
  exact absurd h3 (by omega)
