import OMAReductions.R_Rule30_centerColumn_not_eventually_periodic_R1_H2_R1_H2_R1

theorem OMA.solution : OMA.R_Rule30_centerColumn_not_eventually_periodic_R1_H2_R1_H2_R1.H1 := by
  unfold OMA.R_Rule30_centerColumn_not_eventually_periodic_R1_H2_R1_H2_R1.H1
  intro L h1 h2
  exact absurd h1 h2
