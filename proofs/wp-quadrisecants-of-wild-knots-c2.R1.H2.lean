import OMAReductions.R_wp_quadrisecants_of_wild_knots_c2_R1

theorem OMA.solution : OMA.R_wp_quadrisecants_of_wild_knots_c2_R1.H2 := by
  unfold OMA.R_wp_quadrisecants_of_wild_knots_c2_R1.H2
  intro k hn he
  exact (hn he.injective).elim
