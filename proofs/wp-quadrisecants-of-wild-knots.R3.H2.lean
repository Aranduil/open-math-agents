import OMAReductions.R_wp_quadrisecants_of_wild_knots_R3

theorem OMA.solution : OMA.R_wp_quadrisecants_of_wild_knots_R3.H2 :=
by
  intro k hk hEmb _
  exact False.elim (hk hEmb.injective)
