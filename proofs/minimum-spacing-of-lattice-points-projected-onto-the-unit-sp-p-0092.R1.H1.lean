import OMAReductions.R_minimum_spacing_of_lattice_points_projected_onto_the_unit_sp_p_0092_R1

theorem OMA.solution :
    OMA.R_minimum_spacing_of_lattice_points_projected_onto_the_unit_sp_p_0092_R1.H1 := by
  intro ε h1 h2
  exact (lt_asymm h1 h2).elim
