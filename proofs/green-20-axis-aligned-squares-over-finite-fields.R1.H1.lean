import OMAReductions.R_green_20_axis_aligned_squares_over_finite_fields_R1

theorem OMA.solution : OMA.R_green_20_axis_aligned_squares_over_finite_fields_R1.H1 := by
  unfold OMA.R_green_20_axis_aligned_squares_over_finite_fields_R1.H1
  intro p hp2 hp hodd
  exfalso
  rcases hodd with ⟨k, hk⟩
  first | omega | linarith | simp_all | decide | norm_num
