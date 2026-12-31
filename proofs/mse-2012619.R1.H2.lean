import OMAReductions.R_mse_2012619_R1

theorem OMA.solution : OMA.R_mse_2012619_R1.H2 := by
  intro k hk1 hk2
  interval_cases k <;> norm_num
