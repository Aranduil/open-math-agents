import OMAReductions.R_mse_4946715_R1

open OMA.S_mse_4946715

theorem OMA.solution : OMA.R_mse_4946715_R1.H1 := by
  intro n hn
  unfold f
  split_ifs with h
  · omega
  · omega
