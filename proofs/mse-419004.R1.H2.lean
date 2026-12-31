import OMAReductions.R_mse_419004_R1

theorem OMA.solution : OMA.R_mse_419004_R1.H2 := by
  intro x hx
  have heq : (-(x + 2)) ^ 2 + 2 * (-(x + 2)) = x ^ 2 + 2 * x := by ring
  exact ⟨by linarith, heq⟩
