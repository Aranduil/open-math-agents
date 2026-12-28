import OMAStatements.S_mo_150330

theorem OMA.solution : type_of% @OMA.S_mo_150330.main := fun t => by
  have h : (0 : ℚ) < (t ^ 2 + 1) / (2 * t ^ 2 + 3) := by positivity
  have g : (t ^ 2 + 1) / (2 * t ^ 2 + 3) < 1 := (div_lt_one (by positivity)).2 (by linarith [sq_nonneg t])
  exact ⟨h, g, fun z e => by rw [e] at h g; norm_cast at h g; omega⟩
