import OMAReductions.R_mo_273412_R1

theorem OMA.solution : OMA.R_mo_273412_R1.H1 := by
  intro A T _ h
  have := (Real.exp_pos 1).trans_le h
  have : 1 ≤ Real.log T := by rwa [Real.le_log_iff_exp_le this]
  exact ⟨by positivity, div_le_one_of_le₀ ‹_› (by linarith), by positivity⟩
