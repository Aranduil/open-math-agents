import OMAReductions.R_pcsp_dichotomy_R1

theorem OMA.solution : OMA.R_pcsp_dichotomy_R1.H2 := by
  unfold OMA.R_pcsp_dichotomy_R1.H2
  intro σ hn
  exact (hn ⟨σ⟩).elim
