import OMAReductions.R_pcsp_search_vs_decision_R1

theorem OMA.solution : OMA.R_pcsp_search_vs_decision_R1.H2 := by
  unfold OMA.R_pcsp_search_vs_decision_R1.H2
  intro σ hEmpty
  exfalso
  exact hEmpty ⟨σ⟩
