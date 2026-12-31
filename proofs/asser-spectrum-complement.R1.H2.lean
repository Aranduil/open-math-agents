import OMAReductions.R_asser_spectrum_complement_R1

theorem OMA.solution : OMA.R_asser_spectrum_complement_R1.H2 := by
  intro L h
  exfalso
  exact h ⟨FirstOrder.Language.empty⟩
