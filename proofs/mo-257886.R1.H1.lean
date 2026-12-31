import OMAReductions.R_mo_257886_R1

open PowerSeries OMA.S_mo_257886

theorem OMA.solution : OMA.R_mo_257886_R1.H1 := by
  constructor
  · simp [normalizedDiscriminant, coeff_mk]
  · simp [eisenstein4, coeff_mk]
