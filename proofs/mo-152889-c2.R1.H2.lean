import OMAReductions.R_mo_152889_c2_R1

open OMA.S_mo_152889_c2

theorem OMA.solution : OMA.R_mo_152889_c2_R1.H2 := by
  intro R _ q r ⟨e, he⟩
  refine ⟨e.symm, ?_⟩
  intro v
  have h := he (e.symm v)
  simpa using h.symm
