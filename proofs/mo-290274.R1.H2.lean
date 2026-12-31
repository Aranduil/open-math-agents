import OMAReductions.R_mo_290274_R1

theorem OMA.solution : OMA.R_mo_290274_R1.H2 := by
  unfold OMA.R_mo_290274_R1.H2
  intro a b hn
  exfalso
  exact hn ⟨(0 : ℚ)⟩
