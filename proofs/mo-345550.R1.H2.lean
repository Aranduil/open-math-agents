import OMAReductions.R_mo_345550_R1

theorem OMA.solution : OMA.R_mo_345550_R1.H2 := by
  unfold OMA.R_mo_345550_R1.H2
  intro G _ hn
  exfalso
  exact hn ⟨(1 : G)⟩
