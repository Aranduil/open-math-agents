import OMAReductions.R_oeis_a261382_R1

theorem OMA.solution : OMA.R_oeis_a261382_R1.H2 := by
  unfold OMA.R_oeis_a261382_R1.H2
  intro r h
  exfalso
  exact absurd ⟨r⟩ h
