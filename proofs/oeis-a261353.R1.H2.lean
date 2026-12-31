import OMAReductions.R_oeis_a261353_R1

theorem OMA.solution : OMA.R_oeis_a261353_R1.H2 := by
  unfold OMA.R_oeis_a261353_R1.H2
  intro r hEmpty
  exfalso
  exact hEmpty ⟨0⟩
