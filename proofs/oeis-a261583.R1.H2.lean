import OMAReductions.R_oeis_a261583_R1

theorem OMA.solution : OMA.R_oeis_a261583_R1.H2 := by
  unfold OMA.R_oeis_a261583_R1.H2
  intro r h _
  exact absurd (⟨0⟩ : Nonempty ℚ) h
