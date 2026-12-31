import OMAReductions.R_oeis_a072218_R1

theorem OMA.solution : OMA.R_oeis_a072218_R1.H2 := by
  unfold OMA.R_oeis_a072218_R1.H2
  intro i h
  exact absurd (⟨i⟩ : Nonempty _) h
