import OMAReductions.R_GapConjecture_gap_conjecture_R1_H2_R1

-- Credit: @Inous2018

theorem OMA.solution : OMA.R_GapConjecture_gap_conjecture_R1_H2_R1.H2 := by
  intro G _ _ hne
  exact (hne ⟨1⟩).elim
