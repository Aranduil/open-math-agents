import OMAReductions.R_Bunyakovsky_bunyakovsky_conjecture_R1_H2_R2_H1_R1_H2_R1

theorem OMA.solution : OMA.R_Bunyakovsky_bunyakovsky_conjecture_R1_H2_R2_H1_R1_H2_R1.H2 := by
  intro g hne
  exact (hne ⟨g⟩).elim
