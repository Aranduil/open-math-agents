import OMAReductions.R_Green28_green_28_R2_H2_R1_H2_R1_H2_R1

theorem OMA.solution : OMA.R_Green28_green_28_R2_H2_R1_H2_R1_H2_R1.H2 := by
  intro P Q hne
  exact (hne ⟨P⟩).elim
