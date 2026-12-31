import OMAReductions.R_LovaszPlummerConjecture_sheehan_conjecture_R2_H2_R2_H2_R1

theorem OMA.solution : OMA.R_LovaszPlummerConjecture_sheehan_conjecture_R2_H2_R2_H2_R1.H2 := by
  intro V _ _ G _ hempty _ _ _ v
  exact (hempty ⟨v⟩).elim
