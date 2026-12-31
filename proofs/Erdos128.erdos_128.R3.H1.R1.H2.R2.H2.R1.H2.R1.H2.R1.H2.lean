import OMAReductions.R_Erdos128_erdos_128_R3_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R3_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.H2 := by
  intro V _ _ G _ hne _ _ _ _ _ _ _ _ ⟨v, _⟩
  exact False.elim (hne ⟨v⟩)
