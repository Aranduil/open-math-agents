import OMAReductions.R_Erdos28_erdos_28_R3_H2_R1_H2_R1_H1_R1

theorem OMA.solution : OMA.R_Erdos28_erdos_28_R3_H2_R1_H2_R1_H1_R1.H2 := by
  intro A _ _ _ _ hne h1
  exact False.elim (hne ⟨1, h1⟩)
