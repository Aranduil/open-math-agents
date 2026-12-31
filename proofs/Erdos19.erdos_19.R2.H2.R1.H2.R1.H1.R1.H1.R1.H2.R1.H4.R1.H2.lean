import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1.H2 := by
  intro L hEmpty _ _ hCover
  obtain ⟨e, he, _, _⟩ := hCover 0 1 (by decide)
  exact (hEmpty ⟨e, he⟩).elim
