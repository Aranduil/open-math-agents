import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H3_R2_H2_R1

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H3_R2_H2_R1.H2 := by
  intro L hne _ _ hcov
  obtain ⟨e, he, _⟩ := hcov 0 1 (by decide)
  exact (hne ⟨e, he⟩).elim
