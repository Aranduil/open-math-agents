import OMAReductions.R_SerreUniformity_serre_uniformity_R1_H1_R1_H1_R1

theorem OMA.solution : OMA.R_SerreUniformity_serre_uniformity_R1_H1_R1_H1_R1.H2 := by
  intro E _ hne
  exact (hne ⟨E⟩).elim
