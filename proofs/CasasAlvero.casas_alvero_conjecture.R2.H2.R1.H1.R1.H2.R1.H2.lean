import OMAReductions.R_CasasAlvero_casas_alvero_conjecture_R2_H2_R1_H1_R1_H2_R1

theorem OMA.solution :
    OMA.R_CasasAlvero_casas_alvero_conjecture_R2_H2_R1_H1_R1_H2_R1.H2 := by
  intro K _ _ Q h
  exact (h ⟨0⟩).elim
