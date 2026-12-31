import OMAReductions.R_HasseWeil_exists_hasAnalyticContinuation_R2_H2_R1_H2_R1_H1_R1

theorem OMA.solution :
    OMA.R_HasseWeil_exists_hasAnalyticContinuation_R2_H2_R1_H2_R1_H1_R1.H2 := by
  intro K _ _ E _ h
  exact (h ⟨0⟩).elim
