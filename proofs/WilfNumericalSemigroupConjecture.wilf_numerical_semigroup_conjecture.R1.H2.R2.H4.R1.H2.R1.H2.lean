import OMAReductions.R_WilfNumericalSemigroupConjecture_wilf_numerical_semigroup_conjecture_R1_H2_R2_H4_R1_H2_R1

theorem OMA.solution : OMA.R_WilfNumericalSemigroupConjecture_wilf_numerical_semigroup_conjecture_R1_H2_R2_H4_R1_H2_R1.H2 := by
  intro S hne
  exact (hne ⟨S⟩).elim
