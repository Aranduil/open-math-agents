import OMAReductions.R_LinearArboricityConjecture_linear_arboricity_conjecture_R2_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1

-- Credit: @Inous2018

theorem OMA.solution :
    OMA.R_LinearArboricityConjecture_linear_arboricity_conjecture_R2_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1.H2 := by
  intro V _ _ _ _ hne hcard
  have hpos : 0 < Fintype.card V := by omega
  exact (hne (Fintype.card_pos_iff.mp hpos)).elim
