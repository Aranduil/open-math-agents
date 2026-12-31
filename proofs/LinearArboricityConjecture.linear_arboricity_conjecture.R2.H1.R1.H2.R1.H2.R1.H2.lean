import OMAReductions.R_LinearArboricityConjecture_linear_arboricity_conjecture_R2_H1_R1_H2_R1_H2_R1

-- Credit: @Inous2018

theorem OMA.solution :
    OMA.R_LinearArboricityConjecture_linear_arboricity_conjecture_R2_H1_R1_H2_R1_H2_R1.H2 := by
  intro Vertex _ _ _ half hne _ hcard
  have hpos : 0 < Fintype.card Vertex := by omega
  exact (hne (Fintype.card_pos_iff.mp hpos)).elim
