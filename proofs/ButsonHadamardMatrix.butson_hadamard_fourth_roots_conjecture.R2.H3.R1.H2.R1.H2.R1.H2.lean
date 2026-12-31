import OMAReductions.R_ButsonHadamardMatrix_butson_hadamard_fourth_roots_conjecture_R2_H3_R1_H2_R1_H2_R1

-- Step ButsonHadamardMatrix.butson_hadamard_fourth_roots_conjecture.R2.H3.R1.H2.R1.H2.R1.H2

theorem OMA.solution :
    OMA.R_ButsonHadamardMatrix_butson_hadamard_fourth_roots_conjecture_R2_H3_R1_H2_R1_H2_R1.H2 := by
  intro l hodd _ heven _ _ _
  exact absurd (Nat.even_iff.mp heven) hodd
