import OMAReductions.R_LatinSquare_latinSquareNearTransversal_R2_H2_R1_H1_R1_H2_R1_H2_R1

theorem OMA.solution : OMA.R_LatinSquare_latinSquareNearTransversal_R2_H2_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro n L T s hEven hNotEven
  exact False.elim (hNotEven hEven)
