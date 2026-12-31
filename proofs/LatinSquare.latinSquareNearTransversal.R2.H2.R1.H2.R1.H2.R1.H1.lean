import OMAReductions.R_LatinSquare_latinSquareNearTransversal_R2_H2_R1_H2_R1_H2_R1

theorem OMA.solution : OMA.R_LatinSquare_latinSquareNearTransversal_R2_H2_R1_H2_R1_H2_R1.H1 := by
  unfold OMA.R_LatinSquare_latinSquareNearTransversal_R2_H2_R1_H2_R1_H2_R1.H1
  intro n L h1 h2
  exact absurd h1 h2
