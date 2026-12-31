import OMAReductions.R_LatinSquare_latinSquareNearTransversal_R1_H2_R1_H2_R1_H2_R1

-- Step LatinSquare.latinSquareNearTransversal.R1.H2.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction LatinSquare.latinSquareNearTransversal.R1.H2.R1.H2.R1.H2.R1
-- Credit: @xterLeVrai

theorem OMA.solution : OMA.R_LatinSquare_latinSquareNearTransversal_R1_H2_R1_H2_R1_H2_R1.H1 := by
  unfold OMA.R_LatinSquare_latinSquareNearTransversal_R1_H2_R1_H2_R1_H2_R1.H1
  intro n h1 h2 h3 hodd L hnon
  rcases hodd with ⟨k, hk⟩
  omega
