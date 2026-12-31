import OMAReductions.R_oeis_a066023_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1

-- Credit: @vavo

theorem OMA.solution : OMA.R_oeis_a066023_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.H1 := by
  intro n m A B _ upper lower
  exact False.elim (by omega)
