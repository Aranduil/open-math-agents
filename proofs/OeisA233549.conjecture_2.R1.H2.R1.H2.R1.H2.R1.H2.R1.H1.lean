import OMAReductions.R_OeisA233549_conjecture_2_R1_H2_R1_H2_R1_H2_R1_H2_R1

-- Credit: @vavo

theorem OMA.solution : OMA.R_OeisA233549_conjecture_2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro n p r q s _ upper lower
  exact False.elim (by omega)
