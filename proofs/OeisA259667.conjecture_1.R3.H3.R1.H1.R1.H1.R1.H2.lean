import OMAReductions.R_OeisA259667_conjecture_1_R3_H3_R1_H1_R1_H1_R1
-- Credit: @s618392

/-! Vacuous: two of the numeric bounds on the first variable contradict each other. -/

theorem OMA.solution : OMA.R_OeisA259667_conjecture_1_R3_H3_R1_H1_R1_H1_R1.H2 := by
  delta OMA.R_OeisA259667_conjecture_1_R3_H3_R1_H1_R1_H1_R1.H2
  intros
  exfalso
  omega
