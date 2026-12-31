import OMAReductions.R_OeisA38107_conjecture_R2_H4_R1_H1_R1

theorem OMA.solution : OMA.R_OeisA38107_conjecture_R2_H4_R1_H1_R1.H2 := by
  unfold OMA.R_OeisA38107_conjecture_R2_H4_R1_H1_R1.H2
  intros
  exfalso
  first | omega | linarith
