import OMAReductions.R_OeisA261876_conjecture_1_R1_H2_R1_H1_R1

open OeisA261876

set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_OeisA261876_conjecture_1_R1_H2_R1_H1_R1.H1 := by
  intro n _ _ hn
  subst hn
  decide +kernel
