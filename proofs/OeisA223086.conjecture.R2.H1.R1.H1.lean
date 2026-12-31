import OMAReductions.R_OeisA223086_conjecture_R2_H1_R1

open OeisA223086 Function Finset

set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_OeisA223086_conjecture_R2_H1_R1.H1 := by
  intro N hN
  refine ⟨329, by omega, ?_⟩
  decide +kernel
