import OMAReductions.R_oeis_a383730_R2_H1_R1

open OMA.S_oeis_a383730

set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_oeis_a383730_R2_H1_R1.H1 := by
  intro N hN
  refine ⟨453, by omega, ?_⟩
  decide +kernel
