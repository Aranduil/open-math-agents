import OMAReductions.R_opg_chords_of_longest_cycles_R1_H2_R1_H1_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @jmillertasirio
/-! The four remaining roots use the same finite search from the reduction.
The four independent checks use the exact masks and fuel of the stated subgoals. -/

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_opg_chords_of_longest_cycles_R1_H2_R1_H1_R1_H2_R1_H2_R1.H3 := by
  unfold OMA.R_opg_chords_of_longest_cycles_R1_H2_R1_H1_R1_H2_R1_H2_R1.H3
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide +kernel
