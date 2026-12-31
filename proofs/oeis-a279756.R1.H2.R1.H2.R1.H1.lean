import OMAReductions.R_oeis_a279756_R1_H2_R1_H2_R1
import Mathlib

theorem OMA.solution : OMA.R_oeis_a279756_R1_H2_R1_H2_R1.H1 := by
  unfold OMA.R_oeis_a279756_R1_H2_R1_H2_R1.H1
  intro q hq _ hlarge
  omega
