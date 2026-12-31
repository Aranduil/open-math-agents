import OMAReductions.R_oeis_a175424_R1_H2_R2_H2_R1
import Mathlib

-- Target step: oeis-a175424.R1.H2.R2.H2.R1.H1 (OMA.R_oeis_a175424_R1_H2_R2_H2_R1.H1)
theorem OMA.solution : OMA.R_oeis_a175424_R1_H2_R2_H2_R1.H1 := by
  unfold OMA.R_oeis_a175424_R1_H2_R2_H2_R1.H1
  intro e he _ hbig
  exfalso
  omega
