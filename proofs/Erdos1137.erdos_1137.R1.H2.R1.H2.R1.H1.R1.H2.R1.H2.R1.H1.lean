import OMAReductions.R_Erdos1137_erdos_1137_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @jmillertasirio
/-! The parity split is incompatible with oddness in this branch modulo 3. -/

theorem OMA.solution : OMA.R_Erdos1137_erdos_1137_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro K h _ _ _ ho
  have := Nat.odd_iff.mp ho
  omega
