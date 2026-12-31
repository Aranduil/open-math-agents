import OMAReductions.R_Erdos1137_erdos_1137_R2_H2_R1_H2_R1_H1_R12_H2_R1
import Mathlib

-- Credit: @jmillertasirio
/-! Evenness determines the residue modulo two in this branch modulo 14. -/

theorem OMA.solution : OMA.R_Erdos1137_erdos_1137_R2_H2_R1_H2_R1_H1_R12_H2_R1.H2 := by
  intro M h _ he
  exact (h (Nat.even_iff.mp he)).elim
