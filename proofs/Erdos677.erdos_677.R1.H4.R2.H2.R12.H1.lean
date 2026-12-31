import OMAReductions.R_Erdos677_erdos_677_R1_H4_R2_H2_R12
import Mathlib

-- Credit: @jmillertasirio
/- A nonnegative starting point makes n + k at least k. -/

theorem OMA.solution : OMA.R_Erdos677_erdos_677_R1_H4_R2_H2_R12.H1 := by
  intro n m k e _ hsmall hsep
  exact (hsmall.not_ge ((Nat.le_add_left k n).trans hsep)).elim
