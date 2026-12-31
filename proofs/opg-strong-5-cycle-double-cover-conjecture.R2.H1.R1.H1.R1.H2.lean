import OMAReductions.R_opg_strong_5_cycle_double_cover_conjecture_R2_H1_R1_H1_R1
import Mathlib

-- Credit: @jmillertasirio
/- No graph in this branch can satisfy both bounds on its vertex count. -/

theorem OMA.solution : OMA.R_opg_strong_5_cycle_double_cover_conjecture_R2_H1_R1_H1_R1.H2 := by
  intro n m hlarge _ _ hsmall
  omega
