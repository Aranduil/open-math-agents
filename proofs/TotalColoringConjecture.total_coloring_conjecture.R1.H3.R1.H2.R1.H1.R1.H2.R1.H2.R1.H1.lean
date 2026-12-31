import OMAReductions.R_TotalColoringConjecture_total_coloring_conjecture_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @jmillertasirio
/- The two parity assumptions contradict one another. -/

theorem OMA.solution : OMA.R_TotalColoringConjecture_total_coloring_conjecture_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro n hzero hne
  exact (hne hzero).elim
