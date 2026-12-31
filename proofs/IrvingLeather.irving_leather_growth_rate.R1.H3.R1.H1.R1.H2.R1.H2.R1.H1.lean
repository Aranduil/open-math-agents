import OMAReductions.R_IrvingLeather_irving_leather_growth_rate_R1_H3_R1_H1_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @jmillertasirio
/- The parity assumptions alone are incompatible. -/

theorem OMA.solution : OMA.R_IrvingLeather_irving_leather_growth_rate_R1_H3_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro n hzero hne
  exact (hne hzero).elim
