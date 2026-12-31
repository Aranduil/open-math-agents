import OMAReductions.R_Erdos162_erdos_162_R1_H2_R2_H2_R1
import Mathlib

-- Credit: @jmillertasirio
/- The negative case is incompatible with the lower endpoint of the interval. -/

theorem OMA.solution : OMA.R_Erdos162_erdos_162_R1_H2_R2_H2_R1.H1 := by
  intro α hneg hnonneg
  exact (hneg.not_ge hnonneg).elim
