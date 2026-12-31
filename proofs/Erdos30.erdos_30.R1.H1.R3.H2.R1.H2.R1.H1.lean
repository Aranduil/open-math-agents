import OMAReductions.R_Erdos30_erdos_30_R1_H1_R3_H2_R1_H2_R1
import Mathlib

-- Credit: @jmillertasirio
/- The strict lower endpoint of one half excludes negative exponents. -/

theorem OMA.solution : OMA.R_Erdos30_erdos_30_R1_H1_R3_H2_R1_H2_R1.H1 := by
  intro ε hneg _ hlo
  have hp : (0 : ℝ) < 1 / 2 := by norm_num
  exact ((hp.trans hlo).not_ge hneg.le).elim
