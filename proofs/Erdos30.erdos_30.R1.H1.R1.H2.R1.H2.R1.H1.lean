import OMAReductions.R_Erdos30_erdos_30_R1_H1_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @jmillertasirio
/- No exponent satisfies both strict sign assumptions. -/

theorem OMA.solution : OMA.R_Erdos30_erdos_30_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro ε h₁ h₂
  exact (lt_asymm h₁ h₂).elim
