import OMAReductions.R_Erdos282_erdos_282_R1_H2_R1_H2_R2_H2_R1
import Mathlib

-- Credit: @jmillertasirio
/-! The numerator cannot have remainder zero modulo two and also be odd. -/

theorem OMA.solution : OMA.R_Erdos282_erdos_282_R1_H2_R1_H2_R2_H2_R1.H1 := by
  intro a b he _ _ _ _ _ ho
  obtain ⟨k, hk⟩ := ho
  omega
