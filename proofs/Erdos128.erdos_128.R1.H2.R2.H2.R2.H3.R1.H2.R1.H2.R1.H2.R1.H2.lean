import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @jmillertasirio
/- A map from Fin 6 gives a vertex at index zero. -/

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro V _ G c w hempty
  exact (hempty ⟨w 0⟩).elim
