import OMAReductions.R_oeis_a261282_R1
import Mathlib

-- Credit: @jmillertasirio
/- The quantified rational number already inhabits the specified type. -/

theorem OMA.solution : OMA.R_oeis_a261282_R1.H2 := by
  intro r h
  exact (h ⟨r⟩).elim
