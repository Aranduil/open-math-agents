import OMAReductions.R_mo_199458_R1
import Mathlib

-- Credit: @jmillertasirio
/- The additive identity is an element of the underlying Hilbert space. -/

theorem OMA.solution : OMA.R_mo_199458_R1.H2 := by
  intro H _ _ _ _ h
  exact (h ⟨(0 : H)⟩).elim
