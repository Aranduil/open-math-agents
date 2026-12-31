import OMAReductions.R_mo_387370_R1
import Mathlib

-- Credit: @jmillertasirio
/- The group identity supplies a point of the acting group. -/

theorem OMA.solution : OMA.R_mo_387370_R1.H2 := by
  intro G _ _ ρ h
  exact (h ⟨1⟩).elim
