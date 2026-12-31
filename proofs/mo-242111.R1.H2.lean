import OMAReductions.R_mo_242111_R1
import Mathlib

-- Credit: @jmillertasirio
/- The zero vector inhabits every Lie algebra. -/

theorem OMA.solution : OMA.R_mo_242111_R1.H2 := by
  intro g _ _ _ _ _ H _ b χ B k h
  exact (h ⟨0⟩).elim
