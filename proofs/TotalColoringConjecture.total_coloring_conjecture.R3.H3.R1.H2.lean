import OMAReductions.R_TotalColoringConjecture_total_coloring_conjecture_R3_H3_R1
import Mathlib

-- Credit: @jmillertasirio
/- With no vertices, the odd number one is a valid choice of q. -/

theorem OMA.solution : OMA.R_TotalColoringConjecture_total_coloring_conjecture_R3_H3_R1.H2 := by
  intro V _ _ G _ hempty hno
  haveI : IsEmpty V := not_nonempty_iff.mp hempty
  have hcard : Fintype.card V = 0 := Fintype.card_eq_zero
  exact (hno ⟨1, by decide, by omega, by omega⟩).elim
