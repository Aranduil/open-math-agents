import OMAReductions.R_explicit_vertex_expanders_R1
import Mathlib

-- Credit: @jmillertasirio
/- No real value of the expansion parameter can have both signs. -/

theorem OMA.solution : OMA.R_explicit_vertex_expanders_R1.H1 := by
  intro δ hneg hpos
  exact (lt_asymm hneg hpos).elim
