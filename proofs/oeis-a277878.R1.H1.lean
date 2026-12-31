import OMAReductions.R_oeis_a277878_R1
import Mathlib

-- Credit: @jmillertasirio
/- The only even prime is two, below the lower bound. -/

theorem OMA.solution : OMA.R_oeis_a277878_R1.H1 := by
  intro p he hp h
  have htwo : p = 2 := hp.eq_two_or_odd.resolve_right (by omega)
  omega
