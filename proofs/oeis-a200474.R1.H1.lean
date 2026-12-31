import OMAReductions.R_oeis_a200474_R1
import Mathlib

-- Credit: @jmillertasirio
/- An even prime cannot meet the lower bound in this case. -/

theorem OMA.solution : OMA.R_oeis_a200474_R1.H1 := by
  intro p q he hmin hp
  rcases hp.eq_two_or_odd with h | h <;> omega
