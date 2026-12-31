import OMAReductions.R_oeis_a007374_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @jmillertasirio
/- The inherited divisor is already larger than the upper endpoint. -/

theorem OMA.solution : OMA.R_oeis_a007374_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro x hlo hhi hd
  have hp : 0 < x := by omega
  have h := Nat.le_of_dvd hp hd
  exact (not_le_of_gt (show 1200 < 1806 ^ 2 by decide) (h.trans hhi)).elim
