import OMAReductions.R_CollatzConjecture_collatz_conjecture_R1_H2_R3_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @jmillertasirio
/- The two parity assumptions on the starting point conflict. -/

theorem OMA.solution : OMA.R_CollatzConjecture_collatz_conjecture_R1_H2_R3_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro n k he hn
  exact (hn he).elim
