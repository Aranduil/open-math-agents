import OMAReductions.R_CollatzConjecture_collatz_conjecture_R1_H2_R3_H2_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @jmillertasirio
/- An even starting value greater than one drops at the first step.
This contradicts minimality without any return time assumptions. -/

theorem OMA.solution : OMA.R_CollatzConjecture_collatz_conjecture_R1_H2_R3_H2_R1_H2_R1_H2_R1.H1 := by
  intro n k hev _ hbig _ _ hmin
  have he : Even n := Nat.even_iff.mpr hev
  have hn := hmin 1
  change n ≤ CollatzConjecture.collatzStep n at hn
  rw [CollatzConjecture.collatzStep, if_pos he] at hn
  exact (not_le_of_gt (show n / 2 < n by omega) hn).elim
