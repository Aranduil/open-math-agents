import OMAReductions.R_CollatzConjecture_collatz_conjecture_R1_H1_R2_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1
import Mathlib

-- Credit: @jmillertasirio
/- Even inputs with remainder 14 modulo 27 descend in a single step.
The half is still nonzero modulo three. -/

theorem OMA.solution : OMA.R_CollatzConjecture_collatz_conjecture_R1_H1_R2_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro n heven hn _ h27
  have hlt : n / 2 < n := by omega
  have hpos : 0 < n / 2 := by omega
  have hthree : n / 2 % 3 ≠ 0 := by omega
  have he : Even n := Nat.even_iff.mpr heven
  repeat intro
  right
  refine ⟨n / 2, 1, 0, hpos, hlt, hthree, ?_⟩
  simp [CollatzConjecture.collatzStep, he]
