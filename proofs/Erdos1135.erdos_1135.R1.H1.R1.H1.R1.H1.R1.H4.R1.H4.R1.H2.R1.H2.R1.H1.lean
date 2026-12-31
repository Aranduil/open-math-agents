import OMAReductions.R_Erdos1135_erdos_1135_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @jmillertasirio
/- Every positive even input descends at the first step.
No residue restrictions beyond evenness are needed. -/

theorem OMA.solution : OMA.R_Erdos1135_erdos_1135_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H2_R1_H2_R1.H1 := by
  intro n he _ hn
  have heven : Even n := Nat.even_iff.mpr he
  have down : CollatzConjecture.collatzStep n < n := by
    rw [CollatzConjecture.collatzStep, if_pos heven]
    omega
  repeat intro
  exact ⟨1, down⟩
