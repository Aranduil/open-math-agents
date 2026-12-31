import OMAReductions.R_oeis_a344146_R1_H2_R1_H1_R1_H2_R1_H2_R1
import Mathlib.Tactic.Linarith

theorem OMA.solution : OMA.R_oeis_a344146_R1_H2_R1_H1_R1_H2_R1_H2_R1.H1 := by
  unfold OMA.R_oeis_a344146_R1_H2_R1_H1_R1_H2_R1_H2_R1.H1
  intro n _ hle hc
  exfalso
  have h5000 : 5000 < n := hc.1
  first | omega | linarith | (simp_all [Nat.odd_iff, Nat.even_iff] <;> omega) | simp_all | decide | norm_num
