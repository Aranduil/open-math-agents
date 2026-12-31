import OMAReductions.R_ButsonHadamardMatrix_butson_hadamard_fourth_roots_conjecture_R2_H3_R1_H1_R1_H2_R1_H1_R1
import Mathlib

-- Credit: @jmillertasirio
/- All seven candidate orders are smaller than the lower endpoint. -/

theorem OMA.solution : OMA.R_ButsonHadamardMatrix_butson_hadamard_fourth_roots_conjecture_R2_H3_R1_H1_R1_H2_R1_H1_R1.H2 := by
  intro l hl _ h
  simp only [Finset.mem_insert, Finset.mem_singleton] at h
  omega
