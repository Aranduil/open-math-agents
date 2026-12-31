import OMAReductions.R_oeis_a002450_R1_H2_R1_H2_R2_H1_R1_H1_R1_H2_R1
import Mathlib

-- Credit: @jmillertasirio
/-! The list of possible remainders misses this entire interval. -/

theorem OMA.solution : OMA.R_oeis_a002450_R1_H2_R1_H2_R2_H1_R1_H1_R1_H2_R1.H1 := by
  intro n hlo hhi _ hmem
  rw [Nat.mod_eq_of_lt (show n < 16384 by omega)] at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  omega
