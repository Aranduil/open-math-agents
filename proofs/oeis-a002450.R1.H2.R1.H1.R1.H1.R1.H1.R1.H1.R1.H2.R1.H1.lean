import OMAReductions.R_oeis_a002450_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
import Mathlib

-- Step oeis-a002450.R1.H2.R1.H1.R1.H1.R1.H1.R1.H1.R1.H2.R1.H1.
-- n <= 602 < 2097152, so n % 2097152 = n.
-- No listed residue lies in 301 < n <= 602, so the residue hypothesis cannot hold.

theorem OMA.solution : OMA.R_oeis_a002450_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
  intro n hlo hle _ hmem
  have hn : n % 2097152 = n := Nat.mod_eq_of_lt (by omega)
  rw [hn] at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  omega
