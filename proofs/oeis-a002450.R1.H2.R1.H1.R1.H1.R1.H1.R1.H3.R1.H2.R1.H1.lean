import OMAReductions.R_oeis_a002450_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1
import Mathlib

-- Step oeis-a002450.R1.H2.R1.H1.R1.H1.R1.H1.R1.H3.R1.H2.R1.H1.
-- n <= 602 is smaller than the modulus 2097152, so n % 2097152 = n.
-- Every listed residue is larger than 602, so the residue hypothesis cannot hold.

theorem OMA.solution : OMA.R_oeis_a002450_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1.H1 := by
  intro n _ hle _ hmem
  have hn : n % 2097152 = n := Nat.mod_eq_of_lt (by omega)
  rw [hn] at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  omega
