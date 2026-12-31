import OMAReductions.R_oeis_a002450_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1
import Mathlib

-- Step oeis-a002450.R1.H2.R1.H1.R1.H1.R1.H3.R1.H4.R1.H2.R1.H1.
-- n <= 602 is smaller than the modulus 262144, so n % 262144 = n.
-- Every listed residue is larger than 602, so the residue hypothesis cannot hold.

set_option maxRecDepth 100000 in
theorem OMA.solution : OMA.R_oeis_a002450_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1.H1 := by
  intro n _ hle _ hmem _
  have hn : n % 262144 = n := Nat.mod_eq_of_lt (by omega)
  rw [hn] at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  omega
