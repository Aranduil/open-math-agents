import OMAReductions.R_oeis_a002450_R1_H2_R1_H2_R1_H3_R1_H2_R1
import Mathlib

-- Step oeis-a002450.R1.H2.R1.H2.R1.H3.R1.H2.R1.H1.
-- n <= 602 < 16384, so n % 16384 = n. Every listed residue is at least 8283,
-- which is larger than 602, so no n in the range satisfies the residue condition.

theorem OMA.solution : OMA.R_oeis_a002450_R1_H2_R1_H2_R1_H3_R1_H2_R1.H1 := by
  intro n _ hle _ hmem
  have hn : n % 16384 = n := Nat.mod_eq_of_lt (by omega)
  rw [hn] at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  omega
