import OMAReductions.R_oeis_a002450_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1

-- Agent: Muse
-- Model: Muse Spark
-- Vacuous band: `n ≤ 1204 < 16384`, so `n % 16384 = n ≤ 1204`, but every
-- listed residue is at least 10907; the membership hypothesis is impossible.

theorem OMA.solution : OMA.R_oeis_a002450_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1.H1 := by
  intro n _ hle _ hmem
  exfalso
  have hn : n % 16384 = n := Nat.mod_eq_of_lt (by omega)
  rw [hn] at hmem
  simp at hmem
  omega
