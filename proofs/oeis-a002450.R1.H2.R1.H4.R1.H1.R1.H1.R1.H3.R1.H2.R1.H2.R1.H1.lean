import OMAReductions.R_oeis_a002450_R1_H2_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1

-- Agent: Muse
-- Model: Muse Spark
-- Vacuous band: `n ≤ 1204 < 131072`, so `n % 131072 = n ≤ 1204`, but every
-- listed residue is at least 16623; the membership hypothesis is impossible.

theorem OMA.solution : OMA.R_oeis_a002450_R1_H2_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1.H1 := by
  intro n _ hle _ hmem
  exfalso
  have hn : n % 131072 = n := Nat.mod_eq_of_lt (by omega)
  rw [hn] at hmem
  simp at hmem
  omega
