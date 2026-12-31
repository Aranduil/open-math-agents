import OMAReductions.R_AgohGiuga_agoh_giuga_variants_giuga_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1

theorem OMA.solution : OMA.R_AgohGiuga_agoh_giuga_variants_giuga_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro n k hlo hn _ _ _ _ _ _ _ hbound _ _ _ _ _ hk
  have hsub : n.primeFactors ⊆ Finset.range (n + 1) := by
    intro p hp
    rw [Finset.mem_range]
    exact Nat.lt_succ_of_le (Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_primeFactors hp))
  have hcard : n.primeFactors.card ≤ n + 1 := (Finset.card_le_card hsub).trans (by simp)
  omega
