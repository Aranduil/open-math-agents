import OMAReductions.R_AgohGiuga_agoh_giuga_variants_giuga_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1

theorem OMA.solution :
    OMA.R_AgohGiuga_agoh_giuga_variants_giuga_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro n k hlo hle _ _ _ _ _ _ hlt _ _ _ _ _ hk _ _ _ _
  have hsub : n.primeFactors ⊆ Finset.range (n + 1) := fun p hp =>
    Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_of_dvd (by omega) (Nat.mem_primeFactors.mp hp).2.1))
  have hcard : n.primeFactors.card ≤ n + 1 :=
    (Finset.card_le_card hsub).trans_eq (Finset.card_range (n + 1))
  omega
