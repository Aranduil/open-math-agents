import OMAReductions.R_AgohGiuga_agoh_giuga_variants_giuga_R2_H3_R1_H3_R2_H2_R1_H1_R1

-- Credit: @s618392

theorem OMA.solution : OMA.R_AgohGiuga_agoh_giuga_variants_giuga_R2_H3_R1_H3_R2_H2_R1_H1_R1.H2 := by
  intro n _ hn
  intros
  have hc : n.primeFactors.card ≤ n + 1 := by
    have := Finset.card_le_card (show n.primeFactors ⊆ Finset.range (n + 1) from
      fun p hp => Finset.mem_range.2 (Nat.lt_succ_of_le (Nat.le_of_mem_primeFactors hp)))
    simpa using this
  exfalso
  omega
