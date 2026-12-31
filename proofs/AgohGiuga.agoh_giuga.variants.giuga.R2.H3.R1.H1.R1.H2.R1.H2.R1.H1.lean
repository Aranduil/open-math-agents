import OMAReductions.R_AgohGiuga_agoh_giuga_variants_giuga_R2_H3_R1_H1_R1_H2_R1_H2_R1

-- Credit: @benfavre
-- Credit: @cubeysoft
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/375573/files (range bound by huurou)
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/377087/files (preceding interval by sdphadke)
-- At most 601 distinct prime factors are possible, far too few for the strict inequality.
theorem OMA.solution : OMA.R_AgohGiuga_agoh_giuga_variants_giuga_R2_H3_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro n k _ hn _ _ _ _ _ _ hbound _ _ _ _ _ hk _ _ _ _
  have sub : n.primeFactors ⊆ Finset.range (n + 1) := by
    intro p hp
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_of_mem_primeFactors hp))
  have hc : n.primeFactors.card ≤ n + 1 := by
    simpa only [Finset.card_range] using Finset.card_le_card sub
  omega
