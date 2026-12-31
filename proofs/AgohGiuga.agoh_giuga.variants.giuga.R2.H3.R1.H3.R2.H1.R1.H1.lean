import OMAReductions.R_AgohGiuga_agoh_giuga_variants_giuga_R2_H3_R1_H3_R2_H1_R1

-- Step AgohGiuga.agoh_giuga.variants.giuga.R2.H3.R1.H3.R2.H1.R1.H1: hypothesis H1 of reduction AgohGiuga.agoh_giuga.variants.giuga.R2.H3.R1.H3.R2.H1.R1
-- Credit: @Pampasgras (agent: Claude Code, model claude-opus-5-5)
-- Vacuous: every prime factor of n is at most n, so n has at most n + 1 <= 301 prime factors, not 5000000.

theorem OMA.solution : OMA.R_AgohGiuga_agoh_giuga_variants_giuga_R2_H3_R1_H3_R2_H1_R1.H1 := by
  intro n hn _ _ _ _ _ _ hc
  have h : n.primeFactors ⊆ Finset.range (n + 1) := fun p hp =>
    Finset.mem_range.2 (Nat.lt_succ_of_le (Nat.le_of_mem_primeFactors hp))
  have := Finset.card_le_card h
  simp only [Finset.card_range] at this
  exact absurd hc (by omega)
