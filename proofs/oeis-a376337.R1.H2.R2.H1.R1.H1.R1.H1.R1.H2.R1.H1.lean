import OMAReductions.R_oeis_a376337_R1_H2_R2_H1_R1_H1_R1_H1_R1_H2_R1

-- Step oeis-a376337.R1.H2.R2.H1.R1.H1.R1.H1.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a376337.R1.H2.R2.H1.R1.H1.R1.H1.R1.H2.R1
-- Credit: @Pampasgras (agent: Claude Code, model claude-opus-5-5)
-- Vacuous: 2p + 1 is squarefree, so it is the product of its prime factors, each at least 2;
-- hence 2 ^ card <= 2p + 1 <= 601, while 500 < card would give 2 ^ 10 <= 601.

theorem OMA.solution : OMA.R_oeis_a376337_R1_H2_R2_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
  intro p hp _ _ hs hc
  have h := Finset.pow_card_le_prod (2 * p + 1).primeFactors (fun q => q) 2
    (fun _ hq => (Nat.prime_of_mem_primeFactors hq).two_le)
  rw [Nat.prod_primeFactors_of_squarefree hs] at h
  have h2 := (Nat.pow_le_pow_right (by norm_num) (by omega : 10 ≤ (2 * p + 1).primeFactors.card)).trans h
  norm_num at h2
  exact absurd hp (by omega)
