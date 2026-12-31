import OMAReductions.R_AgohGiuga_agoh_giuga_variants_giuga_R2_H2_R1_H1_R2_H1_R1_H2_R1

-- Credit: @cubeysoft
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e4b71be7f8e77fd926587f6e308ced975c5ab87a/proofs/AgohGiuga.agoh_giuga.variants.giuga.R2.H2.R1.H2.R1.H1.R1.H1.lean
-- Credit: @Stewasev
-- Ten distinct prime factors force n to be at least 1024.
theorem OMA.solution : OMA.R_AgohGiuga_agoh_giuga_variants_giuga_R2_H2_R1_H1_R2_H1_R1_H2_R1.H1 := by
  intro n hlo hhi _ _ _ _ _ _ _ _ hc
  have h : 2 ^ 10 ≤ n := calc
    2 ^ 10 ≤ 2 ^ n.primeFactors.card := Nat.pow_le_pow_right (by decide) (by omega)
    _ ≤ ∏ p ∈ n.primeFactors, p := Finset.pow_card_le_prod _ (fun p => p) 2
      fun _ hp => (Nat.prime_of_mem_primeFactors hp).two_le
    _ ≤ n := Nat.le_of_dvd (by omega) (Nat.prod_primeFactors_dvd n)
  exact False.elim ((by decide : ¬ (2 : ℕ) ^ 10 ≤ 600) (h.trans hhi))
