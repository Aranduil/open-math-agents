import OMAReductions.R_OeisA76495_conjecture_R2_H3_R1_H1_R1_H2_R1_H3_R1_H2_R1

-- Step OeisA76495.conjecture.R2.H3.R1.H1.R1.H2.R1.H3.R1.H2.R1.H1: hypothesis H1 of reduction OeisA76495.conjecture.R2.H3.R1.H1.R1.H2.R1.H3.R1.H2.R1
-- Credit: @huurou

theorem OMA.solution : OMA.R_OeisA76495_conjecture_R2_H3_R1_H1_R1_H2_R1_H3_R1_H2_R1.H1 := by
  intro m hlo hhi _ _ hmin hcard _ _ _ _ _
  have hlower : ∀ p ∈ m.primeFactors, 11 ≤ p := fun p hp =>
    hmin.trans (Nat.minFac_le_of_dvd (Nat.prime_of_mem_primeFactors hp).two_le
      (Nat.dvd_of_mem_primeFactors hp))
  have hprod : 11 ^ m.primeFactors.card ≤ m :=
    (Finset.pow_card_le_prod m.primeFactors id 11 hlower).trans
      (Nat.le_of_dvd (by omega) (Nat.prod_primeFactors_dvd m))
  have hpow : 11 ^ 7 ≤ m :=
    (Nat.pow_le_pow_right (by decide) hcard).trans hprod
  omega
