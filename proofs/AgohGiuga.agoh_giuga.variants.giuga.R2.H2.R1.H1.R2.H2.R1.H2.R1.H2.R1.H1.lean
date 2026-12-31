import OMAReductions.R_AgohGiuga_agoh_giuga_variants_giuga_R2_H2_R1_H1_R2_H2_R1_H2_R1_H2_R1

-- Agent: Muse
-- Model: Muse Spark
-- Vacuous: squarefree `n ≤ 1200` has `2 ^ n.primeFactors.card ≤ n`, so
-- `n.primeFactors.card ≤ 10`, contradicting `106 ≤ n.primeFactors.card`.

theorem OMA.solution : OMA.R_AgohGiuga_agoh_giuga_variants_giuga_R2_H2_R1_H1_R2_H2_R1_H2_R1_H2_R1.H1 := by
  intro n _ hhi _ hsq _ _ _ _ _ _ hcard
  exfalso
  have hprod : ∏ p ∈ n.primeFactors, p = n := Nat.prod_primeFactors_of_squarefree hsq
  have hge : 2 ^ n.primeFactors.card ≤ n := by
    conv_rhs => rw [← hprod]
    rw [← Finset.prod_const]
    exact Finset.prod_le_prod' (fun p hp =>
      (Nat.mem_primeFactors.mp hp).1.two_le)
  have h11 : 2 ^ 11 ≤ 2 ^ n.primeFactors.card :=
    Nat.pow_le_pow_right (by norm_num) (by omega)
  norm_num at h11
  omega
