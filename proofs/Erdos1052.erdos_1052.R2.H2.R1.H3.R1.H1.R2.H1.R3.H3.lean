import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R1_H1_R2_H1_R3

-- Step Erdos1052.erdos_1052.R2.H1.R1.H2.R3.H2.R2.H3.R1.H3: hypothesis H3 of reduction Erdos1052.erdos_1052.R2.H1.R1.H2.R3.H2.R2.H3.R1
-- Credit: @josusanmartin
-- Each odd prime power factor contributes an even term 1 + p ^ v, so 2 to the number of odd primes divides 2 * n.

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R1_H1_R2_H1_R3.H3 := by
  intro n hn h
  have := (Nat.prime_two.pow_dvd_iff_le_factorization (by omega)).1 (h ▸ Finset.prod_const 2 ▸
    (Finset.prod_dvd_prod_of_dvd _ _ fun p hp => (odd_one.add_odd
      ((Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hp)).odd_of_ne_two
        (Finset.ne_of_mem_erase hp)).pow).two_dvd).trans
      (Finset.prod_dvd_prod_of_subset _ _ _ (Finset.erase_subset 2 _)))
  rwa [Nat.factorization_mul (by norm_num) hn.ne', Finsupp.add_apply,
    Nat.prime_two.factorization_self, add_comm] at this
