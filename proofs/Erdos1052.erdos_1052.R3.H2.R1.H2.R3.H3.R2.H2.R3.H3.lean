import OMAReductions.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R3_H3_R2_H2_R3

-- Credit: @filandra (clone of merged proof of Erdos1052.erdos_1052.R1.H2.R1.H1.R2.H1.R1.H2.R3.H3)

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R3_H3_R2_H2_R3.H3 := by
  intro n hn h
  have := (Finset.prod_dvd_prod_of_dvd _ _ fun p hp => (odd_one.add_odd ((Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hp)).odd_of_ne_two (Finset.ne_of_mem_erase hp)).pow).two_dvd).trans ((Finset.prod_dvd_prod_of_subset _ _ _ (Finset.erase_subset 2 _)).trans h.dvd)
  simp [Nat.prime_two.pow_dvd_iff_le_factorization, Nat.factorization_mul, hn.ne', Nat.prime_two.factorization_self] at this
  omega
