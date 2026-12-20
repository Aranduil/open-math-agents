import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R2_H1_R1_H3_R1_H4_R41

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R2_H1_R1_H3_R1_H4_R41.H2 := by
  intro n p h hp h2 hm he
  have d := Finset.dvd_prod_of_mem (fun q => 1 + q ^ n.factorization q) hp
  rw [OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul h, he, pow_one, add_comm] at d
  refine ⟨_, Nat.eq_prime_pow_of_unique_prime_dvd p.succ_ne_zero ?_⟩
  intro r hr e
  by_contra c
  have c := (Nat.coprime_primes hr Nat.prime_two).2 c
  have := hm r (Nat.mem_primeFactors.2 ⟨hr, c.dvd_of_dvd_mul_left (e.trans d), h.2.ne'⟩)
    fun h => by simp [h] at c
  obtain ⟨k, hk⟩ := (Nat.prime_of_mem_primeFactors hp).odd_of_ne_two h2
  have := Nat.le_of_dvd k.succ_pos
    (c.dvd_of_dvd_mul_left (by rwa [show p + 1 = 2 * (k + 1) by omega] at e))
  have := hr.two_le
  omega
