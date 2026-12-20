import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R3_H3_R1_H1_R1_H2_R41

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R3_H3_R1_H1_R1_H2_R41.H3 := by
  intro n P h hP hm
  have p := Nat.prime_of_mem_primeFactors hP
  obtain ⟨r, hr, d⟩ := (p.prime.dvd_finsetProd_iff fun r => 1 + r ^ n.factorization r).1 (by
    rw [OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul h]
    exact (Nat.dvd_of_mem_primeFactors hP).mul_left 2)
  by_cases e : r = 2
  · subst e
    exact .inl (by simpa only [Nat.factorization_def n Nat.prime_two, add_comm 1] using d)
  · refine .inr ⟨r, hr, e, ?_, d⟩
    by_contra s
    have q := Nat.prime_of_mem_primeFactors hr
    have := q.factorization_pos_of_dvd h.2.ne' (Nat.dvd_of_mem_primeFactors hr)
    rw [show n.factorization r = 1 by omega, pow_one] at d
    obtain ⟨k, hk⟩ := q.odd_of_ne_two e
    have := hm r hr
    have := q.two_le
    rw [show 1 + r = 2 * (k + 1) by omega] at d
    obtain t | t := p.dvd_mul.1 d <;> have := Nat.le_of_dvd (by simp) t <;> omega
