import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R2_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R2_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1.H1 := by
  intro c q d h150 h300 _ hodd hsq hpf _ _ _ _ hq3 _ hd6 hord
  exfalso
  have hq_mem : q ∈ c.primeFactors := by
    rw [hpf]
    exact Finset.mem_singleton_self q
  have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors hq_mem
  have hk2 : 2 ≤ c.factorization q := hsq q hq_mem
  have hc_eq : c = q ^ c.factorization q := by
    have h1 := Nat.factorization_prod_pow_eq_self (by omega : c ≠ 0)
    rw [Finsupp.prod, Nat.support_factorization, hpf, Finset.prod_singleton] at h1
    exact h1.symm
  have hq2_le : q ^ 2 ≤ 300 := by
    calc
      q ^ 2 ≤ q ^ c.factorization q := Nat.pow_le_pow_right hq_prime.pos hk2
      _ = c := hc_eq.symm
      _ ≤ 300 := h300
  have hq_le : q ≤ 17 := by
    by_contra h
    have : 18 ≤ q := by omega
    nlinarith
  have hq_odd : Odd q := hodd.of_dvd_nat (Nat.dvd_of_mem_primeFactors hq_mem)
  have hq2 : q % 2 = 1 := Nat.odd_iff.mp hq_odd
  have hq_cases : q = 5 ∨ q = 11 ∨ q = 17 := by omega
  rcases hq_cases with rfl | rfl | rfl
  · rcases le_or_gt (c.factorization 5) 3 with h | h
    · have hpow : 5 ^ c.factorization 5 ≤ 5 ^ 3 := Nat.pow_le_pow_right (by decide) h
      omega
    · have hpow : 5 ^ 4 ≤ 5 ^ c.factorization 5 := Nat.pow_le_pow_right (by decide) h
      omega
  · rcases le_or_gt (c.factorization 11) 2 with h | h
    · have hpow : 11 ^ c.factorization 11 ≤ 11 ^ 2 := Nat.pow_le_pow_right (by decide) h
      omega
    · have hpow : 11 ^ 3 ≤ 11 ^ c.factorization 11 := Nat.pow_le_pow_right (by decide) h
      omega
  · have h4 : (4 : ZMod 17) ^ 4 = 1 := by decide
    have hdvd : d ∣ 4 := by
      rw [← hord]
      exact orderOf_dvd_of_pow_eq_one h4
    have hd_le : d ≤ 4 := Nat.le_of_dvd (by decide) hdvd
    omega
