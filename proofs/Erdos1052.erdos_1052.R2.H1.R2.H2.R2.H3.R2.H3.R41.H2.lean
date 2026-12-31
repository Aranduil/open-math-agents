import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R2_H3_R2_H3_R41

open OMA.R_Erdos1052_erdos_1052_R2
open scoped BigOperators

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R2_H3_R2_H3_R41.H2 := by
  intro n p hn hpS hp2 hsmall he
  have hpn : p + 1 ∣ 2 * n := by
    rw [← (sum_udiv_of_isUnitaryPerfect hn).2, sum_udiv_eq_prod hn.2.ne']
    simpa [he, add_comm] using Finset.dvd_prod_of_mem (fun q => 1 + q ^ n.factorization q) hpS
  refine ⟨_, Nat.eq_prime_pow_of_unique_prime_dvd (by omega) fun {q} hq hqd => ?_⟩
  by_contra hq2
  have h1 := hsmall q (Nat.mem_primeFactors.2 ⟨hq, ((Nat.coprime_primes hq Nat.prime_two).2
    hq2).dvd_of_dvd_mul_left (hqd.trans hpn), hn.2.ne'⟩) hq2
  have h2 := Nat.le_of_dvd (by omega) (((Nat.coprime_primes Nat.prime_two hq).2
    (Ne.symm hq2)).mul_dvd_of_dvd_of_dvd
    ((Nat.prime_of_mem_primeFactors hpS).odd_of_ne_two hp2).add_one.two_dvd hqd)
  have := hq.two_le
  omega
