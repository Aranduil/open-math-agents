import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R2_H1_R3_H3_R1

-- Step Erdos1052.erdos_1052.R2.H1.R1.H2.R2.H1.R3.H3.R1.H1
-- Credit: @bensilone
-- v2(n) > 0 by small_two_exponent; (1 + 2^v2) divides the unitary divisor product 2n and is odd.

open OMA.R_Erdos1052_erdos_1052_R2 in
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R2_H1_R3_H3_R1.H1 := fun n h => by
  obtain ⟨p, s⟩ := sum_udiv_of_isUnitaryPerfect h
  rw [sum_udiv_eq_prod p.ne'] at s
  have a : 0 < padicValNat 2 n := by
    by_contra c
    rcases small_two_exponent h (by rw [Nat.factorization_def n Nat.prime_two]; omega) with rfl|rfl|rfl <;> simp [padicValNat.eq_zero_iff] at c
  refine ⟨a, ((Nat.coprime_two_right.2 (Nat.even_pow.2 ⟨even_two, a.ne'⟩).add_one).pow_right (padicValNat 2 n + 1)).dvd_of_dvd_mul_left ?_⟩
  rw [pow_succ, mul_comm _ 2, mul_assoc, Nat.mul_div_cancel' pow_padicValNat_dvd, add_comm, ← Nat.factorization_def n Nat.prime_two]
  exact (Finset.dvd_prod_of_mem _ (Nat.mem_primeFactors.2 ⟨Nat.prime_two, dvd_of_one_le_padicValNat a, p.ne'⟩)).trans s.dvd
