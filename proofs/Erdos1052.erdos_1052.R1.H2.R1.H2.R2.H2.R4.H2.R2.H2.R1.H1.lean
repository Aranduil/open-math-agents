import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R2_H2_R4_H2_R2_H2_R1

-- Step Erdos1052.erdos_1052.R1.H2.R1.H2.R2.H2.R4.H2.R2.H2.R1.H1
-- Credit: @bensilone
-- v2(n) > 0: an odd one has at most one prime (card_odd_primeFactors_le); (1 + 2^v2) divides the unitary divisor product 2n and is odd.

open OMA.R_Erdos1052_erdos_1052_R1 in
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R2_H2_R4_H2_R2_H2_R1.H1 := fun n h => by
  obtain ⟨p, s⟩ := sum_udiv_of_isUnitaryPerfect h
  rw [sum_udiv_eq_prod p.ne'] at s
  have a : 0 < padicValNat 2 n := by
    by_contra c
    have o : ¬2 ∣ n := fun d => c (one_le_padicValNat_of_dvd p.ne' d)
    have k := card_odd_primeFactors_le h
    rw [Finset.filter_true_of_mem fun q m => show q ≠ 2 from fun e => o (e ▸ Nat.dvd_of_mem_primeFactors m)] at k
    obtain ⟨q, u⟩ := (Finset.card_le_one_iff_subset_singleton (s := n.primeFactors)).1 (by omega)
    have t := prod_primeFactors_pow_self p.ne'
    rcases Finset.subset_singleton_iff.1 u with e | e <;> rw [e] at s t <;> simp at s t
    · omega
    obtain rfl : n = 1 := by omega
    simp at e
  refine ⟨a, ((Nat.coprime_two_right.2 (Nat.even_pow.2 ⟨even_two, a.ne'⟩).add_one).pow_right (padicValNat 2 n + 1)).dvd_of_dvd_mul_left ?_⟩
  rw [pow_succ, mul_comm _ 2, mul_assoc, Nat.mul_div_cancel' pow_padicValNat_dvd, add_comm, ← Nat.factorization_def n Nat.prime_two]
  exact (Finset.dvd_prod_of_mem _ (Nat.mem_primeFactors.2 ⟨Nat.prime_two, dvd_of_one_le_padicValNat a, p.ne'⟩)).trans s.dvd
