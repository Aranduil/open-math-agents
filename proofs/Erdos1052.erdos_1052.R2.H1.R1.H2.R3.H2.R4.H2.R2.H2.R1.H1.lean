import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R3_H2_R4_H2_R2_H2_R1
import Mathlib
-- Step Erdos1052.erdos_1052.R2.H1.R1.H1.R2.H1.R1.H1.R1.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R2.H1.R1.H1.R2.H1.R1.H1.R1
-- Credit: @weed1231
-- Uses the merged unitary divisor-sum lemmas sum_udiv_of_isUnitaryPerfect, sum_udiv_eq_prod and
-- prod_primeFactors_pow_self of reduction Erdos1052.erdos_1052.R2 (credit: adammcarter); the argument repeats our earlier
-- proof of Erdos1052.erdos_1052.R1.H2.R1.H1.R4.H2.R1.H1.

open OMA.R_Erdos1052_erdos_1052_R2 in
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R3_H2_R4_H2_R2_H2_R1.H1 := by
  intro n hn
  obtain ⟨h0, hs⟩ := sum_udiv_of_isUnitaryPerfect hn
  rw [sum_udiv_eq_prod h0.ne'] at hs
  rw [← Nat.factorization_def n Nat.prime_two]
  have ha : 0 < n.factorization 2 := by
    by_contra h
    rcases small_two_exponent hn (by omega) with rfl | rfl | rfl <;>
      norm_num [Nat.factorization_eq_zero_iff] at h
  refine ⟨ha, (Nat.Coprime.pow_right (n.factorization 2 + 1) (Nat.coprime_two_right.2
    (Nat.even_pow.2 ⟨even_two, ha.ne'⟩).add_one)).dvd_of_dvd_mul_left ?_⟩
  rw [pow_succ', mul_assoc, Nat.mul_div_cancel' (Nat.ordProj_dvd n 2), ← hs, add_comm]
  exact Finset.dvd_prod_of_mem _ (Nat.mem_primeFactors.2 ⟨Nat.prime_two,
    (Nat.prime_two.dvd_iff_one_le_factorization h0.ne').2 ha, h0.ne'⟩)
