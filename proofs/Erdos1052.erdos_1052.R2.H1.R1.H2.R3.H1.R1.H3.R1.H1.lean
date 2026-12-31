import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R3_H1_R1_H3_R1
import Mathlib
-- Step Erdos1052.erdos_1052.R2.H1.R1.H2.R3.H1.R1.H3.R1.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R2.H1.R1.H2.R3.H1.R1.H3.R1
-- Credit: @weed1231
-- Shorter proof: the argument of the merged proof of the same statement in
-- proofs/Erdos1052.erdos_1052.R2.H1.R1.H1.R1.H1.R1.H1.R3.H2.R1.H1.lean (evenness from small_two_exponent of
-- reduction Erdos1052.erdos_1052.R2); credit for that argument goes to that file's authors.
-- Uses the merged lemmas sum_udiv_of_isUnitaryPerfect, sum_udiv_eq_prod and small_two_exponent of reduction Erdos1052.erdos_1052.R2 (credit: adammcarter).

open OMA.R_Erdos1052_erdos_1052_R2 in
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R3_H1_R1_H3_R1.H1 := by
  intro n hn
  obtain ⟨h0, hs⟩ := sum_udiv_of_isUnitaryPerfect hn
  rw [sum_udiv_eq_prod h0.ne'] at hs
  rw [← Nat.factorization_def n Nat.prime_two]
  have ha : 0 < n.factorization 2 := by
    by_contra h
    rcases small_two_exponent hn (by omega) with rfl | rfl | rfl <;> norm_num [Nat.factorization_eq_zero_iff] at h
  refine ⟨ha, (Nat.Coprime.pow_right (n.factorization 2 + 1) (Nat.coprime_two_right.2 (Nat.even_pow.2 ⟨even_two, ha.ne'⟩).add_one)).dvd_of_dvd_mul_left ?_⟩
  rw [pow_succ', mul_assoc, Nat.mul_div_cancel' (Nat.ordProj_dvd n 2), ← hs, add_comm]
  exact Finset.dvd_prod_of_mem _ (Nat.mem_primeFactors.2 ⟨Nat.prime_two, (Nat.prime_two.dvd_iff_one_le_factorization h0.ne').2 ha, h0.ne'⟩)
