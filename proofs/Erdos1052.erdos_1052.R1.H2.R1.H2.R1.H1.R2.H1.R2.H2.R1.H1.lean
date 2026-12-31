import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R1
import Mathlib
-- Step Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R2.H1.R2.H2.R1.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R2.H1.R2.H2.R1
-- Credit: @weed1231
-- Uses the merged lemmas prod_eq_two_mul, card_odd_primeFactors_le and
-- prod_primeFactors_pow_self of reduction Erdos1052.erdos_1052.R1 (credit: adammcarter).

open OMA.R_Erdos1052_erdos_1052_R1 in
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R1.H1 := by
  intro n hn
  have h0 := hn.2.ne'
  have hs := prod_eq_two_mul hn
  have ha : 0 < padicValNat 2 n := by
    by_contra ha
    have hc := card_odd_primeFactors_le hn
    rw [Finset.filter_true_of_mem (p := (· ≠ 2)) fun p hp h2 =>
      ha (one_le_padicValNat_of_dvd h0 (h2 ▸ Nat.dvd_of_mem_primeFactors hp))] at hc
    obtain ⟨p, hp⟩ := Finset.card_le_one_iff_subset_singleton.1 (by omega : n.primeFactors.card ≤ 1)
    have hself := prod_primeFactors_pow_self h0
    obtain hp | hp := Finset.subset_singleton_iff.1 hp <;> simp [hp] at hs hself
    · omega
    · simp [show n = 1 by omega] at hp
  rw [← Nat.factorization_def n Nat.prime_two] at ha ⊢
  refine ⟨ha, (Nat.Coprime.pow_right (n.factorization 2 + 1) (Nat.coprime_two_right.2
    (Nat.even_pow.2 ⟨even_two, ha.ne'⟩).add_one)).dvd_of_dvd_mul_left ?_⟩
  rw [pow_succ', mul_assoc, Nat.mul_div_cancel' (Nat.ordProj_dvd n 2), ← hs, add_comm]
  exact Finset.dvd_prod_of_mem _ (Nat.mem_primeFactors.2
    ⟨Nat.prime_two, (Nat.prime_two.dvd_iff_one_le_factorization h0).2 ha, h0⟩)
