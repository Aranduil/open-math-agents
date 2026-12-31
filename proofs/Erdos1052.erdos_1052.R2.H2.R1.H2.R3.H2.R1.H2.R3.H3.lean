import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R3_H2_R1_H2_R3
import Mathlib

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R3_H2_R1_H2_R3.H3 := by
  intro n hn h
  have := (Nat.prime_two.pow_dvd_iff_le_factorization (by omega)).1 (h ▸ Finset.prod_const 2 ▸
    (Finset.prod_dvd_prod_of_dvd _ _ fun p hp => (odd_one.add_odd
      ((Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hp)).odd_of_ne_two
        (Finset.ne_of_mem_erase hp)).pow).two_dvd).trans
      (Finset.prod_dvd_prod_of_subset _ _ _ (Finset.erase_subset 2 _)))
  rwa [Nat.factorization_mul (by norm_num) hn.ne', Finsupp.add_apply,
    Nat.prime_two.factorization_self, add_comm] at this
