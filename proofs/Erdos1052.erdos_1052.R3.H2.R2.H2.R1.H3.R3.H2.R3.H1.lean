import OMAReductions.R_Erdos1052_erdos_1052_R3_H2_R2_H2_R1_H3_R3_H2_R3
import Mathlib
-- Step Erdos1052.erdos_1052.R3.H2.R2.H2.R1.H3.R3.H2.R3.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R3.H2.R2.H2.R1.H3.R3.H2.R3
-- Credit: @weed1231
-- Uses the product formula ucnt1052_formula from the merged reduction Erdos1052.erdos_1052.R3.H2.R2 (credit Salofe).

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R3_H2_R2_H2_R1_H3_R3_H2_R3.H1 := by
  intro n hn
  have key := DFunLike.congr_fun (congrArg Nat.factorization
    (OMA.R_Erdos1052_erdos_1052_R3_H2_R2.ucnt1052_formula n hn)) 2
  rw [Nat.factorization_prod fun _ _ => by positivity, Finsupp.finsetSum_apply,
    Nat.factorization_mul two_ne_zero hn.2.ne', Finsupp.add_apply,
    Nat.prime_two.factorization_self] at key
  by_cases h2 : 2 ∈ n.primeFactors
  · rw [← Finset.add_sum_erase _ _ h2, Nat.factorization_eq_zero_of_not_dvd
      (Nat.even_pow.2 ⟨even_two, (Nat.prime_two.factorization_pos_of_dvd hn.2.ne'
        (Nat.dvd_of_mem_primeFactors h2)).ne'⟩).one_add.not_two_dvd_nat] at key
    omega
  · rw [Finset.erase_eq_self.2 h2]
    omega
