import OMAReductions.R_OeisA17666_conjecture_R1_H2_R3_H2_R1_H2_R1_H2_R1

/-!
Vacuous proof of H1: any positive integer with at least 16 distinct prime factors
is at least 2 ^ 10 = 1024 > 600, contradicting n ≤ 600.
-/

open scoped BigOperators

theorem OMA.solution : OMA.R_OeisA17666_conjecture_R1_H2_R3_H2_R1_H2_R1_H2_R1.H1 := by
  intro n _ h300 h600 _ _ _ _ hcard _
  have hle : 2 ^ 10 ≤ n := by
    calc
      2 ^ 10 ≤ 2 ^ n.primeFactors.card :=
        Nat.pow_le_pow_right (by omega) (by omega)
      _ = ∏ _p ∈ n.primeFactors, 2 := (Finset.prod_const 2).symm
      _ ≤ ∏ p ∈ n.primeFactors, p :=
        Finset.prod_le_prod' fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le
      _ ≤ n := Nat.le_of_dvd (by omega) (Nat.prod_primeFactors_dvd n)
  omega
