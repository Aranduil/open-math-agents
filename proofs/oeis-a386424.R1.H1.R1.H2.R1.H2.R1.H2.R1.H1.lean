import OMAReductions.R_oeis_a386424_R1_H1_R1_H2_R1_H2_R1_H2_R1

/-!
A positive integer `w` with at least 179 distinct prime factors satisfies `2 ^ 11 ≤ w`,
contradicting `w ≤ 1200`.
-/

open scoped BigOperators

theorem OMA.solution : OMA.R_oeis_a386424_R1_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro w hlo hhi _ _ _ _ hcard _
  have hpow : 2 ^ 11 ≤ w := by
    calc
      2 ^ 11 ≤ 2 ^ w.primeFactors.card :=
        Nat.pow_le_pow_right (by decide) (by omega)
      _ = ∏ _p ∈ w.primeFactors, 2 := (Finset.prod_const 2).symm
      _ ≤ ∏ p ∈ w.primeFactors, p := by
        apply Finset.prod_le_prod'
        intro p hp
        exact (Nat.prime_of_mem_primeFactors hp).two_le
      _ ≤ w := Nat.le_of_dvd (by omega) (Nat.prod_primeFactors_dvd w)
  omega
