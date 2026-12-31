import OMAReductions.R_oeis_a386424_R1_H1_R1_H3_R1_H2_R1_H2_R1

theorem OMA.solution : OMA.R_oeis_a386424_R1_H1_R1_H3_R1_H2_R1_H2_R1.H1 := by
  intro w k _ hw _ hw1 _ _ _ _ _ hcard
  have hpow : 2 ^ w.primeFactors.card ≤ ∏ p ∈ w.primeFactors, p := by
    calc 2 ^ w.primeFactors.card
        = ∏ _p ∈ w.primeFactors, 2 := by simp
      _ ≤ ∏ p ∈ w.primeFactors, p :=
        Finset.prod_le_prod' fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le
  have hprod : ∏ p ∈ w.primeFactors, p ≤ w :=
    Nat.le_of_dvd (by omega) (Nat.prod_primeFactors_dvd w)
  have h11 : 2 ^ 11 ≤ 2 ^ w.primeFactors.card :=
    Nat.pow_le_pow_right (by omega) (by omega)
  omega
