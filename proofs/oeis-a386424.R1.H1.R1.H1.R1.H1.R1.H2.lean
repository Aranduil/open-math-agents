import OMAReductions.R_oeis_a386424_R1_H1_R1_H1_R1_H1_R1

theorem OMA.solution : OMA.R_oeis_a386424_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro w _ hw _ h1 _ _ hcard _
  have hle : 2 ^ 9 ≤ w := calc
    2 ^ 9 ≤ 2 ^ w.primeFactors.card := Nat.pow_le_pow_right (by omega) (by omega)
    _ = ∏ _p ∈ w.primeFactors, 2 := (Finset.prod_const 2).symm
    _ ≤ ∏ p ∈ w.primeFactors, p :=
      Finset.prod_le_prod' fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le
    _ ≤ w := Nat.le_of_dvd (by omega) (Nat.prod_primeFactors_dvd w)
  have hbig : 300 < 2 ^ 9 := by decide
  omega
