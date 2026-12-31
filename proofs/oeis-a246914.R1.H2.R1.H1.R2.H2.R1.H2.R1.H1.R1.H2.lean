import OMAReductions.R_oeis_a246914_R1_H2_R1_H1_R2_H2_R1_H2_R1_H1_R1

theorem OMA.solution : OMA.R_oeis_a246914_R1_H2_R1_H1_R2_H2_R1_H2_R1_H1_R1.H2 := by
  intro p k _ hp _ _ _ _ _ hcard
  have hle : 2 ^ 10 ≤ 2 * p + 1 := calc
    2 ^ 10 ≤ 2 ^ (2 * p + 1).primeFactors.card := Nat.pow_le_pow_right (by omega) (by omega)
    _ = ∏ _q ∈ (2 * p + 1).primeFactors, 2 := (Finset.prod_const 2).symm
    _ ≤ ∏ q ∈ (2 * p + 1).primeFactors, q :=
      Finset.prod_le_prod' fun q hq => (Nat.prime_of_mem_primeFactors hq).two_le
    _ ≤ 2 * p + 1 := Nat.le_of_dvd (by omega) (Nat.prod_primeFactors_dvd (2 * p + 1))
  have hbig : 601 < 2 ^ 10 := by decide
  omega
