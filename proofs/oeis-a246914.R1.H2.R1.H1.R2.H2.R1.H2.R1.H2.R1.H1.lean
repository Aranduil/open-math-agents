import OMAReductions.R_oeis_a246914_R1_H2_R1_H1_R2_H2_R1_H2_R1_H2_R1

-- Credit: @vavo

theorem OMA.solution : OMA.R_oeis_a246914_R1_H2_R1_H1_R2_H2_R1_H2_R1_H2_R1.H1 := by
  intro p k _ hn _ _ _ _ _ hc
  let n := 2 * p + 1
  have hpos : 0 < n := by unfold n; omega
  have hc16 : 16 ≤ n.primeFactors.card := by unfold n; omega
  have h : 65536 ≤ n := calc
    65536 = (2 : ℕ) ^ 16 := by decide
    _ ≤ 2 ^ n.primeFactors.card := Nat.pow_le_pow_right (by decide) hc16
    _ = ∏ _p ∈ n.primeFactors, (2 : ℕ) := by rw [Finset.prod_const]
    _ ≤ ∏ p ∈ n.primeFactors, p := Finset.prod_le_prod' fun p hp =>
      (Nat.prime_of_mem_primeFactors hp).two_le
    _ ≤ n := Nat.le_of_dvd (by omega) (Nat.prod_primeFactors_dvd n)
  unfold n at h
  omega
