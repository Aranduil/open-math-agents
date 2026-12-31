import OMAReductions.R_OeisA76495_conjecture_R2_H2_R1_H2_R1_H2_R1

theorem OMA.solution : OMA.R_OeisA76495_conjecture_R2_H2_R1_H2_R1_H2_R1.H1 := by
  intro n hle hodd hcard _ _
  have hpos : 0 < n := by
    rcases hodd with ⟨k, rfl⟩
    omega
  have hpow : 2 ^ 10 ≤ 2 ^ n.primeFactors.card :=
    Nat.pow_le_pow_right (by omega) hcard
  have hprod : 2 ^ n.primeFactors.card ≤ ∏ p ∈ n.primeFactors, p := by
    rw [← Finset.prod_const]
    exact Finset.prod_le_prod' fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le
  have hdvd : (∏ p ∈ n.primeFactors, p) ≤ n :=
    Nat.le_of_dvd hpos (Nat.prod_primeFactors_dvd n)
  omega
