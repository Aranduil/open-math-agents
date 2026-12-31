import OMAReductions.R_OeisA76495_conjecture_R2_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

theorem OMA.solution : OMA.R_OeisA76495_conjecture_R2_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro m k hlo hm _ _ _ _ _ hcard
  have hpow : 2 ^ 11 ≤ 2 ^ m.primeFactors.card := Nat.pow_le_pow_right (by omega) (by omega)
  have h2 : 2 ^ m.primeFactors.card ≤ m.primeFactors.prod id := by
    simpa using Finset.prod_le_prod' (s := m.primeFactors) (f := fun _ => 2) (g := id)
      (fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le)
  have hdvd : m.primeFactors.prod id ≤ m := Nat.le_of_dvd (by omega) (Nat.prod_primeFactors_dvd m)
  omega
