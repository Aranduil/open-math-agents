import OMAReductions.R_OeisA17666_conjecture_R1_H2_R3_H2_R1_H1_R1_H2_R1

theorem OMA.solution : OMA.R_OeisA17666_conjecture_R1_H2_R3_H2_R1_H1_R1_H2_R1.H1 := by
  intro n k _ hle hn _ _ _ hcard _
  exfalso
  have hprod : 2 ^ n.primeFactors.card ≤ ∏ p ∈ n.primeFactors, p := by
    calc
      2 ^ n.primeFactors.card = ∏ _p ∈ n.primeFactors, 2 := by simp
      _ ≤ ∏ p ∈ n.primeFactors, p :=
        Finset.prod_le_prod (fun _ _ => Nat.zero_le _) (fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le)
  have hdiv : (∏ p ∈ n.primeFactors, p) ≤ n :=
    Nat.le_of_dvd (by omega) (Nat.prod_primeFactors_dvd n)
  have hpow : 2 ^ 16 ≤ 2 ^ n.primeFactors.card :=
    Nat.pow_le_pow_right (by norm_num) hcard
  norm_num at hpow
  omega
