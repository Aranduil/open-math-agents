import OMAReductions.R_OeisA17666_conjecture_R1_H2_R3_H2_R1_H2_R1_H2_R1_H2_R1

theorem OMA.solution : OMA.R_OeisA17666_conjecture_R1_H2_R3_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  unfold OMA.R_OeisA17666_conjecture_R1_H2_R3_H2_R1_H2_R1_H2_R1_H2_R1.H1
  intro n k h1 h2 h3 h4 h5 h6 h7 h8
  exfalso
  have hpos : 0 < n := by omega
  have hle : (∏ p ∈ n.primeFactors, p) ≤ n := Nat.le_of_dvd hpos (Nat.prod_primeFactors_dvd n)
  have h2p : 2 ^ n.primeFactors.card ≤ ∏ p ∈ n.primeFactors, p := by
    calc 2 ^ n.primeFactors.card = ∏ _p ∈ n.primeFactors, (2 : ℕ) := by simp
    _ ≤ ∏ p ∈ n.primeFactors, p :=
      Finset.prod_le_prod (fun _ _ => by positivity) (fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le)
  have h16 : 2 ^ 16 ≤ 2 ^ n.primeFactors.card := Nat.pow_le_pow_right (by norm_num) h7
  omega
