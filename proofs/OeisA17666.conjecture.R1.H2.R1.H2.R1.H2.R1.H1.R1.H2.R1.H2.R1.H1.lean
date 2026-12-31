import OMAReductions.R_OeisA17666_conjecture_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1

-- Credit: @vavo

theorem OMA.solution : OMA.R_OeisA17666_conjecture_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro n k p m _ hn hpos hodd _ hc
  have h : 2187 ≤ n := calc
    2187 = (3 : ℕ) ^ 7 := by decide
    _ ≤ 3 ^ n.primeFactors.card := Nat.pow_le_pow_right (by decide) hc
    _ = ∏ _q ∈ n.primeFactors, (3 : ℕ) := by rw [Finset.prod_const]
    _ ≤ ∏ q ∈ n.primeFactors, q := by
      apply Finset.prod_le_prod'
      intro q hq
      have ht := (Nat.prime_of_mem_primeFactors hq).two_le
      have hd := Nat.dvd_of_mem_primeFactors hq
      by_contra! hl
      have : q = 2 := by omega
      subst q
      obtain ⟨a, ha⟩ := hodd
      omega
    _ ≤ n := Nat.le_of_dvd (by omega) (Nat.prod_primeFactors_dvd n)
  omega
