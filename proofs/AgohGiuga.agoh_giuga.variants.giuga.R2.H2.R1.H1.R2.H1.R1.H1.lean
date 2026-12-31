import OMAReductions.R_AgohGiuga_agoh_giuga_variants_giuga_R2_H2_R1_H1_R2_H1_R1

-- Vacuous for a size reason: the hypotheses ask for n <= 300 with at least 82 distinct prime
-- factors. Since the distinct primes of n multiply to a divisor of n and each is at least 2, we get
-- 2 ^ 82 <= n <= 300, which is absurd. (The smallest number with 82 distinct prime factors is the
-- product of the first 82 primes, far beyond 300.)

set_option maxHeartbeats 400000 in
theorem OMA.solution : OMA.R_AgohGiuga_agoh_giuga_variants_giuga_R2_H2_R1_H1_R2_H1_R1.H1 := by
  intro n hn300 _ _ hodd _ _ _ _ _ hcard
  exfalso
  have hn0 : 0 < n := Nat.pos_of_ne_zero (by rintro rfl; simp at hodd)
  have hprod : (∏ p ∈ n.primeFactors, p) ≤ n :=
    Nat.le_of_dvd hn0 (Nat.prod_primeFactors_dvd n)
  have hpow : 2 ^ n.primeFactors.card ≤ ∏ p ∈ n.primeFactors, p := by
    calc 2 ^ n.primeFactors.card = ∏ _p ∈ n.primeFactors, 2 := by
          simp [Finset.prod_const]
      _ ≤ ∏ p ∈ n.primeFactors, p :=
          Finset.prod_le_prod' fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le
  have h82 : (2 : ℕ) ^ 82 ≤ 2 ^ n.primeFactors.card :=
    Nat.pow_le_pow_right (by norm_num) hcard
  have : (2 : ℕ) ^ 82 ≤ 300 := le_trans h82 (le_trans hpow (le_trans hprod hn300))
  norm_num at this
