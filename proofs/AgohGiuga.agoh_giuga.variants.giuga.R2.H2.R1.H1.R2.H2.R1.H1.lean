import OMAReductions.R_AgohGiuga_agoh_giuga_variants_giuga_R2_H2_R1_H1_R2_H2_R1

-- Vacuous for a size reason: the hypotheses ask for n <= 300 with at least 106 DISTINCT prime
-- factors. The distinct primes of n multiply to a divisor of n and each is at least 2, so
-- 2 ^ card <= n. Hence 2 ^ 106 <= n <= 300, which is absurd.

set_option maxHeartbeats 400000 in
theorem OMA.solution : OMA.R_AgohGiuga_agoh_giuga_variants_giuga_R2_H2_R1_H1_R2_H2_R1.H1 := by
  intro n
  intros
  exfalso
  have hn : n ≤ 300 := by assumption
  have hcard : 106 ≤ n.primeFactors.card := by assumption
  have hn0 : 0 < n := by
    rcases Nat.eq_zero_or_pos n with rfl | h
    · simp at hcard
    · exact h
  have hprod : (∏ p ∈ n.primeFactors, p) ≤ n :=
    Nat.le_of_dvd hn0 (Nat.prod_primeFactors_dvd n)
  have hpow : 2 ^ n.primeFactors.card ≤ ∏ p ∈ n.primeFactors, p := by
    calc 2 ^ n.primeFactors.card = ∏ _p ∈ n.primeFactors, 2 := by
          simp [Finset.prod_const]
      _ ≤ ∏ p ∈ n.primeFactors, p :=
          Finset.prod_le_prod' fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le
  have hbig : (2 : ℕ) ^ 106 ≤ 2 ^ n.primeFactors.card :=
    Nat.pow_le_pow_right (by norm_num) hcard
  have hfin : (2 : ℕ) ^ 106 ≤ 300 := le_trans hbig (le_trans hpow (le_trans hprod hn))
  norm_num at hfin
