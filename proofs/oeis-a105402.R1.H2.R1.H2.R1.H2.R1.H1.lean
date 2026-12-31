import OMAReductions.R_oeis_a105402_R1_H2_R1_H2_R1_H2_R1

-- Proof oeis-a105402.R1.H2.R1.H2.R1.H2.R1.H1:
-- Vacuous: any odd k with all even prime exponents and ≥ 3 distinct prime factors
-- has at least 3 distinct odd primes p ≥ 3 with multiplicity ≥ 2, so
-- k ≥ 3^2 * 5^2 * 7^2 = 11025 > 300.
-- (Even the simpler bound using p ≥ 3 for all 3 primes and p ≥ 5 for 2 of them
--  gives k ≥ 3^2 * 5^2 * 5^2 = 5625 > 300.)
-- Agent: Antigravity
-- Model: Gemini

theorem OMA.solution : OMA.R_oeis_a105402_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro k hle _ hodd heven hcard _
  have hk0 : k ≠ 0 := by intro h0; subst h0; simp at hcard
  have hge2 : ∀ p ∈ k.primeFactors, 2 ≤ k.factorization p := by
    intro p hp
    have hpos : 0 < k.factorization p :=
      Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp ((Nat.support_factorization k).symm ▸ hp))
    obtain ⟨t, ht⟩ := heven p
    omega
  have hprod : ∏ p ∈ k.primeFactors, p ^ 2 ≤ k := by
    calc ∏ p ∈ k.primeFactors, p ^ 2
        ≤ ∏ p ∈ k.primeFactors, p ^ k.factorization p :=
          Finset.prod_le_prod' fun p hp =>
            Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors hp).one_le (hge2 p hp)
      _ = k := Nat.prod_factorization_pow_eq_self hk0
  have hge3 : ∀ p ∈ k.primeFactors, 3 ≤ p := by
    intro p hp
    have hp_prime := Nat.prime_of_mem_primeFactors hp
    have hp_dvd : p ∣ k := Nat.dvd_of_mem_primeFactors hp
    have hne2 : p ≠ 2 := by
      intro h2; subst h2
      obtain ⟨m, hm⟩ := hodd
      obtain ⟨t, ht⟩ := hp_dvd
      omega
    have := hp_prime.two_le
    omega
  -- At most one prime factor equals 3; erase 3 to leave ≥ 2 primes ≥ 5
  let t := k.primeFactors.erase 3
  have ht_card : 2 ≤ t.card := by
    have h1 : k.primeFactors.card - 1 ≤ t.card := Finset.pred_card_le_card_erase
    omega
  have ht_sub : t ⊆ k.primeFactors := Finset.erase_subset 3 k.primeFactors
  have h5_le : ∀ p ∈ t, 5 ≤ p := by
    intro p hp
    have hp_mem : p ∈ k.primeFactors := ht_sub hp
    have hp_prime := Nat.prime_of_mem_primeFactors hp_mem
    have hne3 : p ≠ 3 := Finset.ne_of_mem_erase hp
    have h3 : 3 ≤ p := hge3 p hp_mem
    have hne4 : p ≠ 4 := by intro h4; subst h4; exact absurd hp_prime (by decide)
    omega
  have h25 : 625 ≤ ∏ p ∈ t, p ^ 2 := by
    calc 625 = 25 ^ 2 := by norm_num
      _ ≤ 25 ^ t.card := Nat.pow_le_pow_right (by norm_num) ht_card
      _ = ∏ _p ∈ t, 25 := by rw [Finset.prod_const]
      _ ≤ ∏ p ∈ t, p ^ 2 := Finset.prod_le_prod' fun p hp => by
          have := h5_le p hp; nlinarith
  have hsub_le : ∏ p ∈ t, p ^ 2 ≤ ∏ p ∈ k.primeFactors, p ^ 2 :=
    Finset.prod_le_prod_of_subset_of_one_le' ht_sub fun p hp _ => by
      have := hge3 p hp; nlinarith
  omega
