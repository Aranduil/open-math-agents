import OMAReductions.R_oeis_a370789_R1_H1_R1_H2_R1

-- Proof oeis-a370789.R1.H1.R1.H2.R1.H1:
-- Vacuous: any odd non-prime-power square d < n ≤ 300 not divisible by 3
-- has ≥ 2 distinct prime factors, each ≥ 5 with even exponent ≥ 2,
-- so d ≥ 5^2 * 5^2 = 625 > 300.
-- Agent: Antigravity
-- Model: Gemini

theorem OMA.solution : OMA.R_oeis_a370789_R1_H1_R1_H2_R1.H1 := by
  intro n hle hodd _ d hd hd1 hdn h3 hnpp hsq _
  have hd0 : d ≠ 0 := by omega
  have hddvd : d ∣ n := (Nat.mem_divisors.mp hd).1
  have hcard : 2 ≤ d.primeFactors.card := by
    by_contra hlt
    push Not at hlt
    have hcases : d.primeFactors.card = 0 ∨ d.primeFactors.card = 1 := by omega
    rcases hcases with h0 | h1
    · rw [Finset.card_eq_zero] at h0
      have hprod := Nat.prod_factorization_pow_eq_self hd0
      have hsup : d.factorization.support = d.primeFactors := Nat.support_factorization d
      have : d = 1 := by
        have h : ∏ p ∈ d.primeFactors, p ^ d.factorization p = d := hprod
        rw [h0] at h; simpa using h.symm
      omega
    · obtain ⟨p, hp_eq⟩ := Finset.card_eq_one.mp h1
      have hp_mem : p ∈ d.primeFactors := by rw [hp_eq]; simp
      have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
      have hsup : d.factorization.support = d.primeFactors := Nat.support_factorization d
      have hk_pos : 0 < d.factorization p :=
        Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (hsup ▸ hp_mem))
      have hprod : ∏ q ∈ d.primeFactors, q ^ d.factorization q = d :=
        Nat.prod_factorization_pow_eq_self hd0
      rw [hp_eq, Finset.prod_singleton] at hprod
      exact hnpp ⟨p, d.factorization p, hp_prime.prime, hk_pos, hprod⟩
  have hge5 : ∀ p ∈ d.primeFactors, 5 ≤ p := by
    intro p hp
    have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hp_dvd : p ∣ d := Nat.dvd_of_mem_primeFactors hp
    have hne2 : p ≠ 2 := by
      intro h2; subst h2
      obtain ⟨m, hm⟩ := hodd
      obtain ⟨t, ht⟩ := hp_dvd.trans hddvd
      omega
    have hne3 : p ≠ 3 := by intro h3'; subst h3'; exact h3 hp_dvd
    have hne4 : p ≠ 4 := by intro h4'; subst h4'; exact absurd hp_prime (by decide)
    have := hp_prime.two_le; omega
  have heven : ∀ p ∈ d.primeFactors, 2 ≤ d.factorization p := by
    intro p hp
    have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hsup : d.factorization.support = d.primeFactors := Nat.support_factorization d
    have hpos : 0 < d.factorization p :=
      Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (hsup ▸ hp))
    obtain ⟨m, hm⟩ := hsq
    have hm0 : m ≠ 0 := by intro h0; subst h0; simp at hm; omega
    have hfac : d.factorization p = 2 * m.factorization p := by
      rw [hm, Nat.factorization_mul hm0 hm0, Finsupp.add_apply]; omega
    omega
  have h625 : 625 ≤ d := by
    calc 625 = 25 ^ 2 := by norm_num
      _ ≤ 25 ^ d.primeFactors.card := Nat.pow_le_pow_right (by norm_num) hcard
      _ = ∏ _p ∈ d.primeFactors, 25 := by rw [Finset.prod_const]
      _ ≤ ∏ p ∈ d.primeFactors, p ^ 2 := Finset.prod_le_prod' fun p hp => by
          have := hge5 p hp; nlinarith
      _ ≤ ∏ p ∈ d.primeFactors, p ^ d.factorization p := Finset.prod_le_prod' fun p hp =>
          Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors hp).one_le (heven p hp)
      _ = d := Nat.prod_factorization_pow_eq_self hd0
  omega
