import OMAReductions.R_OeisA76495_conjecture_R2_H4_R1_H2_R2_H1_R1_H2_R1_H2_R1

open ArithmeticFunction Finset

private lemma sigma_one_prime_pow {p : ℕ} (hp : p.Prime) (e : ℕ) :
    sigma 1 (p ^ e) = ∑ i ∈ Finset.range (e + 1), p ^ i := by
  rw [ArithmeticFunction.sigma_apply, Nat.divisors_prime_pow hp, Finset.sum_map]
  simp

private lemma sum_pow_mod_two (p : ℕ) (hp : p % 2 = 1) :
    ∀ e, (∑ i ∈ Finset.range (e + 1), p ^ i) % 2 = (e + 1) % 2
  | 0 => by simp
  | e + 1 => by
    rw [Finset.sum_range_succ, Nat.add_mod, sum_pow_mod_two p hp e, Nat.pow_mod, hp, one_pow]
    omega

theorem OMA.solution : OMA.R_OeisA76495_conjecture_R2_H4_R1_H2_R2_H1_R1_H2_R1_H2_R1.H1 := by
  intro n hlo hhi _ _ hodd h4 _ _ hev2
  have hn0 : n ≠ 0 := by omega
  have hev : ∀ p ∈ n.primeFactors, Even (n.factorization p) := by
    intro p hp
    by_cases hp2 : p = 2
    · subst hp2; exact hev2
    · have hprime : p.Prime := Nat.prime_of_mem_primeFactors hp
      have hp_odd : p % 2 = 1 := by
        have := hprime.eq_two_or_odd
        omega
      set e := n.factorization p
      have hdvd : p ^ e ∣ n := Nat.ordProj_dvd n p
      have hcop : Nat.Coprime (p ^ e) (n / p ^ e) :=
        (Nat.coprime_ordCompl hprime hn0).pow_left e
      have hmul : p ^ e * (n / p ^ e) = n := Nat.mul_div_cancel' hdvd
      have hsig : sigma 1 n = sigma 1 (p ^ e) * sigma 1 (n / p ^ e) := by
        conv_lhs => rw [← hmul]
        exact ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hcop
      rw [hsig] at hodd
      have hodd_pe : Odd (sigma 1 (p ^ e)) := (Nat.odd_mul.mp hodd).1
      rw [sigma_one_prime_pow hprime e] at hodd_pe
      have hmod : (∑ i ∈ Finset.range (e + 1), p ^ i) % 2 = 1 := Nat.odd_iff.mp hodd_pe
      rw [sum_pow_mod_two p hp_odd e] at hmod
      exact Nat.even_iff.mpr (by omega)
  set k := ∏ p ∈ n.primeFactors, p ^ (n.factorization p / 2)
  have hnk : n = k ^ 2 := by
    calc n = ∏ p ∈ n.primeFactors, p ^ (n.factorization p) :=
          (Nat.prod_factorization_pow_eq_self hn0).symm
      _ = ∏ p ∈ n.primeFactors, (p ^ (n.factorization p / 2)) ^ 2 := by
          refine Finset.prod_congr rfl fun p hp => ?_
          rw [← pow_mul]
          congr 1
          have := Nat.even_iff.mp (hev p hp)
          omega
      _ = k ^ 2 := Finset.prod_pow n.primeFactors 2 _
  have hk_lo : 25 ≤ k := by nlinarith
  have hk_hi : k ≤ 34 := by nlinarith
  rw [hnk] at h4 ⊢
  interval_cases k
  · norm_num at h4
  · have h676 : (26 : ℕ) ^ 2 = 2 ^ 2 * 13 ^ 2 := by norm_num
    rw [h676, ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (by decide),
      sigma_one_prime_pow (by decide) 2, sigma_one_prime_pow (by decide) 2]
    norm_num [Finset.sum_range_succ]
  · norm_num at h4
  · have h784 : (28 : ℕ) ^ 2 = 2 ^ 4 * 7 ^ 2 := by norm_num
    rw [h784, ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (by decide),
      sigma_one_prime_pow (by decide) 4, sigma_one_prime_pow (by decide) 2]
    norm_num [Finset.sum_range_succ]
  · norm_num at h4
  · have h900 : (30 : ℕ) ^ 2 = 2 ^ 2 * (3 ^ 2 * 5 ^ 2) := by norm_num
    rw [h900, ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (by decide),
      ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (by decide),
      sigma_one_prime_pow (by decide) 2, sigma_one_prime_pow (by decide) 2,
      sigma_one_prime_pow (by decide) 2]
    norm_num [Finset.sum_range_succ]
  · norm_num at h4
  · have h1024 : (32 : ℕ) ^ 2 = 2 ^ 10 := by norm_num
    rw [h1024, sigma_one_prime_pow (by decide) 10]
    norm_num [Finset.sum_range_succ]
  · norm_num at h4
  · have h1156 : (34 : ℕ) ^ 2 = 2 ^ 2 * 17 ^ 2 := by norm_num
    rw [h1156, ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (by decide),
      sigma_one_prime_pow (by decide) 2, sigma_one_prime_pow (by decide) 2]
    norm_num [Finset.sum_range_succ]
