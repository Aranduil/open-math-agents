import OMAReductions.R_OeisA56777_comesFromPrimeQuadruple_of_a_R2_H1_R1_H3_R1_H2_R1_H2_R1

-- Credit: @chelindos-eng

theorem OMA.solution : OMA.R_OeisA56777_comesFromPrimeQuadruple_of_a_R2_H1_R1_H3_R1_H2_R1_H2_R1.H1 := by
  intro n p q a hlo hhi _ hA hcard _ _ _ _ _ hp hq hpq hp4 hq4 ha hn
  have hpa_le : p ^ 3 ≤ p ^ a := Nat.pow_le_pow_right hp.pos ha
  have hp3_le : p = 3 := by
    by_contra hne
    have hp7 : 7 ≤ p := by omega
    have hq11 : 11 ≤ q := by omega
    have hmul : 7 ^ 3 * 11 ≤ p ^ a * q :=
      Nat.mul_le_mul ((Nat.pow_le_pow_left hp7 3).trans hpa_le) hq11
    omega
  subst hp3_le
  have hq7 : 7 ≤ q := by omega
  have ha_le : a ≤ 4 := by
    by_contra hgt
    have ha5 : 5 ≤ a := by omega
    have hpow : 3 ^ 5 ≤ 3 ^ a := Nat.pow_le_pow_right (by norm_num) ha5
    have hmul : 3 ^ 5 * 7 ≤ 3 ^ a * q := Nat.mul_le_mul hpow hq7
    omega
  have ha_cases : a = 3 ∨ a = 4 := by omega
  rcases ha_cases with rfl | rfl
  · have hq_bounds : 12 ≤ q ∧ q ≤ 22 := by omega
    have hq_cases : q = 15 ∨ q = 19 := by omega
    rcases hq_cases with rfl | rfl
    · norm_num at hq
    · have hn513 : n = 513 := by omega
      subst hn513
      have htot := hA.2.2.1
      have h513 : (513 : ℕ).totient = 324 := by
        have hfac : (513 : ℕ) = 3 ^ 3 * 19 := by norm_num
        rw [hfac, Nat.totient_mul (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num),
          Nat.totient_prime (by norm_num)]
        norm_num
      have h525 : (513 + 12 : ℕ).totient = 240 := by
        have hfac : (513 + 12 : ℕ) = 3 * (5 ^ 2 * 7) := by norm_num
        rw [hfac, Nat.totient_mul (by norm_num), Nat.totient_mul (by norm_num),
          Nat.totient_prime (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num),
          Nat.totient_prime (by norm_num)]
        norm_num
      omega
  · have hq_eq : q = 7 := by omega
    subst hq_eq
    have hn567 : n = 567 := by omega
    subst hn567
    have h579 : (567 + 12 : ℕ) = 3 * 193 := by norm_num
    have hp3 : Nat.Prime 3 := by norm_num
    have hp193 : Nat.Prime 193 := by norm_num
    have hpf_le : (567 + 12 : ℕ).primeFactors.card ≤ 2 := by
      rw [h579, Nat.primeFactors_mul (by norm_num) (by norm_num), hp3.primeFactors,
        hp193.primeFactors]
      exact (Finset.card_union_le {3} {193}).trans (by norm_num)
    omega
