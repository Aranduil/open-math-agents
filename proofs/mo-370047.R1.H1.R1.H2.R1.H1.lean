import OMAReductions.R_mo_370047_R1_H1_R1_H2_R1

-- Credit: @vavo

open ArithmeticFunction

private lemma primeSum {p : ℕ} (hp : p.Prime) : sigma 1 p = p + 1 := by
  simpa [Finset.sum_range_succ, Nat.add_comm] using
    (sigma_one_apply_prime_pow (i := 1) hp)

theorem OMA.solution : OMA.R_mo_370047_R1_H1_R1_H2_R1.H1 := by
  rintro x q α s lo hi odd _ ⟨r, rfl⟩
  have hr : 18 ≤ r := by nlinarith
  have hu : r ≤ 24 := by nlinarith
  obtain ⟨k,hk⟩ := odd
  interval_cases r <;> try omega
  · intros
    have h : sigma 1 (19^4) = 137561 := by
      rw [sigma_one_apply_prime_pow (by decide : Nat.Prime 19)]
      decide
    rw [show (19 * 19 : ℕ) = 19^2 by decide, show ((19:ℕ)^2)^2 = 19^4 by decide]
    rw [h, show 137561 = 151 * 911 by decide,
        isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 151 911),
        primeSum (by norm_num : Nat.Prime 151), primeSum (by norm_num : Nat.Prime 911),
        sigma_one_apply_prime_pow (by decide : Nat.Prime 19)]
    decide
  · intros
    have h : sigma 1 (3^4 * 7^4) = 338921 := by
      rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime (3^4) (7^4)),
          sigma_one_apply_prime_pow (by decide : Nat.Prime 3),
          sigma_one_apply_prime_pow (by decide : Nat.Prime 7)]
      decide
    rw [show (21 * 21 : ℕ) = 441 by decide, show (441:ℕ)^2 = 3^4 * 7^4 by decide]
    rw [h, show 338921 = 11^2 * 2801 by decide,
        isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime (11^2) 2801),
        primeSum (by norm_num : Nat.Prime 2801),
        sigma_one_apply_prime_pow (by decide : Nat.Prime 11),
        sigma_one_apply 441]
    decide +kernel
  · intros
    have h : sigma 1 (23^4) = 292561 := by
      rw [sigma_one_apply_prime_pow (by decide : Nat.Prime 23)]
      decide
    rw [show (23 * 23 : ℕ) = 23^2 by decide, show ((23:ℕ)^2)^2 = 23^4 by decide]
    rw [h, primeSum (by norm_num : Nat.Prime 292561),
        sigma_one_apply_prime_pow (by decide : Nat.Prime 23)]
    decide
