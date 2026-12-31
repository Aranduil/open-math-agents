import OMAStatements.S_oeis_a400454

open OMA.S_oeis_a400454 ZMod in
theorem OMA.solution : type_of% @OMA.S_oeis_a400454.main := by
  intro k hk h
  have := Nat.one_lt_two_pow (by omega : k ≠ 0)
  obtain ⟨m, e⟩ := Nat.exists_eq_add_one.2 this.le
  have g : N k = 8 * (m^2 + m) + 1 := by simp [N, pow_add, e]; ring
  by_contra q
  have P := Nat.minFac_prime (by omega : N k ≠ 1)
  have d := (N k).minFac_dvd
  set p := (N k).minFac
  have := Fact.mk P
  have u := P.two_le.lt_of_ne fun h => by rw [← h] at d; omega
  have := Fact.mk u
  have hpdvd : p ∣ (2 ^ m) ^ (2 ^ (k + 1)) + 1 := by
    rw [← Int.natCast_dvd_natCast]
    simpa [pow_mul, show (N k - 1) / 4 = m * 2 ^ (k + 1) by
      rw [pow_succ 2, g, e]; ring_nf; omega] using
      (h.of_dvd (mod_cast d)).symm.dvd
  obtain ⟨t, ht⟩ := Nat.pow_pow_add_primeFactors_one_lt P u.ne' hpdvd
  have ht0 : t ≠ 0 := by
    rintro rfl
    apply P.ne_one
    simpa using ht
  rw [pow_succ, pow_succ, e] at ht
  nlinarith [Nat.minFac_sq_le_self (by omega) q,
    Nat.mul_le_mul_left (4 * (m + 1)) (by omega : 1 ≤ t)]
