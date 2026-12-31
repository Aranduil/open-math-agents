import OMAReductions.R_ProthPrime_infinitely_many_proth_primes_multiplier_three_R1

theorem OMA.solution : OMA.R_ProthPrime_infinitely_many_proth_primes_multiplier_three_R1.H1 := by
  intro n a hn ha
  by_contra h
  have e := pow_succ 2 n
  have : 4 ≤ 2 ^ (n + 1) := Nat.pow_le_pow_right two_pos (by omega : 2 ≤ n + 1)
  have hs := Nat.minFac_sq_le_self (by omega) h
  have hd := Nat.minFac_dvd (3 * 2 ^ (n + 1) + 1)
  have hp := Nat.minFac_prime (show 3 * 2 ^ (n + 1) + 1 ≠ 1 by omega)
  set p := (3 * 2 ^ (n + 1) + 1).minFac
  have := Fact.mk hp
  have : Fact (2 < p) := ⟨lt_of_le_of_ne hp.two_le fun e => by rw [← e] at hd; omega⟩
  obtain ⟨c, hb⟩ : ∃ c : ZMod p, c ^ 2 ^ n = -1 := ⟨ZMod.castHom hd (ZMod p) a ^ 3, by rw [← pow_mul, ← map_pow, ha, map_neg, map_one]⟩
  have := ZMod.orderOf_dvd_card_sub_one (a := c) fun h0 => by simp [h0] at hb
  rw [orderOf_eq_prime_pow (by rw [hb]; exact ZMod.neg_one_ne_one) (by rw [e, pow_mul, hb]; norm_num)] at this
  have : 2 ^ (n + 1) + 1 ≤ p := by have := Nat.le_of_dvd (Nat.sub_pos_of_lt hp.one_lt) this; omega
  nlinarith [Nat.mul_le_mul this this]
