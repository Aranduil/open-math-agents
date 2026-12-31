import OMAReductions.R_oeis_a346275_R2

-- Credit: @aren209

theorem OMA.solution : OMA.R_oeis_a346275_R2.H2 := by
  intro p n hp ho hpn hd
  have := Fact.mk hp
  have : NeZero (p - 1) := ⟨by have := hp.two_le; omega⟩
  have h2 : (2 : ZMod p) ≠ 0 := fun h => hd (by simp [(Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 ((ZMod.natCast_eq_zero_iff 2 p).1 (by simpa using h))])
  have h9 : 9 ∣ 10 ^ n - 1 := by simpa using Nat.sub_dvd_pow_sub_pow 10 1 n
  have := pow_pos (by norm_num : 0 < 10) n
  have hR : ((10 ^ n - 1) / 9 : ℕ) ≠ (0 : ZMod p) := fun h => hd (ho ▸ orderOf_dvd_of_pow_eq_one (by simpa [h] using (congrArg (Nat.cast : ℕ → ZMod p) (by omega : (10 ^ n - 1) / 9 * 9 + 1 = 10 ^ n)).symm))
  obtain ⟨i, hi, hpow⟩ := (IsPrimitiveRoot.iff_orderOf.2 ho).eq_pow_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one (div_ne_zero (neg_ne_zero.2 hR) h2))
  refine ⟨i, by omega, (ZMod.natCast_eq_zero_iff _ _).1 ?_⟩
  simp [hpow, mul_div_cancel₀ _ h2]
