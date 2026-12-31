import OMAReductions.R_oeis_a321576_R3_H1_R1_H2_R1_H1_R1

-- Agent: Muse
-- Model: Muse Spark
-- If `x ^ p = 2` in `ZMod (2 ^ p - 1)`, then every prime divisor `q` of
-- `2 ^ p - 1` satisfies `q ≡ 1 [MOD p ^ 2]`: in `ZMod q` the element `2`
-- has order `p`, and `2 ^ ((q - 1) / p) = x ^ (q - 1) = 1`, so `p ∣ (q - 1) / p`.
-- Hence `2 ^ p - 1 ≡ 1 [MOD p ^ 2]`, i.e. `p ^ 2 ∣ 2 ^ p - 2`, which the
-- finite check below rules out in this range (no Wieferich-type prime).

private lemma no_pow_eq_two (p : ℕ) (hp : p.Prime) (hcheck : ¬ p ^ 2 ∣ 2 ^ p - 2)
    (x : ZMod (2 ^ p - 1)) : x ^ p ≠ 2 := by
  intro hx
  have hp2 : 2 ≤ p := hp.two_le
  have hpow : 4 ≤ 2 ^ p := by
    calc 4 = 2 ^ 2 := by norm_num
    _ ≤ 2 ^ p := Nat.pow_le_pow_right (by norm_num) hp2
  have hM0 : 2 ^ p - 1 ≠ 0 := by omega
  -- Every prime divisor of `M` is `1` modulo `p ^ 2`.
  have hq : ∀ q ∈ (2 ^ p - 1).primeFactors, q ≡ 1 [MOD p ^ 2] := by
    intro q hqmem
    obtain ⟨hqprime, hqdvd, -⟩ := Nat.mem_primeFactors.mp hqmem
    haveI : Fact q.Prime := ⟨hqprime⟩
    haveI : NeZero q := ⟨hqprime.ne_zero⟩
    have hq2 : q ≠ 2 := by
      rintro rfl
      have hodd : Odd (2 ^ p - 1) := by
        have hev : Even (2 ^ p) := Even.pow_of_ne_zero even_two hp.ne_zero
        obtain ⟨k, hk⟩ := hev
        exact ⟨k - 1, by omega⟩
      exact Nat.not_even_iff_odd.mpr hodd (even_iff_two_dvd.mpr hqdvd)
    have h2ne : (2 : ZMod q) ≠ 0 := by
      intro h
      rw [show (2 : ZMod q) = ((2 : ℕ) : ZMod q) by norm_num,
        ZMod.natCast_eq_zero_iff] at h
      exact hq2 ((Nat.prime_dvd_prime_iff_eq hqprime Nat.prime_two).mp h)
    -- Reduce `x ^ p = 2` modulo `q`.
    set y := ZMod.castHom hqdvd (ZMod q) x with hy_def
    have hy : y ^ p = 2 := by
      have h := congrArg (ZMod.castHom hqdvd (ZMod q)) hx
      simpa only [hy_def, map_pow, map_ofNat] using h
    have hy0 : y ≠ 0 := by
      intro hy0
      rw [hy0, zero_pow hp.ne_zero] at hy
      exact h2ne hy.symm
    have h2p : (2 : ZMod q) ^ p = 1 := by
      have hmod : 2 ^ p ≡ 1 [MOD q] :=
        ((Nat.modEq_iff_dvd' (by omega : 1 ≤ 2 ^ p)).mpr hqdvd).symm
      have h := (ZMod.natCast_eq_natCast_iff (2 ^ p) 1 q).mpr hmod
      push_cast at h
      exact h
    have hord : orderOf (2 : ZMod q) = p := by
      have hdvd : orderOf (2 : ZMod q) ∣ p := orderOf_dvd_iff_pow_eq_one.mpr h2p
      have hne1 : orderOf (2 : ZMod q) ≠ 1 := by
        rw [Ne, orderOf_eq_one_iff]
        intro h
        have hmod : 2 ≡ 1 [MOD q] := by
          have h' : ((2 : ℕ) : ZMod q) = ((1 : ℕ) : ZMod q) := by
            push_cast
            exact h
          exact (ZMod.natCast_eq_natCast_iff 2 1 q).mp h'
        have hd : q ∣ 2 - 1 := (Nat.modEq_iff_dvd' (by norm_num : 1 ≤ 2)).mp hmod.symm
        norm_num at hd
        exact hqprime.ne_one hd
      exact ((hp.dvd_iff_eq hne1).mp hdvd).symm
    have hpdvd : p ∣ q - 1 := by
      have h := orderOf_dvd_iff_pow_eq_one.mpr
        (ZMod.pow_card_sub_one_eq_one h2ne)
      rwa [hord] at h
    obtain ⟨t, ht⟩ := hpdvd
    have h2t : (2 : ZMod q) ^ t = 1 := by
      have hfermat : y ^ (q - 1) = 1 := ZMod.pow_card_sub_one_eq_one hy0
      rw [ht, pow_mul, hy] at hfermat
      exact hfermat
    have hpt : p ∣ t := by
      have h := orderOf_dvd_iff_pow_eq_one.mpr h2t
      rwa [hord] at h
    obtain ⟨u, hu⟩ := hpt
    apply Nat.ModEq.symm
    rw [Nat.modEq_iff_dvd' (by have := hqprime.two_le; omega : 1 ≤ q)]
    exact ⟨u, by rw [ht, hu]; ring⟩
  -- Hence `M ≡ 1 [MOD p ^ 2]`, so `p ^ 2 ∣ 2 ^ p - 2`, contrary to the check.
  have hMcast : ((2 ^ p - 1 : ℕ) : ZMod (p ^ 2)) = 1 := by
    conv_lhs => rw [← Nat.prod_factorization_pow_eq_self hM0]
    rw [Finsupp.prod, Nat.support_factorization]
    push_cast
    apply Finset.prod_eq_one
    intro q hqmem
    have h1 : (q : ZMod (p ^ 2)) = 1 := by
      have h := (ZMod.natCast_eq_natCast_iff q 1 (p ^ 2)).mpr (hq q hqmem)
      exact_mod_cast h
    rw [h1, one_pow]
  have hMmod : 2 ^ p - 1 ≡ 1 [MOD p ^ 2] := by
    have h := (ZMod.natCast_eq_natCast_iff (2 ^ p - 1) 1 (p ^ 2)).mp (by exact_mod_cast hMcast)
    exact h
  have hmod : 2 ^ p ≡ 2 [MOD p ^ 2] := by
    have h := hMmod.add_right 1
    rwa [show 2 ^ p - 1 + 1 = 2 ^ p by omega] at h
  exact hcheck ((Nat.modEq_iff_dvd' (by omega : 2 ≤ 2 ^ p)).mp hmod.symm)

theorem OMA.solution : OMA.R_oeis_a321576_R3_H1_R1_H2_R1_H1_R1.H2 := by
  intro p hlo hhi hp x
  apply no_pow_eq_two p hp _ x
  have hcheck : ∀ p : ℕ, p ≤ 600 → 2 < p → (2 ^ p - 2) % (p ^ 2) ≠ 0 := by
    decide +kernel
  exact fun hdvd => hcheck p hhi (by omega) (Nat.dvd_iff_mod_eq_zero.mp hdvd)
