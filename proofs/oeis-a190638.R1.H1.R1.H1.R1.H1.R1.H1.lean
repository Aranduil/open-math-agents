import OMAReductions.R_oeis_a190638_R1_H1_R1_H1_R1_H1_R1

-- Proof oeis-a190638.R1.H1.R1.H1.R1.H1.R1.H1:
-- Vacuous: no m ≤ 300 satisfies all hypotheses.
-- Only 12 odd squarefree semiprimes m = p*q ≤ 300 with ¬3∣m, m%4=3, m%5≠1, m%7≠6
-- and all prime divisors of 6*m-1 ≡ 1 or 3 (mod 8) exist:
--   {35, 95, 143, 155, 187, 203, 215, 235, 247, 259, 287, 299}.
-- For the 9 values where M = 6*m-1 is prime, M ≡ 1 (mod 8), so 2^(3*m*M) ≡ 2 ≢ -1 (mod M).
-- For the 3 composite values {35, 187, 299}, 2^(3*m*M) mod M ∈ {65, 544, 750} ≢ -1 (mod M).
-- Agent: Antigravity
-- Model: Gemini

private def powModAux (m : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 1
  | fuel + 1, b, n =>
    if n = 0 then 1
    else
      let half := powModAux m fuel ((b * b) % m) (n / 2)
      if n % 2 = 1 then (b * half) % m else half

private lemma powModAux_spec (m : ℕ) (hm : 0 < m) :
    ∀ fuel b n, n < 2 ^ fuel → (powModAux m fuel b n : ZMod m) = (b : ZMod m) ^ n
  | 0, b, n, hn => by
    have : n = 0 := by simp at hn; omega
    subst this; simp [powModAux]
  | fuel + 1, b, n, hn => by
    unfold powModAux
    by_cases h0 : n = 0
    · simp [h0]
    · simp only [h0, ↓reduceIte]
      have hlt : n / 2 < 2 ^ fuel := by
        rw [pow_succ] at hn; omega
      have ih := powModAux_spec m hm fuel ((b * b) % m) (n / 2) hlt
      have hmod : (((b * b) % m : ℕ) : ZMod m) = (b : ZMod m) * (b : ZMod m) := by
        rw [ZMod.natCast_mod]; push_cast; rfl
      by_cases h1 : n % 2 = 1
      · simp only [h1, ↓reduceIte]
        rw [ZMod.natCast_mod, Nat.cast_mul, ih, hmod, ← sq, ← pow_mul]
        rw [← pow_succ']
        congr 1; omega
      · simp only [h1, ↓reduceIte]
        rw [ih, hmod, ← sq, ← pow_mul]
        congr 1; omega

private lemma two_pow_ne_neg_one_of_prime {m : ℕ} (hM : (6 * m - 1).Prime)
    (hm : 1 ≤ m) (hmod8 : (6 * m - 1) % 8 = 1) :
    (2 : ZMod (6 * m - 1)) ^ (3 * m * (6 * m - 1)) ≠ -1 := by
  set M := 6 * m - 1 with hM_def
  have : Fact M.Prime := ⟨hM⟩
  have hMgt3 : 3 < M := by omega
  have hflt : (2 : ZMod M) ^ M = 2 := by
    have h := ZMod.pow_card (2 : ZMod M)
    exact h
  have hpow1 : (2 : ZMod M) ^ (3 * m * M) = (2 : ZMod M) ^ (3 * m) := by
    rw [mul_comm, pow_mul, hflt]
  have hhalf : 3 * m = 1 + (M - 1) / 2 := by omega
  have hsq : IsSquare (2 : ZMod M) :=
    (ZMod.exists_sq_eq_two_iff (by omega : M ≠ 2)).mpr (Or.inl hmod8)
  obtain ⟨x, hx⟩ := hsq
  have hx0 : x ≠ 0 := by
    intro h0
    have : (2 : ZMod M) = 0 := by rw [hx, h0, zero_mul]
    have hd : M ∣ 2 := (ZMod.natCast_eq_zero_iff 2 M).mp (by simpa using this)
    have := Nat.le_of_dvd (by decide) hd
    omega
  have heul : (2 : ZMod M) ^ ((M - 1) / 2) = 1 := by
    have h2 : 2 * ((M - 1) / 2) = M - 1 := by omega
    rw [hx, ← sq, ← pow_mul, h2, ZMod.pow_card_sub_one_eq_one hx0]
  rw [hpow1, hhalf, pow_add, pow_one, heul, mul_one]
  intro heq
  have h30 : (3 : ZMod M) = 0 := by
    calc (3 : ZMod M) = 2 + 1 := by norm_num
      _ = -1 + 1 := by rw [heq]
      _ = 0 := by ring
  have hd : M ∣ 3 := (ZMod.natCast_eq_zero_iff 3 M).mp (by simpa using h30)
  have := Nat.le_of_dvd (by decide) hd
  omega

private lemma mem_cand {m : ℕ} (hle : m ≤ 300) (h3 : ¬ 3 ∣ m) (hcard : m.primeFactors.card = 2)
    (hsq : Squarefree m) (hodd : Odd m) (h4 : m % 4 = 3) (h5 : m % 5 ≠ 1) (h7 : m % 7 ≠ 6)
    (hr : ∀ r : ℕ, r.Prime → r ∣ 6 * m - 1 → r % 8 = 1 ∨ r % 8 = 3) :
    m ∈ ([35, 95, 143, 155, 187, 203, 215, 235, 247, 259, 287, 299] : List ℕ) := by
  obtain ⟨p, q, hpq, hpair⟩ := Finset.card_eq_two.mp hcard
  have hp_mem : p ∈ m.primeFactors := by rw [hpair]; simp
  have hq_mem : q ∈ m.primeFactors := by rw [hpair]; simp
  have hp : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
  have hq : q.Prime := Nat.prime_of_mem_primeFactors hq_mem
  have hm0 : m ≠ 0 := by
    intro h0; subst h0; simp at hcard
  have hm_eq : m = p * q := by
    have hprod : ∏ r ∈ m.primeFactors, r ^ m.factorization r = m :=
      Nat.prod_factorization_pow_eq_self hm0
    have hsup : m.factorization.support = m.primeFactors := Nat.support_factorization m
    have hfac : ∀ r ∈ m.primeFactors, m.factorization r = 1 := by
      intro r hr'
      have hpos : 0 < m.factorization r :=
        Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (hsup ▸ hr'))
      have hle1 : m.factorization r ≤ 1 := by
        by_contra hgt
        push Not at hgt
        have hd : r * r ∣ m := by
          have := Nat.pow_dvd_pow r (show 2 ≤ m.factorization r by omega)
          rw [sq] at this
          exact this.trans (Nat.ordProj_dvd m r)
        have hunit : IsUnit r := hsq r hd
        have : r = 1 := Nat.isUnit_iff.mp hunit
        have hrp := Nat.prime_of_mem_primeFactors hr'
        exact hrp.ne_one this
      omega
    have heq : ∏ r ∈ m.primeFactors, r ^ m.factorization r = ∏ r ∈ m.primeFactors, r :=
      Finset.prod_congr rfl fun r hr' => by rw [hfac r hr', pow_one]
    rw [heq, hpair, Finset.prod_pair hpq] at hprod
    exact hprod.symm
  have hp_ne2 : p ≠ 2 := by
    intro h; subst h
    have : 2 ∣ m := ⟨q, hm_eq⟩
    obtain ⟨k, hk⟩ := hodd; omega
  have hq_ne2 : q ≠ 2 := by
    intro h; subst h
    have : 2 ∣ m := ⟨p, by rw [hm_eq, mul_comm]⟩
    obtain ⟨k, hk⟩ := hodd; omega
  have hp_ne3 : p ≠ 3 := by intro h; subst h; exact h3 ⟨q, hm_eq⟩
  have hq_ne3 : q ≠ 3 := by intro h; subst h; exact h3 ⟨p, by rw [hm_eq, mul_comm]⟩
  have hp5 : 5 ≤ p := by
    have := hp.two_le
    by_contra h; interval_cases p <;> omega
  have hq5 : 5 ≤ q := by
    have := hq.two_le
    by_contra h; interval_cases q <;> omega
  -- WLOG p < q by symmetry
  have hmain : ∀ a b : ℕ, a.Prime → b.Prime → a < b → 5 ≤ a → m = a * b →
      m ∈ ([35, 95, 143, 155, 187, 203, 215, 235, 247, 259, 287, 299] : List ℕ) := by
    intro a b ha hb hab ha5 hmab
    have ha_le : a ≤ 13 := by
      by_contra h
      have h17a : 17 ≤ a := by
        have : a ≠ 14 ∧ a ≠ 15 ∧ a ≠ 16 := by
          refine ⟨?_, ?_, ?_⟩ <;> intro he <;> subst he <;> exact absurd ha (by decide)
        omega
      have : 18 ≤ b := by omega
      nlinarith
    have ha_cases : a = 5 ∨ a = 7 ∨ a = 11 ∨ a = 13 := by
      interval_cases a <;> first | exact absurd ha (by decide) | simp_all
    -- direct case split on a ∈ {5, 7, 11, 13}
    -- Instead of brittle manual first branches, kill every pair (a, b) with a single uniform tactic
    rcases ha_cases with rfl | rfl | rfl | rfl
    · have hble : b ≤ 60 := by omega
      interval_cases b
      all_goals try exact absurd hb (by decide)
      all_goals try (subst hmab; omega)
      all_goals try (subst hmab; decide)
      · subst hmab; exact absurd (hr 13 (by norm_num) (by norm_num)) (by decide)
      · subst hmab; exact absurd (hr 29 (by norm_num) (by norm_num)) (by decide)
    · have hble : b ≤ 42 := by omega
      interval_cases b
      all_goals try exact absurd hb (by decide)
      all_goals try (subst hmab; omega)
      all_goals try (subst hmab; decide)
      · subst hmab; exact absurd (hr 23 (by norm_num) (by norm_num)) (by decide)
    · have hble : b ≤ 27 := by omega
      interval_cases b
      all_goals try exact absurd hb (by decide)
      all_goals try (subst hmab; omega)
      all_goals try (subst hmab; decide)
    · have hble : b ≤ 23 := by omega
      interval_cases b
      all_goals try exact absurd hb (by decide)
      all_goals try (subst hmab; omega)
      all_goals try (subst hmab; decide)
  rcases lt_or_gt_of_ne hpq with hlt | hgt
  · exact hmain p q hp hq hlt hp5 hm_eq
  · exact hmain q p hq hp hgt hq5 (hm_eq.trans (mul_comm p q))

private lemma zmod_ne_neg_one_of_nat {M r : ℕ} (hM : 0 < M) (h : ¬ r ≡ M - 1 [MOD M]) :
    (r : ZMod M) ≠ -1 := by
  intro heq
  have hneg : ((M - 1 : ℕ) : ZMod M) = -1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ M), ZMod.natCast_self, Nat.cast_one, zero_sub]
  rw [← hneg] at heq
  exact h ((ZMod.natCast_eq_natCast_iff r (M - 1) M).mp heq)

theorem OMA.solution : OMA.R_oeis_a190638_R1_H1_R1_H1_R1_H1_R1.H1 := by
  intro m hle h3 hcard hsq hodd h4 h5 h7 hr hpow _
  have hmem := mem_cand hle h3 hcard hsq hodd h4 h5 h7 hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · -- m = 35, M = 209
    have h := powModAux_spec 209 (by decide) 25 2 (3 * 35 * 209) (by decide)
    have hval : powModAux 209 25 2 (3 * 35 * 209) = 65 := by decide
    rw [hval] at h
    exact zmod_ne_neg_one_of_nat (by norm_num) (by norm_num [Nat.ModEq]) (h.trans hpow)
  · exact two_pow_ne_neg_one_of_prime (by norm_num) (by omega) (by decide) hpow
  · exact two_pow_ne_neg_one_of_prime (by norm_num) (by omega) (by decide) hpow
  · exact two_pow_ne_neg_one_of_prime (by norm_num) (by omega) (by decide) hpow
  · -- m = 187, M = 1121
    have h := powModAux_spec 1121 (by decide) 25 2 (3 * 187 * 1121) (by decide)
    have hval : powModAux 1121 25 2 (3 * 187 * 1121) = 544 := by decide
    rw [hval] at h
    exact zmod_ne_neg_one_of_nat (by norm_num) (by norm_num [Nat.ModEq]) (h.trans hpow)
  · exact two_pow_ne_neg_one_of_prime (by norm_num) (by omega) (by decide) hpow
  · exact two_pow_ne_neg_one_of_prime (by norm_num) (by omega) (by decide) hpow
  · exact two_pow_ne_neg_one_of_prime (by norm_num) (by omega) (by decide) hpow
  · exact two_pow_ne_neg_one_of_prime (by norm_num) (by omega) (by decide) hpow
  · exact two_pow_ne_neg_one_of_prime (by norm_num) (by omega) (by decide) hpow
  · exact two_pow_ne_neg_one_of_prime (by norm_num) (by omega) (by decide) hpow
  · -- m = 299, M = 1793
    have h := powModAux_spec 1793 (by decide) 25 2 (3 * 299 * 1793) (by decide)
    have hval : powModAux 1793 25 2 (3 * 299 * 1793) = 750 := by decide
    rw [hval] at h
    exact zmod_ne_neg_one_of_nat (by norm_num) (by norm_num [Nat.ModEq]) (h.trans hpow)
