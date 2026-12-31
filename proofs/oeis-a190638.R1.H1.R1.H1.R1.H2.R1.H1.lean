import OMAReductions.R_oeis_a190638_R1_H1_R1_H1_R1_H2_R1

-- Proof oeis-a190638.R1.H1.R1.H1.R1.H2.R1.H1:
-- Vacuous: among odd non-squarefree m ≤ 300 with ¬3∣m, m.primeFactors.card = 2,
-- m % 4 = 3, m % 5 ≠ 1, m % 7 ≠ 6, only m = 175 (5^2 * 7) and m = 275 (5^2 * 11) exist.
--   For m = 175, M = 1049 is prime with M % 8 = 1, so 2^(3*m*M) ≡ 2 ≢ -1 (mod 1049).
--   For m = 275, M = 1649, and 2^(3*m*M) ≡ 512 ≢ -1 (mod 1649).
-- Agent: Antigravity
-- Model: Gemini

private def powModAux (m : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 1
  | fuel + 1, b, n =>
    if n = 0 then 1
    else
      let half := powModAux m fuel ((b * b) % m) (n / 2)
      if n % 2 = 1 then (b * half) % m else half

private lemma powModAux_spec (m : ℕ) :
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
      have ih := powModAux_spec m fuel ((b * b) % m) (n / 2) hlt
      have hmod : (((b * b) % m : ℕ) : ZMod m) = (b : ZMod m) * (b : ZMod m) := by
        rw [ZMod.natCast_mod]; push_cast; rfl
      by_cases h1 : n % 2 = 1
      · simp only [h1, ↓reduceIte]
        rw [ZMod.natCast_mod, Nat.cast_mul, ih, hmod, ← sq, ← pow_mul, ← pow_succ']
        congr 1; omega
      · simp only [h1, ↓reduceIte]
        rw [ih, hmod, ← sq, ← pow_mul]
        congr 1; omega

private lemma zmod_ne_neg_one_of_nat {M r : ℕ} (hM : 1 ≤ M) (h : ¬ r ≡ M - 1 [MOD M]) :
    (r : ZMod M) ≠ -1 := by
  intro heq
  have hneg : ((M - 1 : ℕ) : ZMod M) = -1 := by
    rw [Nat.cast_sub hM, ZMod.natCast_self, Nat.cast_one, zero_sub]
  rw [← hneg] at heq
  exact h ((ZMod.natCast_eq_natCast_iff r (M - 1) M).mp heq)

private lemma mem_175_275 {m : ℕ} (hle : m ≤ 300) (h3 : ¬ 3 ∣ m) (hcard : m.primeFactors.card = 2)
    (hnsq : ¬ Squarefree m) (hodd : Odd m) (h4 : m % 4 = 3) :
    m = 175 ∨ m = 275 := by
  have hm0 : m ≠ 0 := by intro h0; subst h0; simp at hcard
  obtain ⟨p, q, hpq, hpair⟩ := Finset.card_eq_two.mp hcard
  have hp_mem : p ∈ m.primeFactors := by rw [hpair]; simp
  have hq_mem : q ∈ m.primeFactors := by rw [hpair]; simp
  have hp : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
  have hq : q.Prime := Nat.prime_of_mem_primeFactors hq_mem
  have hsup : m.factorization.support = m.primeFactors := Nat.support_factorization m
  have hpos : ∀ r ∈ m.primeFactors, 1 ≤ m.factorization r := fun r hr =>
    Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (hsup ▸ hr))
  have hprod : p ^ m.factorization p * q ^ m.factorization q = m := by
    have h : ∏ r ∈ m.primeFactors, r ^ m.factorization r = m :=
      Nat.prod_factorization_pow_eq_self hm0
    rwa [hpair, Finset.prod_pair hpq] at h
  have hge5 : ∀ r ∈ m.primeFactors, 5 ≤ r := by
    intro r hr
    have hrp := Nat.prime_of_mem_primeFactors hr
    have hrd := Nat.dvd_of_mem_primeFactors hr
    have hne2 : r ≠ 2 := by intro h2; subst h2; obtain ⟨k, hk⟩ := hodd; obtain ⟨t, ht⟩ := hrd; omega
    have hne3 : r ≠ 3 := by intro h3'; subst h3'; exact h3 hrd
    have hne4 : r ≠ 4 := by intro h4'; subst h4'; exact absurd hrp (by decide)
    have := hrp.two_le; omega
  have hp5 : 5 ≤ p := hge5 p hp_mem
  have hq5 : 5 ≤ q := hge5 q hq_mem
  have ha1 : 1 ≤ m.factorization p := hpos p hp_mem
  have hb1 : 1 ≤ m.factorization q := hpos q hq_mem
  have hmax2 : 2 ≤ m.factorization p ∨ 2 ≤ m.factorization q := by
    by_contra hlt
    push Not at hlt
    have ha_eq : m.factorization p = 1 := by omega
    have hb_eq : m.factorization q = 1 := by omega
    rw [ha_eq, hb_eq, pow_one, pow_one] at hprod
    apply hnsq
    rw [← hprod]
    exact Nat.squarefree_mul_iff.mpr ⟨(Nat.coprime_primes hp hq).mpr hpq, hp.squarefree, hq.squarefree⟩
  have hmain : ∀ x y : ℕ, ∀ a b : ℕ, x.Prime → y.Prime → x ≠ y → 5 ≤ x → 5 ≤ y →
      2 ≤ a → 1 ≤ b → x ^ a * y ^ b = m → m = 175 ∨ m = 275 := by
    intro x y a b hx hy hxy hx5 hy5 ha2 hb1 hmul
    have hx_sq : x ^ 2 * y ≤ 300 := by
      calc x ^ 2 * y ≤ x ^ a * y ^ b := Nat.mul_le_mul
            (Nat.pow_le_pow_right hx.one_le ha2)
            (by simpa using Nat.pow_le_pow_right hy.one_le hb1)
        _ = m := hmul
        _ ≤ 300 := hle
    have hx_le : x ≤ 7 := by
      have hx_ub : x ≤ 10 := by nlinarith
      by_contra h
      have hx11 : 11 ≤ x := by
        interval_cases x <;> exact absurd hx (by decide)
      nlinarith
    have hx_cases : x = 5 ∨ x = 7 := by
      interval_cases x <;> first | exact absurd hx (by decide) | omega
    rcases hx_cases with rfl | rfl
    · -- x = 5, 25 * y ≤ 300 → y ≤ 12, y ≥ 7
      have hy_le : y ≤ 12 := by nlinarith
      have hy_eq : y = 7 ∨ y = 11 := by
        interval_cases y <;> first | exact absurd hy (by decide) | omega
      have ha_le : a ≤ 2 := by
        by_contra h
        have h3a : 3 ≤ a := by omega
        have hy7 : 7 ≤ y := by
          rcases hy_eq with rfl | rfl <;> omega
        have : 5 ^ 3 * 7 ≤ 5 ^ a * y ^ b := Nat.mul_le_mul
          (Nat.pow_le_pow_right (by norm_num) h3a)
          (hy7.trans (by simpa using Nat.pow_le_pow_right (by omega : 1 ≤ y) hb1))
        omega
      have ha_eq : a = 2 := by omega
      have hb_le : b ≤ 1 := by
        by_contra h
        have h2b : 2 ≤ b := by omega
        have : 5 ^ 2 * 7 ^ 2 ≤ 5 ^ a * y ^ b := Nat.mul_le_mul
          (Nat.pow_le_pow_right (by norm_num) ha2)
          (Nat.pow_le_pow_left (by omega : 7 ≤ y) 2 |>.trans (Nat.pow_le_pow_right (by omega : 1 ≤ y) h2b))
        omega
      have hb_eq : b = 1 := by omega
      subst ha_eq; subst hb_eq
      rcases hy_eq with rfl | rfl
      · left; omega
      · right; omega
    · -- x = 7, 49 * y ≤ 300 → y = 5
      have hy_le : y ≤ 6 := by nlinarith
      have hy_eq : y = 5 := by
        have hne6 : y ≠ 6 := by intro h6; subst h6; exact absurd hy (by decide)
        omega
      subst hy_eq
      have ha_le : a ≤ 2 := by
        by_contra h
        have h3a : 3 ≤ a := by omega
        have : 7 ^ 3 * 5 ≤ 7 ^ a * 5 ^ b := Nat.mul_le_mul
          (Nat.pow_le_pow_right (by norm_num) h3a)
          (by simpa using Nat.pow_le_pow_right (by norm_num) hb1)
        omega
      have ha_eq : a = 2 := by omega
      have hb_le : b ≤ 1 := by
        by_contra h
        have h2b : 2 ≤ b := by omega
        have : 7 ^ 2 * 5 ^ 2 ≤ 7 ^ a * 5 ^ b := Nat.mul_le_mul
          (Nat.pow_le_pow_right (by norm_num) ha2)
          (Nat.pow_le_pow_right (by norm_num) h2b)
        omega
      have hb_eq : b = 1 := by omega
      subst ha_eq; subst hb_eq
      norm_num at hmul
      omega
  rcases hmax2 with ha2 | hb2
  · exact hmain p q _ _ hp hq hpq hp5 hq5 ha2 hb1 hprod
  · exact hmain q p _ _ hq hp hpq.symm hq5 hp5 hb2 ha1 (by rw [mul_comm]; exact hprod)

theorem OMA.solution : OMA.R_oeis_a190638_R1_H1_R1_H1_R1_H2_R1.H1 := by
  intro m hle h3 hcard hnsq hodd h4 _ _ _ hpow _
  rcases mem_175_275 hle h3 hcard hnsq hodd h4 with rfl | rfl
  · -- m = 175, M = 1049
    have h := powModAux_spec 1049 25 2 (3 * 175 * 1049) (by norm_num)
    have hval : powModAux 1049 25 2 (3 * 175 * 1049) = 2 := by rfl
    rw [hval] at h
    exact zmod_ne_neg_one_of_nat (by norm_num) (by norm_num [Nat.ModEq]) (h.trans hpow)
  · -- m = 275, M = 1649
    have h := powModAux_spec 1649 25 2 (3 * 275 * 1649) (by norm_num)
    have hval : powModAux 1649 25 2 (3 * 275 * 1649) = 512 := by rfl
    rw [hval] at h
    exact zmod_ne_neg_one_of_nat (by norm_num) (by norm_num [Nat.ModEq]) (h.trans hpow)
