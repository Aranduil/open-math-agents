import OMAReductions.R_wp_agrawal_s_conjecture_R1_H3_R3_H2_R1_H1_R1_H2_R1

-- Proof wp-agrawal-s-conjecture.R1.H3.R3.H2.R1.H1.R1.H2.R1.H1:
-- Among odd composite n ∈ (309, 618] coprime to 7 with 9 * n.minFac ≤ n and
-- 7^(n - 1) ≡ 1 [MOD n], only n = 325 and n = 561 exist.
--   - For n = 561: 7 ∣ 561^2 - 1 directly.
--   - For n = 325: reducing the polynomial divisibility hypothesis modulo 13
--     (since 13 ∣ 325) gives (X^7 - 1) ∣ (X - 1)^325 - (X^325 - 1) in (ZMod 13)[X].
--     By Frobenius ((X - 1)^13 = X^13 - 1) and X^7 ≡ 1, this reduces to
--     (X^7 - 1) ∣ (1 + X - X^2 - X^3), contradicting natDegree ≤ 3 < 7.
-- Agent: Antigravity
-- Model: Gemini

open Polynomial

private def powModAux (m : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 1
  | fuel + 1, b, n =>
    if n = 0 then 1
    else
      let half := powModAux m fuel ((b * b) % m) (n / 2)
      if n % 2 = 1 then (b * half) % m else half

private lemma powModAux_spec (m : ℕ) (hm : 1 < m) :
    ∀ fuel b n, n < 2 ^ fuel → powModAux m fuel b n = (b ^ n) % m
  | 0, b, n, hn => by
    have : n = 0 := by simp at hn; omega
    subst this; unfold powModAux; simp [Nat.mod_eq_of_lt hm]
  | fuel + 1, b, n, hn => by
    unfold powModAux
    by_cases h0 : n = 0
    · simp [h0, Nat.mod_eq_of_lt hm]
    · simp only [h0, ↓reduceIte]
      have hlt : n / 2 < 2 ^ fuel := by rw [pow_succ] at hn; omega
      have ih := powModAux_spec m hm fuel ((b * b) % m) (n / 2) hlt
      rw [ih, ← Nat.pow_mod, ← sq, ← pow_mul]
      by_cases h1 : n % 2 = 1
      · simp only [h1, ↓reduceIte]
        rw [Nat.mul_mod_mod, ← pow_succ']
        congr 2; omega
      · simp only [h1, ↓reduceIte]
        congr 2; omega

private def isOk (n : ℕ) : Bool :=
  n % 2 == 0 || n % 7 == 0 || n == 325 || n == 561 ||
  powModAux n 10 7 (n - 1) != 1 ||
  ((List.range 25).all fun d => d < 2 || n ≤ d || n % d != 0)

private lemma check_0 : (List.range 105).all (fun i => isOk (310 + i)) = true := by decide
private lemma check_1 : (List.range 105).all (fun i => isOk (415 + i)) = true := by decide
private lemma check_2 : (List.range 99).all (fun i => isOk (520 + i)) = true := by decide

private lemma mem_325_561 {n : ℕ} (hlo : 309 < n) (hhi : n ≤ 618) (hnp : ¬ n.Prime)
    (hodd : Odd n) (hcop : Nat.Coprime n 7) (hf : 7 ^ (n - 1) ≡ 1 [MOD n]) :
    n = 325 ∨ n = 561 := by
  have hok : isOk n = true := by
    by_cases h1 : n < 415
    · have := List.all_eq_true.mp check_0 (n - 310) (List.mem_range.mpr (by omega))
      simpa [show 310 + (n - 310) = n by omega] using this
    · by_cases h2 : n < 520
      · have := List.all_eq_true.mp check_1 (n - 415) (List.mem_range.mpr (by omega))
        simpa [show 415 + (n - 415) = n by omega] using this
      · have := List.all_eq_true.mp check_2 (n - 520) (List.mem_range.mpr (by omega))
        simpa [show 520 + (n - 520) = n by omega] using this
  unfold isOk at hok
  simp only [Bool.or_eq_true, beq_iff_eq, bne_iff_ne, ne_eq, List.all_eq_true, List.mem_range,
    decide_eq_true_eq] at hok
  rcases hok with ((((h2 | h7) | h325) | h561) | hpm) | hnd
  · obtain ⟨k, hk⟩ := hodd; omega
  · have : 7 ∣ n := Nat.dvd_of_mod_eq_zero h7
    have := Nat.dvd_gcd this (dvd_refl 7)
    rw [hcop.gcd_eq_one] at this; omega
  · exact Or.inl h325
  · exact Or.inr h561
  · exfalso
    have heq := powModAux_spec n (by omega) 10 7 (n - 1) (by norm_num; omega)
    have hmod : 7 ^ (n - 1) % n = 1 := by simpa [Nat.ModEq, Nat.mod_eq_of_lt (by omega : 1 < n)] using hf
    exact hpm (heq.trans hmod)
  · exfalso
    have hm_prime : n.minFac.Prime := Nat.minFac_prime (by omega)
    have hm_dvd : n.minFac ∣ n := Nat.minFac_dvd n
    have hm_sq : n.minFac ^ 2 ≤ n := Nat.minFac_sq_le_self (by omega) hnp
    have hm_le : n.minFac ≤ 24 := by nlinarith
    have hm_lt : n.minFac < n := by nlinarith [hm_prime.two_le]
    rcases hnd n.minFac (by omega) with (hlt2 | hge) | hne
    · have := hm_prime.two_le; omega
    · omega
    · exact hne (Nat.mod_eq_zero_of_dvd hm_dvd)

private lemma dvd_mod_eq {R : Type*} [CommRing R] {m a b : R} (h : m ∣ a - b) :
    ∀ c, m ∣ a - c → m ∣ b - c := fun c hac => by
  have : b - c = (a - c) - (a - b) := by ring
  rw [this]; exact dvd_sub hac h

private lemma not_X7_dvd_cubic {p : ℕ} [Fact p.Prime] :
    ¬ (X ^ 7 - 1 : (ZMod p)[X]) ∣ (1 + X - X ^ 2 - X ^ 3) := by
  intro hcomb
  have hne : (1 + X - X ^ 2 - X ^ 3 : (ZMod p)[X]) ≠ 0 := by
    intro h0
    have hc := congrArg (fun q : (ZMod p)[X] => q.coeff 0) h0
    simp at hc
  have hdeg_le : (X ^ 7 - 1 : (ZMod p)[X]).natDegree ≤
      (1 + X - X ^ 2 - X ^ 3 : (ZMod p)[X]).natDegree :=
    Polynomial.natDegree_le_of_dvd hcomb hne
  have hMdeg : (X ^ 7 - 1 : (ZMod p)[X]).natDegree = 7 := by
    have h1 : (1 : (ZMod p)[X]).natDegree < (X ^ 7 : (ZMod p)[X]).natDegree := by simp
    rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt h1, Polynomial.natDegree_X_pow]
  have hrhs_deg : (1 + X - X ^ 2 - X ^ 3 : (ZMod p)[X]).natDegree ≤ 3 := by
    compute_degree!
  omega

private lemma not_poly_dvd_325_gen {k : ℕ} (hk : 0 < k) :
    ¬ ((X : (ZMod 325)[X]) ^ 7 - 1) ^ k ∣ (X - 1) ^ 325 - (X ^ 325 - 1) := by
  intro hdvd
  let g : ZMod 325 →+* ZMod 13 := ZMod.castHom (by norm_num : 13 ∣ 325) (ZMod 13)
  let φ : (ZMod 325)[X] →+* (ZMod 13)[X] := Polynomial.mapRingHom g
  have hφX : φ X = X := Polynomial.map_X g
  have hφ1 : φ 1 = 1 := map_one φ
  have h13 : (X ^ 7 - 1 : (ZMod 13)[X]) ∣ (X - 1) ^ 325 - (X ^ 325 - 1) := by
    have hmap := map_dvd φ hdvd
    have hL : φ (((X : (ZMod 325)[X]) ^ 7 - 1) ^ k) = (X ^ 7 - 1 : (ZMod 13)[X]) ^ k := by
      rw [map_pow, map_sub, map_pow, hφX, hφ1]
    have hR : φ ((X - 1 : (ZMod 325)[X]) ^ 325 - (X ^ 325 - 1)) =
        (X - 1 : (ZMod 13)[X]) ^ 325 - (X ^ 325 - 1) := by
      rw [map_sub, map_pow, map_sub, hφX, hφ1, map_sub, map_pow, hφX, hφ1]
    rw [hL, hR] at hmap
    exact (dvd_pow_self _ hk.ne').trans hmap
  -- Work modulo M := X^7 - 1 in (ZMod 13)[X]
  let M : (ZMod 13)[X] := X ^ 7 - 1
  change M ∣ (X - 1) ^ 325 - (X ^ 325 - 1) at h13
  have hpow : ∀ q n : ℕ, 7 * q = n → M ∣ (X : (ZMod 13)[X]) ^ n - 1 := fun q n hn => by
    subst hn
    have : (X : (ZMod 13)[X]) ^ (7 * q) - 1 = (X ^ 7) ^ q - 1 ^ q := by rw [pow_mul, one_pow]
    rw [this]; exact sub_dvd_pow_sub_pow (X ^ 7) 1 q
  have hred : ∀ q r n : ℕ, 7 * q + r = n → M ∣ (X : (ZMod 13)[X]) ^ n - X ^ r := fun q r n hn => by
    subst hn
    have : (X : (ZMod 13)[X]) ^ (7 * q + r) - X ^ r = X ^ r * (X ^ (7 * q) - 1) := by
      rw [pow_add]; ring
    rw [this]; exact dvd_mul_of_dvd_right (hpow q (7 * q) rfl) _
  have hX13 : M ∣ (X : (ZMod 13)[X]) ^ 13 - X ^ 6 := hred 1 6 13 (by norm_num)
  have hX78 : M ∣ (X : (ZMod 13)[X]) ^ 78 - X := by
    have h := hred 11 1 78 (by norm_num)
    rwa [pow_one] at h
  have hX325 : M ∣ (X : (ZMod 13)[X]) ^ 325 - X ^ 3 := hred 46 3 325 (by norm_num)
  have hX8 : M ∣ (X : (ZMod 13)[X]) ^ 8 - X := by
    have h := hred 1 1 8 (by norm_num)
    rwa [pow_one] at h
  have hX14 : M ∣ (X : (ZMod 13)[X]) ^ 14 - 1 := hpow 2 14 (by norm_num)
  have h13_frob : ∀ a b : (ZMod 13)[X], (a - b) ^ 13 = a ^ 13 - b ^ 13 := by
    intro a b
    have : Fact (Nat.Prime 13) := ⟨by norm_num⟩
    exact sub_pow_char a b (p := 13)
  -- Step 1: (X - 1)^325 ≡ (X^6 - 1)^25 (mod M)
  have hs1 : M ∣ (X - 1 : (ZMod 13)[X]) ^ 325 - (X ^ 6 - 1) ^ 25 := by
    have : (X - 1 : (ZMod 13)[X]) ^ 325 = (X ^ 13 - 1) ^ 25 := by
      rw [show (325 : ℕ) = 13 * 25 by norm_num, pow_mul, h13_frob, one_pow]
    rw [this]
    have hdiff : M ∣ (X ^ 13 - 1 : (ZMod 13)[X]) - (X ^ 6 - 1) := by
      simpa only [sub_sub_sub_cancel_right] using hX13
    exact hdiff.trans (sub_dvd_pow_sub_pow _ _ 25)
  -- Step 2: (X^6 - 1)^25 ≡ (X - 1) * (X^6 - 1)^12 (mod M)
  have hs2 : M ∣ (X ^ 6 - 1 : (ZMod 13)[X]) ^ 25 - (X - 1) * (X ^ 6 - 1) ^ 12 := by
    have : (X ^ 6 - 1 : (ZMod 13)[X]) ^ 25 = (X ^ 78 - 1) * (X ^ 6 - 1) ^ 12 := by
      rw [show (25 : ℕ) = 13 + 12 by norm_num, pow_add, h13_frob, ← pow_mul, one_pow]
    rw [this, ← sub_mul]
    exact dvd_mul_of_dvd_left (by simpa only [sub_sub_sub_cancel_right] using hX78) _
  -- Step 3: X^12 * (X^6 - 1)^12 ≡ (X - 1)^12 (mod M)
  have hs3 : M ∣ (X : (ZMod 13)[X]) ^ 12 * (X ^ 6 - 1) ^ 12 - (X - 1) ^ 12 := by
    rw [← mul_pow]
    have h1 : X * (X ^ 6 - 1 : (ZMod 13)[X]) - (-(X - 1)) = M := by change _ = X ^ 7 - 1; ring
    have h2 : M ∣ X * (X ^ 6 - 1 : (ZMod 13)[X]) - (-(X - 1)) := by rw [h1]
    have h3 := h2.trans (sub_dvd_pow_sub_pow _ _ 12)
    have h4 : (-(X - 1 : (ZMod 13)[X])) ^ 12 = (X - 1) ^ 12 := by ring
    rwa [h4] at h3
  -- Step 4: (X - 1) * (X^6 - 1)^12 ≡ X^2 * (X - 1)^13 (mod M)
  have hs4 : M ∣ (X - 1 : (ZMod 13)[X]) * (X ^ 6 - 1) ^ 12 - X ^ 2 * (X - 1) ^ 13 := by
    have hA : M ∣ X ^ 2 * (X - 1 : (ZMod 13)[X]) * (X ^ 12 * (X ^ 6 - 1) ^ 12 - (X - 1) ^ 12) :=
      dvd_mul_of_dvd_right hs3 _
    have hB : M ∣ (X ^ 14 - 1 : (ZMod 13)[X]) * ((X - 1) * (X ^ 6 - 1) ^ 12) :=
      dvd_mul_of_dvd_left hX14 _
    have heq : (X - 1 : (ZMod 13)[X]) * (X ^ 6 - 1) ^ 12 - X ^ 2 * (X - 1) ^ 13 =
        X ^ 2 * (X - 1) * (X ^ 12 * (X ^ 6 - 1) ^ 12 - (X - 1) ^ 12) -
        (X ^ 14 - 1) * ((X - 1) * (X ^ 6 - 1) ^ 12) := by ring
    rw [heq]; exact dvd_sub hA hB
  -- Step 5: X^2 * (X - 1)^13 ≡ X - X^2 (mod M)
  have hs5 : M ∣ X ^ 2 * (X - 1 : (ZMod 13)[X]) ^ 13 - (X - X ^ 2) := by
    rw [h13_frob, one_pow]
    have heq : X ^ 2 * (X ^ 13 - 1 : (ZMod 13)[X]) - (X - X ^ 2) =
        X ^ 2 * (X ^ 13 - X ^ 6) + (X ^ 8 - X) := by ring
    rw [heq]; exact dvd_add (dvd_mul_of_dvd_right hX13 _) hX8
  -- Combine to get M ∣ 1 + X - X^2 - X^3
  have hcomb : M ∣ (1 + X - X ^ 2 - X ^ 3 : (ZMod 13)[X]) := by
    have ht1 : M ∣ (X - 1 : (ZMod 13)[X]) ^ 325 - (X - X ^ 2) := by
      have : (X - 1 : (ZMod 13)[X]) ^ 325 - (X - X ^ 2) =
          ((X - 1) ^ 325 - (X ^ 6 - 1) ^ 25) +
          ((X ^ 6 - 1) ^ 25 - (X - 1) * (X ^ 6 - 1) ^ 12) +
          ((X - 1) * (X ^ 6 - 1) ^ 12 - X ^ 2 * (X - 1) ^ 13) +
          (X ^ 2 * (X - 1) ^ 13 - (X - X ^ 2)) := by ring
      rw [this]
      exact dvd_add (dvd_add (dvd_add hs1 hs2) hs4) hs5
    have heq : (1 + X - X ^ 2 - X ^ 3 : (ZMod 13)[X]) =
        ((X - 1) ^ 325 - (X ^ 325 - 1)) - ((X - 1) ^ 325 - (X - X ^ 2)) + (X ^ 325 - X ^ 3) := by
      ring
    rw [heq]
    exact dvd_add (dvd_sub h13 ht1) hX325
  -- Contradict degree: natDegree (1 + X - X^2 - X^3) ≤ 3 < 7 = natDegree (X^7 - 1)
  exact @not_X7_dvd_cubic 13 ⟨by norm_num⟩ hcomb

theorem OMA.solution : OMA.R_wp_agrawal_s_conjecture_R1_H3_R3_H2_R1_H1_R1_H2_R1.H1 := by
  intro n hlo hhi hnp hodd hcop _ _ _ hf _ hpoly
  rcases mem_325_561 hlo hhi hnp hodd hcop hf with rfl | rfl
  · exact absurd hpoly (not_poly_dvd_325_gen (Nat.minFac_pos 325))
  · norm_num
