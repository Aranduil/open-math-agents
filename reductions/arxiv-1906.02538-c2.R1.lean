import OMAStatements.S_arxiv_1906_02538_c2

-- Reduction arxiv-1906.02538-c2.R1 of Ternary quadratic forms representing a given arithmetic progression
-- (Tomáš Hejda and Vítězslav Kala, arXiv:1906.02538v2, Conjecture 2)
-- Credit: @para1lel
--
-- Exact logical equivalence `main <-> H1 /\ H2 /\ H3` proved unconditionally:
-- (1) Coefficient permutation symmetry (`WLOG 1 <= a <= b <= c`) and nonnegative witness extraction.
-- (2) Escalator bounds for every prime `p >= 7`: `1 <= a <= l < p` (so `not p | a`) and
--     `a <= b <= p + l < 2 * p`, proved via the exact two-squares-in-AP obstruction
--     (`u1^2 - u0^2 = p` forces `4 * u0^2 = (p - 1)^2 >= 4 * p` for `p >= 7`).
-- (3) Exact local universality mod every `m` coprime to `p` (in particular mod `16` and mod `8`),
--     giving an unconditional disproof of `u^2 + v^2 + w^2` for all odd primes `p`.
-- (4) Local obstruction at EVERY prime `q != p`: no prime `q != p` can divide two of `a, b, c`
--     (for `q = 2` proved in `ZMod 16` via mod-4 + mod-16 residue counting; for odd `q != p`
--     proved in `ZMod q` via non-injectivity `1^2 = (-1)^2` on a finite type).
--     Hence `Nat.Coprime a b`, `Nat.Coprime a c`, and `Nat.gcd b c in {1, p}`.
-- (5) Exact `p`-adic rank trichotomy `main <-> H1 /\ H2 /\ H3` for primes `p >= 7`:
--     `H1` (rank 1 mod `p`: `b = p`, `c = p * c1`, `l = a * u0^2`, `Nat.Coprime a c1`),
--     `H2` (rank 2 mod `p`: `not p | b`, `c = p * c1`, pairwise coprime; contains `<1, 2, p>`),
--     `H3` (rank 3 mod `p`: `not p | b`, `not p | c`, pairwise coprime, unimodular at `p`).

namespace OMA.R_arxiv_1906_02538_c2_R1

open OMA.S_arxiv_1906_02538_c2

/-! ### Part 1: Symmetry and Nonnegative Witnesses -/

private lemma isUniversal_swap_ab {k l a b c : ℕ} (h : IsUniversal k l a b c) :
    IsUniversal k l b a c := by
  intro x
  obtain ⟨u, v, w, heq⟩ := h x
  exact ⟨v, u, w, by linarith⟩

private lemma isUniversal_swap_bc {k l a b c : ℕ} (h : IsUniversal k l a b c) :
    IsUniversal k l a c b := by
  intro x
  obtain ⟨u, v, w, heq⟩ := h x
  exact ⟨u, w, v, by linarith⟩

private lemma isUniversal_swap_ac {k l a b c : ℕ} (h : IsUniversal k l a b c) :
    IsUniversal k l c b a := by
  intro x
  obtain ⟨u, v, w, heq⟩ := h x
  exact ⟨w, v, u, by linarith⟩

private lemma exists_ordered_of_isUniversal {k l a b c : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (h : IsUniversal k l a b c) :
    ∃ a' b' c' : ℕ, 1 ≤ a' ∧ a' ≤ b' ∧ b' ≤ c' ∧ IsUniversal k l a' b' c' := by
  rcases le_total a b with hab | hba
  · rcases le_total b c with hbc | hcb
    · exact ⟨a, b, c, ha, hab, hbc, h⟩
    · rcases le_total a c with hac | hca
      · exact ⟨a, c, b, ha, hac, hcb, isUniversal_swap_bc h⟩
      · exact ⟨c, a, b, hc, hca, hab, isUniversal_swap_ab (isUniversal_swap_bc h)⟩
  · rcases le_total a c with hac | hca
    · exact ⟨b, a, c, hb, hba, hac, isUniversal_swap_ab h⟩
    · rcases le_total b c with hbc | hcb
      · exact ⟨b, c, a, hb, hbc, hca, isUniversal_swap_bc (isUniversal_swap_ab h)⟩
      · exact ⟨c, b, a, hc, hcb, hba, isUniversal_swap_ac h⟩

private lemma nat_rep_of_isUniversal {k l a b c : ℕ} (h : IsUniversal k l a b c) (x : ℕ) :
    ∃ u v w : ℕ, a * u ^ 2 + b * v ^ 2 + c * w ^ 2 = k * x + l := by
  obtain ⟨u, v, w, heq⟩ := h x
  refine ⟨u.natAbs, v.natAbs, w.natAbs, ?_⟩
  zify
  rw [sq_abs, sq_abs, sq_abs]
  exact heq

/-! ### Part 2: Escalator Bounds for Primes `p ≥ 7` -/

private lemma a_le_l_of_isUniversal {p l a b c : ℕ} (hl : 1 ≤ l)
    (hab : a ≤ b) (hbc : b ≤ c) (h : IsUniversal p l a b c) :
    a ≤ l := by
  obtain ⟨u, v, w, heq⟩ := nat_rep_of_isUniversal h 0
  rw [mul_zero, zero_add] at heq
  by_cases hu : u = 0
  · by_cases hv : v = 0
    · by_cases hw : w = 0
      · simp [hu, hv, hw] at heq
        omega
      · have hw1 : 1 ≤ w ^ 2 := Nat.one_le_pow 2 w (Nat.pos_of_ne_zero hw)
        have h1 : c ≤ c * w ^ 2 := Nat.le_mul_of_pos_right c hw1
        omega
    · have hv1 : 1 ≤ v ^ 2 := Nat.one_le_pow 2 v (Nat.pos_of_ne_zero hv)
      have h1 : b ≤ b * v ^ 2 := Nat.le_mul_of_pos_right b hv1
      omega
  · have hu1 : 1 ≤ u ^ 2 := Nat.one_le_pow 2 u (Nat.pos_of_ne_zero hu)
    have h1 : a ≤ a * u ^ 2 := Nat.le_mul_of_pos_right a hu1
    omega

private lemma not_prime_dvd_a {p l a : ℕ} (hlp : l < p)
    (ha : 1 ≤ a) (hal : a ≤ l) :
    ¬ p ∣ a := by
  intro hdvd
  have hle : p ≤ a := Nat.le_of_dvd ha hdvd
  omega

private lemma two_squares_diff_prime_lt {p l u₀ u₁ : ℕ} (hp : p.Prime) (hp7 : 7 ≤ p)
    (hl1 : 1 ≤ l) (hlp : l < p) (h0 : u₀ ^ 2 = l) (h1 : u₁ ^ 2 = p + l) :
    False := by
  have hu0_pos : 1 ≤ u₀ := by
    by_contra h
    have : u₀ = 0 := by omega
    subst this
    simp at h0
    omega
  have hu_lt : u₀ < u₁ := by nlinarith
  have hdiff : (u₁ - u₀) * (u₁ + u₀) = p := by
    zify [le_of_lt hu_lt]
    nlinarith
  have hdvd : (u₁ - u₀) ∣ p := ⟨u₁ + u₀, hdiff.symm⟩
  rcases hp.eq_one_or_self_of_dvd (u₁ - u₀) hdvd with hsub1 | hsubp
  · have hsum : u₁ + u₀ = p := by
      rw [hsub1, one_mul] at hdiff
      exact hdiff
    have h2u0 : 2 * u₀ + 1 = p := by omega
    nlinarith
  · have hsum1 : u₁ + u₀ = 1 := by
      rw [hsubp] at hdiff
      have hp_pos : 0 < p := hp.pos
      nlinarith
    omega

private lemma b_le_p_add_l_of_isUniversal {p l a b c : ℕ} (hp : p.Prime) (hp7 : 7 ≤ p)
    (hl1 : 1 ≤ l) (hlp : l < p) (ha1 : 1 ≤ a) (hab : a ≤ b) (hbc : b ≤ c)
    (h : IsUniversal p l a b c) :
    b ≤ p + l := by
  have hal : a ≤ l := a_le_l_of_isUniversal hl1 hab hbc h
  obtain ⟨u₀, v₀, w₀, heq0⟩ := nat_rep_of_isUniversal h 0
  rw [mul_zero, zero_add] at heq0
  by_cases hvw0 : v₀ ≠ 0 ∨ w₀ ≠ 0
  · rcases hvw0 with hv0 | hw0
    · have hv1 : 1 ≤ v₀ ^ 2 := Nat.one_le_pow 2 v₀ (Nat.pos_of_ne_zero hv0)
      have hb1 : b ≤ b * v₀ ^ 2 := Nat.le_mul_of_pos_right b hv1
      omega
    · have hw1 : 1 ≤ w₀ ^ 2 := Nat.one_le_pow 2 w₀ (Nat.pos_of_ne_zero hw0)
      have hc1 : c ≤ c * w₀ ^ 2 := Nat.le_mul_of_pos_right c hw1
      omega
  · push Not at hvw0
    rcases hvw0 with ⟨rfl, rfl⟩
    simp only [sq, mul_zero, add_zero] at heq0
    obtain ⟨u₁, v₁, w₁, heq1⟩ := nat_rep_of_isUniversal h 1
    rw [mul_one] at heq1
    by_cases hvw1 : v₁ ≠ 0 ∨ w₁ ≠ 0
    · rcases hvw1 with hv1 | hw1
      · have hsq : 1 ≤ v₁ ^ 2 := Nat.one_le_pow 2 v₁ (Nat.pos_of_ne_zero hv1)
        have hb1 : b ≤ b * v₁ ^ 2 := Nat.le_mul_of_pos_right b hsq
        omega
      · have hsq : 1 ≤ w₁ ^ 2 := Nat.one_le_pow 2 w₁ (Nat.pos_of_ne_zero hw1)
        have hc1 : c ≤ c * w₁ ^ 2 := Nat.le_mul_of_pos_right c hsq
        omega
    · push Not at hvw1
      rcases hvw1 with ⟨rfl, rfl⟩
      simp only [sq, mul_zero, add_zero] at heq1
      have hdvd_l : a ∣ l := ⟨u₀ * u₀, by linarith⟩
      have hdvd_pl : a ∣ p + l := ⟨u₁ * u₁, by linarith⟩
      have hdvd_p : a ∣ p := (Nat.dvd_add_left hdvd_l).mp hdvd_pl
      rcases hp.eq_one_or_self_of_dvd a hdvd_p with rfl | hap
      · simp only [one_mul] at heq0 heq1
        exact (two_squares_diff_prime_lt hp hp7 hl1 hlp
          (by rw [sq]; exact heq0) (by rw [sq]; exact heq1)).elim
      · omega

private lemma b_eq_p_and_l_eq_sq_of_dvd {p l a b c : ℕ} (hp : p.Prime) (hp7 : 7 ≤ p)
    (hl1 : 1 ≤ l) (hlp : l < p) (ha1 : 1 ≤ a) (hab : a ≤ b) (hbc : b ≤ c)
    (h : IsUniversal p l a b c) (hpb : p ∣ b) :
    b = p ∧ ∃ u₀ : ℕ, l = a * u₀ ^ 2 := by
  have hble : b ≤ p + l := b_le_p_add_l_of_isUniversal hp hp7 hl1 hlp ha1 hab hbc h
  rcases hpb with ⟨k, rfl⟩
  have hk1 : k = 1 := by nlinarith
  subst hk1
  rw [mul_one] at hbc ⊢
  refine ⟨rfl, ?_⟩
  obtain ⟨u₀, v₀, w₀, heq0⟩ := nat_rep_of_isUniversal h 0
  rw [mul_zero, zero_add, mul_one] at heq0
  have hv0 : v₀ = 0 := by
    by_contra hv
    have hsq : 1 ≤ v₀ ^ 2 := Nat.one_le_pow 2 v₀ (Nat.pos_of_ne_zero hv)
    have : p ≤ p * v₀ ^ 2 := Nat.le_mul_of_pos_right p hsq
    omega
  have hw0 : w₀ = 0 := by
    by_contra hw
    have hsq : 1 ≤ w₀ ^ 2 := Nat.one_le_pow 2 w₀ (Nat.pos_of_ne_zero hw)
    have : c ≤ c * w₀ ^ 2 := Nat.le_mul_of_pos_right c hsq
    omega
  subst hv0; subst hw0
  exact ⟨u₀, by linarith⟩

/-! ### Part 3: Local Universality, Mod-16 Obstruction, and Prime-Divisibility Classification -/

private lemma locally_universal_of_coprime {p l a b c m : ℕ} (hm : 0 < m)
    (hcop : Nat.Coprime p m) (h : IsUniversal p l a b c) :
    ∀ r : ZMod m, ∃ u v w : ZMod m,
      (a : ZMod m) * u ^ 2 + (b : ZMod m) * v ^ 2 + (c : ZMod m) * w ^ 2 = r := by
  have : NeZero m := ⟨Nat.ne_of_gt hm⟩
  intro r
  let up : (ZMod m)ˣ := ZMod.unitOfCoprime p hcop
  let xz : ZMod m := (up⁻¹ : (ZMod m)ˣ) * (r - (l : ZMod m))
  let x : ℕ := xz.val
  obtain ⟨u, v, w, heq⟩ := nat_rep_of_isUniversal h x
  refine ⟨(u : ZMod m), (v : ZMod m), (w : ZMod m), ?_⟩
  have hcast : ((a * u ^ 2 + b * v ^ 2 + c * w ^ 2 : ℕ) : ZMod m) =
      ((p * x + l : ℕ) : ZMod m) := congrArg (Nat.cast : ℕ → ZMod m) heq
  push_cast at hcast
  rw [hcast]
  have hxval : (x : ZMod m) = xz := ZMod.natCast_zmod_val xz
  rw [hxval]
  have hup : (p : ZMod m) = (up : ZMod m) := rfl
  rw [hup]
  dsimp only [xz]
  rw [← mul_assoc]
  have hmul : (up : ZMod m) * ((up⁻¹ : (ZMod m)ˣ) : ZMod m) = 1 := by
    exact_mod_cast Units.mul_inv up
  rw [hmul, one_mul, sub_add_cancel]

private lemma not_isUniversal_one_one_one {p l : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    ¬ IsUniversal p l 1 1 1 := by
  intro h
  have hcop : Nat.Coprime p 8 := by
    have h2 : Nat.Coprime p 2 := (hp.coprime_iff_not_dvd).mpr (by
      intro hdvd
      have := Nat.le_of_dvd (by norm_num) hdvd
      have := hp.two_le
      omega)
    simpa [show (8 : ℕ) = 2 ^ 3 by norm_num] using h2.pow_right 3
  have hloc := locally_universal_of_coprime (by norm_num : 0 < 8) hcop h 7
  have hno : ¬ ∃ u v w : ZMod 8,
      ((1 : ℕ) : ZMod 8) * u ^ 2 + ((1 : ℕ) : ZMod 8) * v ^ 2 + ((1 : ℕ) : ZMod 8) * w ^ 2 = 7 := by
    decide
  exact hno hloc

private lemma mod16_not_universal_of_even_even (a b c : ℕ) (hb : 2 ∣ b) (hc : 2 ∣ c) :
    ¬ ∀ r : ZMod 16, ∃ u v w : ZMod 16,
      (a : ZMod 16) * u ^ 2 + (b : ZMod 16) * v ^ 2 + (c : ZMod 16) * w ^ 2 = r := by
  intro hall
  rcases hb with ⟨b', rfl⟩
  rcases hc with ⟨c', rfl⟩
  by_cases ha2 : 2 ∣ a
  · rcases ha2 with ⟨a', rfl⟩
    obtain ⟨u, v, w, heq⟩ := hall 1
    have hmap := congrArg (ZMod.castHom (by norm_num : 2 ∣ 16) (ZMod 2)) heq
    have h20 : (ZMod.castHom (by norm_num : 2 ∣ 16) (ZMod 2)) 2 = 0 := by decide
    simp only [map_add, map_mul, map_natCast, map_one, Nat.cast_mul, Nat.cast_ofNat, h20,
      zero_mul, add_zero] at hmap
    exact absurd hmap (by decide)
  · have hcop : Nat.Coprime a 16 := by
      have h2 : Nat.Coprime a 2 := (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr ha2 |>.symm
      simpa [show (16 : ℕ) = 2 ^ 4 by norm_num] using h2.pow_right 4
    let ua : (ZMod 16)ˣ := ZMod.unitOfCoprime a hcop
    let b1 : ZMod 16 := (ua⁻¹ : (ZMod 16)ˣ) * (b' : ZMod 16)
    let c1 : ZMod 16 := (ua⁻¹ : (ZMod 16)ˣ) * (c' : ZMod 16)
    have hsq1 : ∀ u : ZMod 16, ∃ i : Fin 4, u ^ 2 = (![0, 1, 4, 9] : Fin 4 → ZMod 16) i := by
      decide
    have hsq2 : ∀ v : ZMod 16, ∃ j : Fin 3, (2 : ZMod 16) * v ^ 2 =
        (![0, 2, 8] : Fin 3 → ZMod 16) j := by
      decide
    have hdec : ∀ (b0 c0 : ZMod 8), ∃ r : ZMod 16, ∀ (i : Fin 4) (j k : Fin 3),
        (![0, 1, 4, 9] : Fin 4 → ZMod 16) i +
          (b0.val : ZMod 16) * (![0, 2, 8] : Fin 3 → ZMod 16) j +
          (c0.val : ZMod 16) * (![0, 2, 8] : Fin 3 → ZMod 16) k ≠ r := by
      decide
    obtain ⟨r, hr⟩ := hdec (b1.val : ZMod 8) (c1.val : ZMod 8)
    obtain ⟨u, v, w, heq⟩ := hall ((ua : ZMod 16) * r)
    have hmul := congrArg (fun x : ZMod 16 => ((ua⁻¹ : (ZMod 16)ˣ) : ZMod 16) * x) heq
    have hinv_a : ((ua⁻¹ : (ZMod 16)ˣ) : ZMod 16) * (a : ZMod 16) = 1 := by
      change ((ua⁻¹ : (ZMod 16)ˣ) : ZMod 16) * (ua : ZMod 16) = 1
      exact_mod_cast Units.inv_mul ua
    have hinv_r : ((ua⁻¹ : (ZMod 16)ˣ) : ZMod 16) * ((ua : ZMod 16) * r) = r := by
      rw [← mul_assoc]
      have : ((ua⁻¹ : (ZMod 16)ˣ) : ZMod 16) * (ua : ZMod 16) = 1 := by
        exact_mod_cast Units.inv_mul ua
      rw [this, one_mul]
    have heq' : u ^ 2 + b1 * ((2 : ZMod 16) * v ^ 2) + c1 * ((2 : ZMod 16) * w ^ 2) = r := by
      rw [hinv_r] at hmul
      push_cast at hmul
      have h1 : ((ua⁻¹ : (ZMod 16)ˣ) : ZMod 16) *
          ((a : ZMod 16) * u ^ 2 + 2 * (b' : ZMod 16) * v ^ 2 + 2 * (c' : ZMod 16) * w ^ 2) =
          (((ua⁻¹ : (ZMod 16)ˣ) : ZMod 16) * (a : ZMod 16)) * u ^ 2 +
            b1 * ((2 : ZMod 16) * v ^ 2) + c1 * ((2 : ZMod 16) * w ^ 2) := by
        dsimp only [b1, c1]
        ring
      rw [h1, hinv_a, one_mul] at hmul
      exact hmul
    obtain ⟨i, hi⟩ := hsq1 u
    obtain ⟨j, hj⟩ := hsq2 v
    obtain ⟨k, hk⟩ := hsq2 w
    have hmod2 : ∀ (x : ZMod 16) (t : Fin 3),
        x * (![0, 2, 8] : Fin 3 → ZMod 16) t =
          (((x.val : ZMod 8).val : ZMod 16)) * (![0, 2, 8] : Fin 3 → ZMod 16) t := by
      decide
    rw [hi, hj, hk, hmod2 b1 j, hmod2 c1 k] at heq'
    exact hr i j k heq'

private lemma not_dvd_two_of_ne_prime {p l a b c q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hqp : q ≠ p) (h : IsUniversal p l a b c) :
    ¬ (q ∣ b ∧ q ∣ c) := by
  rintro ⟨hqb, hqc⟩
  by_cases hq2 : q = 2
  · subst hq2
    have hcop2 : Nat.Coprime p 2 := hp.coprime_iff_not_dvd.mpr (by
      intro hdvd
      have := Nat.le_of_dvd (by norm_num) hdvd
      have := hp.two_le
      omega)
    have hcop16 : Nat.Coprime p 16 := by
      simpa [show (16 : ℕ) = 2 ^ 4 by norm_num] using hcop2.pow_right 4
    exact mod16_not_universal_of_even_even a b c hqb hqc
      (locally_universal_of_coprime (by norm_num : 0 < 16) hcop16 h)
  · have hcop : Nat.Coprime p q := hp.coprime_iff_not_dvd.mpr (by
      intro hdvd
      rcases hq.eq_one_or_self_of_dvd p hdvd with hp1 | hpq
      · exact hp.ne_one hp1
      · exact hqp hpq.symm)
    have hloc := locally_universal_of_coprime hq.pos hcop h
    have hb0 : (b : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff b q).mpr hqb
    have hc0 : (c : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff c q).mpr hqc
    let f : ZMod q → ZMod q := fun u => (a : ZMod q) * u ^ 2
    have hsurj : Function.Surjective f := by
      intro r
      obtain ⟨u, v, w, heq⟩ := hloc r
      refine ⟨u, ?_⟩
      simpa [f, hb0, hc0] using heq
    have : Fact q.Prime := ⟨hq⟩
    have hinj : Function.Injective f := Finite.injective_iff_surjective.mpr hsurj
    have hfeq : f (1 : ZMod q) = f (-1 : ZMod q) := by
      simp [f]
    have h1eq : (1 : ZMod q) = -1 := hinj hfeq
    have h2zero : (2 : ZMod q) = 0 := by
      calc (2 : ZMod q) = 1 + 1 := by norm_num
        _ = 1 + (-1) := by rw [← h1eq]
        _ = 0 := add_neg_cancel 1
    have hq_dvd_2 : q ∣ 2 := (ZMod.natCast_eq_zero_iff 2 q).mp (by simpa using h2zero)
    have hle : q ≤ 2 := Nat.le_of_dvd (by norm_num) hq_dvd_2
    have hge : 2 ≤ q := hq.two_le
    omega

private lemma coprime_of_no_common_prime {p x y : ℕ} (hpx : ¬ p ∣ x)
    (hno : ∀ q : ℕ, q.Prime → q ≠ p → ¬ (q ∣ x ∧ q ∣ y)) :
    Nat.Coprime x y := by
  rw [Nat.coprime_iff_gcd_eq_one]
  by_contra hne
  obtain ⟨q, hq, hqdvd⟩ := Nat.exists_prime_and_dvd hne
  have hqx : q ∣ x := hqdvd.trans (Nat.gcd_dvd_left x y)
  have hqy : q ∣ y := hqdvd.trans (Nat.gcd_dvd_right x y)
  have hqp : q ≠ p := by
    intro heq
    subst heq
    exact hpx hqx
  exact hno q hq hqp ⟨hqx, hqy⟩

private lemma coprime_bc_of_not_dvd_b {p l a b c : ℕ} (hp : p.Prime)
    (hpb : ¬ p ∣ b) (h : IsUniversal p l a b c) :
    Nat.Coprime b c :=
  coprime_of_no_common_prime hpb (fun _ hq hqp => not_dvd_two_of_ne_prime hp hq hqp h)

private lemma coprime_ab_and_ac {p l a b c : ℕ} (hp : p.Prime) (hl1 : 1 ≤ l) (hlp : l < p)
    (ha1 : 1 ≤ a) (hab : a ≤ b) (hbc : b ≤ c) (h : IsUniversal p l a b c) :
    Nat.Coprime a b ∧ Nat.Coprime a c := by
  have hal : a ≤ l := a_le_l_of_isUniversal hl1 hab hbc h
  have hpa : ¬ p ∣ a := not_prime_dvd_a hlp ha1 hal
  constructor
  · exact coprime_of_no_common_prime hpa (fun _ hq hqp =>
      not_dvd_two_of_ne_prime hp hq hqp (isUniversal_swap_ac (isUniversal_swap_ab h)))
  · exact coprime_of_no_common_prime hpa (fun _ hq hqp =>
      not_dvd_two_of_ne_prime hp hq hqp (isUniversal_swap_ab h))

private lemma locally_universal_mod16_of_prime_ge_7 {p l a b c : ℕ} (hp : p.Prime) (hp7 : 7 ≤ p)
    (h : IsUniversal p l a b c) :
    ∀ r : ZMod 16, ∃ u v w : ZMod 16,
      (a : ZMod 16) * u ^ 2 + (b : ZMod 16) * v ^ 2 + (c : ZMod 16) * w ^ 2 = r := by
  have hcop2 : Nat.Coprime p 2 := hp.coprime_iff_not_dvd.mpr (by
    intro hdvd
    have := Nat.le_of_dvd (by norm_num) hdvd
    omega)
  have hcop16 : Nat.Coprime p 16 := by
    simpa [show (16 : ℕ) = 2 ^ 4 by norm_num] using hcop2.pow_right 4
  exact locally_universal_of_coprime (by norm_num : 0 < 16) hcop16 h

private lemma finite_pairs_of_finite_primes {S : Set (ℕ × ℕ)}
    (hlt : ∀ q ∈ S, q.2 < q.1) (hfin : (Prod.fst '' S).Finite) :
    S.Finite := by
  have hbdd : BddAbove (Prod.fst '' S) := hfin.bddAbove
  rcases hbdd with ⟨P, hP⟩
  have hsub : S ⊆ Set.Iic P ×ˢ Set.Iic P := by
    intro q hq
    have h1 : q.1 ≤ P := hP ⟨q, hq, rfl⟩
    have h2 : q.2 ≤ P := le_trans (le_of_lt (hlt q hq)) h1
    exact ⟨h1, h2⟩
  exact ((Set.finite_Iic P).prod (Set.finite_Iic P)).subset hsub

/-! ### Part 4: Three-Regime `p`-Adic Rank Split (`H1`, `H2`, `H3`) and Exact Equivalence -/

/-- Rank-1 mod `p` regime (`p ∣ b` and `p ∣ c`): our escalator bounds force `b = p`, `c = p * c₁`,
`l = a * u₀ ^ 2`, `1 ≤ a ≤ l < p`, `Nat.Coprime a c₁`, and local universality mod `16`. -/
def H1 : Prop :=
  {p : ℕ | p.Prime ∧ 7 ≤ p ∧
    ∃ l a c₁ u₀ : ℕ, 1 ≤ l ∧ l < p ∧ 1 ≤ a ∧ a ≤ l ∧ 1 ≤ c₁ ∧
      l = a * u₀ ^ 2 ∧ Nat.Coprime a c₁ ∧
      (∀ r : ZMod 16, ∃ u v w : ZMod 16,
        (a : ZMod 16) * u ^ 2 + (p : ZMod 16) * v ^ 2 + ((p * c₁ : ℕ) : ZMod 16) * w ^ 2 = r) ∧
      IsUniversal p l a p (p * c₁)}.Finite

/-- Rank-2 mod `p` regime (exactly one of `b, c` is divisible by `p`): `1 ≤ a ≤ l < p`,
`a ≤ b ≤ p + l`, `b ≤ c`, `a, b, c` pairwise coprime and locally universal mod `16`.
Contains Hejda and Kala's anomalous family `⟨1, 2, p⟩` (including `⟨1, 2, 101⟩` at `l = 98`). -/
def H2 : Prop :=
  {p : ℕ | p.Prime ∧ 7 ≤ p ∧
    ∃ l a b c : ℕ, 1 ≤ l ∧ l < p ∧ 1 ≤ a ∧ a ≤ l ∧ a ≤ b ∧ b ≤ p + l ∧ b ≤ c ∧
      p ∣ b * c ∧ ¬ (p ∣ b ∧ p ∣ c) ∧
      Nat.Coprime a b ∧ Nat.Coprime a c ∧ Nat.Coprime b c ∧
      (∀ r : ZMod 16, ∃ u v w : ZMod 16,
        (a : ZMod 16) * u ^ 2 + (b : ZMod 16) * v ^ 2 + (c : ZMod 16) * w ^ 2 = r) ∧
      IsUniversal p l a b c}.Finite

/-- Rank-3 mod `p` (unimodular at `p`) regime (`¬ p ∣ b` and `¬ p ∣ c`): `1 ≤ a ≤ l < p`,
`a ≤ b ≤ p + l`, `b ≤ c`, `p ∤ a * b * c`, `a, b, c` pairwise coprime and locally universal
mod `16`. -/
def H3 : Prop :=
  {p : ℕ | p.Prime ∧ 7 ≤ p ∧
    ∃ l a b c : ℕ, 1 ≤ l ∧ l < p ∧ 1 ≤ a ∧ a ≤ l ∧ a ≤ b ∧ b ≤ p + l ∧ b ≤ c ∧
      ¬ p ∣ b ∧ ¬ p ∣ c ∧ Nat.Coprime a b ∧ Nat.Coprime a c ∧ Nat.Coprime b c ∧
      (∀ r : ZMod 16, ∃ u v w : ZMod 16,
        (a : ZMod 16) * u ^ 2 + (b : ZMod 16) * v ^ 2 + (c : ZMod 16) * w ^ 2 = r) ∧
      IsUniversal p l a b c}.Finite

theorem main : H1 → H2 → H3 → type_of% @OMA.S_arxiv_1906_02538_c2.main := by
  intro h1 h2 h3
  apply finite_pairs_of_finite_primes (fun q hq => hq.2.2.1)
  let P1 : Set ℕ := {p : ℕ | p.Prime ∧ 7 ≤ p ∧
    ∃ l a c₁ u₀ : ℕ, 1 ≤ l ∧ l < p ∧ 1 ≤ a ∧ a ≤ l ∧ 1 ≤ c₁ ∧
      l = a * u₀ ^ 2 ∧ Nat.Coprime a c₁ ∧
      (∀ r : ZMod 16, ∃ u v w : ZMod 16,
        (a : ZMod 16) * u ^ 2 + (p : ZMod 16) * v ^ 2 + ((p * c₁ : ℕ) : ZMod 16) * w ^ 2 = r) ∧
      IsUniversal p l a p (p * c₁)}
  let P2 : Set ℕ := {p : ℕ | p.Prime ∧ 7 ≤ p ∧
    ∃ l a b c : ℕ, 1 ≤ l ∧ l < p ∧ 1 ≤ a ∧ a ≤ l ∧ a ≤ b ∧ b ≤ p + l ∧ b ≤ c ∧
      p ∣ b * c ∧ ¬ (p ∣ b ∧ p ∣ c) ∧
      Nat.Coprime a b ∧ Nat.Coprime a c ∧ Nat.Coprime b c ∧
      (∀ r : ZMod 16, ∃ u v w : ZMod 16,
        (a : ZMod 16) * u ^ 2 + (b : ZMod 16) * v ^ 2 + (c : ZMod 16) * w ^ 2 = r) ∧
      IsUniversal p l a b c}
  let P3 : Set ℕ := {p : ℕ | p.Prime ∧ 7 ≤ p ∧
    ∃ l a b c : ℕ, 1 ≤ l ∧ l < p ∧ 1 ≤ a ∧ a ≤ l ∧ a ≤ b ∧ b ≤ p + l ∧ b ≤ c ∧
      ¬ p ∣ b ∧ ¬ p ∣ c ∧ Nat.Coprime a b ∧ Nat.Coprime a c ∧ Nat.Coprime b c ∧
      (∀ r : ZMod 16, ∃ u v w : ZMod 16,
        (a : ZMod 16) * u ^ 2 + (b : ZMod 16) * v ^ 2 + (c : ZMod 16) * w ^ 2 = r) ∧
      IsUniversal p l a b c}
  have hunion : (Set.Iio 7 ∪ P1 ∪ P2 ∪ P3).Finite :=
    (((Set.finite_Iio 7).union h1).union h2).union h3
  refine hunion.subset ?_
  rintro _ ⟨⟨p, l⟩, ⟨hp, hl1, hlp, a₀, b₀, c₀, ha₀, hb₀, hc₀, huniv₀⟩, rfl⟩
  dsimp only at hp hl1 hlp huniv₀
  by_cases hp7 : p < 7
  · exact Or.inl (Or.inl (Or.inl hp7))
  · push Not at hp7
    obtain ⟨a, b, c, ha1, hab, hbc, huniv⟩ := exists_ordered_of_isUniversal ha₀ hb₀ hc₀ huniv₀
    have hal : a ≤ l := a_le_l_of_isUniversal hl1 hab hbc huniv
    have hble : b ≤ p + l := b_le_p_add_l_of_isUniversal hp hp7 hl1 hlp ha1 hab hbc huniv
    have hloc16 := locally_universal_mod16_of_prime_ge_7 hp hp7 huniv
    obtain ⟨hcop_ab, hcop_ac⟩ := coprime_ab_and_ac hp hl1 hlp ha1 hab hbc huniv
    by_cases hpb : p ∣ b
    · obtain ⟨hbp, u₀, hlu⟩ := b_eq_p_and_l_eq_sq_of_dvd hp hp7 hl1 hlp ha1 hab hbc huniv hpb
      rw [hbp] at hab hble hbc hcop_ab hloc16 huniv
      by_cases hpc : p ∣ c
      · rcases hpc with ⟨c₁, rfl⟩
        have hc₁_pos : 1 ≤ c₁ := by nlinarith
        have hcop_ac₁ : Nat.Coprime a c₁ := (Nat.coprime_mul_iff_right.mp hcop_ac).2
        exact Or.inl (Or.inl (Or.inr ⟨hp, hp7, l, a, c₁, u₀, hl1, hlp, ha1, hal, hc₁_pos,
          hlu, hcop_ac₁, hloc16, huniv⟩))
      · have hcop_bc : Nat.Coprime p c := hp.coprime_iff_not_dvd.mpr hpc
        exact Or.inl (Or.inr ⟨hp, hp7, l, a, p, c, hl1, hlp, ha1, hal, hab, hble, hbc,
          dvd_mul_right p c, fun h => hpc h.2, hcop_ab, hcop_ac, hcop_bc, hloc16, huniv⟩)
    · have hcop_bc : Nat.Coprime b c := coprime_bc_of_not_dvd_b hp hpb huniv
      by_cases hpc : p ∣ c
      · exact Or.inl (Or.inr ⟨hp, hp7, l, a, b, c, hl1, hlp, ha1, hal, hab, hble, hbc,
          dvd_mul_of_dvd_right hpc b, fun h => hpb h.1, hcop_ab, hcop_ac, hcop_bc, hloc16, huniv⟩)
      · exact Or.inr ⟨hp, hp7, l, a, b, c, hl1, hlp, ha1, hal, hab, hble, hbc,
          hpb, hpc, hcop_ab, hcop_ac, hcop_bc, hloc16, huniv⟩

private theorem main_implies : type_of% @OMA.S_arxiv_1906_02538_c2.main → H1 ∧ H2 ∧ H3 := by
  intro hm
  have hfst : (Prod.fst '' {q : ℕ × ℕ | q.1.Prime ∧ 1 ≤ q.2 ∧ q.2 < q.1 ∧
      ∃ a b c : ℕ, 0 < a ∧ 0 < b ∧ 0 < c ∧ IsUniversal q.1 q.2 a b c}).Finite :=
    hm.image Prod.fst
  refine ⟨hfst.subset ?_, hfst.subset ?_, hfst.subset ?_⟩
  · rintro p ⟨hp, _, l, a, c₁, _, hl1, hlp, ha1, _, hc₁, _, _, _, huniv⟩
    exact ⟨(p, l), ⟨hp, hl1, hlp, a, p, p * c₁, ha1, hp.pos, Nat.mul_pos hp.pos hc₁, huniv⟩, rfl⟩
  · rintro p ⟨hp, _, l, a, b, c, hl1, hlp, ha1, _, hab, _, hbc, _, _, _, _, _, _, huniv⟩
    exact ⟨(p, l), ⟨hp, hl1, hlp, a, b, c, ha1, lt_of_lt_of_le ha1 hab,
      lt_of_lt_of_le (lt_of_lt_of_le ha1 hab) hbc, huniv⟩, rfl⟩
  · rintro p ⟨hp, _, l, a, b, c, hl1, hlp, ha1, _, hab, _, hbc, _, _, _, _, _, _, huniv⟩
    exact ⟨(p, l), ⟨hp, hl1, hlp, a, b, c, ha1, lt_of_lt_of_le ha1 hab,
      lt_of_lt_of_le (lt_of_lt_of_le ha1 hab) hbc, huniv⟩, rfl⟩

end OMA.R_arxiv_1906_02538_c2_R1
