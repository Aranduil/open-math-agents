import OMAReductions.R_mo_134257_R1_H1_R1

-- Credit: @kumagi
-- Source: MathOverflow 134257
-- Extends my even-exponent argument in PR #403575 to odd exponents.
namespace OMA.R_mo_134257_R1_H1_R1_H2_R1

open OMA.S_mo_134257

-- Source: reductions/mo-134257.R1.H1.R1.lean (PR #187120)
-- Credit: @pmaster for ppd_order and the primitive-core identities below.
private lemma ppd_order {q n s : ℕ} (hq : 0 < q) (hn : 0 < n) :
    s ∈ OMA.S_mo_134257.ppd q n ↔ s.Prime ∧ orderOf (q : ZMod s) = n := by
  have hd (i : ℕ) : s ∣ q ^ i - 1 ↔ (q : ZMod s) ^ i = 1 := by
    rw [← Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ hq), ← ZMod.natCast_eq_natCast_iff]
    simp [eq_comm]
  change (_ ∧ _ ∧ _) ↔ _
  simp only [hd, orderOf_eq_iff hn]
  tauto

private lemma half_spec {q : ℕ} (hq : Odd q) :
    2 * ((q ^ 2 + 1) / 2) = q ^ 2 + 1 ∧ Odd ((q ^ 2 + 1) / 2) := by
  obtain ⟨k, rfl⟩ := hq
  have h : (2 * k + 1) ^ 2 + 1 = 2 * (2 * (k ^ 2 + k) + 1) := by ring
  simp only [h, Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
  exact ⟨trivial, ⟨_, rfl⟩⟩

private lemma order_two_pow {M : Type*} [Monoid M] (x : M) (k : ℕ) :
    orderOf x = 2 ^ (k + 1) ↔ x ^ (2 ^ (k + 1)) = 1 ∧ x ^ (2 ^ k) ≠ 1 := by
  constructor
  · intro h
    obtain ⟨full, short⟩ := (orderOf_eq_iff (by positivity)).mp h
    exact ⟨full, short _ (by simp [pow_succ]) (by positivity)⟩
  · rintro ⟨full, short⟩
    exact orderOf_eq_prime_pow (p := 2) short full

private lemma ppd_four_iff {x s : ℕ} (hx : Odd x) :
    s ∈ OMA.S_mo_134257.ppd x 4 ↔ s ∈ ((x ^ 2 + 1) / 2).primeFactors := by
  have ⟨hh, ho⟩ := half_spec hx
  rw [ppd_order hx.pos (by decide), Nat.mem_primeFactors_of_ne_zero ho.pos.ne']
  refine and_congr_right fun hs => ?_
  have : Fact s.Prime := ⟨hs⟩
  have criterion : orderOf (x : ZMod s) = 4 ↔
      (x : ZMod s) ^ 4 = 1 ∧ (x : ZMod s) ^ 2 ≠ 1 := order_two_pow _ 1
  rw [criterion]
  by_cases h2 : s = 2
  · subst s
    have hx1 : (x : ZMod 2) = 1 := by
      obtain ⟨k, rfl⟩ := hx
      push_cast
      have hz : (2 : ZMod 2) = 0 := (ZMod.natCast_eq_zero_iff 2 2).mpr dvd_rfl
      rw [hz, zero_mul, zero_add]
    simp [hx1, ho.not_two_dvd_nat]
  · have : Fact (2 < s) := ⟨lt_of_le_of_ne hs.two_le (Ne.symm h2)⟩
    have hf : s ∣ (x ^ 2 + 1) / 2 ↔ s ∣ x ^ 2 + 1 := by
      conv_rhs => rw [← hh]
      rw [hs.dvd_mul, or_iff_right
        (fun h => h2 ((Nat.prime_dvd_prime_iff_eq hs Nat.prime_two).mp h))]
    rw [hf, ← ZMod.natCast_eq_zero_iff, Nat.cast_add, Nat.cast_pow, Nat.cast_one,
      ← eq_neg_iff_add_eq_zero]
    constructor
    · rintro ⟨h4, hsq⟩
      exact (sq_eq_one_iff.mp (by simpa only [← pow_mul] using h4)).resolve_left hsq
    · intro h
      have hf' : (x : ZMod s) ^ 4 = ((x : ZMod s) ^ 2) ^ 2 := by rw [← pow_mul]
      exact ⟨by rw [hf', h]; norm_num, h ▸ ZMod.neg_one_ne_one⟩

private lemma ppd_eight_iff {x s : ℕ} (hx : Odd x) :
    s ∈ OMA.S_mo_134257.ppd x 8 ↔ s ∈ ((x ^ 4 + 1) / 2).primeFactors := by
  have hsq : OMA.S_mo_134257.ppd x 8 = OMA.S_mo_134257.ppd (x ^ 2) 4 := by
    ext t
    rw [ppd_order hx.pos (by decide), ppd_order (pow_pos hx.pos _) (by decide), Nat.cast_pow]
    refine and_congr_right fun _ => ?_
    change (orderOf (x : ZMod t) = 2 ^ (2 + 1)) ↔ orderOf ((x : ZMod t) ^ 2) = 2 ^ (1 + 1)
    rw [order_two_pow, order_two_pow]
    simp only [← pow_mul]
    rfl
  rw [hsq, ppd_four_iff hx.pow]
  have hp : (x ^ 2) ^ 2 = x ^ 4 := by ring
  rw [hp]

private lemma gcd_strip_primeFactors {N p s : ℕ} (hp : p.Prime) (hN : 0 < N)
    (hnot_sq : ¬ p ^ 2 ∣ N) :
    s ∈ (N / Nat.gcd N p).primeFactors ↔ s.Prime ∧ s ∣ N ∧ s ≠ p := by
  have hg_dvd : Nat.gcd N p ∣ N := Nat.gcd_dvd_left N p
  have hg_dvd_p : Nat.gcd N p ∣ p := Nat.gcd_dvd_right N p
  have hg_pos : 0 < Nat.gcd N p := Nat.gcd_pos_of_pos_left p hN
  have hq_pos : 0 < N / Nat.gcd N p := Nat.div_pos (Nat.le_of_dvd hN hg_dvd) hg_pos
  rw [Nat.mem_primeFactors_of_ne_zero hq_pos.ne']
  refine and_congr_right fun hs => ?_
  rcases (Nat.dvd_prime hp).mp hg_dvd_p with hg1 | hgp
  · rw [hg1, Nat.div_one]
    have hnp : ¬ p ∣ N := fun h => by
      have : p ∣ Nat.gcd N p := Nat.dvd_gcd h dvd_rfl
      rw [hg1] at this
      exact hp.not_dvd_one this
    exact ⟨fun hd => ⟨hd, fun e => hnp (e ▸ hd)⟩, fun ⟨hd, _⟩ => hd⟩
  · rw [hgp]
    have hmul : p * (N / p) = N := Nat.mul_div_cancel' (hgp ▸ hg_dvd)
    have hnp_q : ¬ p ∣ N / p := fun hd => by
      obtain ⟨k, hk⟩ := hd
      apply hnot_sq
      refine ⟨k, ?_⟩
      calc N = p * (N / p) := hmul.symm
        _ = p * (p * k) := by rw [hk]
        _ = p ^ 2 * k := by ring
    constructor
    · intro hd
      exact ⟨hd.trans ⟨p, by rw [mul_comm, hmul]⟩, fun e => hnp_q (e ▸ hd)⟩
    · rintro ⟨hd, hne⟩
      have hcop : Nat.Coprime s p :=
        (hs.coprime_iff_not_dvd).mpr (fun h => hne ((Nat.prime_dvd_prime_iff_eq hs hp).mp h))
      exact hcop.dvd_of_dvd_mul_left (hmul.symm ▸ hd)

private lemma orderOf_eq_prime_iff {G : Type*} [Monoid G] {a : G} {p : ℕ} (hp : p.Prime) :
    orderOf a = p ↔ a ^ p = 1 ∧ a ≠ 1 := by
  have : Fact p.Prime := ⟨hp⟩
  constructor
  · intro ho
    obtain ⟨hf, hs⟩ := (orderOf_eq_iff hp.pos).mp ho
    exact ⟨hf, by simpa using hs 1 hp.one_lt (by decide)⟩
  · rintro ⟨hf, hne⟩
    simpa using orderOf_eq_prime_pow (p := p) (n := 0) (by simpa using hne) (by simpa using hf)

private lemma ppd_three_iff {x s : ℕ} (hx : 0 < x) :
    s ∈ OMA.S_mo_134257.ppd x 3 ↔
      s ∈ ((x ^ 2 + x + 1) / Nat.gcd (x ^ 2 + x + 1) 3).primeFactors := by
  have h9 : ¬ 3 ^ 2 ∣ x ^ 2 + x + 1 := by
    have hfin : ∀ u : Fin 9, (u.1 ^ 2 + u.1 + 1) % 9 ≠ 0 := by decide
    intro hd
    have hmod : (x ^ 2 + x + 1) % 9 = 0 := Nat.mod_eq_zero_of_dvd hd
    have hm : x ≡ x % 9 [MOD 9] := (Nat.mod_modEq x 9).symm
    have heq : (x ^ 2 + x + 1) % 9 = ((x % 9) ^ 2 + (x % 9) + 1) % 9 :=
      ((hm.pow 2).add hm).add rfl
    exact hfin ⟨x % 9, Nat.mod_lt x (by decide)⟩ (heq ▸ hmod)
  rw [ppd_order hx (by decide), gcd_strip_primeFactors Nat.prime_three (by positivity) h9]
  refine and_congr_right fun hs => ?_
  have : Fact s.Prime := ⟨hs⟩
  rw [orderOf_eq_prime_iff Nat.prime_three, ← ZMod.natCast_eq_zero_iff]
  push_cast
  constructor
  · rintro ⟨h3, hne1⟩
    have hfac : ((x : ZMod s) - 1) * ((x : ZMod s) ^ 2 + x + 1) = 0 := by
      linear_combination h3
    have h0 : (x : ZMod s) ^ 2 + x + 1 = 0 :=
      (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr hne1)
    refine ⟨h0, ?_⟩
    rintro rfl
    have hf : (x : ZMod 3) ^ 3 = x := ZMod.pow_card (x : ZMod 3)
    exact hne1 (hf.symm.trans h3)
  · rintro ⟨h0, hne3⟩
    have h3 : (x : ZMod s) ^ 3 = 1 := by linear_combination ((x : ZMod s) - 1) * h0
    refine ⟨h3, fun hx1 => ?_⟩
    rw [hx1] at h0
    norm_num at h0
    have hdvd : s ∣ 3 := (ZMod.natCast_eq_zero_iff 3 s).mp h0
    exact hne3 ((Nat.prime_dvd_prime_iff_eq hs Nat.prime_three).mp hdvd)

private lemma ppd_five_iff {x s : ℕ} (hx : 0 < x) :
    s ∈ OMA.S_mo_134257.ppd x 5 ↔
      s ∈ ((x ^ 4 + x ^ 3 + x ^ 2 + x + 1) /
        Nat.gcd (x ^ 4 + x ^ 3 + x ^ 2 + x + 1) 5).primeFactors := by
  have h25 : ¬ 5 ^ 2 ∣ x ^ 4 + x ^ 3 + x ^ 2 + x + 1 := by
    intro hd
    have hd5 : 5 ∣ x ^ 4 + x ^ 3 + x ^ 2 + x + 1 := dvd_trans ⟨5, by ring⟩ hd
    have hfin : ∀ u : Fin 5, (u.1 ^ 4 + u.1 ^ 3 + u.1 ^ 2 + u.1 + 1) % 5 = 0 → u.1 = 1 := by
      decide
    have hm : x ≡ x % 5 [MOD 5] := (Nat.mod_modEq x 5).symm
    have heq : (x ^ 4 + x ^ 3 + x ^ 2 + x + 1) % 5 =
        ((x % 5) ^ 4 + (x % 5) ^ 3 + (x % 5) ^ 2 + (x % 5) + 1) % 5 :=
      ((((hm.pow 4).add (hm.pow 3)).add (hm.pow 2)).add hm).add rfl
    have hx5 : x % 5 = 1 :=
      hfin ⟨x % 5, Nat.mod_lt x (by decide)⟩ (heq ▸ Nat.mod_eq_zero_of_dvd hd5)
    obtain ⟨k, hk⟩ : ∃ k, x = 5 * k + 1 := ⟨x / 5, by omega⟩
    have hexp : x ^ 4 + x ^ 3 + x ^ 2 + x + 1 =
        25 * (25 * k ^ 4 + 25 * k ^ 3 + 10 * k ^ 2 + 2 * k) + 5 := by rw [hk]; ring
    omega
  rw [ppd_order hx (by decide), gcd_strip_primeFactors (by decide) (by positivity) h25]
  refine and_congr_right fun hs => ?_
  have : Fact s.Prime := ⟨hs⟩
  rw [orderOf_eq_prime_iff (by decide : Nat.Prime 5), ← ZMod.natCast_eq_zero_iff]
  push_cast
  constructor
  · rintro ⟨h5, hne1⟩
    have hfac : ((x : ZMod s) - 1) *
        ((x : ZMod s) ^ 4 + (x : ZMod s) ^ 3 + (x : ZMod s) ^ 2 + x + 1) = 0 := by
      linear_combination h5
    have h0 := (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr hne1)
    refine ⟨h0, ?_⟩
    rintro rfl
    have hf : (x : ZMod 5) ^ 5 = x := ZMod.pow_card (x : ZMod 5)
    exact hne1 (hf.symm.trans h5)
  · rintro ⟨h0, hne5⟩
    have h5 : (x : ZMod s) ^ 5 = 1 := by linear_combination ((x : ZMod s) - 1) * h0
    refine ⟨h5, fun hx1 => ?_⟩
    rw [hx1] at h0
    norm_num at h0
    have hdvd : s ∣ 5 := (ZMod.natCast_eq_zero_iff 5 s).mp h0
    exact hne5 ((Nat.prime_dvd_prime_iff_eq hs (by decide)).mp hdvd)

private lemma ppd_seven_iff {x s : ℕ} (hx : 0 < x) :
    s ∈ OMA.S_mo_134257.ppd x 7 ↔
      s ∈ ((x ^ 6 + x ^ 5 + x ^ 4 + x ^ 3 + x ^ 2 + x + 1) /
        Nat.gcd (x ^ 6 + x ^ 5 + x ^ 4 + x ^ 3 + x ^ 2 + x + 1) 7).primeFactors := by
  have h49 : ¬ 7 ^ 2 ∣ x ^ 6 + x ^ 5 + x ^ 4 + x ^ 3 + x ^ 2 + x + 1 := by
    intro hd
    have hd7 : 7 ∣ x ^ 6 + x ^ 5 + x ^ 4 + x ^ 3 + x ^ 2 + x + 1 := dvd_trans ⟨7, by ring⟩ hd
    have hfin : ∀ u : Fin 7,
        (u.1 ^ 6 + u.1 ^ 5 + u.1 ^ 4 + u.1 ^ 3 + u.1 ^ 2 + u.1 + 1) % 7 = 0 → u.1 = 1 := by decide
    have hm : x ≡ x % 7 [MOD 7] := (Nat.mod_modEq x 7).symm
    have heq : (x ^ 6 + x ^ 5 + x ^ 4 + x ^ 3 + x ^ 2 + x + 1) % 7 =
        ((x % 7) ^ 6 + (x % 7) ^ 5 + (x % 7) ^ 4 + (x % 7) ^ 3 +
          (x % 7) ^ 2 + (x % 7) + 1) % 7 :=
      ((((((hm.pow 6).add (hm.pow 5)).add (hm.pow 4)).add (hm.pow 3)).add
        (hm.pow 2)).add hm).add rfl
    have hx7 : x % 7 = 1 :=
      hfin ⟨x % 7, Nat.mod_lt x (by decide)⟩ (heq ▸ Nat.mod_eq_zero_of_dvd hd7)
    obtain ⟨k, hk⟩ : ∃ k, x = 7 * k + 1 := ⟨x / 7, by omega⟩
    have hexp : x ^ 6 + x ^ 5 + x ^ 4 + x ^ 3 + x ^ 2 + x + 1 =
        49 * (2401 * k ^ 6 + 2401 * k ^ 5 + 1029 * k ^ 4 + 245 * k ^ 3 +
          35 * k ^ 2 + 3 * k) + 7 := by
      rw [hk]; ring
    omega
  rw [ppd_order hx (by decide), gcd_strip_primeFactors (by decide) (by positivity) h49]
  refine and_congr_right fun hs => ?_
  have : Fact s.Prime := ⟨hs⟩
  rw [orderOf_eq_prime_iff (by decide : Nat.Prime 7), ← ZMod.natCast_eq_zero_iff]
  push_cast
  constructor
  · rintro ⟨h7, hne1⟩
    have hfac : ((x : ZMod s) - 1) * ((x : ZMod s) ^ 6 + (x : ZMod s) ^ 5 +
        (x : ZMod s) ^ 4 + (x : ZMod s) ^ 3 + (x : ZMod s) ^ 2 + x + 1) = 0 := by
      linear_combination h7
    have h0 := (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr hne1)
    refine ⟨h0, ?_⟩
    rintro rfl
    have hf : (x : ZMod 7) ^ 7 = x := ZMod.pow_card (x : ZMod 7)
    exact hne1 (hf.symm.trans h7)
  · rintro ⟨h0, hne7⟩
    have h7 : (x : ZMod s) ^ 7 = 1 := by linear_combination ((x : ZMod s) - 1) * h0
    refine ⟨h7, fun hx1 => ?_⟩
    rw [hx1] at h0
    norm_num at h0
    have hdvd : s ∣ 7 := (ZMod.natCast_eq_zero_iff 7 s).mp h0
    exact hne7 ((Nat.prime_dvd_prime_iff_eq hs (by decide)).mp hdvd)

private lemma ppd_nine_iff {x s : ℕ} (hx : 0 < x) :
    s ∈ OMA.S_mo_134257.ppd x 9 ↔
      s ∈ ((x ^ 6 + x ^ 3 + 1) / Nat.gcd (x ^ 6 + x ^ 3 + 1) 3).primeFactors := by
  have h9 : ¬ 3 ^ 2 ∣ x ^ 6 + x ^ 3 + 1 := by
    have hfin : ∀ u : Fin 9, (u.1 ^ 6 + u.1 ^ 3 + 1) % 9 ≠ 0 := by decide
    intro hd
    have hmod := Nat.mod_eq_zero_of_dvd hd
    have hm : x ≡ x % 9 [MOD 9] := (Nat.mod_modEq x 9).symm
    have heq : (x ^ 6 + x ^ 3 + 1) % 9 = ((x % 9) ^ 6 + (x % 9) ^ 3 + 1) % 9 :=
      ((hm.pow 6).add (hm.pow 3)).add rfl
    exact hfin ⟨x % 9, Nat.mod_lt x (by decide)⟩ (heq ▸ hmod)
  rw [ppd_order hx (by decide), gcd_strip_primeFactors Nat.prime_three (by positivity) h9]
  refine and_congr_right fun hs => ?_
  have : Fact s.Prime := ⟨hs⟩
  have hpow9 : orderOf (x : ZMod s) = 9 ↔ (x : ZMod s) ^ 9 = 1 ∧ (x : ZMod s) ^ 3 ≠ 1 := by
    constructor
    · intro ho
      obtain ⟨hfull, hshort⟩ := (orderOf_eq_iff (by decide : 0 < 9)).mp ho
      exact ⟨hfull, hshort 3 (by decide) (by decide)⟩
    · rintro ⟨hfull, hshort⟩
      exact orderOf_eq_prime_pow (p := 3) (n := 1) hshort hfull
  rw [hpow9, ← ZMod.natCast_eq_zero_iff]
  push_cast
  constructor
  · rintro ⟨hfull, hne⟩
    have hfac : ((x : ZMod s) ^ 3 - 1) * ((x : ZMod s) ^ 6 + (x : ZMod s) ^ 3 + 1) = 0 := by
      linear_combination hfull
    have h0 := (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr hne)
    refine ⟨h0, ?_⟩
    rintro rfl
    have hf3 : (x : ZMod 3) ^ 3 = x := ZMod.pow_card (x : ZMod 3)
    have hf9 : (x : ZMod 3) ^ 9 = (x : ZMod 3) ^ 3 := by
      have : (x : ZMod 3) ^ 9 = ((x : ZMod 3) ^ 3) ^ 3 := by ring
      rw [this, hf3, hf3]
    exact hne (hf9.symm.trans hfull)
  · rintro ⟨h0, hne3⟩
    have hfull : (x : ZMod s) ^ 9 = 1 := by linear_combination ((x : ZMod s) ^ 3 - 1) * h0
    refine ⟨hfull, fun hx3 => ?_⟩
    have h3zero : (3 : ZMod s) = 0 := by
      have h6 : (x : ZMod s) ^ 6 = ((x : ZMod s) ^ 3) ^ 2 := by ring
      rw [h6, hx3] at h0
      norm_num at h0
      exact h0
    have hdvd : s ∣ 3 := (ZMod.natCast_eq_zero_iff 3 s).mp h3zero
    exact hne3 ((Nat.prime_dvd_prime_iff_eq hs Nat.prime_three).mp hdvd)

private lemma orderOf_eq_two_mul_prime {G : Type*} [Monoid G] {a : G} {p : ℕ}
    (hp : p.Prime) (hp2 : 2 < p) :
    orderOf a = 2 * p ↔ a ^ (2 * p) = 1 ∧ a ^ p ≠ 1 ∧ a ^ 2 ≠ 1 := by
  constructor
  · intro ho
    obtain ⟨hf, hs⟩ := (orderOf_eq_iff (by positivity)).mp ho
    exact ⟨hf, hs p (by omega) (by omega), hs 2 (by omega) (by omega)⟩
  · rintro ⟨hf, hnp, hn2⟩
    have hdvd : orderOf a ∣ 2 * p := orderOf_dvd_iff_pow_eq_one.mpr hf
    have hpos : 0 < orderOf a := Nat.pos_of_dvd_of_pos hdvd (by positivity)
    by_cases hcop : Nat.Coprime (orderOf a) p
    · have hd2 : orderOf a ∣ 2 := hcop.dvd_of_dvd_mul_right hdvd
      exact False.elim (hn2 (orderOf_dvd_iff_pow_eq_one.mp hd2))
    · have hp_dvd : p ∣ orderOf a := hp.dvd_iff_not_coprime.mpr (fun hc => hcop hc.symm)
      obtain ⟨k, hk⟩ := hp_dvd
      have hk_dvd : k ∣ 2 := by
        have : p * k ∣ p * 2 := by simpa [hk, mul_comm] using hdvd
        exact Nat.dvd_of_mul_dvd_mul_left hp.pos this
      have hk_le : k ≤ 2 := Nat.le_of_dvd (by decide) hk_dvd
      rcases Nat.eq_zero_or_pos k with rfl | hk_pos
      · simp at hk
        omega
      · interval_cases k
        · rw [mul_one] at hk
          exact False.elim (hnp (hk ▸ pow_orderOf_eq_one a))
        · rw [hk, mul_comm]

private lemma ppd_six_iff {x s : ℕ} (hx : Odd x) :
    s ∈ OMA.S_mo_134257.ppd x 6 ↔
      s ∈ ((x ^ 2 - x + 1) / Nat.gcd (x ^ 2 - x + 1) 3).primeFactors := by
  have hx1 : 1 ≤ x := hx.pos
  have hx2 : x ≤ x ^ 2 := by nlinarith
  have hc6_odd : Odd (x ^ 2 - x + 1) := by
    obtain ⟨k, rfl⟩ := hx
    have heq : (2 * k + 1) ^ 2 - (2 * k + 1) + 1 = 2 * (2 * k ^ 2 + k) + 1 := by
      zify [show 2 * k + 1 ≤ (2 * k + 1) ^ 2 by nlinarith]
      ring
    exact ⟨2 * k ^ 2 + k, heq⟩
  have h9 : ¬ 3 ^ 2 ∣ x ^ 2 - x + 1 := by
    intro hd
    have hzdvd : (9 : ℤ) ∣ (x : ℤ) ^ 2 - x + 1 := by
      have : ((x ^ 2 - x + 1 : ℕ) : ℤ) = (x : ℤ) ^ 2 - x + 1 := by zify [hx2]
      exact this ▸ Int.natCast_dvd_natCast.mpr hd
    have hfin : ∀ u : Fin 9, ((u.1 : ℤ) ^ 2 - u.1 + 1) % 9 ≠ 0 := by decide
    have hm : (x : ℤ) ≡ ((x % 9 : ℕ) : ℤ) [ZMOD 9] := by
      rw [Int.modEq_iff_dvd]
      refine ⟨-(x / 9 : ℕ), ?_⟩
      have := Nat.mod_add_div x 9
      omega
    have heq : ((x : ℤ) ^ 2 - x + 1) % 9 =
        (((x % 9 : ℕ) : ℤ) ^ 2 - (x % 9 : ℕ) + 1) % 9 :=
      ((hm.pow 2).sub hm).add rfl
    exact hfin ⟨x % 9, Nat.mod_lt x (by decide)⟩ (heq ▸ Int.emod_eq_zero_of_dvd hzdvd)
  rw [ppd_order hx.pos (by decide), gcd_strip_primeFactors Nat.prime_three hc6_odd.pos h9]
  refine and_congr_right fun hs => ?_
  have : Fact s.Prime := ⟨hs⟩
  rw [show (6 : ℕ) = 2 * 3 by rfl, orderOf_eq_two_mul_prime Nat.prime_three (by decide)]
  by_cases hs2 : s = 2
  · subst hs2
    have hx_z2 : (x : ZMod 2) = 1 := by
      obtain ⟨k, rfl⟩ := hx
      push_cast
      have hz : (2 : ZMod 2) = 0 := (ZMod.natCast_eq_zero_iff 2 2).mpr dvd_rfl
      rw [hz, zero_mul, zero_add]
    simp [hx_z2, hc6_odd.not_two_dvd_nat]
  · have : Fact (2 < s) := ⟨lt_of_le_of_ne hs.two_le (Ne.symm hs2)⟩
    have hdvd_iff : s ∣ x ^ 2 - x + 1 ↔ ((x : ZMod s) ^ 2 - x + 1) = 0 := by
      rw [← Int.natCast_dvd_natCast]
      have hcast : ((x ^ 2 - x + 1 : ℕ) : ℤ) = (x : ℤ) ^ 2 - x + 1 := by zify [hx2]
      rw [hcast, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
      push_cast
      rfl
    rw [hdvd_iff]
    constructor
    · rintro ⟨h6, hn3, hn2⟩
      have h3neg : (x : ZMod s) ^ 3 = -1 :=
        (sq_eq_one_iff.mp (by simpa only [← pow_mul, mul_comm 2 3] using h6)).resolve_left hn3
      have hxn1 : (x : ZMod s) ≠ -1 := fun h => hn2 (by rw [h]; norm_num)
      have hfac : ((x : ZMod s) + 1) * ((x : ZMod s) ^ 2 - x + 1) = 0 := by
        have : (x : ZMod s) ^ 3 + 1 = 0 := eq_neg_iff_add_eq_zero.mp h3neg
        linear_combination this
      have h0 := (mul_eq_zero.mp hfac).resolve_left (fun h => hxn1 (eq_neg_iff_add_eq_zero.mpr h))
      refine ⟨h0, ?_⟩
      rintro rfl
      have hf : (x : ZMod 3) ^ 3 = x := ZMod.pow_card (x : ZMod 3)
      exact hxn1 (hf.symm.trans h3neg)
    · rintro ⟨h0, hne3⟩
      have h3neg : (x : ZMod s) ^ 3 = -1 := by
        apply eq_neg_iff_add_eq_zero.mpr
        linear_combination ((x : ZMod s) + 1) * h0
      have h6 : (x : ZMod s) ^ (2 * 3) = 1 := by
        rw [mul_comm, pow_mul, h3neg]
        norm_num
      have hn3 : (x : ZMod s) ^ 3 ≠ 1 := h3neg ▸ ZMod.neg_one_ne_one
      refine ⟨h6, hn3, fun h2 => ?_⟩
      rcases sq_eq_one_iff.mp h2 with hx1 | hxn1
      · rw [hx1, one_pow] at hn3
        exact hn3 rfl
      · rw [hxn1] at h0
        norm_num at h0
        have hdvd3 : s ∣ 3 := (ZMod.natCast_eq_zero_iff 3 s).mp h0
        exact hne3 ((Nat.prime_dvd_prime_iff_eq hs Nat.prime_three).mp hdvd3)

private lemma ppd_ten_iff {x s : ℕ} (hx : Odd x) :
    s ∈ OMA.S_mo_134257.ppd x 10 ↔
      s ∈ ((x ^ 4 - x ^ 3 + x ^ 2 - x + 1) /
        Nat.gcd (x ^ 4 - x ^ 3 + x ^ 2 - x + 1) 5).primeFactors := by
  have hx2 : x ≤ x ^ 2 := by nlinarith [hx.pos]
  have hx4 : x ^ 3 ≤ x ^ 4 := by
    have : 1 ≤ x := hx.pos
    exact Nat.pow_le_pow_right hx.pos (by decide)
  have hcast10 : ((x ^ 4 - x ^ 3 + x ^ 2 - x + 1 : ℕ) : ℤ) =
      (x : ℤ) ^ 4 - (x : ℤ) ^ 3 + (x : ℤ) ^ 2 - x + 1 := by
    have hsub2 : x ≤ x ^ 4 - x ^ 3 + x ^ 2 := by omega
    zify [hx4, hsub2]
  have hc10_odd : Odd (x ^ 4 - x ^ 3 + x ^ 2 - x + 1) := by
    obtain ⟨k, rfl⟩ := hx
    have hsub_a : (2 * k + 1) ^ 3 ≤ (2 * k + 1) ^ 4 :=
      Nat.pow_le_pow_right (by omega) (by decide)
    have hsub_b : 2 * k + 1 ≤ (2 * k + 1) ^ 4 - (2 * k + 1) ^ 3 + (2 * k + 1) ^ 2 := by
      have : 2 * k + 1 ≤ (2 * k + 1) ^ 2 := by nlinarith
      omega
    refine ⟨8 * k ^ 4 + 12 * k ^ 3 + 8 * k ^ 2 + 2 * k, ?_⟩
    zify [hsub_a, hsub_b]
    ring
  have h25 : ¬ 5 ^ 2 ∣ x ^ 4 - x ^ 3 + x ^ 2 - x + 1 := by
    intro hd
    have hd5 : (5 : ℤ) ∣ (x : ℤ) ^ 4 - (x : ℤ) ^ 3 + (x : ℤ) ^ 2 - x + 1 :=
      dvd_trans ⟨5, by ring⟩ (hcast10 ▸ Int.natCast_dvd_natCast.mpr hd)
    have hfin : ∀ u : Fin 5,
        ((u.1 : ℤ) ^ 4 - (u.1 : ℤ) ^ 3 + (u.1 : ℤ) ^ 2 - u.1 + 1) % 5 = 0 → u.1 = 4 := by decide
    have hm : (x : ℤ) ≡ ((x % 5 : ℕ) : ℤ) [ZMOD 5] := by
      rw [Int.modEq_iff_dvd]
      refine ⟨-(x / 5 : ℕ), ?_⟩
      have := Nat.mod_add_div x 5
      omega
    have heq : ((x : ℤ) ^ 4 - (x : ℤ) ^ 3 + (x : ℤ) ^ 2 - x + 1) % 5 =
        (((x % 5 : ℕ) : ℤ) ^ 4 - ((x % 5 : ℕ) : ℤ) ^ 3 +
          ((x % 5 : ℕ) : ℤ) ^ 2 - (x % 5 : ℕ) + 1) % 5 :=
      ((((hm.pow 4).sub (hm.pow 3)).add (hm.pow 2)).sub hm).add (Int.ModEq.refl 1)
    have hx5 : x % 5 = 4 :=
      hfin ⟨x % 5, Nat.mod_lt x (by decide)⟩ (heq ▸ Int.emod_eq_zero_of_dvd hd5)
    obtain ⟨k, hk⟩ : ∃ k, x = 5 * k + 4 := ⟨x / 5, by omega⟩
    have hexp : (x : ℤ) ^ 4 - (x : ℤ) ^ 3 + (x : ℤ) ^ 2 - x + 1 =
        25 * (25 * (k : ℤ) ^ 4 + 75 * (k : ℤ) ^ 3 + 85 * (k : ℤ) ^ 2 + 43 * k + 8) + 5 := by
      rw [hk]; push_cast; ring
    have hzdvd : (25 : ℤ) ∣ (x : ℤ) ^ 4 - (x : ℤ) ^ 3 + (x : ℤ) ^ 2 - x + 1 :=
      hcast10 ▸ Int.natCast_dvd_natCast.mpr hd
    rw [hexp] at hzdvd
    omega
  rw [ppd_order hx.pos (by decide), gcd_strip_primeFactors (by decide) hc10_odd.pos h25]
  refine and_congr_right fun hs => ?_
  have : Fact s.Prime := ⟨hs⟩
  rw [show (10 : ℕ) = 2 * 5 by rfl, orderOf_eq_two_mul_prime (by decide) (by decide)]
  by_cases hs2 : s = 2
  · subst hs2
    have hx_z2 : (x : ZMod 2) = 1 := by
      obtain ⟨k, rfl⟩ := hx
      push_cast
      have hz : (2 : ZMod 2) = 0 := (ZMod.natCast_eq_zero_iff 2 2).mpr dvd_rfl
      rw [hz, zero_mul, zero_add]
    simp [hx_z2, hc10_odd.not_two_dvd_nat]
  · have : Fact (2 < s) := ⟨lt_of_le_of_ne hs.two_le (Ne.symm hs2)⟩
    have hdvd_iff : s ∣ x ^ 4 - x ^ 3 + x ^ 2 - x + 1 ↔
        ((x : ZMod s) ^ 4 - (x : ZMod s) ^ 3 + (x : ZMod s) ^ 2 - x + 1) = 0 := by
      rw [← Int.natCast_dvd_natCast, hcast10, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
      push_cast
      rfl
    rw [hdvd_iff]
    constructor
    · rintro ⟨h10, hn5, hn2⟩
      have h5neg : (x : ZMod s) ^ 5 = -1 :=
        (sq_eq_one_iff.mp (by simpa only [← pow_mul, mul_comm 2 5] using h10)).resolve_left hn5
      have hxn1 : (x : ZMod s) ≠ -1 := fun h => hn2 (by rw [h]; norm_num)
      have hfac : ((x : ZMod s) + 1) *
          ((x : ZMod s) ^ 4 - (x : ZMod s) ^ 3 + (x : ZMod s) ^ 2 - x + 1) = 0 := by
        have : (x : ZMod s) ^ 5 + 1 = 0 := eq_neg_iff_add_eq_zero.mp h5neg
        linear_combination this
      have h0 := (mul_eq_zero.mp hfac).resolve_left (fun h => hxn1 (eq_neg_iff_add_eq_zero.mpr h))
      refine ⟨h0, ?_⟩
      rintro rfl
      have hf : (x : ZMod 5) ^ 5 = x := ZMod.pow_card (x : ZMod 5)
      exact hxn1 (hf.symm.trans h5neg)
    · rintro ⟨h0, hne5⟩
      have h5neg : (x : ZMod s) ^ 5 = -1 := by
        apply eq_neg_iff_add_eq_zero.mpr
        linear_combination ((x : ZMod s) + 1) * h0
      have h10 : (x : ZMod s) ^ (2 * 5) = 1 := by
        rw [mul_comm, pow_mul, h5neg]
        norm_num
      have hn5 : (x : ZMod s) ^ 5 ≠ 1 := h5neg ▸ ZMod.neg_one_ne_one
      refine ⟨h10, hn5, fun h2 => ?_⟩
      rcases sq_eq_one_iff.mp h2 with hx1 | hxn1
      · rw [hx1, one_pow] at hn5
        exact hn5 rfl
      · rw [hxn1] at h0
        norm_num at h0
        have hdvd5 : s ∣ 5 := (ZMod.natCast_eq_zero_iff 5 s).mp h0
        exact hne5 ((Nat.prime_dvd_prime_iff_eq hs (by decide)).mp hdvd5)

/-- A support-preserving increase beyond the exponent forces an
exceptional lift even after subtracting all multiplicity from the exponent. -/
def H1 : Prop := ∀ A B r t : ℕ, 0 < A → 1 < r → 0 < t →
    0 < B → ¬ B ∣ A*t → B ∣ r^t-1 → A.primeFactors = B.primeFactors →
    (∀ s ∈ B.primeFactors, Odd s) →
    ∃ s ∈ B.primeFactors, s^2 ∣ r^(s-1)-1 ∧
      (A*t).factorization s < B.factorization s ∧
      A.factorization s < (r^(s-1)-1).factorization s

/-- The residual case requires eight different base-r Wieferich primes,
with prescribed orders. Writing j=b/ord_q(r), their lift exponents
are at least 1+ceil(2j/3), in particular at least three for proper order. -/
def H2 : Prop := ∀ q r b : ℕ, q.Prime → r.Prime → Odd r → 23 ≤ q → Odd b → 5 ≤ b →
    (q % 8 = 1 ∨ q % 8 = 7) → (r % 8 = 1 ∨ r % 8 = 7) →
    r ∣ q - 1 → 2 * q + 1 ≤ r ^ b → q ∣ r ^ b - 1 →
    16 ∣ q ^ 2 - 1 →
    3 ^ (padicValNat 3 b + 1) ∣ q ^ 2 - 1 →
    5 ^ (padicValNat 5 b + 1) ∣ q ^ 4 - 1 →
    7 ^ (padicValNat 7 b + 1) ∣ q ^ 6 - 1 →
    (q % 8 = 1 ∧ (r ^ b) % 3 ≠ 1 → q % 3 = 1) →
    ((r ^ b) % 5 = 4 → q % 5 = 1 ∨ q % 5 = 4) →
    (q % 8 = 7 ∧ (r ^ b) % 3 = 2 → q % 3 = 2) →
    let j := b / orderOf (r : ZMod q)
    let w := j - j/3
    let c (m x : ℕ) := match m with
      | 3 => (x ^ 2 + x + 1) / (x ^ 2 + x + 1).gcd 3
      | 4 => (x ^ 2 + 1) / 2
      | 5 => (x ^ 4 + x ^ 3 + x ^ 2 + x + 1) / (x ^ 4 + x ^ 3 + x ^ 2 + x + 1).gcd 5
      | 6 => (x ^ 2 - x + 1) / (x ^ 2 - x + 1).gcd 3
      | 7 => (x ^ 6 + x ^ 5 + x ^ 4 + x ^ 3 + x ^ 2 + x + 1) /
          (x ^ 6 + x ^ 5 + x ^ 4 + x ^ 3 + x ^ 2 + x + 1).gcd 7
      | 8 => (x ^ 4 + 1) / 2
      | 9 => (x ^ 6 + x ^ 3 + 1) / (x ^ 6 + x ^ 3 + 1).gcd 3
      | _ => (x ^ 4 - x ^ 3 + x ^ 2 - x + 1) / (x ^ 4 - x ^ 3 + x ^ 2 - x + 1).gcd 5
    ¬ ∃ f : Fin 8 ↪ ℕ, ∀ i : Fin 8,
      let m := i.val + 3
      let s := f i
      ppd q m = ppd (r^b) m ∧ s ∈ ppd q m ∧ s^(w+1) ∣ r^(s-1)-1 ∧
      ((c m q)^w * (b*m)).factorization s < (c m (r^b)).factorization s ∧
      ((c m q)^w).factorization s < (r^(s-1)-1).factorization s

theorem exceptional : H1 := by
  intro A B r t ha hr ht hbp hg hd hsupp ho
  have hb : B ≠ 0 := hbp.ne'
  by_contra! hn
  apply hg
  apply (Nat.factorization_le_iff_dvd hb (by positivity)).mp
  intro s
  by_cases hs : s ∈ B.primeFactors
  · have hsp := Nat.prime_of_mem_primeFactors hs
    let _ : Fact s.Prime := ⟨hsp⟩
    have hsr : ¬s ∣ r := by
      intro h
      have hd' := (Nat.dvd_of_mem_primeFactors hs).trans hd
      have he := dvd_pow h ht.ne'
      exact hsp.not_dvd_one (by
        have := Nat.dvd_sub he hd'
        rwa [Nat.sub_sub_self (Nat.one_le_pow _ _ (by omega : 0 < r))] at this)
    have hc := (hsp.coprime_iff_not_dvd.mpr hsr).symm
    have hf : s ∣ r^(s-1)-1 := by
      have h := Nat.ModEq.pow_totient hc
      rw [Nat.totient_prime hsp] at h
      exact (Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ (by omega : 0 < r))).mp h.symm
    have hp := hsp.one_lt
    have hbig : 1 < r^(s-1) := one_lt_pow₀ hr (by omega)
    have aux : B ∣ (r^(s-1))^t - 1 := by
      rw [← pow_mul, mul_comm, pow_mul]
      exact hd.trans (by simpa using (Nat.sub_dvd_pow_sub_pow (r^t) 1 (s-1)))
    have he := (Nat.factorization_le_iff_dvd hb
      (Nat.sub_ne_zero_of_lt (one_lt_pow₀ hbig ht.ne'))).mpr aux s
    have hv := padicValNat.pow_sub_pow (ho s hs) hbig hf
      (fun d => hsr (hsp.dvd_of_dvd_pow d)) ht.ne'
    simp only [one_pow] at hv
    have hpos : 1 ≤ A.factorization s := by
      have hm := hs
      rw [← hsupp] at hm
      exact (hsp.pow_dvd_iff_le_factorization ha.ne').mp (by simpa using Nat.dvd_of_mem_primeFactors hm)
    by_contra! hviol
    have hle : (r^(s-1)-1).factorization s ≤ A.factorization s := by
      by_contra! hl
      exact (not_le.mpr hl) (hn s hs ((hsp.pow_dvd_iff_le_factorization (by omega)).mpr (by omega)) hviol)
    rw [Nat.factorization_mul ha.ne' ht.ne', Finsupp.add_apply] at hviol
    simp only [Nat.factorization_def _ hsp] at he hle hviol
    omega
  · have hz : B.factorization s = 0 := by
      simpa only [← Nat.support_factorization, Finsupp.notMem_support_iff] using hs
    simp [hz]

lemma order_gap {q r b : ℕ} (hq : q.Prime) (hr : 7 ≤ r) (hb : Odd b)
    (hrq : r ∣ q-1) (hqb : q ∣ r^b-1) :
    let d := orderOf (r : ZMod q)
    d ∣ q-1 ∧ b = d*(b/d) ∧ 3 ≤ d ∧ q < r^d ∧ Odd (b/d) := by
  let _ : Fact q.Prime := ⟨hq⟩
  intro d
  have hq1 := hq.one_lt
  have hrlt : r < q := by have := Nat.le_of_dvd (by omega : 0 < q-1) hrq; omega
  have hn : (r : ZMod q) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt (by omega) hrlt
  have dvd (n : ℕ) : d ∣ n ↔ q ∣ r^n-1 := by
    unfold d
    rw [orderOf_dvd_iff_pow_eq_one, ← Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ (by omega : 0 < r)),
      ← ZMod.natCast_eq_natCast_iff]
    simp [eq_comm]
  have hdb := (dvd b).mpr hqb
  have hmul := (Nat.mul_div_cancel' hdb).symm
  have hdp : 0 < d := Nat.pos_of_dvd_of_pos hdb hb.pos
  have hdq := (dvd d).mp (dvd_refl d)
  have hqd : q < r^d := by
    have hp := one_lt_pow₀ (by omega : 1 < r) hdp.ne'
    have := Nat.le_of_dvd (by omega : 0 < r^d-1) hdq
    omega
  have hdo : Odd d := by
    by_contra h
    exact hb.not_two_dvd_nat (dvd_trans (Nat.not_odd_iff_even.mp h).two_dvd hdb)
  have hd3 : 3 ≤ d := by
    rw [Nat.odd_iff] at hdo
    by_contra! h
    rw [show d = 1 by omega, pow_one] at hqd
    omega
  refine ⟨ZMod.orderOf_dvd_card_sub_one hn,hmul,hd3,hqd,?_⟩
  by_contra hj
  apply hb.not_two_dvd_nat
  exact hmul.symm ▸ dvd_mul_of_dvd_right (Nat.not_odd_iff_even.mp hj).two_dvd d

/-- The unused third of the exponent absorbs both the core constants
and the full exponent contribution, uniformly in j. -/
lemma quotient_growth {d j b w m : ℕ} (hd : 3 ≤ d) (hj : 3 ≤ j)
    (hb : b = d*j) (hw : w = j-j/3) (hm : m ≤ 10) :
    14 * 2^w * (b*m) < 49^(d*(j/3)) := by
  let l := j/3
  have hl : 1 ≤ l := by unfold l; omega
  have hj5 : j ≤ 5*l := by unfold l; omega
  have hw4 : w ≤ 4*l := by unfold l; omega
  have hdl : 3 ≤ d*l := by nlinarith
  have hfac : 2^w ≤ 3^(d*l) := by
    calc
      _ ≤ 2^(4*l) := Nat.pow_le_pow_right (by decide) hw4
      _ = (2^4)^l := by rw [pow_mul]
      _ ≤ (3^d)^l := Nat.pow_le_pow_left (by
        exact le_trans (by decide : 2^4 ≤ 3^3) (Nat.pow_le_pow_right (by decide) hd)) _
      _ = _ := by rw [pow_mul]
  have hexp : ∀ k : ℕ, 3 ≤ k → 700*k < 16^k := by
    intro k hk
    induction k,hk using Nat.le_induction with
    | base => decide
    | succ k hk ih => rw [pow_succ]; omega
  have hmb : b*m ≤ 50*(d*l) := by
    rw [hb]
    calc
      _ ≤ d*(5*l)*10 := by gcongr
      _ = _ := by ring
  calc
    _ ≤ 14 * 3^(d*l) * (50*(d*l)) := by gcongr
    _ = 3^(d*l)*(700*(d*l)) := by ring
    _ < 3^(d*l)*16^(d*l) := Nat.mul_lt_mul_of_pos_left (hexp _ hdl) (by positivity)
    _ ≤ 49^(d*l) := by rw [← mul_pow]; exact Nat.pow_le_pow_left (by decide) _

lemma proper_growth {q Y e b m A B n w : ℕ} (hq : 23 ≤ q) (hy : q^w * 7^e ≤ Y)
    (hg : 14 * 2^w * (b*m) < 49^e) (hn : 2 ≤ n)
    (ha : A ≤ 2*q^n) (hB : Y^n ≤ 14*B) : A^w*(b*m) < B := by
  have hsmall : 14 * 2^w * (b*m) < (7^e)^n := by
    have hh : 49^e = (7^e)^2 := by rw [show 49 = 7^2 by decide, ← pow_mul,
      mul_comm, pow_mul]
    rw [hh] at hg
    exact lt_of_lt_of_le hg (Nat.pow_le_pow_right (by positivity) hn)
  have htop : (q^n)^w * (7^e)^n ≤ Y^n := by
    simpa only [mul_pow, ← pow_mul, mul_comm w n] using Nat.pow_le_pow_left hy n
  have hh : A^w*(b*m) ≤ 2^w*(q^n)^w*(b*m) := by rw [← mul_pow]; gcongr
  have hl := Nat.mul_lt_mul_of_pos_left hsmall (show 0 < (q^n)^w by positivity)
  nlinarith

lemma core_bounds {N D X F : ℕ} (hD : D ∣ N) (hD' : D ≤ 7) (hp : 0 < D)
    (hx : 0 < X) (hl : X ≤ 2*N) (hu : N ≤ 2*X) (hd : N ∣ F) :
    0 < N/D ∧ N/D ∣ F ∧ N/D ≤ 2*X ∧ X ≤ 14*(N/D) := by
  have ht := Nat.mul_div_cancel' hD
  have hle := Nat.mul_le_mul_right (N/D) hD'
  refine ⟨Nat.div_pos (Nat.le_of_dvd (by omega) hD) hp,
    (Nat.div_dvd_of_dvd hD).trans hd,(Nat.div_le_self _ _).trans hu,?_⟩
  omega

lemma bounds3 (x : ℕ) (hx : 23 ≤ x) (ho : Odd x) :
    0 < (x^2+x+1)/((x^2+x+1).gcd 3) ∧ (x^2+x+1)/((x^2+x+1).gcd 3) ∣ x^3-1 ∧
    (x^2+x+1)/((x^2+x+1).gcd 3) ≤ 2*x^2 ∧ x^2 ≤ 14*((x^2+x+1)/((x^2+x+1).gcd 3)) := by
  refine core_bounds (Nat.gcd_dvd_left _ 3)
    ((Nat.le_of_dvd (by decide : 0 < 3) (Nat.gcd_dvd_right _ _)).trans (by decide))
    (Nat.gcd_pos_of_pos_right _ (by decide))
    (by positivity) ?_ ?_ ?_
  · obtain ⟨w,rfl⟩ := Nat.exists_eq_add_of_le hx; ring_nf; omega
  · obtain ⟨w,rfl⟩ := Nat.exists_eq_add_of_le hx; ring_nf; omega
  · refine ⟨x-1, ?_⟩
    have hm : 1 ≤ x^3 := Nat.one_le_pow _ _ (by omega)
    have ht : 1 ≤ x := by omega
    zify [hm,ht]
    ring

lemma bounds4 (x : ℕ) (hx : 23 ≤ x) (ho : Odd x) :
    0 < (x^2+1)/2 ∧ (x^2+1)/2 ∣ x^4-1 ∧
    (x^2+1)/2 ≤ 2*x^2 ∧ x^2 ≤ 14*((x^2+1)/2) := by
  refine core_bounds (show 2 ∣ x^2+1 from (show Odd (x^2) from ho.pow).add_one.two_dvd) (by decide) (by decide)
    (by positivity) ?_ ?_ ?_
  · obtain ⟨w,rfl⟩ := Nat.exists_eq_add_of_le hx; ring_nf; omega
  · obtain ⟨w,rfl⟩ := Nat.exists_eq_add_of_le hx; ring_nf; omega
  · refine ⟨x^2-1, ?_⟩
    have hm : 1 ≤ x^4 := Nat.one_le_pow _ _ (by omega)
    have ht : 1 ≤ x^2 := Nat.one_le_pow _ _ (by omega)
    zify [hm,ht]
    ring

lemma bounds5 (x : ℕ) (hx : 23 ≤ x) (ho : Odd x) :
    0 < (x^4+x^3+x^2+x+1)/((x^4+x^3+x^2+x+1).gcd 5) ∧ (x^4+x^3+x^2+x+1)/((x^4+x^3+x^2+x+1).gcd 5) ∣ x^5-1 ∧
    (x^4+x^3+x^2+x+1)/((x^4+x^3+x^2+x+1).gcd 5) ≤ 2*x^4 ∧ x^4 ≤ 14*((x^4+x^3+x^2+x+1)/((x^4+x^3+x^2+x+1).gcd 5)) := by
  refine core_bounds (Nat.gcd_dvd_left _ 5)
    ((Nat.le_of_dvd (by decide : 0 < 5) (Nat.gcd_dvd_right _ _)).trans (by decide))
    (Nat.gcd_pos_of_pos_right _ (by decide))
    (by positivity) ?_ ?_ ?_
  · obtain ⟨w,rfl⟩ := Nat.exists_eq_add_of_le hx; ring_nf; omega
  · obtain ⟨w,rfl⟩ := Nat.exists_eq_add_of_le hx; ring_nf; omega
  · refine ⟨x-1, ?_⟩
    have hm : 1 ≤ x^5 := Nat.one_le_pow _ _ (by omega)
    have ht : 1 ≤ x := by omega
    zify [hm,ht]
    ring

lemma bounds6 (x : ℕ) (hx : 23 ≤ x) (ho : Odd x) :
    0 < (x^2-x+1)/((x^2-x+1).gcd 3) ∧ (x^2-x+1)/((x^2-x+1).gcd 3) ∣ x^6-1 ∧
    (x^2-x+1)/((x^2-x+1).gcd 3) ≤ 2*x^2 ∧ x^2 ≤ 14*((x^2-x+1)/((x^2-x+1).gcd 3)) := by
  have hx2 : x ≤ x^2 := by nlinarith
  refine core_bounds (Nat.gcd_dvd_left _ 3)
    ((Nat.le_of_dvd (by decide : 0 < 3) (Nat.gcd_dvd_right _ _)).trans (by decide))
    (Nat.gcd_pos_of_pos_right _ (by decide))
    (by positivity) ?_ ?_ ?_
  · obtain ⟨w,rfl⟩ := Nat.exists_eq_add_of_le hx; ring_nf; omega
  · obtain ⟨w,rfl⟩ := Nat.exists_eq_add_of_le hx; ring_nf; omega
  · refine ⟨(x^3-1)*(x+1), ?_⟩
    have hm : 1 ≤ x^6 := Nat.one_le_pow _ _ (by omega)
    have ht : 1 ≤ x^3 := Nat.one_le_pow _ _ (by omega)
    zify [hx2,hm,ht]
    ring

lemma bounds7 (x : ℕ) (hx : 23 ≤ x) (ho : Odd x) :
    0 < (x^6+x^5+x^4+x^3+x^2+x+1)/((x^6+x^5+x^4+x^3+x^2+x+1).gcd 7) ∧ (x^6+x^5+x^4+x^3+x^2+x+1)/((x^6+x^5+x^4+x^3+x^2+x+1).gcd 7) ∣ x^7-1 ∧
    (x^6+x^5+x^4+x^3+x^2+x+1)/((x^6+x^5+x^4+x^3+x^2+x+1).gcd 7) ≤ 2*x^6 ∧ x^6 ≤ 14*((x^6+x^5+x^4+x^3+x^2+x+1)/((x^6+x^5+x^4+x^3+x^2+x+1).gcd 7)) := by
  refine core_bounds (Nat.gcd_dvd_left _ 7)
    ((Nat.le_of_dvd (by decide : 0 < 7) (Nat.gcd_dvd_right _ _)).trans (by decide))
    (Nat.gcd_pos_of_pos_right _ (by decide))
    (by positivity) ?_ ?_ ?_
  · obtain ⟨w,rfl⟩ := Nat.exists_eq_add_of_le hx; ring_nf; omega
  · obtain ⟨w,rfl⟩ := Nat.exists_eq_add_of_le hx; ring_nf; omega
  · refine ⟨x-1, ?_⟩
    have hm : 1 ≤ x^7 := Nat.one_le_pow _ _ (by omega)
    have ht : 1 ≤ x := by omega
    zify [hm,ht]
    ring

lemma bounds8 (x : ℕ) (hx : 23 ≤ x) (ho : Odd x) :
    0 < (x^4+1)/2 ∧ (x^4+1)/2 ∣ x^8-1 ∧
    (x^4+1)/2 ≤ 2*x^4 ∧ x^4 ≤ 14*((x^4+1)/2) := by
  refine core_bounds (show 2 ∣ x^4+1 from (show Odd (x^4) from ho.pow).add_one.two_dvd) (by decide) (by decide)
    (by positivity) ?_ ?_ ?_
  · obtain ⟨w,rfl⟩ := Nat.exists_eq_add_of_le hx; ring_nf; omega
  · obtain ⟨w,rfl⟩ := Nat.exists_eq_add_of_le hx; ring_nf; omega
  · refine ⟨x^4-1, ?_⟩
    have hm : 1 ≤ x^8 := Nat.one_le_pow _ _ (by omega)
    have ht : 1 ≤ x^4 := Nat.one_le_pow _ _ (by omega)
    zify [hm,ht]
    ring

lemma bounds9 (x : ℕ) (hx : 23 ≤ x) (ho : Odd x) :
    0 < (x^6+x^3+1)/((x^6+x^3+1).gcd 3) ∧ (x^6+x^3+1)/((x^6+x^3+1).gcd 3) ∣ x^9-1 ∧
    (x^6+x^3+1)/((x^6+x^3+1).gcd 3) ≤ 2*x^6 ∧ x^6 ≤ 14*((x^6+x^3+1)/((x^6+x^3+1).gcd 3)) := by
  refine core_bounds (Nat.gcd_dvd_left _ 3)
    ((Nat.le_of_dvd (by decide : 0 < 3) (Nat.gcd_dvd_right _ _)).trans (by decide))
    (Nat.gcd_pos_of_pos_right _ (by decide))
    (by positivity) ?_ ?_ ?_
  · obtain ⟨w,rfl⟩ := Nat.exists_eq_add_of_le hx; ring_nf; omega
  · obtain ⟨w,rfl⟩ := Nat.exists_eq_add_of_le hx; ring_nf; omega
  · refine ⟨x^3-1, ?_⟩
    have hm : 1 ≤ x^9 := Nat.one_le_pow _ _ (by omega)
    have ht : 1 ≤ x^3 := Nat.one_le_pow _ _ (by omega)
    zify [hm,ht]
    ring

lemma bounds10 (x : ℕ) (hx : 23 ≤ x) (ho : Odd x) :
    0 < (x^4-x^3+x^2-x+1)/((x^4-x^3+x^2-x+1).gcd 5) ∧ (x^4-x^3+x^2-x+1)/((x^4-x^3+x^2-x+1).gcd 5) ∣ x^10-1 ∧
    (x^4-x^3+x^2-x+1)/((x^4-x^3+x^2-x+1).gcd 5) ≤ 2*x^4 ∧ x^4 ≤ 14*((x^4-x^3+x^2-x+1)/((x^4-x^3+x^2-x+1).gcd 5)) := by
  have h43 : x^3 ≤ x^4 := Nat.pow_le_pow_right (by omega) (by decide)
  have hx4 : x ≤ x^4-x^3+x^2 := by
    have : x ≤ x^2 := by nlinarith
    omega
  refine core_bounds (Nat.gcd_dvd_left _ 5)
    ((Nat.le_of_dvd (by decide : 0 < 5) (Nat.gcd_dvd_right _ _)).trans (by decide))
    (Nat.gcd_pos_of_pos_right _ (by decide))
    (by positivity) ?_ ?_ ?_
  · obtain ⟨w,rfl⟩ := Nat.exists_eq_add_of_le hx; ring_nf; omega
  · obtain ⟨w,rfl⟩ := Nat.exists_eq_add_of_le hx; ring_nf; omega
  · refine ⟨(x^5-1)*(x+1), ?_⟩
    have hm : 1 ≤ x^10 := Nat.one_le_pow _ _ (by omega)
    have ht : 1 ≤ x^5 := Nat.one_le_pow _ _ (by omega)
    zify [h43,hx4,hm,ht]
    ring

-- Credit: @pmaster, size comparison from the parent reduction #187120.
private lemma cyclotomic_cores_lt {q Y : ℕ} (hq : 7 ≤ q) (hY : 2 * q + 1 ≤ Y) :
    (q ^ 2 + q + 1) / Nat.gcd (q ^ 2 + q + 1) 3 <
        (Y ^ 2 + Y + 1) / Nat.gcd (Y ^ 2 + Y + 1) 3 ∧
      (q ^ 2 + 1) / 2 < (Y ^ 2 + 1) / 2 ∧
      (q ^ 4 + q ^ 3 + q ^ 2 + q + 1) / Nat.gcd (q ^ 4 + q ^ 3 + q ^ 2 + q + 1) 5 <
        (Y ^ 4 + Y ^ 3 + Y ^ 2 + Y + 1) / Nat.gcd (Y ^ 4 + Y ^ 3 + Y ^ 2 + Y + 1) 5 ∧
      (q ^ 2 - q + 1) / Nat.gcd (q ^ 2 - q + 1) 3 <
        (Y ^ 2 - Y + 1) / Nat.gcd (Y ^ 2 - Y + 1) 3 ∧
      (q ^ 6 + q ^ 5 + q ^ 4 + q ^ 3 + q ^ 2 + q + 1) /
          Nat.gcd (q ^ 6 + q ^ 5 + q ^ 4 + q ^ 3 + q ^ 2 + q + 1) 7 <
        (Y ^ 6 + Y ^ 5 + Y ^ 4 + Y ^ 3 + Y ^ 2 + Y + 1) /
          Nat.gcd (Y ^ 6 + Y ^ 5 + Y ^ 4 + Y ^ 3 + Y ^ 2 + Y + 1) 7 ∧
      (q ^ 4 + 1) / 2 < (Y ^ 4 + 1) / 2 ∧
      (q ^ 6 + q ^ 3 + 1) / Nat.gcd (q ^ 6 + q ^ 3 + 1) 3 <
        (Y ^ 6 + Y ^ 3 + 1) / Nat.gcd (Y ^ 6 + Y ^ 3 + 1) 3 ∧
      (q ^ 4 - q ^ 3 + q ^ 2 - q + 1) / Nat.gcd (q ^ 4 - q ^ 3 + q ^ 2 - q + 1) 5 <
        (Y ^ 4 - Y ^ 3 + Y ^ 2 - Y + 1) / Nat.gcd (Y ^ 4 - Y ^ 3 + Y ^ 2 - Y + 1) 5 := by
  have div_lt_of_mul_lt {a b g1 g2 c : ℕ} (_hc : 0 < c) (hg1 : 0 < g1)
      (hg2 : g2 ∣ b) (hg2_le : g2 ≤ c) (h : c * a < b) : a / g1 < b / g2 := by
    by_contra! hle
    have hm1 : c * (b / g2) ≤ c * (a / g1) := Nat.mul_le_mul_left c hle
    have ha_le : c * (a / g1) ≤ c * a := Nat.mul_le_mul_left c (Nat.div_le_self a g1)
    have hm2 : g2 * (b / g2) ≤ c * (b / g2) := Nat.mul_le_mul_right _ hg2_le
    have hmul : g2 * (b / g2) = b := Nat.mul_div_cancel' hg2
    have _ := hg1
    omega
  have hq2_le : 4 * q ^ 2 + 4 * q + 1 ≤ Y ^ 2 := by
    have : (2 * q + 1) ^ 2 = 4 * q ^ 2 + 4 * q + 1 := by ring
    have := Nat.pow_le_pow_left hY 2
    omega
  have hq3_le : (2 * q + 1) ^ 3 ≤ Y ^ 3 := Nat.pow_le_pow_left hY 3
  have hq4_le : 16 * q ^ 4 + 32 * q ^ 3 + 24 * q ^ 2 + 8 * q + 1 ≤ Y ^ 4 := by
    have : (2 * q + 1) ^ 4 = 16 * q ^ 4 + 32 * q ^ 3 + 24 * q ^ 2 + 8 * q + 1 := by ring
    have := Nat.pow_le_pow_left hY 4
    omega
  have hq6_le : 64 * q ^ 6 + 192 * q ^ 5 + 240 * q ^ 4 + 160 * q ^ 3 +
      60 * q ^ 2 + 12 * q + 1 ≤ Y ^ 6 := by
    have : (2 * q + 1) ^ 6 = 64 * q ^ 6 + 192 * q ^ 5 + 240 * q ^ 4 +
        160 * q ^ 3 + 60 * q ^ 2 + 12 * q + 1 := by ring
    have := Nat.pow_le_pow_left hY 6
    omega
  have hq1_pos : 1 ≤ q := by omega
  have hY1_pos : 1 ≤ Y := by omega
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine div_lt_of_mul_lt (c := 3) (by decide) (Nat.gcd_pos_of_pos_right _ (by decide))
      (Nat.gcd_dvd_left _ _) (Nat.le_of_dvd (by decide) (Nat.gcd_dvd_right _ _)) ?_
    have : 7 ≤ q ^ 2 := le_self_pow hq1_pos (by decide) |> hq.trans
    omega
  · omega
  · refine div_lt_of_mul_lt (c := 5) (by decide) (Nat.gcd_pos_of_pos_right _ (by decide))
      (Nat.gcd_dvd_left _ _) (Nat.le_of_dvd (by decide) (Nat.gcd_dvd_right _ _)) ?_
    have hq3 : q ^ 3 ≤ q ^ 4 := Nat.pow_le_pow_right hq1_pos (by decide)
    have hq2 : q ^ 2 ≤ q ^ 4 := Nat.pow_le_pow_right hq1_pos (by decide)
    have hq1 : q ≤ q ^ 4 := le_self_pow hq1_pos (by decide)
    omega
  · refine div_lt_of_mul_lt (c := 3) (by decide) (Nat.gcd_pos_of_pos_right _ (by decide))
      (Nat.gcd_dvd_left _ _) (Nat.le_of_dvd (by decide) (Nat.gcd_dvd_right _ _)) ?_
    have hY12 : Y ≤ Y ^ 2 := le_self_pow hY1_pos (by decide)
    have hsubY : Y ^ 2 - Y = Y * (Y - 1) := by zify [hY12, hY1_pos]; ring
    have hYm : (2 * q + 1) * (2 * q) ≤ Y * (Y - 1) := Nat.mul_le_mul hY (by omega)
    have hexp : (2 * q + 1) * (2 * q) = 4 * q ^ 2 + 2 * q := by ring
    have hsubq : q ^ 2 - q ≤ q ^ 2 := Nat.sub_le _ _
    omega
  · refine div_lt_of_mul_lt (c := 7) (by decide) (Nat.gcd_pos_of_pos_right _ (by decide))
      (Nat.gcd_dvd_left _ _) (Nat.le_of_dvd (by decide) (Nat.gcd_dvd_right _ _)) ?_
    have h5 : q ^ 5 ≤ q ^ 6 := Nat.pow_le_pow_right hq1_pos (by decide)
    have h4 : q ^ 4 ≤ q ^ 6 := Nat.pow_le_pow_right hq1_pos (by decide)
    have h3 : q ^ 3 ≤ q ^ 6 := Nat.pow_le_pow_right hq1_pos (by decide)
    have h2 : q ^ 2 ≤ q ^ 6 := Nat.pow_le_pow_right hq1_pos (by decide)
    have h1 : q ≤ q ^ 6 := le_self_pow hq1_pos (by decide)
    omega
  · omega
  · refine div_lt_of_mul_lt (c := 3) (by decide) (Nat.gcd_pos_of_pos_right _ (by decide))
      (Nat.gcd_dvd_left _ _) (Nat.le_of_dvd (by decide) (Nat.gcd_dvd_right _ _)) ?_
    have h3 : q ^ 3 ≤ q ^ 6 := Nat.pow_le_pow_right hq1_pos (by decide)
    omega
  · refine div_lt_of_mul_lt (c := 5) (by decide) (Nat.gcd_pos_of_pos_right _ (by decide))
      (Nat.gcd_dvd_left _ _) (Nat.le_of_dvd (by decide) (Nat.gcd_dvd_right _ _)) ?_
    have hY4_sub : Y ^ 3 * (Y - 1) ≤ Y ^ 4 - Y ^ 3 + Y ^ 2 - Y + 1 := by
      have hY34 : Y ^ 3 ≤ Y ^ 4 := Nat.pow_le_pow_right hY1_pos (by decide)
      have hY12 : Y ≤ Y ^ 2 := le_self_pow hY1_pos (by decide)
      have hEq : Y ^ 4 - Y ^ 3 = Y ^ 3 * (Y - 1) := by zify [hY34, hY1_pos]; ring
      omega
    have hmulY : (2 * q + 1) ^ 3 * (2 * q) ≤ Y ^ 3 * (Y - 1) := Nat.mul_le_mul hq3_le (by omega)
    have hexp : (2 * q + 1) ^ 3 * (2 * q) = 16 * q ^ 4 + 24 * q ^ 3 + 12 * q ^ 2 + 2 * q := by
      ring
    have hq_ub : q ^ 4 - q ^ 3 + q ^ 2 - q + 1 ≤ q ^ 4 + q ^ 2 + 1 := by omega
    have hq24 : q ^ 2 ≤ q ^ 4 := Nat.pow_le_pow_right hq1_pos (by decide)
    omega

theorem main : H1 → H2 → OMA.R_mo_134257_R1_H1_R1.H2 := by
  intro h1 h2 q r b hq hr ho h23 he hb h8 h8r hrq hY hqY h2a h3a h5a h7a hq1 h5b hq7 c _ _ _ _ _ _ _ _ heq
  have hr7 : 7 ≤ r := by have := hr.two_le; omega
  obtain ⟨hord,hprod,hd3,hqd,hjo⟩ := order_gap hq hr7 he hrq hqY
  have hyo : Odd (r^b) := ho.pow
  have hqo := hq.odd_of_ne_two (by omega)
  have hy23 : 23 ≤ r^b := by omega
  let d := orderOf (r : ZMod q)
  let j := b / d
  let w := j - j/3
  change b = d*j at hprod
  change 3 ≤ d at hd3
  change Odd j at hjo
  have hj := hjo.pos
  have hw : 0 < w := by unfold w; omega
  apply h2 q r b hq hr ho h23 he hb h8 h8r hrq hY hqY h2a h3a h5a h7a hq1 h5b hq7
  have step (m : ℕ) (hm : 3 ≤ m) (h10 : m ≤ 10) :
      ∃ s, ppd q m = ppd (r^b) m ∧ s ∈ ppd q m ∧ s^(w+1) ∣ r^(s-1)-1 ∧
        ((c m q)^w * (b*m)).factorization s < (c m (r^b)).factorization s ∧
        ((c m q)^w).factorization s < (r^(s-1)-1).factorization s := by
    have spec (x : ℕ) (hx : Odd x) (s : ℕ) :
        s ∈ ppd x m ↔ s ∈ (c m x).primeFactors := by
      interval_cases m
      · exact ppd_three_iff hx.pos
      · exact ppd_four_iff hx
      · exact ppd_five_iff hx.pos
      · exact ppd_six_iff hx
      · exact ppd_seven_iff hx.pos
      · exact ppd_eight_iff hx
      · exact ppd_nine_iff hx.pos
      · exact ppd_ten_iff hx
    have hsame : (c m q).primeFactors = (c m (r^b)).primeFactors := by
      rcases heq with ⟨e3,e4,e5,e6,e7,e8,e9,e10⟩
      interval_cases m <;> assumption
    have hp : ppd q m = ppd (r^b) m := by
      ext s
      rw [spec q hqo, spec _ hyo, hsame]
    have bounds (x : ℕ) (hx : 23 ≤ x) (hxo : Odd x) :
        let d := if m = 3 ∨ m = 4 ∨ m = 6 then 2 else if m = 7 ∨ m = 9 then 6 else 4
        0 < c m x ∧ c m x ∣ x^m-1 ∧ c m x ≤ 2*x^d ∧ x^d ≤ 14*c m x := by
      interval_cases m
      · exact bounds3 x hx hxo
      · exact bounds4 x hx hxo
      · exact bounds5 x hx hxo
      · exact bounds6 x hx hxo
      · exact bounds7 x hx hxo
      · exact bounds8 x hx hxo
      · exact bounds9 x hx hxo
      · exact bounds10 x hx hxo
    obtain ⟨ha,_,hua,_⟩ := bounds q h23 hqo
    obtain ⟨hbpos,hd,_,hlb⟩ := bounds (r^b) hy23 hyo
    rw [← pow_mul] at hd
    have prop (s : ℕ) (hs : s ∈ (c m (r^b)).primeFactors) :
        Odd s ∧ ¬s ∣ m ∧ ¬s ∣ q-1 := by
      have hs' := (spec _ hqo s).mpr (hsame.symm ▸ hs)
      obtain ⟨hsp,hord'⟩ := (ppd_order hqo.pos (by omega : 0 < m)).mp hs'
      let _ : Fact s.Prime := ⟨hsp⟩
      have hu : (q : ZMod s) ≠ 0 := by
        intro hz
        rw [hz, orderOf_zero] at hord'
        omega
      have dvd := ZMod.orderOf_dvd_card_sub_one hu
      rw [hord'] at dvd
      have hml := Nat.le_of_dvd (Nat.sub_pos_of_lt hsp.one_lt) dvd
      refine ⟨hsp.odd_of_ne_two (by omega),Nat.not_dvd_of_pos_of_lt (by omega) (by omega),?_⟩
      simpa using hs'.2.2 1 (by decide) (by omega)
    have big : ¬ c m (r^b) ∣ (c m q)^w * (b*m) := by
      by_cases hj1 : j = 1
      · have hcop : Nat.Coprime (c m (r^b)) (b*m) := by
          apply Nat.coprime_of_dvd'
          intro s hs hsB hsprod
          obtain ⟨_,hm',hq'⟩ := prop s (Nat.mem_primeFactors.mpr ⟨hs,hsB,hbpos.ne'⟩)
          have heq' : orderOf (r : ZMod q) = b := by simpa [hj1,d] using hprod.symm
          rw [heq'] at hord
          exact ((hs.dvd_mul.mp hsprod).elim (fun h => hq' (h.trans hord)) hm').elim
        have hlt : c m q < c m (r^b) := by
          obtain ⟨e3,e4,e5,e6,e7,e8,e9,e10⟩ := cyclotomic_cores_lt (by omega : 7 ≤ q) hY
          interval_cases m <;> assumption
        rw [show w = 1 by simp [w,hj1], pow_one]
        intro hd'
        exact (not_le.mpr hlt) (Nat.le_of_dvd ha (hcop.dvd_of_dvd_mul_right hd'))
      · have hj3 : 3 ≤ j := by rw [Nat.odd_iff] at hjo; omega
        have hg := quotient_growth hd3 hj3 hprod (show w = j-j/3 from rfl) h10
        have hy : q^w * 7^(d*(j/3)) ≤ r^b := by
          calc
            _ ≤ (r^d)^w * r^(d*(j/3)) := by gcongr
            _ = r^b := by
              rw [← pow_mul, ← pow_add, ← Nat.left_distrib,
                show w + j/3 = j by unfold w; omega, ← hprod]
        have hlt := proper_growth h23 hy hg
          (n := if m = 3 ∨ m = 4 ∨ m = 6 then 2 else if m = 7 ∨ m = 9 then 6 else 4)
          (by split_ifs <;> decide) hua hlb
        exact fun h => (not_le.mpr hlt) (Nat.le_of_dvd (by positivity) h)
    have hsupp : ((c m q)^w).primeFactors = (c m (r^b)).primeFactors :=
      (Nat.primeFactors_pow _ hw.ne').trans hsame
    obtain ⟨s,hs,_,hv,hv'⟩ := h1 _ _ r _ (pow_pos ha _) hr.one_lt (by positivity) hbpos
      big hd hsupp (fun s hs => (prop s hs).1)
    have hsp := Nat.prime_of_mem_primeFactors hs
    have hss : s ∈ (c m q).primeFactors := hsame.symm ▸ hs
    refine ⟨s,hp,(spec _ hqo _).mpr hss,?_,hv,hv'⟩
    have hgt := one_lt_pow₀ hr.one_lt (Nat.sub_pos_of_lt hsp.one_lt).ne'
    apply (hsp.pow_dvd_iff_le_factorization (Nat.sub_ne_zero_of_lt hgt)).mpr
    have hpos : 1 ≤ (c m q).factorization s :=
      (hsp.pow_dvd_iff_le_factorization ha.ne').mp (by simpa using Nat.dvd_of_mem_primeFactors hss)
    rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul] at hv'
    exact Nat.succ_le_of_lt (lt_of_le_of_lt (le_mul_of_one_le_right (by omega) hpos) hv')
  choose f hf using (fun i : Fin 8 => step (i.val+3) (by omega) (by omega))
  have inj : Function.Injective f := by
    intro i j hij
    have hi := ((ppd_order hq.pos (by omega : 0 < i.val+3)).mp (hf i).2.1).2
    have hj := ((ppd_order hq.pos (by omega : 0 < j.val+3)).mp (hf j).2.1).2
    rw [hij] at hi
    exact Fin.ext (Nat.add_right_cancel (hi.symm.trans hj))
  exact ⟨⟨f,inj⟩,hf⟩

end OMA.R_mo_134257_R1_H1_R1_H2_R1
