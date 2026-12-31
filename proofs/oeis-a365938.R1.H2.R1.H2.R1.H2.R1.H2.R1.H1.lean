import OMAReductions.R_oeis_a365938_R1_H2_R1_H2_R1_H2_R1_H2_R1

-- Step oeis-a365938.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a365938.R1.H2.R1.H2.R1.H2.R1.H2.R1
-- Credit: @huurou
-- H1 := ∀ k : ℕ, 2648 < k → k ≤ 5296 → G k 1 = 1

-- Credit: @Aranduil
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e838bb6bc70456fcf027b1b21c2de59526280e43/proofs/oeis-a365938.R1.H1.R1.H2.R1.H2.R1.H1.lean
/- 上記の第1列の証明から、計算の正当性を示す補題、先頭の6ブロック、
   250行目の検証を利用する。866行目で未確認の区間を追加し、
   5296行目まで第2列が1であることを示す。 -/

namespace LongPhi

open OMA.S_oeis_a365938

-- The totient, packed differences, and propagation lemmas are adapted from
-- Credit: @sbkoth
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/082737af1e9b77146560f4c8dc2dd0bb844408b8/reductions/oeis-a365938.R1.H1.R1.H2.R1.H2.R1.lean (via LTS Wiki)

/-! ### Part 1: Fast kernel totient via primes <= 317 -/

private def primesLe317 : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317]
private lemma primesLe317_prime : ∀ p ∈ primesLe317, p.Prime := by decide +kernel
private lemma primesLe317_sorted : primesLe317.Pairwise (· ≤ ·) := by decide +kernel
private lemma primesLe317_le : ∀ p ∈ primesLe317, p ≤ 317 := by decide +kernel

private lemma primesLe317_cover :
    (List.range 318).all (fun p =>
      decide (p ≤ 1) || primesLe317.contains p ||
      primesLe317.any (fun q => decide (q < p) && (p % q == 0))) = true := by
  decide +kernel

private lemma mem_primesLe317_of_prime {p : ℕ} (hp : p.Prime) (hle : p ≤ 317) :
    p ∈ primesLe317 := by
  have hall := List.all_eq_true.mp primesLe317_cover p (List.mem_range.mpr (by omega))
  simp only [Bool.or_eq_true, decide_eq_true_eq, List.contains_iff_mem, List.any_eq_true,
             Bool.and_eq_true, beq_iff_eq] at hall
  rcases hall with (h1 | hmem) | ⟨q, hq_mem, hq_lt, hmod⟩
  · exact absurd h1 (by have := hp.two_le; omega)
  · exact hmem
  · have hqp : q.Prime := primesLe317_prime q hq_mem
    have hdvd : q ∣ p := Nat.dvd_of_mod_eq_zero hmod
    rcases (Nat.dvd_prime hp).mp hdvd with hq1 | hqeq
    · exact absurd hq1 hqp.ne_one
    · exact absurd hqeq (by omega)

private def stripPow (p m acc : ℕ) : ℕ → ℕ × ℕ
  | 0 => (m, acc)
  | fuel + 1 =>
    if m % p == 0 then stripPow p (m / p) (acc * p) fuel
    else (m, acc)

private lemma stripPow_spec {p m acc fuel : ℕ} (hp : 2 ≤ p) (hm : 0 < m)
    (hlt : m < 2 ^ fuel) :
    ∃ k : ℕ, m = p ^ k * (stripPow p m acc fuel).1 ∧
      (stripPow p m acc fuel).2 = acc * p ^ k ∧
      ¬ p ∣ (stripPow p m acc fuel).1 ∧
      0 < (stripPow p m acc fuel).1 ∧
      (stripPow p m acc fuel).1 ≤ m := by
  induction fuel generalizing m acc with
  | zero => simp at hlt; omega
  | succ fuel ih =>
    rw [stripPow]
    by_cases hd : m % p == 0
    · rw [if_pos hd]
      have hdvd : p ∣ m := Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp hd)
      have hm_div_pos : 0 < m / p := Nat.div_pos (Nat.le_of_dvd hm hdvd) (by omega)
      have hm_div_lt : m / p < 2 ^ fuel := by
        have h1 : 2 * (m / p) ≤ p * (m / p) := Nat.mul_le_mul_right _ hp
        have h2 : p * (m / p) = m := Nat.mul_div_cancel' hdvd
        have h3 : 2 ^ (fuel + 1) = 2 * 2 ^ fuel := by ring
        omega
      obtain ⟨k, hk1, hk2, hnd, hpos, hle⟩ := ih (m := m / p) (acc := acc * p) hm_div_pos hm_div_lt
      refine ⟨k + 1, ?_, ?_, hnd, hpos, le_trans hle (Nat.div_le_self m p)⟩
      · calc m = p * (m / p) := (Nat.mul_div_cancel' hdvd).symm
          _ = p * (p ^ k * (stripPow p (m / p) (acc * p) fuel).1) := by conv_lhs => rw [hk1]
          _ = p ^ (k + 1) * (stripPow p (m / p) (acc * p) fuel).1 := by ring
      · rw [hk2]; ring
    · rw [if_neg hd]
      have hnd : ¬ p ∣ m := fun h => hd (beq_iff_eq.mpr (Nat.mod_eq_zero_of_dvd h))
      exact ⟨0, by simp, by simp, hnd, hm, le_rfl⟩

private def phiByPrimes : List ℕ → ℕ → ℕ
  | [], m => if m ≤ 1 then 1 else m - 1
  | p :: rest, m =>
    if m < p * p then
      if m ≤ 1 then 1 else m - 1
    else if m % p == 0 then
      let r := stripPow p (m / p) (p - 1) 17
      r.2 * phiByPrimes rest r.1
    else
      phiByPrimes rest m

private lemma prime_of_no_small_fac {m B : ℕ} (h1 : 1 < m) (hB : m < B * B)
    (hno : ∀ q : ℕ, q.Prime → q ∣ m → B ≤ q) : m.Prime := by
  by_contra hnp
  have hp : m.minFac.Prime := Nat.minFac_prime (by omega)
  have hd : m.minFac ∣ m := Nat.minFac_dvd m
  have hsq : m.minFac * m.minFac ≤ m := by rw [← sq]; exact Nat.minFac_sq_le_self h1.le hnp
  have hge : B ≤ m.minFac := hno m.minFac hp hd
  have : B * B ≤ m.minFac * m.minFac := Nat.mul_le_mul hge hge
  omega

private lemma phiByPrimes_eq (ps : List ℕ) (m : ℕ) (hm : 0 < m) (hm_lt : m < 101124)
    (hps : ∀ p ∈ ps, p.Prime) (hple : ∀ p ∈ ps, p ≤ 317)
    (hsort : ps.Pairwise (· ≤ ·))
    (hcov : ∀ q : ℕ, q.Prime → q ∣ m → q ∈ ps ∨ 318 ≤ q) :
    phiByPrimes ps m = m.totient := by
  induction ps generalizing m with
  | nil =>
    rw [phiByPrimes]
    by_cases h1 : m ≤ 1
    · have : m = 1 := by omega
      subst this; simp
    · rw [if_neg h1]
      have hp : m.Prime := prime_of_no_small_fac (by omega) (by norm_num; exact hm_lt)
        (fun q hq hd => (hcov q hq hd).resolve_left (by simp))
      exact (Nat.totient_prime hp).symm
  | cons p rest ih =>
    rw [phiByPrimes]
    have hp : p.Prime := hps p (by simp)
    have hp317 : p ≤ 317 := hple p (by simp)
    have hps_rest : ∀ r ∈ rest, r.Prime := fun r hr => hps r (by simp [hr])
    have hple_rest : ∀ r ∈ rest, r ≤ 317 := fun r hr => hple r (by simp [hr])
    have hsort_head : ∀ r ∈ rest, p ≤ r := (List.pairwise_cons.mp hsort).1
    have hsort_rest : rest.Pairwise (· ≤ ·) := (List.pairwise_cons.mp hsort).2
    by_cases hsmall : m < p * p
    · rw [if_pos hsmall]
      by_cases h1 : m ≤ 1
      · have : m = 1 := by omega
        subst this; simp
      · rw [if_neg h1]
        have hprime : m.Prime := prime_of_no_small_fac (by omega) hsmall (fun q hq hd => by
          rcases hcov q hq hd with hmem | h318
          · rcases List.mem_cons.mp hmem with rfl | hrest
            · exact le_rfl
            · exact hsort_head q hrest
          · omega)
        exact (Nat.totient_prime hprime).symm
    · rw [if_neg hsmall]
      by_cases hd : m % p == 0
      · rw [if_pos hd]
        have hdvd : p ∣ m := Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp hd)
        have hm0_pos : 0 < m / p := Nat.div_pos (Nat.le_of_dvd hm hdvd) hp.pos
        have hm0_lt_pow : m / p < 2 ^ 17 := by
          have : m / p ≤ m := Nat.div_le_self m p
          norm_num; omega
        obtain ⟨k, hk1, hk2, hnd, hm'_pos, hm'_le⟩ :=
          stripPow_spec (acc := p - 1) hp.two_le hm0_pos hm0_lt_pow
        set r := stripPow p (m / p) (p - 1) 17
        have hm'_lt : r.1 < 101124 := lt_of_le_of_lt (le_trans hm'_le (Nat.div_le_self m p)) hm_lt
        have hcov' : ∀ q : ℕ, q.Prime → q ∣ r.1 → q ∈ rest ∨ 318 ≤ q := by
          intro q hq hq_dvd
          have hq_m : q ∣ m := dvd_trans hq_dvd ⟨p ^ (k + 1), by
            calc m = p * (m / p) := (Nat.mul_div_cancel' hdvd).symm
              _ = p * (p ^ k * r.1) := by conv_lhs => rw [hk1]
              _ = r.1 * p ^ (k + 1) := by ring⟩
          rcases hcov q hq hq_m with hmem | h318
          · rcases List.mem_cons.mp hmem with rfl | hrest
            · exact absurd hq_dvd hnd
            · exact Or.inl hrest
          · exact Or.inr h318
        have hih := ih r.1 hm'_pos hm'_lt hps_rest hple_rest hsort_rest hcov'
        dsimp only; rw [hih, hk2]
        have hm_eq : m = p ^ (k + 1) * r.1 := by
          calc m = p * (m / p) := (Nat.mul_div_cancel' hdvd).symm
            _ = p * (p ^ k * r.1) := by conv_lhs => rw [hk1]
            _ = p ^ (k + 1) * r.1 := by ring
        have hcop : (p ^ (k + 1)).Coprime r.1 :=
          Nat.Coprime.pow_left (k + 1) (hp.coprime_iff_not_dvd.mpr hnd)
        rw [hm_eq, Nat.totient_mul hcop, Nat.totient_prime_pow hp (Nat.succ_pos k)]
        simp [mul_comm]
      · rw [if_neg hd]
        have hnd : ¬ p ∣ m := fun h => hd (beq_iff_eq.mpr (Nat.mod_eq_zero_of_dvd h))
        refine ih m hm hm_lt hps_rest hple_rest hsort_rest (fun q hq hq_dvd => ?_)
        rcases hcov q hq hq_dvd with hmem | h318
        · rcases List.mem_cons.mp hmem with rfl | hrest
          · exact absurd hq_dvd hnd
          · exact Or.inl hrest
        · exact Or.inr h318

private def phiFast (n : ℕ) : ℕ := phiByPrimes primesLe317 n

private lemma phiFast_eq {n : ℕ} (hn : 0 < n) (hlt : n < 101124) : phiFast n = n.totient :=
  phiByPrimes_eq primesLe317 n hn hlt primesLe317_prime primesLe317_le primesLe317_sorted
    (fun q hq _ => by
      by_cases h : q ≤ 317
      · exact Or.inl (mem_primesLe317_of_prime hq h)
      · exact Or.inr (by omega))

/-! ### Part 2: Halved Gilbreath rows -/

private def adiff (a b : ℕ) : ℕ := if a ≤ b then b - a else a - b

private lemma adiff_eq_natAbs (a b : ℕ) : adiff a b = Int.natAbs ((b : ℤ) - (a : ℤ)) := by
  unfold adiff
  split_ifs with h
  · exact (Int.natAbs_natCast_sub_natCast_of_ge (a := b) (b := a) h).symm
  · exact (Int.natAbs_natCast_sub_natCast_of_le (a := b) (b := a) (Nat.le_of_not_ge h)).symm

private lemma even_adiff {x y : ℕ} (hx : Even x) (hy : Even y) : Even (adiff x y) := by
  obtain ⟨a, ha⟩ := hx; obtain ⟨b, hb⟩ := hy
  unfold adiff; rw [ha, hb]; split_ifs
  · exact ⟨b - a, by omega⟩
  · exact ⟨a - b, by omega⟩

private lemma G_even {k j : ℕ} (hk : 1 ≤ k) (hj : 2 ≤ j) : Even (G k j) := by
  induction k generalizing j with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero =>
      change Even (Int.natAbs ((G 0 (j + 1) : ℤ) - (G 0 j : ℤ)))
      rw [← adiff_eq_natAbs]
      exact even_adiff (Nat.totient_even (by omega)) (Nat.totient_even (by omega))
    | succ k =>
      change Even (Int.natAbs ((G (k + 1) (j + 1) : ℤ) - (G (k + 1) j : ℤ)))
      rw [← adiff_eq_natAbs]
      exact even_adiff (ih (Nat.succ_pos k) hj) (ih (Nat.succ_pos k) (by omega))

private def H (k j : ℕ) : ℕ := G (k + 1) (j + 2) / 2

private lemma H_zero (j : ℕ) : H 0 j = adiff ((j + 3).totient / 2) ((j + 4).totient / 2) := by
  obtain ⟨a, ha⟩ := Nat.totient_even (show 2 < j + 3 by omega)
  obtain ⟨b, hb⟩ := Nat.totient_even (show 2 < j + 4 by omega)
  change Int.natAbs (((j + 4).totient : ℤ) - ((j + 3).totient : ℤ)) / 2 = _
  rw [← adiff_eq_natAbs, ha, hb]
  unfold adiff; split_ifs <;> omega

private lemma H_succ (k j : ℕ) : H (k + 1) j = adiff (H k j) (H k (j + 1)) := by
  obtain ⟨a, ha⟩ := G_even (Nat.succ_pos k) (show 2 ≤ j + 2 by omega)
  obtain ⟨b, hb⟩ := G_even (Nat.succ_pos k) (show 2 ≤ j + 3 by omega)
  change Int.natAbs ((G (k + 1) (j + 3) : ℤ) - (G (k + 1) (j + 2) : ℤ)) / 2 =
    adiff (G (k + 1) (j + 2) / 2) (G (k + 1) (j + 3) / 2)
  rw [← adiff_eq_natAbs, ha, hb]
  unfold adiff; split_ifs <;> omega

/-! ### Part 3: 17-bit SWAR-in-Nat lane arithmetic and exactness -/

private abbrev W : ℕ := 17
private abbrev B : ℕ := 131072
private abbrev HALF : ℕ := 65536
private abbrev LMASK : ℕ := 65535

private lemma B_eq_pow : B = 2 ^ W := by norm_num
private lemma HALF_eq_pow : HALF = 2 ^ (W - 1) := by norm_num
private lemma shiftLeft_W (x : ℕ) : x <<< W = x * B := by rw [Nat.shiftLeft_eq, ← B_eq_pow]
private lemma shiftRight_W (x : ℕ) : x >>> W = x / B := by rw [Nat.shiftRight_eq_div_pow, ← B_eq_pow]
private lemma shiftRight_Wm1 (x : ℕ) : x >>> (W - 1) = x / HALF := by rw [Nat.shiftRight_eq_div_pow, ← HALF_eq_pow]

private lemma tb_add_mul_lt {u v w i : ℕ} (_hu : u < 2 ^ w) (hi : i < w) :
    (u + v * 2 ^ w).testBit i = u.testBit i := by
  rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
  have hpow : 2 ^ w = 2 ^ i * 2 ^ (w - i) := by rw [← pow_add, show i + (w - i) = w by omega]
  have hd : (u + v * 2 ^ w) / 2 ^ i = u / 2 ^ i + (v * 2 ^ (w - i)) := by
    rw [hpow, show v * (2 ^ i * 2 ^ (w - i)) = (v * 2 ^ (w - i)) * 2 ^ i by ring]
    exact Nat.add_mul_div_right u _ (pow_pos (by decide) _)
  have hev : 2 ∣ 2 ^ (w - i) := by
    rw [show w - i = (w - i - 1) + 1 by omega, pow_succ]
    exact ⟨2 ^ (w - i - 1), by ring⟩
  obtain ⟨t, ht⟩ := hev
  rw [hd, ht, show v * (2 * t) = (v * t) * 2 by ring, Nat.add_mul_mod_self_right]

private lemma tb_add_mul_ge {u v w i : ℕ} (hu : u < 2 ^ w) (hi : w ≤ i) :
    (u + v * 2 ^ w).testBit i = v.testBit (i - w) := by
  rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
  have hpow : 2 ^ i = 2 ^ w * 2 ^ (i - w) := by rw [← pow_add, show w + (i - w) = i by omega]
  rw [hpow, ← Nat.div_div_eq_div_mul,
      Nat.add_mul_div_right u v (pow_pos (by decide) _), Nat.div_eq_of_lt hu, zero_add]

private lemma add_mul_div_mod (u v : ℕ) (hu : u < B) :
    (u + v * B) % B = u ∧ (u + v * B) / B = v :=
  ⟨by rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hu],
   by rw [Nat.add_mul_div_right _ _ (by decide : 0 < B), Nat.div_eq_of_lt hu, zero_add]⟩

private lemma sub_split_exact {u1 v1 u2 v2 : ℕ} (hu : u2 ≤ u1) (hv : v2 ≤ v1) :
    (u1 + v1 * B) - (u2 + v2 * B) = (u1 - u2) + (v1 - v2) * B := by
  have h1 : (u1 - u2) + u2 = u1 := Nat.sub_add_cancel hu
  have h2 : (v1 - v2) * B + v2 * B = v1 * B := by rw [← Nat.add_mul, Nat.sub_add_cancel hv]
  omega

private lemma land_shift_split (x y : ℕ) :
    x &&& y = (x % B &&& y % B) + ((x / B) &&& (y / B)) * B := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [B_eq_pow]
  have hlt : x % 2 ^ W &&& y % 2 ^ W < 2 ^ W :=
    lt_of_le_of_lt Nat.and_le_left (Nat.mod_lt _ (pow_pos (by decide) W))
  rw [Nat.testBit_land]
  by_cases hi : i < W
  · rw [tb_add_mul_lt hlt hi, Nat.testBit_land, Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow]
    simp [hi]
  · rw [tb_add_mul_ge hlt (Nat.le_of_not_lt hi), Nat.testBit_land,
        Nat.testBit_div_two_pow, Nat.testBit_div_two_pow, show i - W + W = i by omega]

private lemma lor_shift_split (x y : ℕ) :
    x ||| y = (x % B ||| y % B) + ((x / B) ||| (y / B)) * B := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [B_eq_pow]
  have hlt : x % 2 ^ W ||| y % 2 ^ W < 2 ^ W :=
    Nat.or_lt_two_pow (Nat.mod_lt _ (pow_pos (by decide) W)) (Nat.mod_lt _ (pow_pos (by decide) W))
  rw [Nat.testBit_lor]
  by_cases hi : i < W
  · rw [tb_add_mul_lt hlt hi, Nat.testBit_lor, Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow]
    simp [hi]
  · rw [tb_add_mul_ge hlt (Nat.le_of_not_lt hi), Nat.testBit_lor,
        Nat.testBit_div_two_pow, Nat.testBit_div_two_pow, show i - W + W = i by omega]

private lemma lor_half_of_lt {u : ℕ} (hu : u < HALF) : u ||| HALF = u + HALF := by
  apply Nat.eq_of_testBit_eq; intro i
  have hu' : u < 2 ^ 16 := by dsimp only [HALF] at hu; omega
  have h1 : u + HALF = u + 1 * 2 ^ 16 := by dsimp only [HALF]; omega
  have hH : HALF = 2 ^ 16 := by norm_num
  rw [Nat.testBit_lor, h1, hH]
  by_cases hi : i < 16
  · rw [tb_add_mul_lt hu' hi, Nat.testBit_two_pow]
    simp [show 16 ≠ i by omega]
  · by_cases he : i = 16
    · subst he; rw [tb_add_mul_ge hu' le_rfl, Nat.testBit_two_pow]; simp
    · rw [tb_add_mul_ge hu' (by omega), Nat.testBit_two_pow]
      have hf1 : u.testBit i = false :=
        Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hu' (Nat.pow_le_pow_right (by decide) (by omega)))
      have hf2 : (1 : ℕ).testBit (i - 16) = false :=
        Nat.testBit_eq_false_of_lt (calc (1 : ℕ) < 2 ^ 1 := by decide
          _ ≤ 2 ^ (i - 16) := Nat.pow_le_pow_right (by decide) (by omega))
      simp [hf1, hf2, show 16 ≠ i by omega]

private lemma lane_bit_and_half {u v : ℕ} (hu : u < HALF) (hv : v < HALF) :
    ((u + HALF - v) &&& HALF) / HALF = if v ≤ u then 1 else 0 := by
  have hH : HALF = 2 ^ 16 := by norm_num
  split_ifs with h
  · rw [show u + HALF - v = (u - v) + HALF by omega, ← lor_half_of_lt (by omega)]
    have h1 : ((u - v) ||| HALF) &&& HALF = HALF := by
      apply Nat.eq_of_testBit_eq; intro i
      rw [Nat.testBit_land, Nat.testBit_lor, hH, Nat.testBit_two_pow]
      by_cases hi : i = 16
      · subst hi; simp
      · simp [show 16 ≠ i by omega]
    rw [h1, Nat.div_self (by decide : 0 < HALF)]
  · have hlt : u + HALF - v < HALF := by omega
    have h0 : (u + HALF - v) &&& HALF = 0 := by
      apply Nat.eq_of_testBit_eq; intro i
      rw [Nat.testBit_land, Nat.zero_testBit, hH, Nat.testBit_two_pow]
      by_cases hi : i = 16
      · subst hi
        have hf : (u + HALF - v).testBit 16 = false :=
          Nat.testBit_eq_false_of_lt (by dsimp only [HALF] at hlt; omega : u + HALF - v < 2 ^ 16)
        simp [hf]
      · simp [show 16 ≠ i by omega]
    rw [h0, Nat.zero_div]

private lemma land_lmask_add_half {u : ℕ} (hu : u < HALF) : (u + HALF) &&& LMASK = u := by
  rw [← lor_half_of_lt hu]
  have hH : HALF = 2 ^ 16 := by norm_num
  have hL : LMASK = 2 ^ 16 - 1 := by norm_num
  apply Nat.eq_of_testBit_eq; intro i
  rw [Nat.testBit_land, Nat.testBit_lor, hL, Nat.testBit_two_pow_sub_one, hH, Nat.testBit_two_pow]
  by_cases hi : i < 16
  · simp [hi, show 16 ≠ i by omega]
  · have hf : u.testBit i = false :=
      Nat.testBit_eq_false_of_lt (lt_of_lt_of_le (by dsimp only [HALF] at hu; omega : u < 2 ^ 16)
        (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_lt hi)))
    simp [hi, hf]

private def ones : ℕ → ℕ
  | 0 => 0
  | n + 1 => 1 + ones n * B

private lemma ones_add (a b : ℕ) : ones (a + b) = ones a + ones b * B ^ a := by
  induction a with
  | zero => simp [ones]
  | succ a ih => rw [show a + 1 + b = (a + b) + 1 by omega, ones, ih, ones]; ring

private lemma ones_lt_Bn (n : ℕ) : ones n < B ^ n := by
  induction n with
  | zero => simp [ones]
  | succ n ih =>
    rw [ones, pow_succ]
    have : 1 < B := by decide
    nlinarith

private lemma ones_mul_half_lt (n : ℕ) : ones n * HALF < B ^ n := by
  induction n with
  | zero => simp [ones]
  | succ n ih =>
    rw [ones, pow_succ]
    nlinarith

private def onesFast.go (fuel n : ℕ) : ℕ :=
  match fuel with
  | 0 => 0
  | fuel + 1 =>
    if n == 0 then 0
    else if n % 2 == 0 then
      let h := onesFast.go fuel (n / 2)
      h + (h <<< (n / 2 * W))
    else
      let h := onesFast.go fuel (n / 2)
      1 + ((h + (h <<< (n / 2 * W))) <<< W)

private def onesFast (n : ℕ) : ℕ := onesFast.go 20 n

private lemma onesFast_go_eq (fuel n : ℕ) (h : n < 2 ^ fuel) : onesFast.go fuel n = ones n := by
  induction fuel generalizing n with
  | zero => simp at h; subst h; rfl
  | succ fuel ih =>
    rw [onesFast.go]
    by_cases hz : n = 0
    · subst hz; simp [ones]
    · rw [if_neg (beq_iff_eq.not.mpr hz)]
      have hdiv : n / 2 < 2 ^ fuel := by
        have : 2 ^ (fuel + 1) = 2 * 2 ^ fuel := by ring
        omega
      have hih := ih (n / 2) hdiv
      have hpow : 2 ^ (n / 2 * W) = B ^ (n / 2) := by rw [B_eq_pow, ← pow_mul, mul_comm]
      by_cases hev : n % 2 = 0
      · rw [if_pos (beq_iff_eq.mpr hev)]; dsimp only
        rw [hih, Nat.shiftLeft_eq, hpow, ← ones_add, show n / 2 + n / 2 = n by omega]
      · rw [if_neg (beq_iff_eq.not.mpr hev)]; dsimp only
        rw [hih, shiftLeft_W, Nat.shiftLeft_eq, hpow, ← ones_add, ← ones,
            show (n / 2 + n / 2).succ = n by omega]

private lemma onesFast_eq (n : ℕ) (h : n < 2 ^ 20) : onesFast n = ones n :=
  onesFast_go_eq 20 n h

private def lane (x i : ℕ) : ℕ := (x / B ^ i) % B

private def AllBelow (n x : ℕ) : Prop :=
  x < B ^ n ∧ ∀ i < n, lane x i < HALF

private lemma AllBelow_zero {x : ℕ} : AllBelow 0 x ↔ x = 0 := by
  unfold AllBelow; simp

private lemma AllBelow_succ {n x : ℕ} :
    AllBelow (n + 1) x ↔ x % B < HALF ∧ AllBelow n (x / B) := by
  constructor
  · intro ⟨hxb, hl⟩
    refine ⟨by simpa [lane] using hl 0 (Nat.succ_pos n), ?_, ?_⟩
    · have : B ^ (n + 1) = B * B ^ n := by ring
      exact Nat.div_lt_of_lt_mul (by omega)
    · intro i hi
      have h := hl (i + 1) (Nat.succ_lt_succ hi)
      simpa [lane, pow_succ', Nat.div_div_eq_div_mul] using h
  · intro ⟨h0, hxb, hl⟩
    refine ⟨?_, ?_⟩
    · have hdm := Nat.div_add_mod x B
      have hpow : B ^ (n + 1) = B * B ^ n := by ring
      nlinarith
    · intro i hi
      cases i with
      | zero => simpa [lane] using h0
      | succ i =>
        have h := hl i (Nat.lt_of_succ_lt_succ hi)
        simpa [lane, pow_succ', Nat.div_div_eq_div_mul] using h

private lemma AllBelow_of_land_half {n x : ℕ} (hxb : x < B ^ n)
    (hbit : x &&& (ones n * HALF) = 0) : AllBelow n x := by
  induction n generalizing x with
  | zero => exact AllBelow_zero.mpr (by simpa using hxb)
  | succ n ih =>
    rw [ones] at hbit
    have he : (1 + ones n * B) * HALF = HALF + (ones n * HALF) * B := by ring
    rw [he, land_shift_split] at hbit
    have ⟨hmH, hdH⟩ := add_mul_div_mod HALF (ones n * HALF) (by decide)
    rw [hmH, hdH] at hbit
    have hlo_lt : x % B &&& HALF < B := lt_of_le_of_lt Nat.and_le_right (by decide)
    have hlo : x % B &&& HALF = 0 := by
      have := congrArg (· % B) hbit
      rwa [(add_mul_div_mod _ _ hlo_lt).1, Nat.zero_mod] at this
    have hhi : (x / B) &&& (ones n * HALF) = 0 := by
      have := congrArg (· / B) hbit
      rwa [(add_mul_div_mod _ _ hlo_lt).2, Nat.zero_div] at this
    have hlt0 : x % B < HALF := by
      by_contra hge
      have hltB : x % B < B := Nat.mod_lt x (by decide)
      have hsub_lt : x % B - HALF < 2 ^ 16 := by dsimp only [B, HALF] at hge hltB ⊢; omega
      have htb : (x % B).testBit 16 = true := by
        have h1 : x % B = (x % B - HALF) + 1 * 2 ^ 16 := by dsimp only [HALF] at hge ⊢; omega
        rw [h1, tb_add_mul_ge hsub_lt le_rfl]; simp
      have hf : (x % B &&& HALF).testBit 16 = false := by rw [hlo]; exact Nat.zero_testBit 16
      rw [Nat.testBit_land, htb, show HALF = 2 ^ 16 by norm_num, Nat.testBit_two_pow] at hf
      simp at hf
    have hdiv_lt : x / B < B ^ n := by
      have : B ^ (n + 1) = B * B ^ n := by ring
      exact Nat.div_lt_of_lt_mul (by omega)
    exact AllBelow_succ.mpr ⟨hlt0, ih hdiv_lt hhi⟩

private lemma AllBelow_le_one_of_sub {n x : ℕ} (hx : AllBelow n x)
    (hsub : x - (x &&& ones n) = 0) : ∀ i < n, lane x i ≤ 1 := by
  induction n generalizing x with
  | zero => intro i hi; omega
  | succ n ih =>
    obtain ⟨_, hrest⟩ := AllBelow_succ.mp hx
    have heq : x &&& ones (n + 1) = x := Nat.le_antisymm Nat.and_le_left (Nat.le_of_sub_eq_zero hsub)
    rw [ones, land_shift_split] at heq
    have ⟨hm1, hd1⟩ := add_mul_div_mod 1 (ones n) (by decide)
    rw [hm1, hd1] at heq
    have hlo_lt : x % B &&& 1 < B := lt_of_le_of_lt Nat.and_le_right (by decide)
    have hlo_eq : x % B &&& 1 = x % B := by
      have := congrArg (· % B) heq
      rwa [(add_mul_div_mod _ _ hlo_lt).1] at this
    have hhi_eq : (x / B) &&& ones n = x / B := by
      have := congrArg (· / B) heq
      rwa [(add_mul_div_mod _ _ hlo_lt).2] at this
    intro i hi
    cases i with
    | zero =>
      simp only [lane, pow_zero, Nat.div_one]
      rw [← hlo_eq]; exact Nat.and_le_right
    | succ i =>
      have h := ih hrest (by rw [hhi_eq]; simp) i (Nat.lt_of_succ_lt_succ hi)
      simpa [lane, pow_succ', Nat.div_div_eq_div_mul] using h

private lemma le_lor_ones_half (n a b : ℕ) (ha : AllBelow n a) (hb : AllBelow n b) :
    b ≤ a ||| (ones n * HALF) := by
  induction n generalizing a b with
  | zero => rw [AllBelow_zero] at ha hb; subst ha hb; simp
  | succ n ih =>
    obtain ⟨ha0, ha'⟩ := AllBelow_succ.mp ha
    obtain ⟨hb0, hb'⟩ := AllBelow_succ.mp hb
    have hM : ones (n + 1) * HALF = HALF + (ones n * HALF) * B := by rw [ones]; ring
    rw [hM, lor_shift_split]
    have ⟨hmH, hdH⟩ := add_mul_div_mod HALF (ones n * HALF) (by decide)
    rw [hmH, hdH, lor_half_of_lt ha0]
    have hih := ih (a / B) (b / B) ha' hb'
    have hsb : b = b % B + (b / B) * B := by have := Nat.div_add_mod b B; nlinarith
    have hmul : (b / B) * B ≤ (a / B ||| ones n * HALF) * B := Nat.mul_le_mul_right B hih
    have hadd : b % B ≤ a % B + HALF := Nat.le_add_left_of_le (le_of_lt hb0)
    calc b = b % B + (b / B) * B := hsb
      _ ≤ (a % B + HALF) + (a / B ||| ones n * HALF) * B := Nat.add_le_add hadd hmul

private lemma and_ones_half_mod_half (n z : ℕ) : (z &&& (ones n * HALF)) % HALF = 0 := by
  have hH : HALF = 2 ^ 16 := by norm_num
  apply Nat.eq_of_testBit_eq; intro i
  rw [hH, Nat.testBit_mod_two_pow, Nat.zero_testBit]
  by_cases hi : i < 16
  · simp only [hi, decide_true, Bool.true_and, Nat.testBit_land]
    have hz : (ones n * 2 ^ 16).testBit i = false := by
      rw [show ones n * 2 ^ 16 = 0 + ones n * 2 ^ 16 by ring,
          tb_add_mul_lt (pow_pos (by decide) 16) hi, Nat.zero_testBit]
    change (z.testBit i && (ones n * 2 ^ 16).testBit i) = false
    rw [hz, Bool.and_false]
  · simp [hi]

private lemma bit_div_le_ones (n z : ℕ) (hz : z < B ^ n) :
    ((z &&& (ones n * HALF)) / HALF) ≤ ones n := by
  induction n generalizing z with
  | zero =>
    have : z = 0 := by simpa using hz
    subst this; simp [ones]
  | succ n ih =>
    have hM : ones (n + 1) * HALF = HALF + (ones n * HALF) * B := by rw [ones]; ring
    rw [hM, land_shift_split]
    have ⟨hmH, hdH⟩ := add_mul_div_mod HALF (ones n * HALF) (by decide)
    rw [hmH, hdH]
    have hdiv_lt : z / B < B ^ n := by
      have : B ^ (n + 1) = B * B ^ n := by ring
      exact Nat.div_lt_of_lt_mul (by omega)
    have hih := ih (z / B) hdiv_lt
    have hlo : (z % B &&& HALF) / HALF ≤ 1 := by
      have : z % B &&& HALF ≤ 1 * HALF := by rw [one_mul]; exact Nat.and_le_right
      exact Nat.div_le_of_le_mul this
    obtain ⟨q, hq⟩ := Nat.dvd_of_mod_eq_zero (and_ones_half_mod_half n (z / B))
    have hqd : (z / B &&& ones n * HALF) / HALF = q := by
      rw [hq]; exact Nat.mul_div_cancel_left q (by decide : 0 < HALF)
    have hsplit : ((z % B &&& HALF) + (z / B &&& ones n * HALF) * B) / HALF =
        (z % B &&& HALF) / HALF + q * B := by
      rw [hq, show (z % B &&& HALF) + HALF * q * B = (z % B &&& HALF) + (q * B) * HALF by ring]
      exact Nat.add_mul_div_right _ _ (by decide : 0 < HALF)
    rw [hsplit, ones, ← hqd]
    exact Nat.add_le_add hlo (Nat.mul_le_mul_right B hih)

private def swarAdiff (M L a b : ℕ) : ℕ :=
  let d1 := (a ||| M) - b
  let d2 := (b ||| M) - a
  let s := (d1 &&& M) >>> (W - 1)
  let pm := s * LMASK
  let nm := L - pm
  (d1 &&& pm) ||| (d2 &&& nm)

private lemma swarAdiff_split {n a b : ℕ} (ha : AllBelow (n + 1) a) (hb : AllBelow (n + 1) b) :
    swarAdiff (ones (n + 1) * HALF) (ones (n + 1) * LMASK) a b =
    adiff (a % B) (b % B) + swarAdiff (ones n * HALF) (ones n * LMASK) (a / B) (b / B) * B := by
  obtain ⟨ha0, ha'⟩ := AllBelow_succ.mp ha
  obtain ⟨hb0, hb'⟩ := AllBelow_succ.mp hb
  have hM_split : ones (n + 1) * HALF = HALF + (ones n * HALF) * B := by rw [ones]; ring
  have hL_split : ones (n + 1) * LMASK = LMASK + (ones n * LMASK) * B := by rw [ones]; ring
  have ha_sp : a = a % B + (a / B) * B := by have := Nat.div_add_mod a B; nlinarith
  have hb_sp : b = b % B + (b / B) * B := by have := Nat.div_add_mod b B; nlinarith
  have ⟨hmH, hdH⟩ := add_mul_div_mod HALF (ones n * HALF) (by decide)
  have ⟨hmL, hdL⟩ := add_mul_div_mod LMASK (ones n * LMASK) (by decide)
  have hle1 : b / B ≤ (a / B) ||| (ones n * HALF) := le_lor_ones_half n (a / B) (b / B) ha' hb'
  have hle2 : a / B ≤ (b / B) ||| (ones n * HALF) := le_lor_ones_half n (b / B) (a / B) hb' ha'
  have hd10_lt : a % B + HALF - b % B < B := by dsimp only [B, HALF] at ha0 hb0 ⊢; omega
  have hd20_lt : b % B + HALF - a % B < B := by dsimp only [B, HALF] at ha0 hb0 ⊢; omega
  have hble1 : b % B ≤ a % B + HALF := Nat.le_add_left_of_le (le_of_lt hb0)
  have hale2 : a % B ≤ b % B + HALF := Nat.le_add_left_of_le (le_of_lt ha0)
  have hd1_eq : (a ||| ones (n + 1) * HALF) - b =
      (a % B + HALF - b % B) + ((a / B ||| ones n * HALF) - b / B) * B := by
    rw [hM_split, lor_shift_split, hmH, hdH, lor_half_of_lt ha0]
    conv_lhs => rw [hb_sp]
    exact sub_split_exact hble1 hle1
  have hd2_eq : (b ||| ones (n + 1) * HALF) - a =
      (b % B + HALF - a % B) + ((b / B ||| ones n * HALF) - a / B) * B := by
    rw [hM_split, lor_shift_split, hmH, hdH, lor_half_of_lt hb0]
    conv_lhs => rw [ha_sp]
    exact sub_split_exact hale2 hle2
  have ⟨hm1, hd1⟩ := add_mul_div_mod (a % B + HALF - b % B) ((a / B ||| ones n * HALF) - b / B) hd10_lt
  have ⟨hm2, hd2⟩ := add_mul_div_mod (b % B + HALF - a % B) ((b / B ||| ones n * HALF) - a / B) hd20_lt
  have hd1'_lt : (a / B ||| ones n * HALF) - b / B < B ^ n := by
    have hpow : B ^ n = 2 ^ (n * W) := by rw [B_eq_pow, ← pow_mul, mul_comm]
    have haM : (a / B) ||| (ones n * HALF) < B ^ n :=
      hpow ▸ Nat.or_lt_two_pow (hpow ▸ ha'.1) (hpow ▸ ones_mul_half_lt n)
    exact lt_of_le_of_lt (Nat.sub_le _ _) haM
  have hs'_le : (((a / B ||| ones n * HALF) - b / B) &&& (ones n * HALF)) / HALF ≤ ones n :=
    bit_div_le_ones n _ hd1'_lt
  have hs0_eq : ((a % B + HALF - b % B) &&& HALF) / HALF = if b % B ≤ a % B then 1 else 0 :=
    lane_bit_and_half ha0 hb0
  have hs0_le : ((a % B + HALF - b % B) &&& HALF) / HALF ≤ 1 := by
    rw [hs0_eq]; split_ifs <;> omega
  have hpm0_le : (((a % B + HALF - b % B) &&& HALF) / HALF) * LMASK ≤ LMASK := by
    have := Nat.mul_le_mul_right LMASK hs0_le; simpa using this
  have hpm0_lt : (((a % B + HALF - b % B) &&& HALF) / HALF) * LMASK < B :=
    lt_of_le_of_lt hpm0_le (by decide)
  have hnm0_lt : LMASK - (((a % B + HALF - b % B) &&& HALF) / HALF) * LMASK < B :=
    lt_of_le_of_lt (Nat.sub_le _ _) (by decide)
  have hs_split :
      ((((a % B + HALF - b % B) &&& HALF) +
        (((a / B ||| ones n * HALF) - b / B) &&& (ones n * HALF)) * B) / HALF) =
      (((a % B + HALF - b % B) &&& HALF) / HALF) +
      ((((a / B ||| ones n * HALF) - b / B) &&& (ones n * HALF)) / HALF) * B := by
    obtain ⟨q, hq⟩ := Nat.dvd_of_mod_eq_zero (and_ones_half_mod_half n ((a / B ||| ones n * HALF) - b / B))
    have hqd : (((a / B ||| ones n * HALF) - b / B) &&& (ones n * HALF)) / HALF = q := by
      rw [hq]; exact Nat.mul_div_cancel_left q (by decide : 0 < HALF)
    rw [hqd, hq, show ((a % B + HALF - b % B) &&& HALF) + HALF * q * B =
      ((a % B + HALF - b % B) &&& HALF) + (q * B) * HALF by ring]
    exact Nat.add_mul_div_right _ _ (by decide : 0 < HALF)
  have hlow_eq :
      ((a % B + HALF - b % B) &&& ((((a % B + HALF - b % B) &&& HALF) / HALF) * LMASK)) |||
      ((b % B + HALF - a % B) &&& (LMASK - (((a % B + HALF - b % B) &&& HALF) / HALF) * LMASK)) =
      adiff (a % B) (b % B) := by
    rw [hs0_eq]
    split_ifs with hba
    · simp only [one_mul, Nat.sub_self, Nat.and_zero, Nat.or_zero]
      rw [show a % B + HALF - b % B = (a % B - b % B) + HALF by omega,
          land_lmask_add_half (lt_of_le_of_lt (Nat.sub_le _ _) ha0)]
      unfold adiff; split_ifs <;> omega
    · simp only [zero_mul, Nat.and_zero, Nat.zero_or, Nat.sub_zero]
      rw [show b % B + HALF - a % B = (b % B - a % B) + HALF by omega,
          land_lmask_add_half (lt_of_le_of_lt (Nat.sub_le _ _) hb0)]
      unfold adiff; rw [if_pos (by omega)]
  have hc1 : (a % B + HALF - b % B) &&& ((((a % B + HALF - b % B) &&& HALF) / HALF) * LMASK) < B :=
    lt_of_le_of_lt Nat.and_le_right hpm0_lt
  have hc2 : (b % B + HALF - a % B) &&& (LMASK - (((a % B + HALF - b % B) &&& HALF) / HALF) * LMASK) < B :=
    lt_of_le_of_lt Nat.and_le_right hnm0_lt
  set s0 := ((a % B + HALF - b % B) &&& HALF) / HALF
  set s' := (((a / B ||| ones n * HALF) - b / B) &&& (ones n * HALF)) / HALF
  simp only [swarAdiff, shiftRight_Wm1]
  rw [hd1_eq, hd2_eq, hM_split, hL_split]
  have hdm : ((a % B + HALF - b % B) + ((a / B ||| ones n * HALF) - b / B) * B) &&&
      (HALF + ones n * HALF * B) =
    ((a % B + HALF - b % B) &&& HALF) +
      (((a / B ||| ones n * HALF) - b / B) &&& ones n * HALF) * B := by
    rw [land_shift_split, hm1, hd1, hmH, hdH]
  rw [hdm, hs_split]
  have hmul_sp : (s0 + s' * B) * LMASK = s0 * LMASK + s' * LMASK * B := by ring
  rw [hmul_sp, sub_split_exact hpm0_le (Nat.mul_le_mul_right LMASK hs'_le)]
  have hl1 : ((a % B + HALF - b % B) + ((a / B ||| ones n * HALF) - b / B) * B) &&&
      (s0 * LMASK + s' * LMASK * B) =
    ((a % B + HALF - b % B) &&& (s0 * LMASK)) +
      (((a / B ||| ones n * HALF) - b / B) &&& (s' * LMASK)) * B := by
    rw [land_shift_split, hm1, hd1, (add_mul_div_mod _ _ hpm0_lt).1, (add_mul_div_mod _ _ hpm0_lt).2]
  have hl2 : ((b % B + HALF - a % B) + ((b / B ||| ones n * HALF) - a / B) * B) &&&
      ((LMASK - s0 * LMASK) + (ones n * LMASK - s' * LMASK) * B) =
    ((b % B + HALF - a % B) &&& (LMASK - s0 * LMASK)) +
      (((b / B ||| ones n * HALF) - a / B) &&& (ones n * LMASK - s' * LMASK)) * B := by
    rw [land_shift_split, hm2, hd2, (add_mul_div_mod _ _ hnm0_lt).1, (add_mul_div_mod _ _ hnm0_lt).2]
  rw [hl1, hl2, lor_shift_split,
      (add_mul_div_mod _ _ hc1).1, (add_mul_div_mod _ _ hc1).2,
      (add_mul_div_mod _ _ hc2).1, (add_mul_div_mod _ _ hc2).2,
      hlow_eq]

private lemma swarAdiff_spec (n a b : ℕ) (ha : AllBelow n a) (hb : AllBelow n b) :
    AllBelow n (swarAdiff (ones n * HALF) (ones n * LMASK) a b) ∧
    ∀ i < n, lane (swarAdiff (ones n * HALF) (ones n * LMASK) a b) i = adiff (lane a i) (lane b i) := by
  induction n generalizing a b with
  | zero =>
    rw [AllBelow_zero] at ha hb; subst ha hb
    refine ⟨AllBelow_zero.mpr (by simp [swarAdiff, ones]), fun i hi => by omega⟩
  | succ n ih =>
    obtain ⟨ha0, ha'⟩ := AllBelow_succ.mp ha
    obtain ⟨hb0, hb'⟩ := AllBelow_succ.mp hb
    obtain ⟨ih_ab, ih_lane⟩ := ih (a / B) (b / B) ha' hb'
    rw [swarAdiff_split ha hb]
    have hlow_lt : adiff (a % B) (b % B) < HALF := by unfold adiff; split_ifs <;> omega
    have hlow_B : adiff (a % B) (b % B) < B := lt_trans hlow_lt (by decide)
    have ⟨hmR, hdR⟩ := add_mul_div_mod (adiff (a % B) (b % B))
      (swarAdiff (ones n * HALF) (ones n * LMASK) (a / B) (b / B)) hlow_B
    refine ⟨AllBelow_succ.mpr ⟨by rwa [hmR], by rwa [hdR]⟩, fun i hi => ?_⟩
    cases i with
    | zero => simp [lane, hmR]
    | succ i =>
      have h := ih_lane i (Nat.lt_of_succ_lt_succ hi)
      have hstep : lane (adiff (a % B) (b % B) + swarAdiff (ones n * HALF) (ones n * LMASK) (a / B) (b / B) * B) (i + 1) =
          lane (swarAdiff (ones n * HALF) (ones n * LMASK) (a / B) (b / B)) i := by
        unfold lane; rw [pow_succ', ← Nat.div_div_eq_div_mul, hdR]
      rw [hstep, h]; unfold lane; rw [pow_succ', ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul]

/-! ### Part 4: Odlyzko {0, 2}-prefix induction -/

private lemma odlyzko_step (k0 m t : ℕ) (h0 : G k0 0 = if Even k0 then 1 else 0)
    (h1 : G k0 1 = 1) (htail : ∀ j, 2 ≤ j → j ≤ 2 + m → G k0 j = 0 ∨ G k0 j = 2)
    (ht : t ≤ m) :
    (G (k0 + t) 0 = if Even (k0 + t) then 1 else 0) ∧ G (k0 + t) 1 = 1 ∧
      ∀ j, 2 ≤ j → j ≤ 2 + (m - t) → G (k0 + t) j = 0 ∨ G (k0 + t) j = 2 := by
  induction t with
  | zero => simpa using ⟨h0, h1, htail⟩
  | succ t ih =>
    obtain ⟨ih0, ih1, iht⟩ := ih (by omega)
    have h2 : G (k0 + t) 2 = 0 ∨ G (k0 + t) 2 = 2 := iht 2 (by omega) (by omega)
    refine ⟨?_, ?_, ?_⟩
    · rw [show k0 + (t + 1) = (k0 + t) + 1 by omega]
      change Int.natAbs ((G (k0 + t) 1 : ℤ) - G (k0 + t) 0) = _
      rw [ih0, ih1]
      by_cases he : Even (k0 + t)
      · have hne : ¬ Even (k0 + t + 1) := by obtain ⟨r, hr⟩ := he; intro ⟨s, hs⟩; omega
        simp [he, hne]
      · have he' : Even (k0 + t + 1) := by
          have : (k0 + t) % 2 = 1 := by rw [Nat.even_iff] at he; omega
          exact ⟨(k0 + t + 1) / 2, by omega⟩
        simp [he, he']
    · rw [show k0 + (t + 1) = (k0 + t) + 1 by omega]
      change Int.natAbs ((G (k0 + t) 2 : ℤ) - G (k0 + t) 1) = 1
      rw [ih1]; rcases h2 with h2 | h2 <;> simp [h2]
    · intro j hjlo hjhi
      rw [show k0 + (t + 1) = (k0 + t) + 1 by omega]
      change Int.natAbs ((G (k0 + t) (j + 1) : ℤ) - G (k0 + t) j) = 0 ∨
        Int.natAbs ((G (k0 + t) (j + 1) : ℤ) - G (k0 + t) j) = 2
      rcases iht j hjlo (by omega) with ha | ha <;>
        rcases iht (j + 1) (by omega) (by omega) with hb | hb <;>
        rw [ha, hb] <;> decide

/-! ### Part 5: Packing H 0, SWAR iteration, and kernel verification -/

private def packH0 (prev s : ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 =>
    let cur := phiFast (s + 1) / 2
    adiff prev cur + (packH0 cur (s + 1) n <<< W)

private def packH0Chunk (s n : ℕ) : ℕ :=
  packH0 (phiFast s / 2) s n

private lemma packH0_lane (prev s n : ℕ) (hbound : ∀ i < n,
    adiff (if i = 0 then prev else phiFast (s + i) / 2) (phiFast (s + i + 1) / 2) < B) :
    ∀ i < n, lane (packH0 prev s n) i =
      adiff (if i = 0 then prev else phiFast (s + i) / 2) (phiFast (s + i + 1) / 2) := by
  induction n generalizing prev s with
  | zero => intro i hi; omega
  | succ n ih =>
    rw [packH0, shiftLeft_W]
    have h0 : adiff prev (phiFast (s + 1) / 2) < B := by simpa using hbound 0 (Nat.succ_pos n)
    have ⟨hm, hd⟩ := add_mul_div_mod (adiff prev (phiFast (s + 1) / 2))
      (packH0 (phiFast (s + 1) / 2) (s + 1) n) h0
    intro i hi
    cases i with
    | zero => simp [lane, hm]
    | succ i =>
      have h := ih (phiFast (s + 1) / 2) (s + 1) (fun j hj => by
        have hb' := hbound (j + 1) (Nat.succ_lt_succ hj)
        rw [show s + (j + 1) = s + 1 + j by omega] at hb'
        by_cases hj0 : j = 0
        · subst hj0; simpa using hb'
        · simpa [hj0] using hb') i (Nat.lt_of_succ_lt_succ hi)
      have hstep : lane (adiff prev (phiFast (s + 1) / 2) + packH0 (phiFast (s + 1) / 2) (s + 1) n * B) (i + 1) =
          lane (packH0 (phiFast (s + 1) / 2) (s + 1) n) i := by
        unfold lane; rw [pow_succ', ← Nat.div_div_eq_div_mul, hd]
      rw [hstep, h]
      by_cases hi0 : i = 0
      · subst hi0; simp [show s + 1 = s + 0 + 1 by omega]
      · simp [hi0, show s + 1 + i = s + (i + 1) by omega]

private def swarStep (M L mask x : ℕ) : ℕ :=
  swarAdiff M L (x &&& mask) (x >>> W)

private def swarIter : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, _, x => x
  | k + 1, M, L, mask, x =>
    let M' := M >>> W
    let L' := L >>> W
    let mask' := mask >>> W
    swarIter k M' L' mask' (swarStep M' L' mask' x)

private lemma land_mask_lane (m x j : ℕ) (hj : j < m) :
    lane (x &&& (B ^ m - 1)) j = lane x j := by
  unfold lane
  have he : B ^ m = 2 ^ (m * W) := by rw [B_eq_pow, ← pow_mul, mul_comm]
  rw [he, Nat.and_two_pow_sub_one_eq_mod, ← he]
  have hpow : B ^ m = B ^ j * B ^ (m - j) := by rw [← pow_add, show j + (m - j) = m by omega]
  rw [hpow, Nat.mod_mul_right_div_self]
  have hpow2 : B ^ (m - j) = B * B ^ (m - j - 1) := by rw [← pow_succ']; congr 1; omega
  rw [hpow2, Nat.mod_mul_right_mod]

private lemma swarIter_spec (k n x : ℕ) (hx : AllBelow (n + k) x) :
    let o := ones (n + k)
    let y := swarIter k (o * HALF) (o * LMASK) (B ^ (n + k) - 1) x
    AllBelow n y ∧ ∀ i < n, lane y i =
      Nat.iterate (fun f j => adiff (f j) (f (j + 1))) k (lane x) i := by
  induction k generalizing n x with
  | zero =>
    change AllBelow n x ∧ ∀ i < n, lane x i = lane x i
    exact ⟨by simpa using hx, fun _ _ => rfl⟩
  | succ k ih =>
    have hM' : (ones (n + (k + 1)) * HALF) >>> W = ones (n + k) * HALF := by
      rw [shiftRight_W, show n + (k + 1) = (n + k) + 1 by omega, ones]
      have : (1 + ones (n + k) * B) * HALF = HALF + (ones (n + k) * HALF) * B := by ring
      rw [this]; exact (add_mul_div_mod HALF _ (by decide)).2
    have hL' : (ones (n + (k + 1)) * LMASK) >>> W = ones (n + k) * LMASK := by
      rw [shiftRight_W, show n + (k + 1) = (n + k) + 1 by omega, ones]
      have : (1 + ones (n + k) * B) * LMASK = LMASK + (ones (n + k) * LMASK) * B := by ring
      rw [this]; exact (add_mul_div_mod LMASK _ (by decide)).2
    have hmask' : (B ^ (n + (k + 1)) - 1) >>> W = B ^ (n + k) - 1 := by
      rw [shiftRight_W, show n + (k + 1) = (n + k) + 1 by omega, pow_succ]
      have hpos : 1 ≤ B ^ (n + k) := pow_pos (by decide : 0 < B) _
      have he : B ^ (n + k) * B - 1 = (B - 1) + (B ^ (n + k) - 1) * B := by
        have h1 : B ^ (n + k) * B = B + (B ^ (n + k) - 1) * B := by
          rw [show B + (B ^ (n + k) - 1) * B = (1 + (B ^ (n + k) - 1)) * B by ring,
              Nat.add_sub_of_le hpos]
        rw [h1, ← Nat.sub_add_comm (by decide : 1 ≤ B)]
      rw [he]; exact (add_mul_div_mod (B - 1) _ (by decide)).2
    have ha_ab : AllBelow (n + k) (x &&& (B ^ (n + k) - 1)) := by
      have he : B ^ (n + k) = 2 ^ ((n + k) * W) := by rw [B_eq_pow, ← pow_mul, mul_comm]
      refine ⟨by rw [he, Nat.and_two_pow_sub_one_eq_mod]; exact Nat.mod_lt _ (pow_pos (by decide) _),
              fun i hi => by rw [land_mask_lane (n + k) x i hi]; exact hx.2 i (by omega)⟩
    have hb_ab : AllBelow (n + k) (x >>> W) := by
      rw [shiftRight_W]
      exact (AllBelow_succ.mp (by simpa [show n + (k + 1) = (n + k) + 1 by omega] using hx)).2
    have hstep := swarAdiff_spec (n + k) (x &&& (B ^ (n + k) - 1)) (x >>> W) ha_ab hb_ab
    have hih := ih n (swarStep (ones (n + k) * HALF) (ones (n + k) * LMASK) (B ^ (n + k) - 1) x) hstep.1
    have hunfold : swarIter (k + 1) (ones (n + (k + 1)) * HALF) (ones (n + (k + 1)) * LMASK)
        (B ^ (n + (k + 1)) - 1) x =
      swarIter k (ones (n + k) * HALF) (ones (n + k) * LMASK) (B ^ (n + k) - 1)
        (swarStep (ones (n + k) * HALF) (ones (n + k) * LMASK) (B ^ (n + k) - 1) x) := by
      simp only [swarIter, hM', hL', hmask']
    dsimp only
    rw [hunfold]
    refine ⟨hih.1, fun i hi => ?_⟩
    rw [hih.2 i hi]
    have hfun : ∀ m j, j + m < n + k →
        Nat.iterate (fun f r => adiff (f r) (f (r + 1))) m
          (lane (swarStep (ones (n + k) * HALF) (ones (n + k) * LMASK) (B ^ (n + k) - 1) x)) j =
        Nat.iterate (fun f r => adiff (f r) (f (r + 1))) (m + 1) (lane x) j := by
      intro m
      induction m with
      | zero =>
        intro j hj
        simp only [Function.iterate_zero_apply, swarStep]
        rw [hstep.2 j hj, land_mask_lane (n + k) x j hj, shiftRight_W]
        rw [show (0 + 1) = 1 by rfl, Function.iterate_one]
        congr 1; unfold lane; rw [pow_succ', Nat.div_div_eq_div_mul]
      | succ m ihm =>
        intro j hj
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
            ihm j (by omega), ihm (j + 1) (by omega)]
    exact hfun k i (by omega)

-- Each proof field is checked as part of its declaration. This bounds
-- peak memory when verifying a long sequence of packed computations.
private structure Checked (P : Prop) : Type where
  proof : P

private def combine : List ℕ → ℕ
  | [] => 0
  | x :: xs => x + (combine xs <<< (1000 * W))

private def p0 : ℕ := combine [
  0x95003080140007c0025803e4029c00e8005d001e000b400ff00bb8055801ec003c001a002a001d0014b007b0013c01380110008b0051801f000000001802ac01f801430092801800088010700af803f00120004e0033003e402a201180054800a40054008e0070005000238007c0044003f00228013d008380018002000d0008e004e8023c0080003900438028800b0002b80134009c009200810056001e0005200258020401e0012c005f001300104011b009d803d80144000c0006002d802140137009b80270009400e30097803480110001c001a003600250012c0062000a0009000a400680042801800030002f0032801d4012b006f0002c005000f9009d804e80230008400248036c024c009c003300168009000b4008e0045801a4005c001c002000190011f006c0006400900105009a804d001b000040012003d8023c01000076001e80094007a0060002b800cc0046002300310026c01430069000f400b40098006100318012000540038003e802340119007780068000800cf00898044801f400380006002b801f400c400480016800cc00ed0094804a001980044002c00150010800e400500010000d000d00082004880190000a00050028801e000d8005a001a8008400c50083802d8012000540026002b801fc01080053000580030006c00570041001840040004400420020000dc004e80004000400860063003f801d8004c000f802f4021c00c0004200148008400bf008980368013c0056001e001b8016000fb006b800f0009000e1007c80348013400080007802dc01ec00d800600018c00c600db007e802a800c8003c00228021c01a40107005a000ec0078003e0048003a80134003a002f0035801dc00b8003e00020003000a4006c003c801cc0070001d0024801a000a400338001c001000ad0080803800120003c0028801f4014800e9005f8013000c400a0005800388016c00180006002a001e000cc0054001680070008e0064001b00068001c000d8029401f400f9005f8013800700064004c0036801480012001e002a8016c00d7005980060004800bd006b80358018000520023001c001280094002f000d0006c009f00798036001080018000c00178013400a80036800ac009c00bd0067803380178002800038026401a400b4004e000c00030009f0065801e0008c00300024002b801b800db0053801080064002c00330033801300034002800268017400d100498000800000074005200258010c0050001c002600180007c003200118008c00a5006a8035001200016000a8014c010800bd0046800500080009c0051002f001180006000300180012400a4004c001400058008900648024000b0003400168021c018c008a0026000b0005c0050003e0026001080042002300254015a00a000368002c001400830058802c00148004c0020001e80124007800260008800440058004c002f80100001e001700168010000b3003f000a40084009500538020000b400000006001d0012000a50050801380054007b0051001bc00a40016000600180013000af003c000940078005400330021000bc00280020001a800fc00a1003a80010001000770055802a8011c0038000f001c801380048000f80094004c00580046002900100003400128010400d00095003e80078005c008b0049801f800b40004000b001f80120008f004180090001c004a003700168007000220010801a4014400a1003b800c0005400440031001b000900022001c001f0011800740030000600010005000390021800f0001c00048018c01140060001d00080005c005c00400024800c4001e000f000600070007f00300007c006c00750043801c800980008000a001a800fc0060002a000c00040005f003d8015000900026000a0014400f60083002d0001c001000340029001d800c0001c0018001c800ec0075002b800080008003f002e8018000ac003000110016800f0005400188006400340053003e801880074001c000d8009c0084005a0027000a00054004c002c001a800a0000600030013800d8006b002f800a80054005d0034801200060001c000c800cc00ac005c001d000400024002c0025001a00094001800140014000b00048001e0003000040047002f8017800b8002a000a8011400bc003800100001000100047003180188008800160011000c80080005b00210004c0048003c002100158008000000000800bc00940059002580080002c00300022000b000300015000d0010400b0005700238007800280022001c0014000780004000800118009c004d001c800100018003f0025800f000700020000900090006c0030000f800440024003500288010800540012000780074006000340011000400034003b002280110007000060000000c00080003f001d80048001000220019000a800380010000c000d800840041001680038002400140010000e80058000c000b000b8006c003b00150000400000029001b0009c0044001400068009c006c0024000f0004800180027001b800d8004c000600030005000400024000c8002c002c002d0017800b8004800040001800540044002d0014800480014001f0016800800028000a000500064004e002000098001c00100010000d000980040000c00080008800480023000d800080000001b001180088003c000a00048006c0040001400068001c0010000e000c000800030000800038002c0028001d000a8001c00160017000d800480018000200010004800300017000b80028000c0011000b800380010000200018003c002c0015000780010000c0008000580044001c000400030002c001a000f0006000040004000b00078003800180004000180024001800060002000080004000700058002800100003000180010000c0007000300004000400050003000140008000000008000c000800030001800040002000100010000400020000,
  0x1408040001b00257015180a8803e800420021007c80538023c00fc002d00138023d014b80738027000b400528057c04bc02ed01078031001c4015c00fc00b18043400c80080007c80474020800ae80074003c019a01200099004b0013c006a0077804a4017c006c000d0007801ef016f80b7803d0005e0053005a80388025800db80284020c01bc010e0096003800040000a8078c057c02bd012280408014401b8012d00468015000d00057806bc0500028400f6003780130011e00f200a9003c0001c003e00828049c028100ee8007000f001dc0110009e8049c010e0063005e803e401bc008d8027401a401e0015600b6003c000700044003a002d001ec00a7001180158023b0139809c8043c006800100075005100287013380340007c01d30137806c802300082006c008a00564021c009e00268015400b0009f008b80324009a00800087c052e02ab00fb800f00028019401170078003640104004c805cc043c01bc00ab0028800c001cb0151809d8033c0030002f004d80360026f00e40025c027c02300112008b8032c000c0006804bc0390025d0110803a80124017c0120006c0023800c8005c007900528021000ae002c8012c010c00e200888035400d200770086804ac025500ef80078007801bf01368088803a000f0006b007f804b0019c008080244012400da00d6009800390009c00318041c0388024c00c8002480214022f012580728027000060003006d80498021001020037000f801dd0124806600210003c003000768050c025c00db002e801b0014c00d200948036400900074004c002d001ec00ae80024001401af0136809b0041800ea0046805cc0460015c00500023801240184012a009f803dc00d00047002b8028001f400c000168014c0211011b808d803600020003b008100474020400f0003e8011c012c00dc0062001f8003c00250067804e8025800ba8015400ac00f200c3006f002c400c40070007d8045c022d00f880180006001bf011580768034c008c001b006780468018c007b8016c013801980116008e002d00084004080234023001fc00b90022001c401a401060096803340018001b00620040401b800ba00360016801c5010f80528021000cc00438065404a4025100ca80040002800b0009a00868037c00ae0087008700438021b00dd801000030011c00d20086003c000a00038006b8048c01580051001f000fc01680112007580234006e0049004400310022700e380240015001dd01078077002b4002000108042c0320020d00ec80348017401bf0109805d0022000a80055004f003b4024b00d180270010000e800ca008c00310004c00500076804140144005f000580030018301018075803cc00f600330056003b001640084001500064017f011e807c8026c0080005c0045002b801fd00be801600168015600cd007d002ac0016000b0051803d0021b00e380328014c015800d7003f801100082003d8051c03ec022500d7802d0016400d0008d007d002ec0030003e0070003f001f700ba0002c006001ad010680830038800a0002780414030c0154007d002800114017f011b807e002640078003c0036802b0012c006600258018c01b900f3006fc03240060000a805ac03f401f900de801d00048016b00f1804c00194005a003f005600394020f00b4001dc00f0007a00790077802d000700072007680414020900bf800780010016700ee805880268008c0021004980340014c0084002a000e8013000ec008200300004c0024003b002b001bc009b001d001c401cb00e9806380234000c00140044802e4019c00b4002e800e8012e00ea005d001a000740039805640404019c008a001e000c000a4008800728031000a2005c00628038401d300ab000d40018015800d100718035000c2005100578033c013c0065000f800b0010800c600708024c007000380032002b001b000a2002400168015c00c30057001dc0014001600508033c018500c28038800e4014f00eb80520017c003000180052803e801f300a5001b4014400f8009a006000230004c004400370021001b500a3800280018014700eb80758033400c0004700598036000d80036801ac011c016500ee8077002f800600013802fc025801ad00a0800a000d0017f00d6806b002cc00280022005580304018800ae0028800c400e000a5003980100006c003480414036001e500aa8020800d400bc00a00058801bc00660052005d80360018c00a200100002400fa00b5005e802a0006c0013804d4033c00e4003e001900150017700e380718026800660033001c801c801a300a78015000f0014c00ca006e002800024000a804bc032c013c0094002300078010400b50046801c800940032004b00370017c007880064007800d4008b00638025800640066005c002f8019d009480040003000b400880062802cc009e003c0041002d401240053800ec0078012500dc8058801a400640040003300220018500a7802100134013c00ae00540020000200018004800300017f00b180288011c012c00af0042801b0008a002e8032402ac0180007a0017800c400ac00910057001c8003600380055002f80116005a8004c0028011900c8805a8029400b4003c004c802f40108005300088004800e000b200668022c0054003f0025801a001770095801c8014c010c0090005c0022800100007804440324019100a4801c80094011f00b5802d000b400480024003b002d4015c008d0025000b4009800790051801e0001800260050802cc01300078000a00080013b00b2805900284009000318031402440104005a00150007c010700ca8065002100058002b8018c01800114005c001580134014700ad804d00210003000110047802b8015b009b80168004c00d40099003b80120002c002a0049802fc017d007f8014800a80054005a00578023c00740044004c002d00144006c80034001c00d6,
  0x900c780898044b01770037c02a00230015d00eb80640016400ea00b70060003a80155000b80060029401ec00e8805ec018e007b009c006f001e0006c803dc01f002e702328119006b8012c005b806ec05e0041901728016001f802fc01be0101805c8002e004d00d3807c8036c0184006480284025801810093802f0010c007680a040820046d018e80340012801b8015700c00041400f400c400cc0073003d701cd802d0006002dc01cb00e10065400fc003180b640798022a00af004600314033801fc010b805b0008a004500408044003f3016b003c4032c030401d40107005b0003000168092c067c02e2015100668021c02f701f980b400438013e008c00b8007d4041f01680018400c4017e013700c080428007c00b400d9806d40388014c000b000600200017a00f08076c01d8007700b28082802f400d5803ac024002fd021480b4002f000a0004c806a4053803b901a0805980304030001c600f98058c003c000000c00077003640180004f0023002a8019600a30034000ec008e006a0059004110160803a0025001e4016c00ed00570012000bc00cc807640300010e00050007802bd01d380e98073001c2007380aec074c022000bd001f8007802bb02058102805e4012000a700818053002fa011f0046802dc027c016b00e780570001c002400ab8079c03a8017400480013002b701cd8077001ec00e40072008c0070403c8016e00528024c0180012000ec00580006c008c00da8072c0360013d00088010802a0019200e4806740114004d0061804e0029400cc8038c01c802ab021a810d005f8012c0080006d004e802c800f2003880314034f01c6809d803f00090002900b380718038b01978036000a002a501dc80aa0039000d0008000b40075003dd016780348015000a800c400e0805440078008000ca0078003bf01678016000e002e501c080af804d4012c006c00b5806fc026800f5003c00124029f01eb80e0004f0008c003f0052804200383016b00464038c038101bb80dd80540002800108075c05dc03300154005a801bc029701d8809e802c000dc006e00918073402b000ae8036401b4012e010500db805f8014400b000a6805ec033c014a000000050026c01b000e48062c015800c000cf006d8026400c38022c011801d0018600f200520008400408061405500360011f0029802a002f0019000a500400006c001400a2006c0035f01af806b801b0021e017b007a802b0009000258092c070003b9014280358029401ec014a00d98049800d600ac009280544030801178001c00100208019000cc005300154006a809fc06b401bc00710026801d002cb01dd80ee806040156007e0069804b00357014f800f0013802fd01ab80c9004940008002a00a1005f8034d019c8064001b00192012f0091002e400b6007600ab00798035400ff80344020c01ac012500a40038400ba009b00a300630033c0147002080050027301a280c48057800ac0018007e805d4026400cc003c00258029c01b200d28044c00d0008600460037802e8011a003e802b402c401a400de804d800120009009a806780288013800618019c0269019c807a00340015400668089c069c038d01338008800480170011e00af803e4009000a800bb80624034701320009400c001ec015600d7005c8014a007700a1806e4027c00b60032801d40180013e00b28036000ca0065005880460032b015b8048002d802d0019000d4004c000480010008f805c40329016a803c001b00284017600740021000c00060006b4058a036f01498031001140166013c00da00538010c00a000b38063c01f800980007000400257018d80c68064c01500050009d00678021c00998013c00a0025101b480ca8044400d2009f005d0038002c801010031002840220013500c5004fc0054002f0089805d003470165804a00154024b019a806e001a0007400398092406e40371014f8037801200164011000c28050c0080005c009c0058002ac00f38004c00d80260016900a8004b4014400740070804bc021c00c6003c001c0026301c980e48048400c00060005600430024600c3801e402000226013000bf80538006000120097805fc02c8013e0030001500297017e8085802ac00be008900a3806a80324011a0021000b8009800ab00bd8048000c4009800aa806540329013780168004802040174008400340012e005d00810059001b000a90048001780233019c80b7003b0004c00258053c04800321012b8036002c402df017580ba804cc005800110046803c002b80132004a8017401e4016c008e002900060004a00988066c029400c5002e00174014c010600ba804fc00c0008a00ae405b202ef0114000bc00000255016f80ab00514014c008400888051c020400a4001f001000188014400af8037800b7005b803d803f002f400f9802d4024c0291017b80960034400300008807c40550027c013e005a0016801b8013f00828028800480035008f8063002d0010200388025401b800fb00b38043800b20093007c80464028c00fc000600060021f018780c38050c00ec003f008580598017000780037801bc0249018880c4004f001140058804340388026400d7001180170022c013600a4003ec002e00330097805c002df013d8039001500192011700810027800b00057806a4058c03290106802b00160013c00f4006f0021c0076008c00ab0058802c3012b801b000400209015b80ad80520009c000a8075c050c01dc00aa003480204021c016200c08047c00a40036002d002d002b70102002a40228023c01570092802e000200026008b8057c022800ee00468015401c8014e00810030000f60054006a8055002fb00ff0010c008800d400c0009a8038400ac00aa00a98057c02bd00fd8008800c8017800f0009d8046c01100054007e005a001b0007e0021000c401f701728090002a800a600650054003a8029d,
  0x2b4815a0096001cc008280b1c084c033800ed0035001ac034802be0186807cc014a00a500950075004180192006a8042c044c029201500087000c8001780e3c09b8041a01cb00558015c03ff029580c300384014a00ed00fc80ac0059401cb80524031401a40157013a0083401c2010b00fc809ac058d01ed800f801300433029581038070c01a0009b00fa009c403a4016e00570019c03d702d28169007b00014001e00a50072005210200805c804f40507028d81468086c0080002d0094806c0051b027180958028c03d102c280d700370015400a280e3c0afc04a4015b00508028801d401ae0137007c801d40104012400a20042c018c000f000d40316022d014380928020a00e7011580aa4039c013200648033402f60237015600714014200a10090807f0057b01e3001cc02700410024700d9804500040003400fb80a140509029680aa803440423028180e0004bc0096005c00e880a4404cc01a4005e8039c0240017d0141807800140010000da8086c050801be00010001003bf02bf815f808fc01ac008f00cf008a402a000ab803dc01f00374029a0138007b001da00bf00a5006f004f501db8020802d0044c0253013d0081400100023010f809f0048001fe007e0027402a201ef00dc805400138007e00dc80a8c05b101d8804e80294023c01ce00df8049c01760123012f009d804eb021b80310007803700280014f008f0014c004080ad407e0036c0119004c00384035a023f01408069c0138009c00540057004a4019e803c4043004cd029e813e006c80034001980e9409bc0334015c005e0018003a7027a80dd805a8018c006f00e100a8c0563021b8042000e8022c01b1012600704015401320133809b4042c0198000000078025201c30134808d401f800a080ec40ab003e40114804cc030c03ed02aa80f000410013400b6007200588048001e9006d8041003dc021c013280730004e000500fb809d804eb0227807a8037403b4024c00e40045000a8005280a2c087c054501df8044801d001b001a40126006b8018c00f801040094003d80144800f4007c038f025f810500864027c00b600f28098403540129002b80100038f02af813d8064800ae00a200a10064004bb01c50035c032002940189012f807200040004200f480a2c04bc020400810032003eb0259809c003100170009600bd0093004ec01e6004e001e0025401a3012b80708004c008000fd00960048001b300238017003ff0256812b0086c01e00095009a80730026000998049c02d003bd02bc814e8068400e80072806b4061803d80162005c803c4043302518128807fc00b40018008a006c0047401fc003b000640377025080cf0042801280104011580a34051901d080528032401b0014a0132806e800b200b20109009d804eb01cd80140005002e4020500e6006c401a0005880dbc092c02c8011100690024c036f02958115005300078003c008300670045001b0005700468047d02668110006600088001b809b4072c0491020c80748025402cc022000c5003d00156008400d2409de03fe0141003f0025802580192010c80744015000b601048094c04a501b18024801200363024181208082401d000fc010e009000324012c005c8024001e201c40141006c0011e008e8060c06000438015e00370033003b4020d00e1004c80036003800e5009a80498021600888022c0304021100c580400007c005000b8808bc047401670032802a00284018e011c806ac011a010b00d680704047701cd801f000e003500241011700784017c005580c540864024c0098002800160035f026f81378081401d4008d007e806400408018c00210025803e4021100f200564003c005a00f1808cc046501fa80708023401c8019800d80042800e8007000d700a20050f01bb80510022c016a015c00e8804ac011800e400e300808046d01df802b8015003b7022d80f5006d00110003300c20084402a800c78029c029003e102688134007000154008a803e40420045501c780528035003eb02538118805f4003c001e00cf008d002dc012c006e80228033b023e80cc004e0019200ab00df809c404e101b8802a000f001f401840105005f40112011000c00061003ec0180001500058023601a400f78070001c400b000cf008e0036400f10044002240333025980f18050400ea006e00858063003dc019200618036c03d502208110007180000002e80cb4087c043d0200806a802c4035001ea009b002bc00ca006500900077404680177802bc016001e401b4011d005f0011200f901038086c034c011f0008800f002e401cf010d0087401e0006600c90087002f400f0800f4012002ac01ea012700648010c00c00095005e00431019080280028002d801bc01038061c0068001500b700894048b0205807d80214031d02178079801b0010c009800d08092c03b00155005e8021001d4017900f70060c00b4008600ee008a0044f018c000c40150038d02268102006f0015c005b8066c054802e00105004e0021402c802380121805b8010600c2007b004f0033801178040c0348037801ef0105807000030001f80a44075003e401b6004200170032401ee00b68044c015200ba00df80930049701860040c027c0150010e00df804f400b800aa00e9808c403e4014600040003002cc020000d8805ac01b0008100ab0077402dc014a007180204027401f0011c00610007200378073405a0040501978034803900423020e80ee805400020002400928064403c401b00048001980345022680c6003980100007f80bf408f4032400f90052002040158012a00f08066c016800cc00e7007f8036c01358016400b0029801de01070076001b400bf00de0086c030400f60048001f8021c01c000f8004f800fc00980063005380437017a002d402a0038d01f780c5004d40078003800bb8074403ed01f4806a0018002c001d700af80384001e,
  0x28a80748053405db039181a5808ac00300053015580d8004bc01ec00a6803cc0525034081230075001bc0098011d00d2006640231003a8014802e40240019e80aac02180198019b00d38069b029f802d0015003cc02890157809b0022800a2014280dec0504017300448022804d703a98177006c0012c0096009900810067702c3808d005e8056002c5019b809a800800040813440ce40671031080a6004b0051c02d4011d005b4019800ec00c280a30071b0267003ec01f802e0029201a000880019c0148017080ccc050401ef002e8009004cb034f816500a8002bc00b9012e00c9403e0010c802a401540482036001c100a780204012000e3009a00630021e00658053403c0022b019700a1c0038000900f800c0406e302db80a200328046402fd00d3803f001d4014a016f80dec06a8029100910032c02d8023601778089400300096013e00b3006040234800ec00f0050c02f8018180b7402dc00e200e380a8c04bc016a00628032404bf03af819f8085c01e800ed00c4808d00438014d80644050c0564032a01a600af00108003e013a80c8c05b002b8007e00150030c0252010b005280190011d8156c0dc006df0258003c402d0022801c0019f0096001900140016780da406d102568013000800537031d81388088c026600ba010580b50045401f400990028003ec031201968085400ac005280b2408b0055801e50052005dc064b033d818d8094c0090002600cf00a20067702e180aa80318045a032e0108004400100007f80f140bec057c01c500720035402e40229018b00b2c021c013e017d00c5805cc02460006000c8049d0313818980b300188009c014000bc803d401230062003d403a802b8018c008f801fa00f300c800970068f024c0061c050c054402f40105004e8004c002580dbc0a880669030880c000310044c031001250057c00a20051010e00d1406e30249006140464025c01b8019400940018c013400e500860055c01eb001280190050b0349819380a6c027000e8013600c3002e800de004e001b4048b035e81af00a78023400e000bd00898061d027b801980200058f03058182809ac00900075013880b800534024c009a803cc039c025e010200590016c00948120c0e4c06cc0215004c00264021001c8012d8066c0130010c012480a5405700255004080094047f0322817e80a8401a00099014700bfc04300158005f804740537035b818000810012c007500678064005fb0257806c004c804e002f4017e8098400f0001c80fa40ad804b0020a0098802fc047702f980dc0053801b00084011d00d500660022e002a0019802fc0244017d0083001300168018480bdc05ed02388010000a0026c01ec015a809ac01f8008900ee80b40048c0153805e403d40470030a014e80654017a00d500b4008d0063502ba807c003a0055302f28179008d400780024012600be0053c027e00ad80474053102ef80e4804380118008b80c840a5c05a001f80074802f40230020a0192808c80174012b0148c0c460500018f80104001804ad02ef817780b8002d400ba80d7409a8040c014b0023801f8044002f00188008280174014400cc0075005e7024b806b804ac036c01ff0173808b800200014011800c00064102a08096802f4045f031380d80040001e000b9011580cd8060002460063001d802980205010980570009c00bc013a80b1c055801eb000d801c004fb0307818380b4402be00c280ca409440424014a805bc02e0038202ec01a9009580150007980a4c080803e40153006600524053402bc016e809dc00e8004d010d00ab405c30293803300020040002d4010e0053001720105010e00b4005f4022b0075002dc01980181816c4088c01200126013a00b80057c01d4001b0007c044302d78118807b0024c00b5811040bdc039c0147008200354040402ea0193808800066004a008200690056402280070805ac05a902d4816a008800008003600da809240588026a006c001b0043b03078115005880120006e00f800bb004f801a4006b8038c02e401f70149009540252011f012e80a94055c01fa001d000e0038c027901058073002500101013380b3803ec0162006300318033c02a601a000880017400b280a0408e0061d02178059004840444028000f900498000c0006010b00b30059702c380af8039c0410028900fa805d000d80037810a40c440621021480310031802d001b601628085000ea00f800fe808c40540021c002a00088042502f8817c00a10023c00d8010080a1c0268009c004c00258044f030d81868097c01fc00b0007e00730057801ec8021402b804f502da816d008f800a000770101009dc05b1027880780022002f0022600e70047c015c00e0011f80ca804e001538057402bc027401ea0112805e400dc00d4012a80a6c0534026a00480004803d402b4015800a2001d40048010500b1003dc0134803940300046802dc014e806a4015a00ac804bc0518050801d6004000420051f030181808082000420039010f80ad8044001de008c0034802d001ef00f180630020400cc010100b800605020580238020002dc02020168808140108012c015600ae0056f02040007c003c024e01d4012f00870022c00c400f480ab40420017e007a002b0040702f3812f8066c018c00990099807c004bc01ec007a8046c04e102ab81358070000a00034010d80b4c05a50266807600350045c028b00d0803d8015400d4009c0083005f701fe0052c0298025a020a016d007f801040116012000960041a0180001f8009003800266013e809fc0210005d00fd80af803e4012f8022c011803f502e68173008f0017c00de00c80076004a401bf005e8044003a0021001218066c0040002000ea00ab0054c025e008400270043502c280b400278014800a380fb40b9405c902488060001c001b80183014f0086c00d400aa011080994053b01f5000dc02a00501,
  0xae014900fc006e80216807cc03e80296025201bf00ba002d4019001ad00ef807cd0308802400020064003ae01f280f1c03a8016e019980ef4057401dc005d0026804280372020e80b0400f000a200f500c1008100309009f0064406b403bb015a806f00060006c019200fc006cc036600ff003dc052a038d0138805e800d000678138c0fc008c902e6807b805b4046402d401d100a2c01ec018b011980b4c083302e50013c00a005c9042a81f980d440334013c018100f8003d000c50074803a8053c03f801f580bf40208009800dd00af007c7031d8051004100648037d01eb80cb800f00096019280ec40754037800b400310040402dc011f00514019200f80187011b808db02df0079c04c803bc02c60198808340174014c01b880f5407a9034780268007003a802c801e880dc401c4006e017e00f60056401b68079c06cc0735044e822700c58025c01100093007f8079d02ff80588049806e7041581d10099c005e002f014400dec0564029000ca003a805fd03cb8151809200312010d0179810bc06e2021a003280198036802da01fe80b5c0144018c01c800f1007e702d6000f4007c040a02f701e380de8032c012c010b00c90055801640078803d405af042781ab8081001e0013400c880900078b0344809b805e0070903c781cf80b4000a800798146c0ebc0774032a00c000570063003ab0157807d801ec00cb010e00d44075c025e805a402d4035e02e601c08092c01c6018b01bb80efc05e0025e0046000c0059f03f781fb80eec03b80119017b80ef804b801860021000a00490039801e2009e0017c0122010800a80073802a5007700764051c029201dc80b2c0054002a014900f700827035980910024c04b2034800f9004e0024400ed8164410a407f8034800ca803c402c0027001ef80b2000c600f201ab00ee8063a022a8016c02a0068103b38165809d003020119011380c6c058c01a5005f80300053c041e022280c04025000ec009c008b005d802220063004b006a503ce81e700cb800900020018280ec407610354807a00190058703ad8149007600134010e01b301048082302c10075403ac01b801c801c080b5402540178016f00e100738028800270019805eb03a981320082002f000f7014f80e800564020a00a78044c05640406020a80a6400b8005b80abc09080670024e007480714062c032501b780a14005a002d00ca80a00074b037d80c18041405a003cc01710069001d400e8815cc102c068401f100298023003ac028601d080c7c029a017301a200ec006c402c500098003005e503a381bf00c840270010e018d80e7c043401320073003a0030802d001e780abc01fe00ec00dc80bb0078002a00089805cc0614038e017a007a00040001c8119c0c6c0735039280c6002b80567039a80fa8043800c000a1017981010080702cf8081005280404028301b480b10019c0146015180bac076102b08016000f0057f03d981ec80dac0290008d013700d5403c00114007f803940434036001ba80a44023400f000e900a00072502ad802380350067303bf81df80afc006c00c0016e00cf0074f033580b68039002de0253013e8066801c600e281404102c081c02840053003e003d40280013b006d001ac013e019b00e38064402a00027000500551038b81c580d4001e8004c8153c0e3404f8022200b680524061b03e581e000aa801fa00d5006f00710054001ba804b40480065d03d081e800a9800100007815240ee405ec026a00b40045005af03a7812a006d0028800fc012080d8407bb02a3002ec022802c4023401d000a9001c201dd01a600cc0070502a18015800b003c002f401da80ca40224008a012a80dd40534017a806dc042c054803b00158006f0024c00df80a8c08d0069c02cd00a0005b405d8035e01908096c0048005d013b80d6006fb032780b48050405fd03a3814b806500130009480e940c380718027c00840044002b0024601dd80afc0204019801a100dc8058801da80114017c05ab0377819280cc0038400d98117c0c3804d8018e00020001004f003ac01e980a600162011100f680a90075b02d580690048804cc02b501b980a600058002a8138c0e34057c023e00a7002d00488032000e6003c001b60102015d80fa007cf032f80bb80370030e026401b800a5000b8010e016580bd4066002540005001800564032401b680c5c02c00119010900ad404d401a4005d00360054803d001e0009b00118009600d100a30059a01ca006d00584051402e201b680cf401b0002a014700db006d70311806c00154051b038e80fc003e001b40138015680e2c06f0023c0058002d001e001f201950089401aa0158018700eb8070802880028000a803f202eb0160809e4030400fa015580d8c04bc01ec009f004700534038601dc80a2400000000009c008400678026480424057006bd035f81970095c001c0042010080a9406bd034080c880474059703a381500060c01ae00f4011e00d50051c015980694034c0304025901ad80be002200122016080d5c073d029f800d800d804b0032e019a00b8002ae0132013400b9404000150006a002ac0392030601c08091401ac011200d200a0006e4028e00840055005ff03558123005c4004e0027013f80d680624030600ae0023804fd03708138007300152005b813ec0eec0775027d806a0056404040253016e008c401fc0154012280a8406af027c001240120039002d601d600bf802ac00d3813d40d5c035400e7005b80280040c034601c800ab0025e00fb00d20094006540255802bc04600671034c8174008700060009f015f00c6c069502fa806e0016803720299012d006c001e800be013240eea079702b1806f0028c026602050149007d4016800fe016680c8405a4025b003d8009004ef035281a900bcc01ac008a013a00d300470014e0078004b0059d039881cc009d001a400d0802f404c80689]

private def slice (x s n : ℕ) : ℕ := (x >>> (s * W)) &&& ((1 <<< (n * W)) - 1)

private lemma slice_eq (x s n : ℕ) : slice x s n = (x / B ^ s) % B ^ n := by
  unfold slice
  have hs : x >>> (s * W) = x / B ^ s := by
    rw [Nat.shiftRight_eq_div_pow, B_eq_pow, ← pow_mul, mul_comm]
  have hn : 1 <<< (n * W) = B ^ n := by
    rw [Nat.shiftLeft_eq, one_mul, B_eq_pow, ← pow_mul, mul_comm]
  have hn2 : B ^ n = 2 ^ (n * W) := by rw [B_eq_pow, ← pow_mul, mul_comm]
  rw [hs, hn, hn2, Nat.and_two_pow_sub_one_eq_mod, ← hn2]

private lemma lane_of_slice {x s n i : ℕ} (hi : i < n) :
    lane x (s + i) = lane (slice x s n) i := by
  rw [slice_eq]; unfold lane
  rw [pow_add, ← Nat.div_div_eq_div_mul]
  have hpow : B ^ n = B ^ i * B ^ (n - i) := by rw [← pow_add, show i + (n - i) = n by omega]
  rw [hpow, Nat.mod_mul_right_div_self]
  have hpow2 : B ^ (n - i) = B * B ^ (n - i - 1) := by rw [← pow_succ']; congr 1; omega
  rw [hpow2, Nat.mod_mul_right_mod]

private lemma phiFast_div2_lt_B {n : ℕ} (hn : 0 < n) (hlt : n < 100030) :
    phiFast n / 2 < B := by
  rw [phiFast_eq hn (by omega)]
  have hle : n.totient ≤ n := Nat.totient_le n
  have : n.totient / 2 ≤ n.totient := Nat.div_le_self _ _
  have : B = 131072 := rfl
  omega

private lemma adiff_phiFast_lt_B {s i : ℕ} (hs : 0 < s) (hi : s + i < 100029) :
    adiff (phiFast (s + i) / 2) (phiFast (s + i + 1) / 2) < B := by
  have h1 := phiFast_div2_lt_B (n := s + i) (by omega) (by omega)
  have h2 := phiFast_div2_lt_B (n := s + i + 1) (by omega) (by omega)
  unfold adiff; split_ifs <;> omega

private lemma chunk_lane_eq_H0 {s n : ℕ} (hs : 3 ≤ s) (hhi : s + n ≤ 100028)
    (hc : packH0Chunk s n = slice p0 (s - 3) n) :
    ∀ i < n, lane p0 (s - 3 + i) = H 0 (s - 3 + i) := by
  intro i hi
  rw [lane_of_slice hi, ← hc, packH0Chunk]
  rw [packH0_lane (phiFast s / 2) s n (fun j hj => by
    have := adiff_phiFast_lt_B (s := s) (i := j) (by omega) (by omega)
    split_ifs with h0
    · subst h0; simpa using this
    · exact this) i hi]
  have hif : (if i = 0 then phiFast s / 2 else phiFast (s + i) / 2) = phiFast (s + i) / 2 := by
    split_ifs with h0
    · subst h0; simp
    · rfl
  rw [hif, phiFast_eq (by omega) (by omega), phiFast_eq (by omega) (by omega), H_zero]
  rw [show s + i = (s - 3 + i) + 3 by omega, show s - 3 + i + 3 + 1 = (s - 3 + i) + 4 by omega]

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 20000 in
private def block_0 : Checked (packH0Chunk 3 1000 = slice p0 0 1000) := ⟨by decide +kernel⟩
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 20000 in
private def block_1000 : Checked (packH0Chunk 1003 1000 = slice p0 1000 1000) := ⟨by decide +kernel⟩
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 20000 in
private def block_2000 : Checked (packH0Chunk 2003 1000 = slice p0 2000 1000) := ⟨by decide +kernel⟩
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 20000 in
private def block_3000 : Checked (packH0Chunk 3003 1000 = slice p0 3000 1000) := ⟨by decide +kernel⟩
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 20000 in
private def block_4000 : Checked (packH0Chunk 4003 1000 = slice p0 4000 1000) := ⟨by decide +kernel⟩
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 20000 in
private def block_5000 : Checked (packH0Chunk 5003 1000 = slice p0 5000 1000) := ⟨by decide +kernel⟩

private def Span (lo hi : ℕ) := ∀ i, lo ≤ i → i < hi → lane p0 i = H 0 i

private theorem joinSpan (a b c : ℕ) (hl : Span a b) (hr : Span b c) : Span a c := by
  intro i hi hj
  by_cases h : i < b
  · exact hl i hi h
  · exact hr i (by omega) hj

private theorem buildSpan (a m : ℕ) (h : a + m ≤ 100000)
    (hc : packH0Chunk (a + 3) m = slice p0 a m) : Span a (a + m) := by
  intro i hi hj
  have he := chunk_lane_eq_H0 (s := a + 3) (n := m) (by omega) (by omega) (by simpa using hc)
    (i - a) (by omega)
  rw [show a + 3 - 3 + (i - a) = i by omega] at he
  exact he

set_option maxHeartbeats 2000000 in
private lemma verifiedData : Span 0 6000 := by
  apply joinSpan 0 3000 6000
  · apply joinSpan 0 2000 3000
    · apply joinSpan 0 1000 2000
      · exact buildSpan 0 1000 (by decide) block_0.proof
      · exact buildSpan 1000 1000 (by decide) block_1000.proof
    · exact buildSpan 2000 1000 (by decide) block_2000.proof
  · apply joinSpan 3000 5000 6000
    · apply joinSpan 3000 4000 5000
      · exact buildSpan 3000 1000 (by decide) block_3000.proof
      · exact buildSpan 4000 1000 (by decide) block_4000.proof
    · exact buildSpan 5000 1000 (by decide) block_5000.proof

private def rowsSmall : ℕ → List ℕ
  | 0 => (List.range 252).map fun i => phiFast (i + 1)
  | k + 1 =>
    let r := rowsSmall k
    r.zipWith adiff r.tail

private lemma tail_getElem? (r : List ℕ) (j : ℕ) : r.tail[j]? = r[j + 1]? := by
  cases r with
  | nil => simp
  | cons _ _ => simp

private lemma rowsSmall_getElem? (k j : ℕ) (h : k + j < 252) :
    (rowsSmall k)[j]? = some (G k j) := by
  induction k generalizing j with
  | zero =>
    simp only [rowsSmall, List.getElem?_map, List.getElem?_range (show j < 252 by omega),
               Option.map_some]
    rw [phiFast_eq (by omega) (by omega)]; rfl
  | succ k ih =>
    have h0 := ih j (by omega)
    have h1 := ih (j + 1) (by omega)
    simp only [rowsSmall, List.getElem?_zipWith', h0, tail_getElem?, h1,
               Option.map_some, Option.bind_some]
    rw [adiff_eq_natAbs]; rfl

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private lemma head250_eq : rowsSmall 250 = [1, 1] := by decide +kernel

private lemma row250_0 : G 250 0 = 1 := by
  have h := rowsSmall_getElem? 250 0 (by omega)
  rw [head250_eq] at h; simpa using h.symm

private lemma row250_1 : G 250 1 = 1 := by
  have h := rowsSmall_getElem? 250 1 (by omega)
  rw [head250_eq] at h; simpa using h.symm


private def evolve (m t x : ℕ) : ℕ :=
  let o := onesFast m
  swarIter t (o * HALF) (o * LMASK) ((1 <<< (m * W)) - 1) x

private def Packed (s k m x : ℕ) : Prop :=
  AllBelow m x ∧ ∀ i < m, lane x i = H k (s + i)

private lemma initial (s m : ℕ) (h : s + m ≤ 6000) :
    Packed s 0 m (slice p0 s m) := by
  have he (i : ℕ) (hi : i < m) : lane (slice p0 s m) i = H 0 (s+i) := by
    rw [← lane_of_slice hi]
    exact verifiedData _ (by omega) (by omega)
  refine ⟨⟨?_, ?_⟩, he⟩
  · rw [slice_eq]
    exact Nat.mod_lt _ (pow_pos (by decide) _)
  · intro i hi
    rw [he i hi, H_zero]
    have h1 := Nat.totient_le (s+i+3)
    have h2 := Nat.totient_le (s+i+4)
    unfold adiff HALF
    split_ifs <;> omega

private lemma advance (s k n t x y : ℕ) (hs : n + t < 2 ^ 20)
    (hx : Packed s k (n + t) x) (hy : evolve (n + t) t x = y) :
    Packed s (k + t) n y := by
  unfold evolve at hy
  rw [onesFast_eq (n+t) hs, show 1 <<< ((n+t) * W) = B^(n+t) by
    rw [Nat.shiftLeft_eq, one_mul, B_eq_pow, ← pow_mul, mul_comm]] at hy
  have ok := swarIter_spec t n x hx.1
  obtain ⟨ha,hb⟩ := ok
  subst y
  refine ⟨ha, fun i hi => (hb i hi).trans ?_⟩
  have step (u j : ℕ) (hj : j + u < n + t) :
      Nat.iterate (fun f r => adiff (f r) (f (r + 1))) u (lane x) j =
        H (k + u) (s + j) := by
    induction u generalizing j with
    | zero => exact hx.2 _ (by omega)
    | succ u ih =>
      rw [Function.iterate_succ_apply', ih j (by omega), ih (j+1) (by omega),
          ← Nat.add_assoc, ← Nat.add_assoc, H_succ]
  exact step t i (by omega)

private def Window (s k n : ℕ) : Prop :=
  ∀ i < n, G k (s + i + 2) = 0 ∨ G k (s + i + 2) = 2

private def small (n y : ℕ) := y - (y &&& onesFast n) == 0

private lemma window (s k n y : ℕ) (hn : n < 2 ^ 20) (hy : Packed s k n y)
    (h : small n y = true) : Window s (k + 1) n := by
  unfold small at h
  rw [onesFast_eq n hn, beq_iff_eq] at h
  intro i hi
  have hu := AllBelow_le_one_of_sub hy.1 h i hi
  rw [hy.2 i hi] at hu
  obtain ⟨r, hr⟩ := G_even (show 1 ≤ k + 1 by omega) (show 2 ≤ s + i + 2 by omega)
  unfold H at hu
  rw [hr] at hu ⊢
  omega

/- If the tail of row k is binary after division by 2 through diagonal e,
   it stays binary within that triangle. On moving down to row t, it is
   enough to certify the additional strip of width d-e. -/
private def Reach (k e : ℕ) : Prop :=
  (G k 0 = if Even k then 1 else 0) ∧ G k 1 = 1 ∧
  ∀ i, i + k < e → G k (i + 2) = 0 ∨ G k (i + 2) = 2

private theorem descend (k e t : ℕ) (h1 : k ≤ t) (h2 : t < e)
    (hk : Reach k e) : Reach t e := by
  have ht := odlyzko_step k (e-k-1) (t-k) hk.1 hk.2.1 (by
    intro j hj hj'
    have h := hk.2.2 (j-2) (by omega)
    rwa [show j-2+2 = j by omega] at h) (by omega)
  rw [show k+(t-k) = t by omega] at ht
  exact ⟨ht.1, ht.2.1, fun i hi => ht.2.2 (i+2) (by omega) (by omega)⟩

private theorem extend (k e t d : ℕ) (h1 : k ≤ t) (h2 : t < e)
    (hk : Reach k e) (hw : Window (e-t) t (d-e)) : Reach t d := by
  have h := descend k e t h1 h2 hk
  refine ⟨h.1, h.2.1, fun i hi => ?_⟩
  by_cases he : i + t < e
  · exact h.2.2 i he
  · have hh := hw (i-(e-t)) (by omega)
    rwa [show e-t+(i-(e-t)) = i by omega] at hh


private def check250_249 : ℕ := evolve 2945 249 (slice p0 0 2945)

set_option maxHeartbeats 80000000 in
set_option maxRecDepth 20000 in
private def packed250_249 : Checked (Packed 0 249 2696 check250_249) :=
  ⟨advance 0 0 2696 249 (slice p0 0 2945) check250_249 (by decide) (initial 0 2945 (by decide)) rfl⟩

set_option maxHeartbeats 80000000 in
set_option maxRecDepth 20000 in
private def row250 : Checked (Window 0 250 2696) :=
  ⟨window 0 249 2696 check250_249 (by decide) packed250_249.proof (by decide +kernel)⟩

private theorem covered250 : Reach 250 2946 := by
  refine ⟨by rw [row250_0]; decide, row250_1, fun i hi => ?_⟩
  simpa only [zero_add] using row250.proof i (by omega)

-- 866行目では先頭2080個がcovered250の範囲に残る。残りの2351個を検証する。
private def check866_865 : ℕ := evolve 3216 865 (slice p0 2080 3216)

set_option maxHeartbeats 80000000 in
set_option maxRecDepth 20000 in
private def packed866_865 : Checked (Packed 2080 865 2351 check866_865) :=
  ⟨advance 2080 0 2351 865 (slice p0 2080 3216) check866_865 (by decide)
    (initial 2080 3216 (by decide)) rfl⟩

set_option maxHeartbeats 80000000 in
set_option maxRecDepth 20000 in
private def row866 : Checked (Window 2080 866 2351) :=
  ⟨window 2080 865 2351 check866_865 (by decide) packed866_865.proof (by decide +kernel)⟩

private theorem covered866 : Reach 866 5297 :=
  extend 250 2946 866 5297 (by decide) (by decide) covered250 row866.proof

end LongPhi

open LongPhi in
theorem OMA.solution : OMA.R_oeis_a365938_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro k hlo hhi
  exact (descend 866 5297 k (by omega) (by omega) covered866).2.1
