import OMAReductions.R_oeis_a006318_R1_H2_R1_H2_R1_H1_R1

open OMA.S_oeis_a006318 OMA.R_oeis_a006318_R1_H2_R1
namespace SchroderRabin
open Finset Polynomial

private def B : ℕ := 2 ^ 73
private def T : ℕ := 2 ^ 45
private def K : ℕ := 2 ^ 25
private def BMASK : ℕ := B - 1

private lemma Bgt : 1 < B := by decide
private lemma Bpos : 0 < B := Nat.zero_lt_of_lt Bgt

private def dg (x i : ℕ) : ℕ := x / B ^ i % B
private def enc (m : ℕ) (v : ℕ → ℕ) : ℕ := ∑ i ∈ range m, v i * B ^ i

private lemma dg_small (x i : ℕ) : dg x i < B := Nat.mod_lt _ Bpos

private lemma dg_vanish {x i m : ℕ} (h : x < B ^ m) (hi : m ≤ i) : dg x i = 0 := by
  rw [dg, Nat.div_eq_of_lt (h.trans_le (Nat.pow_le_pow_right Bpos hi)), Nat.zero_mod]

private lemma enc_succ (m : ℕ) (v : ℕ → ℕ) : enc (m + 1) v = enc m v + v m * B ^ m := by
  simp [enc, sum_range_succ]

private lemma enc_lt {m : ℕ} {v : ℕ → ℕ} (hv : ∀ i < m, v i < B) : enc m v < B ^ m := by
  induction m with
  | zero => simp [enc]
  | succ m ih =>
    have h := ih fun i hi => hv i (by omega)
    have e := Nat.mul_le_mul_right (B ^ m) (show v m + 1 ≤ B from hv m (by omega))
    rw [add_mul, one_mul] at e
    rw [enc_succ, pow_succ', add_comm]
    omega

private lemma enc_dg_mod (m x : ℕ) : enc m (dg x) = x % B ^ m := by
  induction m with
  | zero => simp [enc, Nat.mod_one]
  | succ m ih =>
    rw [enc_succ, ih, dg, pow_succ, ← Nat.mod_mul_right_div_self]
    have hs := Nat.mod_add_div (x % (B ^ m * B)) (B ^ m)
    rw [Nat.mod_mod_of_dvd _ (dvd_mul_right _ _), mul_comm (B ^ m)] at hs
    exact hs

private lemma enc_dg {m x : ℕ} (h : x < B ^ m) : enc m (dg x) = x :=
  (enc_dg_mod m x).trans (Nat.mod_eq_of_lt h)

private lemma dg_enc {m : ℕ} {v : ℕ → ℕ} (hv : ∀ i < m, v i < B) {i : ℕ} (hi : i < m) :
    dg (enc m v) i = v i := by
  induction m with
  | zero => omega
  | succ m ih =>
    have h := enc_lt (m := m) (v := v) (fun i hi => hv i (by omega))
    rw [enc_succ]
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with h' | h'
    · have : i = m := by omega
      subst i
      rw [dg, mul_comm (v m), Nat.add_mul_div_left _ _ (pow_pos Bpos _),
        Nat.div_eq_of_lt h, zero_add, Nat.mod_eq_of_lt (hv _ (by omega))]
    · have h4 : i < m := by omega
      have hm := Nat.pow_dvd_pow B (show i + 1 ≤ m by omega)
      rw [pow_succ] at hm
      rw [dg, ← Nat.mod_mul_right_div_self, Nat.add_mod,
        Nat.mod_eq_zero_of_dvd (hm.trans (dvd_mul_left _ _)), add_zero,
        Nat.mod_mod, Nat.mod_mul_right_div_self]
      exact ih (fun j hj => hv j (by omega)) h4

private lemma dg_ext {x y : ℕ} (h : ∀ i, dg x i = dg y i) : x = y := by
  let m := x + y + 1
  have hx : x < B ^ m := lt_trans (by omega) (Nat.lt_pow_self Bgt)
  have hy : y < B ^ m := lt_trans (by omega) (Nat.lt_pow_self Bgt)
  rw [← enc_dg hx, ← enc_dg hy]
  exact Finset.sum_congr rfl fun i _ => by rw [h i]

private lemma dg_add (x y : ℕ) (hs : ∀ j, dg x j + dg y j < B) (i : ℕ) :
    dg (x + y) i = dg x i + dg y i := by
  let m := x + y + i + 1
  have hm : x + y + i < B ^ m := lt_trans (Nat.lt_succ_self _) (Nat.lt_pow_self Bgt)
  have h : enc m (fun j => dg x j + dg y j) = x + y := by
    simp only [enc, add_mul, sum_add_distrib]
    exact congrArg₂ (· + ·) (enc_dg (show x < B ^ m by omega)) (enc_dg (show y < B ^ m by omega))
  rw [← h]
  exact dg_enc (fun j _ => hs j) (by dsimp [m]; omega)

private lemma dg_scale (a x : ℕ) (hs : ∀ j, a * dg x j < B) (i : ℕ) :
    dg (a * x) i = a * dg x i := by
  let m := x + i + 1
  have hm : x + i < B ^ m := lt_trans (Nat.lt_succ_self _) (Nat.lt_pow_self Bgt)
  have h : enc m (fun j => a * dg x j) = a * x := by
    simp only [enc, mul_assoc, ← Finset.mul_sum]
    exact congrArg (a * ·) (enc_dg (show x < B ^ m by omega))
  rw [← h]
  exact dg_enc (fun j _ => hs j) (by dsimp [m]; omega)

private lemma dg_sub (x y : ℕ) (hs : ∀ j, dg y j ≤ dg x j) :
    y ≤ x ∧ ∀ i, dg (x - y) i = dg x i - dg y i := by
  have he (i : ℕ) : y + enc (x + y + i + 1) (fun j => dg x j - dg y j) = x := by
    let m := x + y + i + 1
    have hm : x + y + i < B ^ m := lt_trans (Nat.lt_succ_self _) (Nat.lt_pow_self Bgt)
    calc
      _ = enc m (dg y) + enc m (fun j => dg x j - dg y j) := by
        rw [enc_dg (show y < B ^ m by omega)]
      _ = enc m (dg x) := by
        rw [enc, enc, enc, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun j _ => by rw [← add_mul, Nat.add_sub_of_le (hs j)]
      _ = _ := enc_dg (by omega)
  refine ⟨by have := he 0; omega, fun i => ?_⟩
  have h' : x - y = enc (x + y + i + 1) (fun j => dg x j - dg y j) := by
    have := he i; omega
  rw [h']
  exact dg_enc (fun j _ => lt_of_le_of_lt (Nat.sub_le _ _) (dg_small _ _)) (by omega)

private lemma dg_bits (x i j : ℕ) :
    (dg x i).testBit j = (decide (j < 73) && x.testBit (j + 73 * i)) := by
  rw [dg, B, Nat.testBit_mod_two_pow, ← pow_mul, Nat.testBit_add]

private lemma dg_and (x y i : ℕ) : dg (x &&& y) i = dg x i &&& dg y i := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [dg_bits, Nat.testBit_and, Nat.testBit_and, dg_bits, dg_bits]
  by_cases hj : j < 73 <;> simp [hj]

private lemma dg_shift (x h i : ℕ) : dg (x >>> (73 * h)) i = dg x (h + i) := by
  rw [dg, dg, B, Nat.shiftRight_eq_div_pow, pow_mul, Nat.div_div_eq_div_mul, pow_add]

private lemma dg_block {s y : ℕ} (hy : y < B ^ s) (z : ℕ) (i : ℕ) :
    dg (y + B ^ s * z) (s + i) = dg z i := by
  rw [dg, pow_add, ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ (pow_pos Bpos s),
    Nat.div_eq_of_lt hy, zero_add, dg]

private lemma dg_low {s i : ℕ} (hi : i < s) (y z : ℕ) :
    dg (y + B ^ s * z) i = dg y i := by
  have hm := Nat.pow_dvd_pow B (show i + 1 ≤ s from hi)
  rw [pow_succ] at hm
  rw [dg, ← Nat.mod_mul_right_div_self, Nat.add_mod,
    Nat.mod_eq_zero_of_dvd (hm.trans (dvd_mul_right _ _)), add_zero,
    Nat.mod_mod, Nat.mod_mul_right_div_self, dg]

private def tile (n s y : ℕ) : ℕ := ((B ^ (s * n) - 1) / (B ^ s - 1)) * y

private lemma tile_sum (n : ℕ) {s : ℕ} (hs : 0 < s) (y : ℕ) :
    tile n s y = (∑ j ∈ range n, (B ^ s) ^ j) * y := by
  have h : 1 < B ^ s := one_lt_pow₀ Bgt (by omega)
  rw [tile, pow_mul, ← geom_sum_mul_of_one_le h.le n, Nat.mul_div_cancel _ (by omega)]

private lemma tile_succ (n : ℕ) {s : ℕ} (hs : 0 < s) (y : ℕ) :
    tile (n + 1) s y = y + B ^ s * tile n s y := by
  rw [tile_sum _ hs, tile_sum _ hs, sum_range_succ']
  simp only [pow_succ', ← Finset.mul_sum, pow_zero]
  ring

private lemma tile_bound {n s y : ℕ} (hs : 0 < s) (hy : y < B ^ s) :
    tile n s y < B ^ (s * n) := by
  induction n with
  | zero => simp [tile]
  | succ n ih =>
    rw [tile_succ _ hs, Nat.mul_succ, add_comm (s * n), pow_add]
    have hh := Nat.mul_le_mul_left (B ^ s) (Nat.succ_le_of_lt ih)
    rw [Nat.mul_succ] at hh
    omega

private lemma dg_tile {n s y i j : ℕ} (hs : 0 < s) (hy : y < B ^ s)
    (hi : i < n) (hj : j < s) : dg (tile n s y) (s * i + j) = dg y j := by
  induction n generalizing i with
  | zero => omega
  | succ n ih =>
    rw [tile_succ _ hs]
    cases i with
    | zero => rw [mul_zero, zero_add, dg_low hj]
    | succ i =>
      rw [show s * (i + 1) + j = s + (s * i + j) by ring, dg_block hy]
      exact ih (by omega)

private lemma dg_tile1 {m y : ℕ} (hy : y < B) (i : ℕ) :
    dg (tile m 1 y) i = if i < m then y else 0 := by
  by_cases hi : i < m
  · rw [if_pos hi]
    have hh := dg_tile (n := m) (s := 1) (y := y) (i := i) (j := 0) (by decide) (by simpa using hy) hi (by decide)
    simpa only [one_mul, add_zero, dg, pow_zero, Nat.div_one, Nat.mod_eq_of_lt hy] using hh
  · rw [if_neg hi]
    exact dg_vanish (tile_bound (by decide : 0 < 1) (by simpa using hy)) (by omega)

private lemma dg_mask (s j : ℕ) : dg (B ^ s - 1) j = if j < s then B - 1 else 0 := by
  by_cases hl : j < s
  · rw [if_pos hl]
    apply Nat.eq_of_testBit_eq
    intro i
    rw [dg_bits, B, ← pow_mul, Nat.testBit_two_pow_sub_one, Nat.testBit_two_pow_sub_one]
    by_cases hi : i < 73
    · have h : i + 73 * j < 73 * s := by omega
      simp [hi, h]
    simp [hi]
  rw [if_neg hl]
  exact dg_vanish (Nat.sub_lt (pow_pos Bpos _) (by decide)) (by omega)

private lemma dg_full (x i : ℕ) : dg x i &&& (B - 1) = dg x i :=
  (Nat.and_two_pow_sub_one_eq_mod (dg x i) 73).trans (Nat.mod_eq_of_lt (dg_small _ _))

private lemma dg_hi_mask {m k i x : ℕ} (hk : k ≤ 28) (hi : i < m) :
    dg ((x >>> 45) &&& tile m 1 (2 ^ k - 1)) i = (dg x i / T) % 2 ^ k := by
  have hy : 2 ^ k - 1 < B := by
    have : 2 ^ k ≤ 2 ^ 28 := Nat.pow_le_pow_right (by decide) hk
    dsimp [B]; omega
  rw [dg_and, dg_tile1 hy, if_pos hi, Nat.and_two_pow_sub_one_eq_mod, dg, Nat.shiftRight_eq_div_pow,
    Nat.div_div_eq_div_mul, mul_comm (2 ^ 45), ← Nat.div_div_eq_div_mul, dg,
    show B = 2 ^ 45 * 2 ^ 28 from rfl, T, Nat.mod_mul_right_div_self]
  have hdvd : 2 ^ k ∣ 2 ^ 28 := Nat.pow_dvd_pow 2 hk
  have hdvd2 : 2 ^ k ∣ 2 ^ 45 * 2 ^ 28 := hdvd.trans (dvd_mul_left _ _)
  rw [Nat.mod_mod_of_dvd _ hdvd2, Nat.mod_mod_of_dvd _ hdvd]

private def Good (m p x : ℕ) : Prop := (∀ i, dg x i < 2 * p) ∧ (∀ i, m ≤ i → dg x i = 0)
private def Exact (m p x : ℕ) : Prop := (∀ i, dg x i < p) ∧ (∀ i, m ≤ i → dg x i = 0)

private lemma rescale {p v : ℕ} (hp : 0 < p) (hb : p < 2 ^ 17) (h : v < 2 ^ 28 * p) :
    v * (T / p) < B ∧ p * (v * (T / p) / T) ≤ v ∧ v < p * (v * (T / p) / T) + 2 * p := by
  let r := T / p
  let t := v * r / T
  have hv : v < T := by dsimp [T]; omega
  have he : r * p ≤ T := Nat.div_mul_le_self _ _
  have hf : T < r * p + p := by
    have := Nat.mod_lt T hp
    have := Nat.mod_add_div T p
    rw [mul_comm p] at this; dsimp [r]; omega
  have h1 : t * T ≤ v * r := Nat.div_mul_le_self _ _
  have h2 : v * r < t * T + T := by
    have hc := Nat.mod_lt (v * r) (by decide : 0 < T)
    have hc' := Nat.mod_add_div (v * r) T
    rw [mul_comm T] at hc'; dsimp [t]; omega
  refine ⟨?_, ?_, ?_⟩
  · change v * r < B
    have hr : 0 < r := Nat.div_pos (by dsimp [T]; omega) hp
    have hlt := Nat.mul_lt_mul_of_pos_right h hr
    have hn := Nat.mul_le_mul_left (2 ^ 28) he
    rw [mul_assoc, mul_comm p] at hlt
    dsimp [T, B] at *
    omega
  · change p * t ≤ v
    have g := Nat.mul_le_mul_left p h1
    have k := Nat.mul_le_mul_left v he
    have : T * (p * t) ≤ T * v := by nlinarith
    exact Nat.le_of_mul_le_mul_left this (by decide)
  · change v < p * t + 2 * p
    have g := Nat.mul_lt_mul_of_pos_left h2 hp
    have k := Nat.mul_le_mul_left v hf.le
    have b := Nat.mul_lt_mul_of_pos_left hv hp
    have : T * v < T * (p * t + 2 * p) := by nlinarith
    exact Nat.lt_of_mul_lt_mul_left this

private def redM (m p x : ℕ) : ℕ :=
  Nat.sub x (Nat.mul p (Nat.land (Nat.shiftRight (Nat.mul x (Nat.div T p)) 45) (tile m 1 (2 ^ 28 - 1))))

private lemma redM_spec {m p x : ℕ} (hp : 0 < p) (hb : p < 2 ^ 17)
    (hx : ∀ i, dg x i < 2 ^ 28 * p) (hs : ∀ i, m ≤ i → dg x i = 0) :
    Good m p (redM m p x) ∧ ∀ i, (dg (redM m p x) i : ZMod p) = dg x i := by
  let y := ((x * (T / p)) >>> 45) &&& tile m 1 (2 ^ 28 - 1)
  have hscale (i : ℕ) : dg (x * (T / p)) i = dg x i * (T / p) := by
    rw [mul_comm, dg_scale _ _ (by intro j; rw [mul_comm]; exact (rescale hp hb (hx j)).1), mul_comm]
  have hy (i : ℕ) : dg y i = dg x i * (T / p) / T := by
    by_cases hi : i < m
    · dsimp only [y]
      rw [dg_hi_mask (k := 28) le_rfl hi, hscale]
      have hlt : dg x i * (T / p) / T < 2 ^ 28 := by
        have h1 := (rescale hp hb (hx i)).1
        rw [show B = T * 2 ^ 28 from rfl] at h1
        exact Nat.div_lt_of_lt_mul (by linarith)
      exact Nat.mod_eq_of_lt hlt
    · rw [hs _ (by omega), zero_mul, Nat.zero_div]
      exact dg_vanish (lt_of_le_of_lt Nat.and_le_right
        (tile_bound (by decide : 0 < 1) (by decide : 2 ^ 28 - 1 < B ^ 1))) (by omega)
  have hz (i : ℕ) : dg (p * y) i = p * dg y i :=
    dg_scale p y (by intro j; rw [hy]; exact (rescale hp hb (hx j)).2.1.trans_lt (dg_small _ _)) i
  have hr := (dg_sub x (p * y) (by intro j; rw [hz, hy]; exact (rescale hp hb (hx j)).2.1)).2
  have hd (i : ℕ) : dg (redM m p x) i = dg x i - p * dg y i := by
    change dg (x - p * y) i = _
    rw [hr, hz]
  refine ⟨⟨fun i => ?_, fun i hi => ?_⟩, fun i => ?_⟩
  · rw [hd, hy]; have := (rescale hp hb (hx i)).2.2; omega
  · rw [hd, hs _ hi, Nat.zero_sub]
  · rw [hd, Nat.cast_sub (by rw [hy]; exact (rescale hp hb (hx i)).2.1)]; simp

private lemma canon_arith {p v : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hb : p < 2 ^ 17) (hv : v < 4 * p) :
    (v + 1) * (T / p) < B ∧
    (v + 1) * (T / p) / T < 4 ∧
    p * ((v + 1) * (T / p) / T) ≤ v ∧
    v < p * ((v + 1) * (T / p) / T) + p := by
  have hp_pos : 0 < p := hp.pos
  have hp_gt2 : 2 < p := by have := hp.two_le; omega
  let r := T / p
  have hrp_lt : r * p < T := by
    have hle : r * p ≤ T := Nat.div_mul_le_self T p
    have hne : r * p ≠ T := by
      intro heq
      have hdvd : p ∣ 2 ^ 45 := ⟨r, by rw [mul_comm]; exact heq.symm⟩
      have hd2 : p ∣ 2 := hp.dvd_of_dvd_pow hdvd
      have := Nat.le_of_dvd (by decide) hd2
      omega
    omega
  have hrp_gt : T < r * p + p := by
    have := Nat.mod_lt T hp_pos
    have := Nat.mod_add_div T p
    rw [mul_comm p] at this; dsimp [r]; omega
  have hr_big : 4 * p < r := by
    have : (4 * p + 1) * p ≤ T := by dsimp [T]; nlinarith
    have : 4 * p + 1 ≤ T / p := (Nat.le_div_iff_mul_le hp_pos).mpr this
    dsimp [r]; omega
  have h1 : (v + 1) * r < 4 * T := by
    have hvp : v + 1 ≤ 4 * p := by omega
    calc (v + 1) * r ≤ (4 * p) * r := Nat.mul_le_mul_right r hvp
      _ = 4 * (r * p) := by ring
      _ < 4 * T := by omega
  have hB : (v + 1) * r < B := by
    have : 4 * T < B := by decide
    omega
  have hq4 : (v + 1) * r / T < 4 := Nat.div_lt_of_lt_mul h1
  let q := (v + 1) * r / T
  have hq_le : q * T ≤ (v + 1) * r := Nat.div_mul_le_self _ _
  have hq_lt : (v + 1) * r < (q + 1) * T := by
    have hmod := Nat.mod_lt ((v + 1) * r) (by decide : 0 < T)
    have hdiv := Nat.mod_add_div ((v + 1) * r) T
    change (v + 1) * r % T + T * q = (v + 1) * r at hdiv
    nlinarith
  refine ⟨hB, hq4, ?_, ?_⟩
  · change p * q ≤ v
    by_contra! hlt
    have hle : v + 1 ≤ p * q := by omega
    have hmul : (v + 1) * r ≤ p * q * r := Nat.mul_le_mul_right r hle
    have : q * T ≤ q * (r * p) := by
      calc q * T ≤ (v + 1) * r := hq_le
        _ ≤ p * q * r := hmul
        _ = q * (r * p) := by ring
    rcases Nat.eq_zero_or_pos q with hq0 | hqpos
    · rw [hq0, mul_zero] at hlt; omega
    · have := Nat.le_of_mul_le_mul_left this hqpos
      omega
  · change v < p * q + p
    by_contra! hge
    have hge' : p * (q + 1) + 1 ≤ v + 1 := by nlinarith
    have hmul : (p * (q + 1) + 1) * r ≤ (v + 1) * r := Nat.mul_le_mul_right r hge'
    have hlow : (q + 1) * T < (p * (q + 1) + 1) * r := by
      have hq3 : q + 1 ≤ 4 := Nat.succ_le_of_lt hq4
      have : (q + 1) * T < (q + 1) * (r * p + p) := Nat.mul_lt_mul_of_pos_left hrp_gt (Nat.succ_pos q)
      nlinarith
    omega

private def canonM (m p y : ℕ) : ℕ :=
  Nat.sub y (Nat.mul p (Nat.land (Nat.shiftRight (Nat.mul (Nat.add y (tile m 1 1)) (Nat.div T p)) 45) (tile m 1 3)))

private lemma canonM_spec {m p y : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hb : p < 2 ^ 17)
    (hy : ∀ i, dg y i < 4 * p) (hs : ∀ i, m ≤ i → dg y i = 0) :
    Exact m p (canonM m p y) ∧ ∀ i, (dg (canonM m p y) i : ZMod p) = dg y i := by
  have h1B : (1 : ℕ) < B := Bgt
  have hy1 (i : ℕ) : dg (y + tile m 1 1) i = if i < m then dg y i + 1 else 0 := by
    rw [dg_add y (tile m 1 1) (by
      intro j; rw [dg_tile1 h1B]; have := hy j; split_ifs <;> dsimp [B] <;> omega)]
    rw [dg_tile1 h1B]
    by_cases hi : i < m
    · rw [if_pos hi, if_pos hi]
    · rw [if_neg hi, if_neg hi, hs i (by omega)]
  have hscale (i : ℕ) : dg ((y + tile m 1 1) * (T / p)) i =
      if i < m then (dg y i + 1) * (T / p) else 0 := by
    rw [mul_comm, dg_scale _ _ (by
      intro j; rw [hy1]; split_ifs
      · rw [mul_comm]; exact (canon_arith hp hp2 hb (hy j)).1
      · rw [mul_zero]; exact Bpos), hy1]
    split_ifs <;> simp [mul_comm]
  let q := (((y + tile m 1 1) * (T / p)) >>> 45) &&& tile m 1 3
  have hq (i : ℕ) : dg q i = if i < m then (dg y i + 1) * (T / p) / T else 0 := by
    by_cases hi : i < m
    · rw [if_pos hi]
      dsimp only [q]
      have h3 : (3 : ℕ) = 2 ^ 2 - 1 := rfl
      rw [h3, dg_hi_mask (k := 2) (by decide) hi, hscale, if_pos hi]
      exact Nat.mod_eq_of_lt (canon_arith hp hp2 hb (hy i)).2.1
    · rw [if_neg hi]
      exact dg_vanish (lt_of_le_of_lt Nat.and_le_right
        (tile_bound (by decide : 0 < 1) (by decide : 3 < B ^ 1))) (by omega)
  have hpq (i : ℕ) : dg (p * q) i = p * dg q i := by
    apply dg_scale
    intro j
    rw [hq]
    split_ifs
    · exact (canon_arith hp hp2 hb (hy j)).2.2.1.trans_lt (dg_small _ _)
    · rw [mul_zero]; exact Bpos
  have hsub := (dg_sub y (p * q) (by
    intro j; rw [hpq, hq]; split_ifs
    · exact (canon_arith hp hp2 hb (hy j)).2.2.1
    · rw [mul_zero]; exact Nat.zero_le _)).2
  have hd (i : ℕ) : dg (canonM m p y) i = dg y i - p * dg q i := by
    change dg (y - p * q) i = _
    rw [hsub, hpq]
  refine ⟨⟨fun i => ?_, fun i hi => ?_⟩, fun i => ?_⟩
  · rw [hd, hq]
    by_cases hi : i < m
    · rw [if_pos hi]
      have hle := (canon_arith hp hp2 hb (hy i)).2.2.1
      have hlt := (canon_arith hp hp2 hb (hy i)).2.2.2
      omega
    · rw [if_neg hi, hs i (by omega), mul_zero, Nat.zero_sub]; exact hp.pos
  · rw [hd, hs i hi, Nat.zero_sub]
  · rw [hd, Nat.cast_sub (by
      rw [hq]; split_ifs
      · exact (canon_arith hp hp2 hb (hy i)).2.2.1
      · rw [mul_zero]; exact Nat.zero_le _)]
    simp

private noncomputable def coded (R : Type) [CommSemiring R] (m x : ℕ) : R[X] :=
  ∑ i ∈ range m, C (dg x i : R) * X ^ i

private lemma coded_coeff (R : Type) [CommSemiring R] {m x : ℕ}
    (h : ∀ i, m ≤ i → dg x i = 0) (i : ℕ) :
    (coded R m x).coeff i = (dg x i : R) := by
  rw [coded, finsetSum_coeff, sum_eq_single i]
  · simp
  · intro j _ hn; simp [coeff_X_pow, Ne.symm hn]
  · intro hj; rw [h _ (le_of_not_gt (fun hi => hj (mem_range.mpr hi)))]; simp

private lemma coded_eval {m x : ℕ} (h : ∀ i, m ≤ i → dg x i = 0) :
    (coded ℕ m x).eval B = x := by
  rw [coded, Polynomial.eval_finsetSum]
  simp only [eval_mul, eval_C, eval_pow, eval_X, Nat.cast_id]
  have hh : x < B ^ (m + x) := lt_of_le_of_lt (Nat.le_add_left _ _) (Nat.lt_pow_self Bgt)
  refine Eq.trans ?_ (enc_dg hh)
  apply sum_subset (range_mono (Nat.le_add_right _ _))
  intro j _ hj
  rw [h _ (le_of_not_gt (fun hi => hj (mem_range.mpr hi))), zero_mul]

private lemma dg_eval (q : ℕ[X]) (hq : ∀ i, q.coeff i < B) (i : ℕ) :
    dg (q.eval B) i = q.coeff i := by
  have h : q.eval B = enc (q.natDegree + 1) q.coeff := Polynomial.eval_eq_sum_range B
  by_cases hi : i < q.natDegree + 1
  · rw [h]; exact dg_enc (fun j _ => hq j) hi
  rw [h, dg_vanish (enc_lt (fun j _ => hq j)) (le_of_not_gt hi),
    coeff_eq_zero_of_natDegree_lt (by omega)]

private lemma conv_gen {m1 m2 p x y : ℕ} (hm : m1 ≤ 305) (hp : 0 < p) (hb : p < 2 ^ 17)
    (hx : Good m1 p x) (hy : Good m2 p y) (i : ℕ) :
    dg (x * y) i < 2 ^ 28 * p ∧
    (m1 + m2 ≤ i + 1 → dg (x * y) i = 0) ∧
    (dg (x * y) i : ZMod p) = ((coded (ZMod p) m1 x) * (coded (ZMod p) m2 y)).coeff i := by
  have hsmall (j : ℕ) : ((coded ℕ m1 x) * (coded ℕ m2 y)).coeff j < 2 ^ 28 * p := by
    rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun a b => (coded ℕ m1 x).coeff a * (coded ℕ m2 y).coeff b) j]
    let s := (range j.succ).filter fun k => k < m1
    have hc : s.card ≤ 305 := by
      have hs : s ⊆ range m1 := fun k hk => mem_range.mpr (mem_filter.mp hk).2
      exact (card_le_card hs).trans (by rw [card_range]; exact hm)
    simp only [coded_coeff ℕ hx.2, coded_coeff ℕ hy.2, Nat.cast_id]
    calc (∑ k ∈ range j.succ, dg x k * dg y (j - k))
        = ∑ k ∈ s, dg x k * dg y (j - k) := by
          symm; apply sum_subset (filter_subset _ _)
          intro k hk hk'
          have h : m1 ≤ k := le_of_not_gt (fun hl => hk' (mem_filter.mpr ⟨hk, hl⟩))
          rw [hx.2 k h, zero_mul]
      _ ≤ ∑ _k ∈ s, 2 * p * (2 * p) :=
          sum_le_sum fun k _ => Nat.mul_le_mul (hx.1 k).le (hy.1 (j - k)).le
      _ = s.card * (2 * p * (2 * p)) := by simp
      _ ≤ 305 * (2 * p * (2 * p)) := Nat.mul_le_mul_right _ hc
      _ = (1220 * p) * p := by ring
      _ < 2 ^ 28 * p := Nat.mul_lt_mul_of_pos_right (by omega) hp
  have hh := dg_eval (coded ℕ m1 x * coded ℕ m2 y)
    (fun j => (hsmall j).trans (by dsimp [B]; omega)) i
  rw [eval_mul, coded_eval hx.2, coded_eval hy.2] at hh
  rw [hh]
  refine ⟨hsmall i, ?_, ?_⟩
  · intro hi
    rw [coeff_mul]
    apply Finset.sum_eq_zero
    intro ab hab
    have hsum := Finset.HasAntidiagonal.mem_antidiagonal.mp hab
    rw [coded_coeff ℕ hx.2, coded_coeff ℕ hy.2]
    rcases (show m1 ≤ ab.1 ∨ m2 ≤ ab.2 by omega) with h1 | h2
    · rw [hx.2 _ h1, Nat.cast_zero, zero_mul]
    · rw [hy.2 _ h2, Nat.cast_zero, mul_zero]
  · rw [coeff_mul, coeff_mul, Nat.cast_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [coded_coeff ℕ hx.2, coded_coeff ℕ hy.2, coded_coeff _ hx.2, coded_coeff _ hy.2]
    simp

private lemma Exact.toGood {m p x : ℕ} (h : Exact m p x) : Good m p x :=
  ⟨fun i => (h.1 i).trans_le (by omega), h.2⟩

private structure Ctx where
  d : ℕ
  p : ℕ
  pf : ℕ
  J : ℕ
  tp : ℕ
  m2d : ℕ
  md : ℕ
  o2d : ℕ
  t2d : ℕ
  od : ℕ
  td : ℕ
  s2p : ℕ
  shd : ℕ
  shd1 : ℕ

private def mkCtx (d p pf J : ℕ) : Ctx :=
  { d := d, p := p, pf := pf, J := J
    tp := Nat.div T p
    m2d := tile (2 * d) 1 (2 ^ 28 - 1)
    md := tile d 1 (2 ^ 28 - 1)
    o2d := tile (2 * d) 1 1
    t2d := tile (2 * d) 1 3
    od := tile d 1 1
    td := tile d 1 3
    s2p := tile (2 * d) 1 (2 * p)
    shd := Nat.mul 73 d
    shd1 := Nat.mul 73 (Nat.sub d 1) }

private def redFast (mask tp p x : ℕ) : ℕ :=
  Nat.sub x (Nat.mul p (Nat.land (Nat.shiftRight (Nat.mul x tp) 45) mask))

private def canonFast (ones threes tp p y : ℕ) : ℕ :=
  Nat.sub y (Nat.mul p (Nat.land (Nat.shiftRight (Nat.mul (Nat.add y ones) tp) 45) threes))

private def mulMod (c : Ctx) (a b : ℕ) : Option ℕ :=
  let prod := redFast c.m2d c.tp c.p (Nat.mul a b)
  let top := Nat.shiftRight prod c.shd
  let q := redFast c.md c.tp c.p (Nat.shiftRight (Nat.mul top c.J) c.shd1)
  let qf := redFast c.m2d c.tp c.p (Nat.mul q c.pf)
  let raw := Nat.sub (Nat.add prod c.s2p) qf
  let diff := canonFast c.o2d c.t2d c.tp c.p raw
  if Nat.beq (Nat.shiftRight diff c.shd) 0 then some diff else none

private lemma mulMod_spec {d p pf J a b r : ℕ}
    (hd : 3 < d) (hd' : d ≤ 303) (hp : p.Prime) (hp2 : p ≠ 2) (hb : p < 2 ^ 17)
    (hpf : Exact (d + 1) p pf) (hJ : Exact d p J) (ha : Exact d p a) (hb' : Exact d p b)
    (hres : mulMod (mkCtx d p pf J) a b = some r) :
    Exact d p r ∧
    AdjoinRoot.mk (coded (ZMod p) (d + 1) pf) (coded (ZMod p) d r) =
      AdjoinRoot.mk (coded (ZMod p) (d + 1) pf) (coded (ZMod p) d a) *
      AdjoinRoot.mk (coded (ZMod p) (d + 1) pf) (coded (ZMod p) d b) := by
  have hp_pos : 0 < p := hp.pos
  have hprod_conv := conv_gen (by omega : d ≤ 305) hp_pos hb ha.toGood hb'.toGood
  have hprod_red := redM_spec (m := 2 * d) hp_pos hb (fun i => (hprod_conv i).1)
    (fun i hi => (hprod_conv i).2.1 (by omega))
  let prod := redM (2 * d) p (a * b)
  have hprod_lt (i : ℕ) : dg prod i < 2 * p := hprod_red.1.1 i
  have hprod_hi (i : ℕ) (hi : 2 * d ≤ i) : dg prod i = 0 := hprod_red.1.2 i hi
  have htop_good : Good d p (prod >>> (73 * d)) := by
    refine ⟨fun i => ?_, fun i hi => ?_⟩
    · rw [dg_shift]; exact hprod_lt _
    · rw [dg_shift]; exact hprod_hi _ (by omega)
  have htopJ := conv_gen (by omega : d ≤ 305) hp_pos hb htop_good hJ.toGood
  have hq_red := redM_spec (m := d) (x := ((prod >>> (73 * d)) * J) >>> (73 * (d - 1))) hp_pos hb
    (fun i => by rw [dg_shift]; exact (htopJ _).1)
    (fun i hi => by rw [dg_shift]; exact (htopJ _).2.1 (by omega))
  let q := redM d p (((prod >>> (73 * d)) * J) >>> (73 * (d - 1)))
  have hqf_conv := conv_gen (by omega : d ≤ 305) hp_pos hb hq_red.1 hpf.toGood
  have hqf_red := redM_spec (m := 2 * d) hp_pos hb (fun i => (hqf_conv i).1)
    (fun i hi => (hqf_conv i).2.1 (by omega))
  let qf := redM (2 * d) p (q * pf)
  have hqf_lt (i : ℕ) : dg qf i < 2 * p := hqf_red.1.1 i
  have hqf_hi (i : ℕ) (hi : 2 * d ≤ i) : dg qf i = 0 := hqf_red.1.2 i hi
  have h2pB : 2 * p < B := by dsimp [B]; omega
  have hadd : ∀ i, dg (prod + tile (2 * d) 1 (2 * p)) i =
      if i < 2 * d then dg prod i + 2 * p else 0 := by
    intro i
    rw [dg_add prod (tile (2 * d) 1 (2 * p)) (by
      intro j; rw [dg_tile1 h2pB]; have := hprod_lt j; split_ifs <;> dsimp [B] <;> omega)]
    rw [dg_tile1 h2pB]
    by_cases hi : i < 2 * d
    · rw [if_pos hi, if_pos hi]
    · rw [if_neg hi, if_neg hi, hprod_hi i (by omega)]
  have hraw_sub := (dg_sub (prod + tile (2 * d) 1 (2 * p)) qf (by
    intro j; rw [hadd]
    by_cases hj : j < 2 * d
    · rw [if_pos hj]; have := hqf_lt j; omega
    · rw [if_neg hj, hqf_hi j (by omega)])).2
  let raw := prod + tile (2 * d) 1 (2 * p) - qf
  have hraw_dg (i : ℕ) : dg raw i = if i < 2 * d then dg prod i + 2 * p - dg qf i else 0 := by
    change dg (prod + tile (2 * d) 1 (2 * p) - qf) i = _
    rw [hraw_sub, hadd]
    by_cases hi : i < 2 * d
    · rw [if_pos hi, if_pos hi]
    · rw [if_neg hi, if_neg hi, Nat.zero_sub]
  have hcanon := canonM_spec (m := 2 * d) hp hp2 hb
    (fun i => by
      rw [hraw_dg]
      by_cases hi : i < 2 * d
      · rw [if_pos hi]; have := hprod_lt i; omega
      · rw [if_neg hi]; omega)
    (fun i hi => by rw [hraw_dg, if_neg (by omega)])
  let diff := canonM (2 * d) p raw
  have hres' : (if Nat.beq (diff >>> (73 * d)) 0 then some diff else none) = some r := hres
  have hzero : diff >>> (73 * d) = 0 := by
    by_cases h : Nat.beq (diff >>> (73 * d)) 0 = true
    · exact Nat.eq_of_beq_eq_true h
    · rw [if_neg h] at hres'; cases hres'
  have hr_eq : diff = r := by
    rw [if_pos (Nat.beq_eq.mpr hzero)] at hres'
    exact Option.some.inj hres'
  subst hr_eq
  have hhi_zero (i : ℕ) (hi : d ≤ i) : dg diff i = 0 := by
    have := dg_shift diff d (i - d)
    rw [show d + (i - d) = i by omega, hzero] at this
    simpa [dg] using this.symm
  have hexact : Exact d p diff := ⟨hcanon.1.1, hhi_zero⟩
  refine ⟨hexact, ?_⟩
  have hpoly : coded (ZMod p) d diff =
      coded (ZMod p) d a * coded (ZMod p) d b - coded (ZMod p) d q * coded (ZMod p) (d + 1) pf := by
    ext i
    rw [coded_coeff _ hexact.2, coeff_sub, hcanon.2, hraw_dg]
    by_cases hi : i < 2 * d
    · rw [if_pos hi, Nat.cast_sub (by have := hqf_lt i; omega), Nat.cast_add,
        Nat.cast_mul, ZMod.natCast_self, mul_zero, add_zero, hprod_red.2, hqf_red.2,
        (hprod_conv i).2.2, (hqf_conv i).2.2]
    · rw [if_neg hi, Nat.cast_zero]
      have hz1 : (coded (ZMod p) d a * coded (ZMod p) d b).coeff i = 0 := by
        rw [← (hprod_conv i).2.2, (hprod_conv i).2.1 (by omega), Nat.cast_zero]
      have hz2 : (coded (ZMod p) d q * coded (ZMod p) (d + 1) pf).coeff i = 0 := by
        rw [← (hqf_conv i).2.2, (hqf_conv i).2.1 (by omega), Nat.cast_zero]
      rw [hz1, hz2, sub_zero]
  rw [hpoly, map_sub, map_mul, map_mul, AdjoinRoot.mk_self, mul_zero, sub_zero]

private def addMod (c : Ctx) (a b : ℕ) : ℕ :=
  canonFast c.od c.td c.tp c.p (Nat.add a b)

private lemma addMod_spec {d p pf J a b : ℕ}
    (hp : p.Prime) (hp2 : p ≠ 2) (hb : p < 2 ^ 17)
    (ha : Exact d p a) (hb' : Exact d p b) :
    Exact d p (addMod (mkCtx d p pf J) a b) ∧
    coded (ZMod p) d (addMod (mkCtx d p pf J) a b) = coded (ZMod p) d a + coded (ZMod p) d b := by
  have hsum : ∀ i, dg (a + b) i = dg a i + dg b i :=
    dg_add a b (fun j => by have := ha.1 j; have := hb'.1 j; dsimp [B]; omega)
  have hc := canonM_spec (m := d) hp hp2 hb
    (fun i => by rw [hsum]; have := ha.1 i; have := hb'.1 i; omega)
    (fun i hi => by rw [hsum, ha.2 i hi, hb'.2 i hi])
  refine ⟨hc.1, ?_⟩
  ext i
  change (coded (ZMod p) d (canonM d p (a + b))).coeff i = _
  rw [coded_coeff _ hc.1.2, hc.2, hsum, Nat.cast_add, coeff_add, coded_coeff _ ha.2, coded_coeff _ hb'.2]

private def powModAux (c : Ctx) : ℕ → ℕ → ℕ → ℕ → Option ℕ
  | 0, _, _, acc => some acc
  | fuel + 1, e, base, acc =>
    if Nat.beq e 0 then some acc
    else if Nat.beq e 1 then mulMod c acc base
    else
      match (if Nat.beq (Nat.mod e 2) 1 then mulMod c acc base else some acc) with
      | none => none
      | some acc' =>
        match mulMod c base base with
        | none => none
        | some base' => powModAux c fuel (Nat.div e 2) base' acc'

private lemma powModAux_spec {d p pf J : ℕ}
    (hd : 3 < d) (hd' : d ≤ 303) (hp : p.Prime) (hp2 : p ≠ 2) (hb : p < 2 ^ 17)
    (hpf : Exact (d + 1) p pf) (hJ : Exact d p J) :
    ∀ fuel e base acc r, e < 2 ^ fuel → Exact d p base → Exact d p acc →
      powModAux (mkCtx d p pf J) fuel e base acc = some r →
      Exact d p r ∧
      AdjoinRoot.mk (coded (ZMod p) (d + 1) pf) (coded (ZMod p) d r) =
        AdjoinRoot.mk (coded (ZMod p) (d + 1) pf) (coded (ZMod p) d acc) *
        (AdjoinRoot.mk (coded (ZMod p) (d + 1) pf) (coded (ZMod p) d base)) ^ e := by
  intro fuel
  induction fuel with
  | zero =>
    intro e base acc r he _ hacc hres
    have he0 : e = 0 := by simp at he; omega
    subst he0
    simp only [powModAux, Option.some.injEq] at hres
    subst hres
    exact ⟨hacc, by simp⟩
  | succ fuel ih =>
    intro e base acc r he hbase hacc hres
    unfold powModAux at hres
    by_cases h0 : Nat.beq e 0 = true
    · rw [if_pos h0] at hres
      have he0 : e = 0 := Nat.eq_of_beq_eq_true h0
      subst he0
      cases hres
      exact ⟨hacc, by simp⟩
    rw [if_neg h0] at hres
    by_cases h1 : Nat.beq e 1 = true
    · rw [if_pos h1] at hres
      have he1 : e = 1 := Nat.eq_of_beq_eq_true h1
      subst he1
      simpa using mulMod_spec hd hd' hp hp2 hb hpf hJ hacc hbase hres
    rw [if_neg h1] at hres
    cases hacc1 : (if Nat.beq (Nat.mod e 2) 1 then mulMod (mkCtx d p pf J) acc base else some acc) with
    | none => rw [hacc1] at hres; cases hres
    | some acc' =>
      rw [hacc1] at hres
      dsimp only at hres
      cases hbase1 : mulMod (mkCtx d p pf J) base base with
      | none => rw [hbase1] at hres; cases hres
      | some base' =>
        rw [hbase1] at hres
        dsimp only at hres
        obtain ⟨hbase', hbase'_eq⟩ := mulMod_spec hd hd' hp hp2 hb hpf hJ hbase hbase hbase1
        have hacc'_spec : Exact d p acc' ∧
            AdjoinRoot.mk (coded (ZMod p) (d + 1) pf) (coded (ZMod p) d acc') =
            AdjoinRoot.mk (coded (ZMod p) (d + 1) pf) (coded (ZMod p) d acc) *
            (AdjoinRoot.mk (coded (ZMod p) (d + 1) pf) (coded (ZMod p) d base)) ^ (e % 2) := by
          by_cases hodd : Nat.beq (Nat.mod e 2) 1 = true
          · rw [if_pos hodd] at hacc1
            have hm : e % 2 = 1 := Nat.eq_of_beq_eq_true hodd
            rw [hm, pow_one]
            exact mulMod_spec hd hd' hp hp2 hb hpf hJ hacc hbase hacc1
          · rw [if_neg hodd] at hacc1
            cases hacc1
            have hm : e % 2 = 0 := by
              have : e % 2 ≠ 1 := fun h => hodd (Nat.beq_eq.mpr h)
              omega
            rw [hm, pow_zero, mul_one]
            exact ⟨hacc, rfl⟩
        have he_div : e / 2 < 2 ^ fuel := by rw [pow_succ'] at he; omega
        obtain ⟨hr_ex, hr_eq⟩ := ih (e / 2) base' acc' r he_div hbase' hacc'_spec.1 hres
        refine ⟨hr_ex, ?_⟩
        rw [hr_eq, hacc'_spec.2, hbase'_eq, ← sq, ← pow_mul, mul_assoc, ← pow_add]
        congr 2
        omega

private def buildBaby (c : Ctx) (b : ℕ) : ℕ → ℕ → Option (List ℕ × ℕ)
  | 0, cur => some ([], cur)
  | k + 1, cur =>
    match mulMod c cur b with
    | none => none
    | some nxt =>
      match buildBaby c b k nxt with
      | none => none
      | some (rest, last) => some (cur :: rest, last)

private lemma buildBaby_spec {d p pf J b : ℕ}
    (hd : 3 < d) (hd' : d ≤ 303) (hp : p.Prime) (hp2 : p ≠ 2) (hb : p < 2 ^ 17)
    (hpf : Exact (d + 1) p pf) (hJ : Exact d p J) (hb' : Exact d p b) :
    ∀ k s cur bs bm, Exact d p cur →
      AdjoinRoot.mk (coded (ZMod p) (d + 1) pf) (coded (ZMod p) d cur) =
        (AdjoinRoot.mk (coded (ZMod p) (d + 1) pf) (coded (ZMod p) d b)) ^ s →
      buildBaby (mkCtx d p pf J) b k cur = some (bs, bm) →
      bs.length = k ∧ Exact d p bm ∧
      AdjoinRoot.mk (coded (ZMod p) (d + 1) pf) (coded (ZMod p) d bm) =
        (AdjoinRoot.mk (coded (ZMod p) (d + 1) pf) (coded (ZMod p) d b)) ^ (s + k) ∧
      ∀ i (hi : i < bs.length), Exact d p (bs[i]'hi) ∧
        AdjoinRoot.mk (coded (ZMod p) (d + 1) pf) (coded (ZMod p) d (bs[i]'hi)) =
          (AdjoinRoot.mk (coded (ZMod p) (d + 1) pf) (coded (ZMod p) d b)) ^ (s + i) := by
  intro k
  induction k with
  | zero =>
    intro s cur bs bm hcur hcur_eq hres
    simp only [buildBaby, Option.some.injEq, Prod.mk.injEq] at hres
    rcases hres with ⟨rfl, rfl⟩
    refine ⟨rfl, hcur, by simpa using hcur_eq, fun i hi => by simp at hi⟩
  | succ k ih =>
    intro s cur bs bm hcur hcur_eq hres
    unfold buildBaby at hres
    cases hmul : mulMod (mkCtx d p pf J) cur b with
    | none => rw [hmul] at hres; cases hres
    | some nxt =>
      rw [hmul] at hres
      dsimp only at hres
      cases hrec : buildBaby (mkCtx d p pf J) b k nxt with
      | none => rw [hrec] at hres; cases hres
      | some p' =>
        rw [hrec] at hres
        obtain ⟨rest, last⟩ := p'
        simp only [Option.some.injEq, Prod.mk.injEq] at hres
        rcases hres with ⟨rfl, rfl⟩
        obtain ⟨hnxt, hnxt_eq⟩ := mulMod_spec hd hd' hp hp2 hb hpf hJ hcur hb' hmul
        rw [hcur_eq, ← pow_succ] at hnxt_eq
        obtain ⟨hlen, hbm, hbm_eq, hrest⟩ := ih (s + 1) nxt rest last hnxt hnxt_eq hrec
        refine ⟨by simp [hlen], hbm, by rw [hbm_eq, show s + 1 + k = s + (k + 1) by omega], ?_⟩
        intro i hi
        cases i with
        | zero => exact ⟨hcur, by simpa using hcur_eq⟩
        | succ i =>
          have hi' : i < rest.length := by simp at hi; omega
          simpa [show s + 1 + i = s + (i + 1) by omega] using hrest i hi'

private def evalChunk (bs : List ℕ) (a_sh acc : ℕ) : ℕ :=
  match bs with
  | [] => acc
  | bi :: rest =>
    let coeff := Nat.land a_sh BMASK
    evalChunk rest (Nat.shiftRight a_sh 73) (Nat.add acc (Nat.mul coeff bi))

private lemma dg_zero_eq (x : ℕ) : Nat.land x BMASK = dg x 0 := by
  rw [dg, pow_zero, Nat.div_one, BMASK, B]
  exact Nat.and_two_pow_sub_one_eq_mod x 73

private lemma evalChunk_spec {d p : ℕ} (_hp : 0 < p) (hb : p < 2 ^ 17)
    (bs : List ℕ) (hbs_len : bs.length ≤ 16)
    (hbs : ∀ i (hi : i < bs.length), Exact d p (bs[i]'hi))
    (a_sh : ℕ) (ha_sh : ∀ i, dg a_sh i < p)
    (acc : ℕ) (hacc_dg : ∀ i, dg acc i < (16 - bs.length) * p * p + 1)
    (hacc_hi : ∀ i, d ≤ i → dg acc i = 0) :
    (∀ i, dg (evalChunk bs a_sh acc) i < 16 * p * p + 1) ∧
    (∀ i, d ≤ i → dg (evalChunk bs a_sh acc) i = 0) ∧
    ∀ i, (dg (evalChunk bs a_sh acc) i : ZMod p) =
      (dg acc i : ZMod p) + ∑ j ∈ range bs.length,
        (dg a_sh j : ZMod p) * (dg (bs.getD j 0) i : ZMod p) := by
  induction bs generalizing a_sh acc with
  | nil =>
    refine ⟨hacc_dg, hacc_hi, fun _ => ?_⟩
    simp [evalChunk]
  | cons bi rest ih =>
    simp only [evalChunk]
    have hbi : Exact d p bi := hbs 0 (by simp)
    have hrest : ∀ i (hi : i < rest.length), Exact d p (rest[i]'hi) :=
      fun i hi => hbs (i + 1) (by simp; omega)
    have hc_eq : Nat.land a_sh BMASK = dg a_sh 0 := dg_zero_eq a_sh
    have hc_lt : dg a_sh 0 < p := ha_sh 0
    have hmul_dg (i : ℕ) : dg (dg a_sh 0 * bi) i = dg a_sh 0 * dg bi i := by
      apply dg_scale
      intro j
      have h1 := hbi.1 j
      have : dg a_sh 0 * dg bi j < p * p := Nat.mul_lt_mul'' hc_lt h1
      have : p * p < B := by dsimp [B]; nlinarith
      omega
    have hadd_dg (i : ℕ) : dg (acc + dg a_sh 0 * bi) i = dg acc i + dg a_sh 0 * dg bi i := by
      rw [dg_add acc (dg a_sh 0 * bi) (by
        intro j
        rw [hmul_dg]
        have h1 := hacc_dg j
        have h2 : dg a_sh 0 * dg bi j < p * p := Nat.mul_lt_mul'' hc_lt (hbi.1 j)
        have : 16 * p * p + 1 < B := by dsimp [B]; nlinarith
        have hlen : (16 - (bi :: rest).length) + 1 ≤ 16 := by simp at hbs_len ⊢; omega
        nlinarith)]
      rw [hmul_dg]
    have hacc'_dg (i : ℕ) : dg (acc + Nat.land a_sh BMASK * bi) i < (16 - rest.length) * p * p + 1 := by
      rw [hc_eq, hadd_dg]
      have h1 := hacc_dg i
      have h2 : dg a_sh 0 * dg bi i < p * p := Nat.mul_lt_mul'' hc_lt (hbi.1 i)
      have hlen : 16 - (bi :: rest).length + 1 = 16 - rest.length := by simp at hbs_len ⊢; omega
      nlinarith
    have hacc'_hi (i : ℕ) (hi : d ≤ i) : dg (acc + Nat.land a_sh BMASK * bi) i = 0 := by
      rw [hc_eq, hadd_dg, hacc_hi i hi, hbi.2 i hi, mul_zero, add_zero]
    have ha_sh' (i : ℕ) : dg (Nat.shiftRight a_sh 73) i < p := by
      change dg (a_sh >>> (73 * 1)) i < p
      rw [dg_shift]
      exact ha_sh (1 + i)
    obtain ⟨h1, h2, h3⟩ := ih (by simp at hbs_len; omega) hrest (Nat.shiftRight a_sh 73) ha_sh'
      (acc + Nat.land a_sh BMASK * bi) hacc'_dg hacc'_hi
    refine ⟨h1, h2, fun i => ?_⟩
    change (dg (evalChunk rest (Nat.shiftRight a_sh 73) (acc + Nat.land a_sh BMASK * bi)) i : ZMod p) = _
    rw [h3 i, hc_eq, hadd_dg, Nat.cast_add, Nat.cast_mul, List.length_cons, sum_range_succ']
    simp only [List.getD_cons_zero, List.getD_cons_succ]
    have hsh : ∀ j, dg (Nat.shiftRight a_sh 73) j = dg a_sh (j + 1) := by
      intro j
      have := dg_shift a_sh 1 j
      simpa [add_comm] using this
    simp_rw [hsh]
    ring

private def composeLoop (c : Ctx) (bs : List ℕ) (bm a : ℕ) : ℕ → ℕ → Option ℕ
  | 0, acc => some acc
  | j + 1, acc =>
    let a_sh := Nat.shiftRight a (Nat.mul 73 (Nat.mul j 16))
    let cs := evalChunk bs a_sh 0
    let chunk := canonFast c.od c.td c.tp c.p (redFast c.md c.tp c.p cs)
    match mulMod c acc bm with
    | none => none
    | some prod => composeLoop c bs bm a j (addMod c prod chunk)

private def composeMod (c : Ctx) (a b : ℕ) : Option ℕ :=
  match buildBaby c b 16 1 with
  | none => none
  | some (bs, bm) =>
    let r := Nat.div (Nat.add c.d 15) 16
    composeLoop c bs bm a r 0

private lemma one_exact {d p : ℕ} (hd : 0 < d) (hp : 1 < p) :
    Exact d p 1 ∧ coded (ZMod p) d 1 = 1 := by
  have hl (i : ℕ) (hi : 0 < i) : dg 1 i = 0 :=
    dg_vanish (m := 1) (by rw [pow_one]; exact Bgt) hi
  have h0 : dg 1 0 = 1 := by rw [dg, pow_zero, Nat.div_one, Nat.mod_eq_of_lt Bgt]
  have h : Exact d p 1 := by
    refine ⟨fun i => ?_, fun i hi => hl i (by omega)⟩
    cases i with
    | zero => rw [h0]; exact hp
    | succ i => rw [hl _ (by omega)]; omega
  refine ⟨h, ?_⟩
  ext i
  rw [coded_coeff _ h.2]
  cases i with
  | zero => simp [h0]
  | succ i => rw [hl _ (by omega)]; simp [coeff_one]

private lemma zero_exact {d p : ℕ} (hp : 0 < p) :
    Exact d p 0 ∧ coded (ZMod p) d 0 = 0 := by
  have h : Exact d p 0 := ⟨fun i => by simpa [dg] using hp, fun i _ => by simp [dg]⟩
  refine ⟨h, ?_⟩
  ext i
  rw [coded_coeff _ h.2]
  simp [dg]

private lemma X_exact {d p : ℕ} (hd : 1 < d) (hp : 1 < p) :
    Exact d p B ∧ coded (ZMod p) d B = X := by
  have hdg (i : ℕ) : dg B i = if i = 1 then 1 else 0 := by
    by_cases hi : i = 1
    · subst hi; rw [if_pos rfl, dg, pow_one, Nat.div_self Bpos, Nat.mod_eq_of_lt Bgt]
    · rw [if_neg hi]
      cases i with
      | zero => rw [dg, pow_zero, Nat.div_one, Nat.mod_self]
      | succ k =>
        exact dg_vanish (m := 2) (by decide) (by omega)
  have h : Exact d p B := ⟨fun i => by rw [hdg]; split_ifs <;> omega,
    fun i hi => by rw [hdg, if_neg (by omega)]⟩
  refine ⟨h, ?_⟩
  ext i
  rw [coded_coeff _ h.2, hdg, coeff_X]
  by_cases hi : i = 1
  · subst hi; simp
  · rw [if_neg hi, if_neg (Ne.symm hi)]; simp

private lemma composeMod_spec {d p pf J a b r : ℕ}
    (hd : 3 < d) (hd' : d ≤ 303) (hp : p.Prime) (hp2 : p ≠ 2) (hb : p < 2 ^ 17)
    (hpf : Exact (d + 1) p pf) (hJ : Exact d p J) (ha : Exact d p a) (hb' : Exact d p b)
    (hres : composeMod (mkCtx d p pf J) a b = some r) :
    Exact d p r ∧
    AdjoinRoot.mk (coded (ZMod p) (d + 1) pf) (coded (ZMod p) d r) =
      aeval (AdjoinRoot.mk (coded (ZMod p) (d + 1) pf) (coded (ZMod p) d b)) (coded (ZMod p) d a) := by
  unfold composeMod at hres
  cases hbaby : buildBaby (mkCtx d p pf J) b 16 1 with
  | none => rw [hbaby] at hres; cases hres
  | some p' =>
    rw [hbaby] at hres
    dsimp only at hres
    obtain ⟨bs, bm⟩ := p'
    have h1 := one_exact (d := d) (p := p) (by omega) hp.one_lt
    obtain ⟨hbs_len, hbm, hbm_eq, hbs_spec⟩ :=
      buildBaby_spec hd hd' hp hp2 hb hpf hJ hb' 16 0 1 bs bm h1.1 (by rw [h1.2, map_one, pow_zero]) hbaby
    let mk := AdjoinRoot.mk (coded (ZMod p) (d + 1) pf)
    let zb := mk (coded (ZMod p) d b)
    have hloop : ∀ k acc res, Exact d p acc →
        composeLoop (mkCtx d p pf J) bs bm a k acc = some res →
        Exact d p res ∧
        mk (coded (ZMod p) d res) =
          mk (coded (ZMod p) d acc) * zb ^ (16 * k) +
          ∑ i ∈ range (16 * k), (AdjoinRoot.of (coded (ZMod p) (d + 1) pf)) (dg a i : ZMod p) * zb ^ i := by
      intro k
      induction k with
      | zero =>
        intro acc res hacc hcl
        simp only [composeLoop, Option.some.injEq] at hcl
        subst hcl
        exact ⟨hacc, by simp⟩
      | succ k ih =>
        intro acc res hacc hcl
        unfold composeLoop at hcl
        dsimp only at hcl
        cases hmul : mulMod (mkCtx d p pf J) acc bm with
        | none => rw [hmul] at hcl; cases hcl
        | some prod =>
          rw [hmul] at hcl
          dsimp only at hcl
          let a_sh := a >>> (73 * (k * 16))
          have ha_sh (i : ℕ) : dg a_sh i < p := by
            dsimp [a_sh]; rw [dg_shift]; exact ha.1 _
          obtain ⟨hcs_dg, hcs_hi, hcs_eq⟩ := evalChunk_spec hp.pos hb bs (by omega)
            (fun i hi => (hbs_spec i hi).1) a_sh ha_sh 0
            (fun i => by simp [dg, hbs_len]) (fun i _ => by simp [dg])
          let cs := evalChunk bs a_sh 0
          have hcs_red := redM_spec (m := d) hp.pos hb
            (fun i => by
              have h1 := hcs_dg i
              have hp2' : 1 ≤ p := hp.pos
              have : 16 * p * p + 1 ≤ 2 ^ 28 * p := by nlinarith
              omega) hcs_hi
          have hchunk_spec := canonM_spec (m := d) hp hp2 hb
            (fun i => by have := hcs_red.1.1 i; omega) hcs_red.1.2
          let chunk := canonM d p (redM d p cs)
          have hchunk_poly : coded (ZMod p) d chunk =
              ∑ j ∈ range 16, C (dg a (k * 16 + j) : ZMod p) * coded (ZMod p) d (bs.getD j 0) := by
            ext i
            rw [coded_coeff _ hchunk_spec.1.2, hchunk_spec.2, hcs_red.2, hcs_eq i,
              finsetSum_coeff, hbs_len]
            simp only [dg, Nat.zero_div, Nat.zero_mod, Nat.cast_zero, zero_add]
            refine Finset.sum_congr rfl fun j hj => ?_
            have hj' : j < bs.length := by rw [hbs_len]; exact mem_range.mp hj
            have hbi_hi : ∀ t, d ≤ t → dg (bs.getD j 0) t = 0 := by
              rw [List.getD_eq_getElem _ _ hj']; exact (hbs_spec j hj').1.2
            rw [coeff_C_mul, coded_coeff _ hbi_hi]
            have hsh_eq : dg a_sh j = dg a (k * 16 + j) := dg_shift a (k * 16) j
            exact congrArg (fun x : ℕ => (x : ZMod p) * (dg (bs.getD j 0) i : ZMod p)) hsh_eq
          have hchunk_mk : mk (coded (ZMod p) d chunk) =
              ∑ j ∈ range 16, (AdjoinRoot.of (coded (ZMod p) (d + 1) pf)) (dg a (k * 16 + j) : ZMod p) * zb ^ j := by
            rw [hchunk_poly, map_sum]
            refine Finset.sum_congr rfl fun j hj => ?_
            have hj' : j < bs.length := by rw [hbs_len]; exact mem_range.mp hj
            rw [map_mul, AdjoinRoot.mk_C, List.getD_eq_getElem _ _ hj']
            have hjeq := (hbs_spec j hj').2
            rw [zero_add] at hjeq
            exact congrArg _ hjeq
          obtain ⟨hprod_ex, hprod_eq⟩ := mulMod_spec hd hd' hp hp2 hb hpf hJ hacc hbm hmul
          obtain ⟨hadd_ex, hadd_poly⟩ := addMod_spec (d := d) (p := p) (pf := pf) (J := J) hp hp2 hb hprod_ex hchunk_spec.1
          have hcl' : composeLoop (mkCtx d p pf J) bs bm a k (addMod (mkCtx d p pf J) prod chunk) = some res := hcl
          obtain ⟨hres_ex, hres_eq⟩ := ih (addMod (mkCtx d p pf J) prod chunk) res hadd_ex hcl'
          refine ⟨hres_ex, ?_⟩
          rw [hres_eq, hadd_poly, map_add, hprod_eq, hbm_eq, zero_add, hchunk_mk, add_mul, mul_assoc,
            ← pow_add, show 16 + 16 * k = 16 * (k + 1) by ring, add_assoc]
          refine congrArg (mk (coded (ZMod p) d acc) * zb ^ (16 * (k + 1)) + ·) ?_
          have hsum_eq : (∑ j ∈ range 16, (AdjoinRoot.of (coded (ZMod p) (d + 1) pf)) (dg a (k * 16 + j) : ZMod p) * zb ^ j) * zb ^ (16 * k) =
              ∑ j ∈ range 16, (AdjoinRoot.of (coded (ZMod p) (d + 1) pf)) (dg a (16 * k + j) : ZMod p) * zb ^ (16 * k + j) := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [mul_assoc, ← pow_add, mul_comm k 16, add_comm j (16 * k)]
          rw [hsum_eq, show 16 * (k + 1) = 16 * k + 16 by ring, Finset.sum_range_add]
          exact add_comm _ _
    have hz0 := zero_exact (d := d) (p := p) hp.pos
    let numChunks := (d + 15) / 16
    obtain ⟨hr_ex, hr_eq⟩ := hloop numChunks 0 r hz0.1 hres
    refine ⟨hr_ex, ?_⟩
    rw [hr_eq, hz0.2, map_zero, zero_mul, zero_add]
    have hle : d ≤ 16 * numChunks := by dsimp [numChunks]; omega
    symm
    change aeval zb (∑ i ∈ range d, C (dg a i : ZMod p) * X ^ i) = _
    rw [map_sum]
    have hsub : (∑ i ∈ range d, aeval zb (C (dg a i : ZMod p) * X ^ i)) =
        ∑ i ∈ range (16 * numChunks), aeval zb (C (dg a i : ZMod p) * X ^ i) := by
      apply Finset.sum_subset (range_mono hle)
      intro i _ hi
      have hi' : d ≤ i := le_of_not_gt (fun h => hi (mem_range.mpr h))
      rw [ha.2 i hi', Nat.cast_zero, map_zero, zero_mul, map_zero]
    rw [hsub]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul, aeval_C, map_pow, aeval_X]
    rfl

private lemma aeval_pow_char {p : ℕ} [Fact p.Prime] {f : (ZMod p)[X]}
    (hf : 0 < f.natDegree) (g : (ZMod p)[X]) (x : AdjoinRoot f) :
    ∀ k : ℕ, (aeval x g) ^ (p ^ k) = aeval (x ^ (p ^ k)) g := by
  have hp : p.Prime := Fact.out
  have hnt : Nontrivial (AdjoinRoot f) := by
    refine ⟨⟨0, 1, fun h => ?_⟩⟩
    have h1 : (AdjoinRoot.mk f) 1 = 0 := by simpa using h.symm
    have hdvd : f ∣ 1 := AdjoinRoot.mk_eq_zero.mp h1
    have := natDegree_eq_zero_of_isUnit (isUnit_of_dvd_one hdvd)
    omega
  have hchar : CharP (AdjoinRoot f) p :=
    charP_of_injective_ringHom (AdjoinRoot.of f).injective p
  have hstep (y : AdjoinRoot f) : (aeval y g) ^ p = aeval (y ^ p) g := by
    induction g using Polynomial.induction_on' with
    | add g1 g2 ih1 ih2 =>
      rw [map_add, add_pow_char, ih1, ih2, map_add]
    | monomial n c =>
      rw [aeval_monomial, aeval_monomial, mul_pow, ← pow_mul, mul_comm n p, pow_mul]
      congr 1
      change (AdjoinRoot.of f c) ^ p = AdjoinRoot.of f c
      rw [← map_pow, ZMod.pow_card]
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, pow_mul, ih, hstep, ← pow_mul]

private lemma frob_compose {p : ℕ} [Fact p.Prime] {f : (ZMod p)[X]}
    (hf : 0 < f.natDegree) {a b : (ZMod p)[X]} {u v : ℕ}
    (ha : AdjoinRoot.mk f a = (AdjoinRoot.mk f X) ^ (p ^ u))
    (hb : AdjoinRoot.mk f b = (AdjoinRoot.mk f X) ^ (p ^ v)) :
    aeval (AdjoinRoot.mk f b) a = (AdjoinRoot.mk f X) ^ (p ^ (u + v)) := by
  have ha' : aeval (AdjoinRoot.mk f X) a = (AdjoinRoot.mk f X) ^ (p ^ u) := by
    simpa [AdjoinRoot.aeval_eq] using ha
  rw [hb, ← aeval_pow_char hf a (AdjoinRoot.mk f X) v, ha', ← pow_mul, ← pow_add]

private def buildFrobTab (c : Ctx) : ℕ → ℕ → Option (List ℕ)
  | 0, _ => some []
  | k + 1, cur =>
    if Nat.beq k 0 then some [cur]
    else
      match composeMod c cur cur with
      | none => none
      | some nxt =>
        match buildFrobTab c k nxt with
        | none => none
        | some rest => some (cur :: rest)

private lemma buildFrobTab_spec {d p pf J : ℕ} [Fact p.Prime]
    (hd : 3 < d) (hd' : d ≤ 303) (hp : p.Prime) (hp2 : p ≠ 2) (hb : p < 2 ^ 17)
    (hpf : Exact (d + 1) p pf) (hJ : Exact d p J)
    (hdeg : (coded (ZMod p) (d + 1) pf).natDegree = d) :
    ∀ k s cur tab, Exact d p cur →
      AdjoinRoot.mk (coded (ZMod p) (d + 1) pf) (coded (ZMod p) d cur) =
        (AdjoinRoot.mk (coded (ZMod p) (d + 1) pf) X) ^ (p ^ (2 ^ s)) →
      buildFrobTab (mkCtx d p pf J) k cur = some tab →
      tab.length = k ∧
      ∀ j (hj : j < tab.length), Exact d p (tab[j]'hj) ∧
        AdjoinRoot.mk (coded (ZMod p) (d + 1) pf) (coded (ZMod p) d (tab[j]'hj)) =
          (AdjoinRoot.mk (coded (ZMod p) (d + 1) pf) X) ^ (p ^ (2 ^ (s + j))) := by
  intro k
  induction k with
  | zero =>
    intro s cur tab _ _ hres
    simp only [buildFrobTab, Option.some.injEq] at hres
    subst hres
    exact ⟨rfl, fun j hj => by simp at hj⟩
  | succ k ih =>
    intro s cur tab hcur hcur_eq hres
    unfold buildFrobTab at hres
    by_cases hk0 : Nat.beq k 0 = true
    · rw [if_pos hk0] at hres
      have hk : k = 0 := Nat.eq_of_beq_eq_true hk0
      subst hk
      cases hres
      refine ⟨rfl, fun j hj => ?_⟩
      have hj0 : j = 0 := by simp at hj; omega
      subst hj0
      exact ⟨hcur, by simpa using hcur_eq⟩
    rw [if_neg hk0] at hres
    cases hcomp : composeMod (mkCtx d p pf J) cur cur with
    | none => rw [hcomp] at hres; cases hres
    | some nxt =>
      rw [hcomp] at hres
      dsimp only at hres
      cases hrec : buildFrobTab (mkCtx d p pf J) k nxt with
      | none => rw [hrec] at hres; cases hres
      | some rest =>
        rw [hrec] at hres
        cases hres
        obtain ⟨hnxt, hnxt_eq⟩ := composeMod_spec hd hd' hp hp2 hb hpf hJ hcur hcur hcomp
        rw [frob_compose (by omega : 0 < (coded (ZMod p) (d + 1) pf).natDegree) hcur_eq hcur_eq] at hnxt_eq
        rw [show 2 ^ s + 2 ^ s = 2 ^ (s + 1) by rw [pow_succ]; omega] at hnxt_eq
        obtain ⟨hlen, hrest⟩ := ih (s + 1) nxt rest hnxt hnxt_eq hrec
        refine ⟨by simp [hlen], fun j hj => ?_⟩
        cases j with
        | zero => exact ⟨hcur, by simpa using hcur_eq⟩
        | succ j =>
          have hj' : j < rest.length := by simp at hj; omega
          simpa [show s + 1 + j = s + (j + 1) by omega] using hrest j hj'

private def frobEval (c : Ctx) : List ℕ → ℕ → ℕ → Option ℕ
  | [], _, res => some res
  | fj :: rest, k, res =>
    if Nat.beq k 0 then some res
    else if Nat.beq (Nat.mod k 2) 1 then
      match composeMod c res fj with
      | none => none
      | some res' => frobEval c rest (Nat.div k 2) res'
    else
      frobEval c rest (Nat.div k 2) res

private lemma frobEval_spec {d p pf J : ℕ} [Fact p.Prime]
    (hd : 3 < d) (hd' : d ≤ 303) (hp : p.Prime) (hp2 : p ≠ 2) (hb : p < 2 ^ 17)
    (hpf : Exact (d + 1) p pf) (hJ : Exact d p J)
    (hdeg : (coded (ZMod p) (d + 1) pf).natDegree = d) :
    ∀ tab s k acc r e,
      k < 2 ^ tab.length →
      (∀ j (hj : j < tab.length), Exact d p (tab[j]'hj) ∧
        AdjoinRoot.mk (coded (ZMod p) (d + 1) pf) (coded (ZMod p) d (tab[j]'hj)) =
          (AdjoinRoot.mk (coded (ZMod p) (d + 1) pf) X) ^ (p ^ (2 ^ (s + j)))) →
      Exact d p acc →
      AdjoinRoot.mk (coded (ZMod p) (d + 1) pf) (coded (ZMod p) d acc) =
        (AdjoinRoot.mk (coded (ZMod p) (d + 1) pf) X) ^ (p ^ e) →
      frobEval (mkCtx d p pf J) tab k acc = some r →
      Exact d p r ∧
      AdjoinRoot.mk (coded (ZMod p) (d + 1) pf) (coded (ZMod p) d r) =
        (AdjoinRoot.mk (coded (ZMod p) (d + 1) pf) X) ^ (p ^ (e + k * 2 ^ s)) := by
  intro tab
  induction tab with
  | nil =>
    intro s k acc r e hk _ hacc hacc_eq hres
    have hk0 : k = 0 := by simp at hk; omega
    subst hk0
    simp only [frobEval, Option.some.injEq] at hres
    subst hres
    exact ⟨hacc, by simpa using hacc_eq⟩
  | cons fj rest ih =>
    intro s k acc r e hk htab hacc hacc_eq hres
    unfold frobEval at hres
    by_cases hk0 : Nat.beq k 0 = true
    · rw [if_pos hk0] at hres
      have hkz : k = 0 := Nat.eq_of_beq_eq_true hk0
      subst hkz
      cases hres
      exact ⟨hacc, by simpa using hacc_eq⟩
    rw [if_neg hk0] at hres
    have hrest_tab : ∀ j (hj : j < rest.length), Exact d p (rest[j]'hj) ∧
        AdjoinRoot.mk (coded (ZMod p) (d + 1) pf) (coded (ZMod p) d (rest[j]'hj)) =
          (AdjoinRoot.mk (coded (ZMod p) (d + 1) pf) X) ^ (p ^ (2 ^ ((s + 1) + j))) := by
      intro j hj
      have h := htab (j + 1) (by simp; omega)
      rw [show s + (j + 1) = s + 1 + j by omega] at h
      exact h
    have hk_div : k / 2 < 2 ^ rest.length := by simp [pow_succ'] at hk; omega
    by_cases hodd : Nat.beq (Nat.mod k 2) 1 = true
    · rw [if_pos hodd] at hres
      have hkm : k % 2 = 1 := Nat.eq_of_beq_eq_true hodd
      cases hcomp : composeMod (mkCtx d p pf J) acc fj with
      | none => rw [hcomp] at hres; cases hres
      | some acc' =>
        rw [hcomp] at hres
        dsimp only at hres
        have hfj := htab 0 (by simp)
        obtain ⟨hacc'_ex, hacc'_eq⟩ := composeMod_spec hd hd' hp hp2 hb hpf hJ hacc hfj.1 hcomp
        rw [frob_compose (by omega : 0 < (coded (ZMod p) (d + 1) pf).natDegree) hacc_eq (by simpa using hfj.2)] at hacc'_eq
        obtain ⟨hr_ex, hr_eq⟩ := ih (s + 1) (k / 2) acc' r (e + 2 ^ s) hk_div hrest_tab hacc'_ex hacc'_eq hres
        refine ⟨hr_ex, ?_⟩
        rw [hr_eq]
        congr 2
        have hdiv : k = 2 * (k / 2) + 1 := by omega
        rw [pow_succ]; calc
          e + 2 ^ s + k / 2 * (2 ^ s * 2) = e + (2 * (k / 2) + 1) * 2 ^ s := by ring
          _ = e + k * 2 ^ s := by rw [← hdiv]
    · rw [if_neg hodd] at hres
      have hkm : k % 2 = 0 := by
        have : k % 2 ≠ 1 := fun h => hodd (Nat.beq_eq.mpr h)
        omega
      obtain ⟨hr_ex, hr_eq⟩ := ih (s + 1) (k / 2) acc r e hk_div hrest_tab hacc hacc_eq hres
      refine ⟨hr_ex, ?_⟩
      rw [hr_eq]
      congr 2
      have hdiv : k = 2 * (k / 2) := by omega
      rw [pow_succ]; calc
        e + k / 2 * (2 ^ s * 2) = e + (2 * (k / 2)) * 2 ^ s := by ring
        _ = e + k * 2 ^ s := by rw [← hdiv]

private def subX (p g : ℕ) : ℕ :=
  let c1 := Nat.land (Nat.shiftRight g 73) BMASK
  if Nat.beq c1 0 then Nat.add g (Nat.mul (Nat.sub p 1) B) else Nat.sub g B

private lemma subX_spec {d p g : ℕ} (hd : 1 < d) (hp : 1 < p) (hb : p < 2 ^ 17)
    (hg : Exact d p g) :
    Exact d p (subX p g) ∧ coded (ZMod p) d (subX p g) = coded (ZMod p) d g - X := by
  have hc1 : Nat.land (Nat.shiftRight g 73) BMASK = dg g 1 := by
    rw [dg_zero_eq]; simpa using dg_shift g 1 0
  have hBdg (i : ℕ) : dg B i = if i = 1 then 1 else 0 := by
    by_cases hi : i = 1
    · subst hi; rw [if_pos rfl, dg, pow_one, Nat.div_self Bpos, Nat.mod_eq_of_lt Bgt]
    · rw [if_neg hi]
      cases i with
      | zero => rw [dg, pow_zero, Nat.div_one, Nat.mod_self]
      | succ k => exact dg_vanish (m := 2) (by decide) (by omega)
  unfold subX
  dsimp only
  rw [hc1]
  by_cases hz : Nat.beq (dg g 1) 0 = true
  · rw [if_pos hz]
    change Exact d p (g + (p - 1) * B) ∧ coded (ZMod p) d (g + (p - 1) * B) = coded (ZMod p) d g - X
    have hg1 : dg g 1 = 0 := Nat.eq_of_beq_eq_true hz
    have hmul (i : ℕ) : dg ((p - 1) * B) i = if i = 1 then p - 1 else 0 := by
      rw [dg_scale _ _ (fun j => by rw [hBdg]; split_ifs <;> dsimp [B] <;> omega), hBdg]
      split_ifs <;> simp
    have hadd (i : ℕ) : dg (g + (p - 1) * B) i = if i = 1 then p - 1 else dg g i := by
      rw [dg_add _ _ (fun j => by rw [hmul]; have := hg.1 j; split_ifs <;> dsimp [B] <;> omega), hmul]
      split_ifs with h
      · subst h; rw [hg1, zero_add]
      · rw [add_zero]
    have hex : Exact d p (g + (p - 1) * B) :=
      ⟨fun i => by
        rw [hadd]
        by_cases hi : i = 1
        · rw [if_pos hi]; omega
        · rw [if_neg hi]; exact hg.1 i,
       fun i hi => by rw [hadd, if_neg (by omega)]; exact hg.2 i hi⟩
    refine ⟨hex, ?_⟩
    ext i
    rw [coded_coeff _ hex.2, coeff_sub, coded_coeff _ hg.2, coeff_X, hadd]
    by_cases hi : i = 1
    · subst hi; rw [if_pos rfl, if_pos rfl, hg1, Nat.cast_zero, zero_sub, Nat.cast_sub (by omega),
        ZMod.natCast_self, Nat.cast_one, zero_sub]
    · rw [if_neg hi, if_neg (Ne.symm hi), sub_zero]
  · rw [if_neg hz]
    change Exact d p (g - B) ∧ coded (ZMod p) d (g - B) = coded (ZMod p) d g - X
    have hg1 : 0 < dg g 1 := by
      have : dg g 1 ≠ 0 := fun h => hz (Nat.beq_eq.mpr h)
      omega
    have hsub := (dg_sub g B (fun j => by
      rw [hBdg]; by_cases h : j = 1
      · rw [if_pos h, h]; omega
      · rw [if_neg h]; omega)).2
    have hex : Exact d p (g - B) :=
      ⟨fun i => by rw [hsub]; exact lt_of_le_of_lt (Nat.sub_le _ _) (hg.1 i),
       fun i hi => by rw [hsub, hg.2 i hi, Nat.zero_sub]⟩
    refine ⟨hex, ?_⟩
    ext i
    rw [coded_coeff _ hex.2, coeff_sub, coded_coeff _ hg.2, coeff_X, hsub, hBdg]
    by_cases hi : i = 1
    · subst hi; rw [if_pos rfl, if_pos rfl, Nat.cast_sub hg1, Nat.cast_one]
    · rw [if_neg hi, if_neg (Ne.symm hi), Nat.sub_zero, sub_zero]

private def checkFactors (c : Ctx) (ftab : List ℕ) : List ℕ → ℕ → Option ℕ
  | [], acc => some acc
  | r :: rest, acc =>
    match frobEval c ftab (Nat.div c.d r) B with
    | none => none
    | some g =>
      let gx := subX c.p g
      match mulMod c acc gx with
      | none => none
      | some acc' => checkFactors c ftab rest acc'

private lemma checkFactors_spec {d p pf J : ℕ} [Fact p.Prime]
    (hd : 3 < d) (hd' : d ≤ 303) (hp : p.Prime) (hp2 : p ≠ 2) (hb : p < 2 ^ 17)
    (hpf : Exact (d + 1) p pf) (hJ : Exact d p J)
    (hdeg : (coded (ZMod p) (d + 1) pf).natDegree = d)
    (ftab : List ℕ) (hftab_len : d < 2 ^ ftab.length)
    (hftab : ∀ j (hj : j < ftab.length), Exact d p (ftab[j]'hj) ∧
      AdjoinRoot.mk (coded (ZMod p) (d + 1) pf) (coded (ZMod p) d (ftab[j]'hj)) =
        (AdjoinRoot.mk (coded (ZMod p) (d + 1) pf) X) ^ (p ^ (2 ^ j))) :
    ∀ fs acc res, Exact d p acc →
      checkFactors (mkCtx d p pf J) ftab fs acc = some res →
      Exact d p res ∧
      AdjoinRoot.mk (coded (ZMod p) (d + 1) pf) (coded (ZMod p) d res) =
        AdjoinRoot.mk (coded (ZMod p) (d + 1) pf) (coded (ZMod p) d acc) *
        (fs.map fun r => AdjoinRoot.mk (coded (ZMod p) (d + 1) pf) (X ^ (p ^ (d / r)) - X)).prod := by
  intro fs
  induction fs with
  | nil =>
    intro acc res hacc hres
    simp only [checkFactors, Option.some.injEq] at hres
    subst hres
    exact ⟨hacc, by simp⟩
  | cons r rest ih =>
    intro acc res hacc hres
    unfold checkFactors at hres
    cases hf : frobEval (mkCtx d p pf J) ftab (Nat.div d r) B with
    | none =>
      change (match frobEval (mkCtx d p pf J) ftab (Nat.div d r) B with | none => none | some g => _) = some res at hres
      rw [hf] at hres; cases hres
    | some g =>
      change (match frobEval (mkCtx d p pf J) ftab (Nat.div d r) B with | none => none | some g => _) = some res at hres
      rw [hf] at hres
      dsimp only at hres
      cases hm : mulMod (mkCtx d p pf J) acc (subX p g) with
      | none =>
        change (match mulMod (mkCtx d p pf J) acc (subX p g) with | none => none | some acc' => _) = some res at hres
        rw [hm] at hres; cases hres
      | some acc' =>
        change (match mulMod (mkCtx d p pf J) acc (subX p g) with | none => none | some acc' => _) = some res at hres
        rw [hm] at hres
        dsimp only at hres
        have hX := X_exact (d := d) (p := p) (by omega) hp.one_lt
        have hdiv_lt : d / r < 2 ^ ftab.length := (Nat.div_le_self d r).trans_lt hftab_len
        obtain ⟨hg_ex, hg_eq⟩ := frobEval_spec hd hd' hp hp2 hb hpf hJ hdeg ftab 0 (d / r) B g 0
          hdiv_lt (by simpa using hftab) hX.1 (by rw [hX.2]; simp) hf
        simp only [zero_add, pow_zero, mul_one] at hg_eq
        obtain ⟨hgx_ex, hgx_poly⟩ := subX_spec (d := d) (p := p) (by omega) hp.one_lt hb hg_ex
        obtain ⟨hacc'_ex, hacc'_eq⟩ := mulMod_spec hd hd' hp hp2 hb hpf hJ hacc hgx_ex hm
        obtain ⟨hres_ex, hres_eq⟩ := ih acc' res hacc'_ex hres
        refine ⟨hres_ex, ?_⟩
        rw [hres_eq, hacc'_eq, hgx_poly, map_sub, hg_eq, List.map_cons, List.prod_cons, mul_assoc]
        congr 2

private def isPrimeB (n : ℕ) : Bool :=
  2 ≤ n && (List.range n).all (fun d => d < 2 || n % d != 0)

private lemma isPrimeB_iff {n : ℕ} : isPrimeB n = true ↔ n.Prime := by
  unfold isPrimeB
  rw [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  constructor
  · rintro ⟨h2, hall⟩
    rw [Nat.prime_def_lt']
    refine ⟨h2, fun m hm2 hmn hdvd => ?_⟩
    have h := hall m (List.mem_range.mpr hmn)
    simp only [Bool.or_eq_true, decide_eq_true_eq, bne_iff_ne] at h
    rcases h with hlt | hne
    · omega
    · exact hne (Nat.mod_eq_zero_of_dvd hdvd)
  · intro hp
    refine ⟨hp.two_le, fun d hd => ?_⟩
    have hdn : d < n := List.mem_range.mp hd
    simp only [Bool.or_eq_true, decide_eq_true_eq, bne_iff_ne]
    by_cases hd2 : d < 2
    · left; exact hd2
    · right; intro hmod
      rcases (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero hmod) with rfl | rfl <;> omega

private def makeJ (d p pf : ℕ) : ℕ :=
  let lo := Nat.land (Nat.shiftRight pf 146) (Nat.sub (B ^ (Nat.sub d 2)) 1)
  let raw := Nat.sub (tile (Nat.sub d 2) 1 p) lo
  let neg_lo := canonM (Nat.sub d 2) p raw
  Nat.add neg_lo (Nat.add (Nat.mul (Nat.sub p 2) (B ^ (Nat.sub d 2))) (B ^ (Nat.sub d 1)))

private lemma makeJ_exact {d p pf : ℕ} (hd : 3 < d) (hp : p.Prime) (hp2 : p ≠ 2) (hb : p < 2 ^ 17)
    (hpf : Exact (d + 1) p pf) : Exact d p (makeJ d p pf) := by
  have hp_gt2 : 2 < p := by have := hp.two_le; omega
  let lo := (pf >>> 146) &&& (B ^ (d - 2) - 1)
  have hlo (i : ℕ) : dg lo i = if i < d - 2 then dg pf (2 + i) else 0 := by
    dsimp [lo]
    rw [dg_and, dg_mask, show (146 : ℕ) = 73 * 2 from rfl, dg_shift]
    by_cases hi : i < d - 2
    · rw [if_pos hi, if_pos hi, dg_full]
    · rw [if_neg hi, if_neg hi, Nat.and_zero]
  have hpB : p < B := by dsimp [B]; omega
  have hsub := (dg_sub (tile (d - 2) 1 p) lo (fun j => by
    rw [dg_tile1 hpB, hlo]; split_ifs
    · exact (hpf.1 _).le
    · exact le_rfl)).2
  let raw := tile (d - 2) 1 p - lo
  have hraw (i : ℕ) : dg raw i = if i < d - 2 then p - dg pf (2 + i) else 0 := by
    dsimp [raw]; rw [hsub, dg_tile1 hpB, hlo]
    split_ifs <;> rfl
  have hc := canonM_spec (m := d - 2) hp hp2 hb
    (fun i => by rw [hraw]; split_ifs <;> omega)
    (fun i hi => by rw [hraw, if_neg (by omega)])
  let neg_lo := canonM (d - 2) p raw
  have hneg_lt (i : ℕ) : dg neg_lo i < p := hc.1.1 i
  have hneg_hi (i : ℕ) (hi : d - 2 ≤ i) : dg neg_lo i = 0 := hc.1.2 i hi
  have hpow_dg (k c i : ℕ) (hcB : c < B) : dg (c * B ^ k) i = if i = k then c else 0 := by
    by_cases hi : i = k
    · subst hi; rw [if_pos rfl, dg, Nat.mul_div_cancel _ (pow_pos Bpos _), Nat.mod_eq_of_lt hcB]
    · rw [if_neg hi]
      rcases lt_or_gt_of_ne hi with hlt | hgt
      · have hdvd : B ^ (i + 1) ∣ B ^ k := Nat.pow_dvd_pow B (by omega)
        rw [pow_succ] at hdvd
        rw [dg, ← Nat.mod_mul_right_div_self, Nat.mod_eq_zero_of_dvd (hdvd.trans (dvd_mul_left _ _)), Nat.zero_div]
      · exact dg_vanish (m := k + 1) (by
          rw [pow_succ']; exact Nat.mul_lt_mul_of_pos_right hcB (pow_pos Bpos _)) (by omega)
  have htail_dg (i : ℕ) : dg ((p - 2) * B ^ (d - 2) + B ^ (d - 1)) i =
      if i = d - 2 then p - 2 else if i = d - 1 then 1 else 0 := by
    have h1 : dg ((p - 2) * B ^ (d - 2)) i = if i = d - 2 then p - 2 else 0 :=
      hpow_dg (d - 2) (p - 2) i (by dsimp [B]; omega)
    have h2 : dg (1 * B ^ (d - 1)) i = if i = d - 1 then 1 else 0 :=
      hpow_dg (d - 1) 1 i Bgt
    rw [← one_mul (B ^ (d - 1)), dg_add _ _ (fun j => by
      rw [hpow_dg _ _ _ (by dsimp [B]; omega), hpow_dg _ _ _ Bgt]
      split_ifs <;> omega), h1, h2]
    split_ifs <;> omega
  have hall_dg (i : ℕ) : dg (makeJ d p pf) i =
      if i < d - 2 then dg neg_lo i else if i = d - 2 then p - 2 else if i = d - 1 then 1 else 0 := by
    change dg (neg_lo + ((p - 2) * B ^ (d - 2) + B ^ (d - 1))) i = _
    rw [dg_add _ _ (fun j => by
      rw [htail_dg]; have := hneg_lt j
      by_cases hj : j < d - 2
      · rw [if_neg (by omega), if_neg (by omega), add_zero]; dsimp [B]; omega
      · rw [hneg_hi j (by omega), zero_add]; split_ifs <;> dsimp [B] <;> omega), htail_dg]
    by_cases hi : i < d - 2
    · rw [if_pos hi, if_neg (by omega), if_neg (by omega), add_zero]
    · rw [if_neg hi, hneg_hi i (by omega), zero_add]
  refine ⟨fun i => ?_, fun i hi => ?_⟩
  · rw [hall_dg]; split_ifs
    · exact hneg_lt i
    · omega
    · omega
    · exact hp.pos
  · rw [hall_dg, if_neg (by omega), if_neg (by omega), if_neg (by omega)]

private def primeFactorsList (d : ℕ) : List ℕ :=
  (List.range (d + 1)).filter (fun r => isPrimeB r && Nat.beq (Nat.mod d r) 0)

private lemma primeFactorsList_nodup (d : ℕ) : (primeFactorsList d).Nodup :=
  List.Nodup.filter _ List.nodup_range

private lemma primeFactorsList_mem {d r : ℕ} (hd : 0 < d) :
    r ∈ primeFactorsList d ↔ r ∈ d.primeFactors := by
  unfold primeFactorsList
  rw [List.mem_filter, List.mem_range, Bool.and_eq_true, isPrimeB_iff, Nat.beq_eq,
    Nat.mem_primeFactors]
  constructor
  · rintro ⟨_, hrp, hmod⟩
    exact ⟨hrp, Nat.dvd_of_mod_eq_zero hmod, hd.ne'⟩
  · rintro ⟨hrp, hdvd, _⟩
    exact ⟨Nat.lt_succ_of_le (Nat.le_of_dvd hd hdvd), hrp, Nat.mod_eq_zero_of_dvd hdvd⟩

private def rabinCheck (d p pf : ℕ) : Bool :=
  let J := makeJ d p pf
  let c := mkCtx d p pf J
  match powModAux c 17 p B 1 with
  | none => false
  | some xp =>
    match buildFrobTab c 9 xp with
    | none => false
    | some ftab =>
      match frobEval c ftab d B with
      | none => false
      | some xpd =>
        if !Nat.beq xpd B then false
        else
          match checkFactors c ftab (primeFactorsList d) 1 with
          | none => false
          | some acc => !Nat.beq acc 0

private lemma rabinCheck_sound {d p pf : ℕ} (hd : 3 < d) (hd' : d ≤ 303)
    (hp : p.Prime) (hp2 : p ≠ 2) (hb : p < 2 ^ 17)
    (hpf : Exact (d + 1) p pf) (hpoly : coded (ZMod p) (d + 1) pf = schroderPoly p d)
    (hcheck : rabinCheck d p pf = true) :
    let : Fact p.Prime := ⟨hp⟩
    ¬ GCDMonoid.gcd (schroderPoly p d) (X ^ (p ^ d) - X) ∣
        ∏ factor ∈ d.primeFactors, (X ^ (p ^ (d / factor)) - X) := by
  let : Fact p.Prime := ⟨hp⟩
  have hdeg : (coded (ZMod p) (d + 1) pf).natDegree = d := by
    rw [hpoly]; exact schroderDegree p d
  let J := makeJ d p pf
  have hJ : Exact d p J := makeJ_exact hd hp hp2 hb hpf
  unfold rabinCheck at hcheck
  dsimp only at hcheck
  cases hxp : powModAux (mkCtx d p pf J) 17 p B 1 with
  | none => rw [hxp] at hcheck; cases hcheck
  | some xp =>
    rw [hxp] at hcheck
    dsimp only at hcheck
    cases htab : buildFrobTab (mkCtx d p pf J) 9 xp with
    | none => rw [htab] at hcheck; cases hcheck
    | some ftab =>
      rw [htab] at hcheck
      dsimp only at hcheck
      cases hxpd : frobEval (mkCtx d p pf J) ftab d B with
      | none => rw [hxpd] at hcheck; cases hcheck
      | some xpd =>
        rw [hxpd] at hcheck
        dsimp only at hcheck
        by_cases hret : Nat.beq xpd B = true
        · rw [hret] at hcheck
          simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hcheck
          cases hfac : checkFactors (mkCtx d p pf J) ftab (primeFactorsList d) 1 with
          | none => rw [hfac] at hcheck; cases hcheck
          | some acc =>
            rw [hfac] at hcheck
            have hacc_ne0 : acc ≠ 0 := by
              intro hz
              rw [hz] at hcheck
              simp at hcheck
            have h1 := one_exact (d := d) (p := p) (by omega) hp.one_lt
            have hX := X_exact (d := d) (p := p) (by omega) hp.one_lt
            obtain ⟨hxp_ex, hxp_eq⟩ := powModAux_spec hd hd' hp hp2 hb hpf hJ 17 p B 1 xp hb hX.1 h1.1 hxp
            rw [h1.2, hX.2, map_one, one_mul] at hxp_eq
            obtain ⟨htab_len, htab_spec⟩ := buildFrobTab_spec hd hd' hp hp2 hb hpf hJ hdeg 9 0 xp ftab
              hxp_ex (by simpa using hxp_eq) htab
            have hd_lt : d < 2 ^ ftab.length := by rw [htab_len]; omega
            obtain ⟨hxpd_ex, hxpd_eq⟩ := frobEval_spec hd hd' hp hp2 hb hpf hJ hdeg ftab 0 d B xpd 0
              hd_lt (by simpa using htab_spec) hX.1 (by rw [hX.2]; simp) hxpd
            have hxpd_B : xpd = B := Nat.eq_of_beq_eq_true hret
            rw [hxpd_B, hX.2, zero_add, pow_zero, mul_one] at hxpd_eq
            have hsplits : schroderPoly p d ∣ (X ^ (p ^ d) - X : (ZMod p)[X]) := by
              rw [← hpoly]
              exact AdjoinRoot.mk_eq_zero.mp (by rw [map_sub, map_pow, hxpd_eq.symm, sub_self])
            obtain ⟨hacc_ex, hacc_eq⟩ := checkFactors_spec hd hd' hp hp2 hb hpf hJ hdeg ftab hd_lt
              (by simpa using htab_spec) (primeFactorsList d) 1 acc h1.1 hfac
            rw [h1.2, map_one, one_mul] at hacc_eq
            have hprod_eq : (∏ factor ∈ d.primeFactors,
                AdjoinRoot.mk (coded (ZMod p) (d + 1) pf) (X ^ (p ^ (d / factor)) - X)) =
                ((primeFactorsList d).map fun r =>
                  AdjoinRoot.mk (coded (ZMod p) (d + 1) pf) (X ^ (p ^ (d / r)) - X)).prod := by
              have hfin : (primeFactorsList d).toFinset = d.primeFactors := by
                ext r; rw [List.mem_toFinset, primeFactorsList_mem (by omega)]
              rw [← hfin, List.prod_toFinset _ (primeFactorsList_nodup d)]
            have hnonzero : AdjoinRoot.mk (coded (ZMod p) (d + 1) pf) (coded (ZMod p) d acc) ≠ 0 := by
              intro hzero
              have hpoly_ne : coded (ZMod p) d acc ≠ 0 := by
                intro hcz
                apply hacc_ne0
                apply dg_ext
                intro i
                have hc := congrArg (fun q : (ZMod p)[X] => q.coeff i) hcz
                rw [coded_coeff _ hacc_ex.2, coeff_zero] at hc
                have hdvd : p ∣ dg acc i := (ZMod.natCast_eq_zero_iff _ _).mp hc
                have hlt := hacc_ex.1 i
                have h0 : dg acc i = 0 := by
                  rcases Nat.eq_zero_or_pos (dg acc i) with h | h
                  · exact h
                  · exact absurd (Nat.le_of_dvd h hdvd) (not_le.mpr hlt)
                simpa [dg] using h0
              have hdvd_f : coded (ZMod p) (d + 1) pf ∣ coded (ZMod p) d acc :=
                AdjoinRoot.mk_eq_zero.mp hzero
              have hdeg_acc : (coded (ZMod p) d acc).natDegree < d := by
                have hle : (coded (ZMod p) d acc).natDegree ≤ d - 1 := by
                  unfold coded
                  apply natDegree_sum_le_of_forall_le
                  intro i hi
                  exact (natDegree_C_mul_X_pow_le _ _).trans (by have := mem_range.mp hi; omega)
                omega
              have := natDegree_le_of_dvd hdvd_f hpoly_ne
              omega
            dsimp only
            intro hdvd_gcd
            apply hnonzero
            rw [hacc_eq, ← hprod_eq, ← map_prod, hpoly]
            exact AdjoinRoot.mk_eq_zero.mpr ((dvd_gcd (dvd_refl _) hsplits).trans hdvd_gcd)
        · rw [if_pos (by simp [hret])] at hcheck; cases hcheck

-- Fast Schroder evaluator (summand recurrence)
private lemma term_mul_fac (n k : ℕ) (hk : k ≤ n) :
    (n + k).choose (2 * k) * catalan k * ((n - k).factorial * k.factorial * (k + 1).factorial) =
      (n + k).factorial := by
  have hcat : (k + 1) * catalan k = (2 * k).choose k := by
    rw [catalan_eq_centralBinom_div, Nat.centralBinom_eq_two_mul_choose]
    exact Nat.mul_div_cancel' (Nat.centralBinom_eq_two_mul_choose k ▸ Nat.succ_dvd_centralBinom k)
  have h2k : catalan k * k.factorial * (k + 1).factorial = (2 * k).factorial := by
    have hcb := Nat.choose_mul_factorial_mul_factorial (show k ≤ 2 * k by omega)
    rw [show 2 * k - k = k by omega, ← hcat] at hcb
    have hfac : (k + 1).factorial = (k + 1) * k.factorial := Nat.factorial_succ k
    calc catalan k * k.factorial * (k + 1).factorial
        = (k + 1) * catalan k * k.factorial * k.factorial := by rw [hfac]; ring
      _ = (2 * k).factorial := hcb
  have hnk := Nat.choose_mul_factorial_mul_factorial (show 2 * k ≤ n + k by omega)
  rw [show n + k - 2 * k = n - k by omega] at hnk
  calc (n + k).choose (2 * k) * catalan k * ((n - k).factorial * k.factorial * (k + 1).factorial)
      = (n + k).choose (2 * k) * (catalan k * k.factorial * (k + 1).factorial) * (n - k).factorial := by ring
    _ = (n + k).choose (2 * k) * (2 * k).factorial * (n - k).factorial := by rw [h2k]
    _ = (n + k).factorial := hnk

private lemma term_succ (n k : ℕ) (hk : k < n) :
    (n + (k + 1)).choose (2 * (k + 1)) * catalan (k + 1) =
      ((n + k).choose (2 * k) * catalan k) * ((n + k + 1) * (n - k)) / ((k + 1) * (k + 2)) := by
  have h1 := term_mul_fac n k (by omega)
  have h2 := term_mul_fac n (k + 1) (by omega)
  have hpos : 0 < (n - k).factorial * k.factorial * (k + 1).factorial :=
    Nat.mul_pos (Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)) (Nat.factorial_pos _)
  have hsub : (n - k).factorial = (n - k) * (n - (k + 1)).factorial := by
    have heq : n - k = (n - (k + 1)) + 1 := by omega
    conv_lhs => rw [heq, Nat.factorial_succ, ← heq]
  have hfk1 : (k + 1).factorial = (k + 1) * k.factorial := Nat.factorial_succ k
  have hfk2 : (k + 2).factorial = (k + 2) * (k + 1).factorial := Nat.factorial_succ (k + 1)
  have hfnk : (n + (k + 1)).factorial = (n + k + 1) * (n + k).factorial := by
    rw [show n + (k + 1) = (n + k) + 1 by omega, Nat.factorial_succ]
  have hmul : ((n + (k + 1)).choose (2 * (k + 1)) * catalan (k + 1)) * ((k + 1) * (k + 2)) =
      ((n + k).choose (2 * k) * catalan k) * ((n + k + 1) * (n - k)) := by
    apply Nat.eq_of_mul_eq_mul_right hpos
    calc ((n + (k + 1)).choose (2 * (k + 1)) * catalan (k + 1)) * ((k + 1) * (k + 2)) *
          ((n - k).factorial * k.factorial * (k + 1).factorial)
        = (n - k) * ((n + (k + 1)).choose (2 * (k + 1)) * catalan (k + 1) *
            ((n - (k + 1)).factorial * (k + 1).factorial * (k + 2).factorial)) := by
          rw [hsub, hfk2, hfk1]; ring
      _ = (n - k) * (n + (k + 1)).factorial := by rw [h2]
      _ = (n + k + 1) * (n - k) * (n + k).factorial := by rw [hfnk]; ring
      _ = ((n + k).choose (2 * k) * catalan k) * ((n + k + 1) * (n - k)) *
          ((n - k).factorial * k.factorial * (k + 1).factorial) := by rw [← h1]; ring
  rw [← hmul, Nat.mul_div_cancel _ (by positivity)]

private def schroderLoop (n : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, acc => acc
  | steps + 1, k, t, acc =>
    let t' := t * ((n + k + 1) * (n - k)) / ((k + 1) * (k + 2))
    schroderLoop n steps (k + 1) t' (acc + t')

private def schroderFast (n : ℕ) : ℕ :=
  schroderLoop n n 0 1 1

private lemma schroderLoop_eq (n : ℕ) :
    ∀ steps k acc, k + steps ≤ n →
      schroderLoop n steps k ((n + k).choose (2 * k) * catalan k) acc =
        acc + ∑ j ∈ Finset.Ico (k + 1) (k + steps + 1), (n + j).choose (2 * j) * catalan j := by
  intro steps
  induction steps with
  | zero => intro k acc _; simp [schroderLoop]
  | succ steps ih =>
    intro k acc hle
    unfold schroderLoop
    rw [← term_succ n k (by omega), ih (k + 1) _ (by omega)]
    rw [show Finset.Ico (k + 1) (k + (steps + 1) + 1) =
          insert (k + 1) (Finset.Ico (k + 1 + 1) (k + 1 + steps + 1)) by
      ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega]
    rw [Finset.sum_insert (by simp)]
    omega

private lemma schroderFast_eq (n : ℕ) : schroderFast n = schroder n := by
  unfold schroderFast schroder
  have h0 : (n + 0).choose (2 * 0) * catalan 0 = 1 := by simp [catalan_zero]
  have hloop := schroderLoop_eq n n 0 1 (by omega)
  rw [h0] at hloop
  rw [hloop, zero_add, zero_add]
  have hrange : Finset.range (n + 1) = insert 0 (Finset.Ico 1 (n + 1)) := by
    ext x; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
  rw [hrange, Finset.sum_insert (by simp), h0]

private lemma sch_coeff (p n j : ℕ) (hj : j ≤ n) :
    (schroderPoly p n).coeff j = (schroder (n - j) : ZMod p) := by
  unfold schroderPoly
  rw [finsetSum_coeff, sum_eq_single (n - j)]
  · have h : j = n - (n - j) := by omega
    rw [coeff_C_mul, coeff_X_pow, if_pos h, mul_one]
  · intro k hk hne
    have hkn := mem_range.mp hk
    have h : j ≠ n - k := by omega
    simp [coeff_X_pow, h]
  · intro h; exact (h (mem_range.mpr (by omega))).elim

private def actual (L : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k + 1, i => K * actual L k i + dg (L (15 - k)) i

private def packScan (L : ℕ → ℕ) (n p : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => redM (n + 1) p (K * packScan L n p k + (L (15 - k) >>> (73 * (153 - n))))

private def layerCheck (L : ℕ → ℕ) : Bool :=
  (List.range 16).all fun j => L j < B ^ 154 && (List.range 154).all fun i => dg (L j) i < K

private lemma packSpec (L : ℕ → ℕ) (hl : layerCheck L = true)
    {n p : ℕ} (hn : n ≤ 153) (hp : 0 < p) (hb : p < 2 ^ 17)
    (k : ℕ) (hk : k ≤ 16) :
    Good (n + 1) p (packScan L n p k) ∧
    (∀ i, (dg (packScan L n p k) i : ZMod p) = actual L k (153 - n + i)) := by
  induction k with
  | zero =>
    refine ⟨⟨fun i => by simp [packScan, dg]; omega, fun i _ => by simp [packScan, dg]⟩,
      fun i => by simp [packScan, actual, dg]⟩
  | succ k ih =>
    obtain ⟨hx, he⟩ := ih (by omega)
    let x := packScan L n p k
    let y := L (15 - k) >>> (73 * (153 - n))
    have hh := List.all_eq_true.mp hl (15 - k) (List.mem_range.mpr (by omega))
    rw [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hh
    have hy0 (i : ℕ) (hi' : n + 1 ≤ i) : dg y i = 0 := by
      dsimp [y]; rw [dg_shift]; exact dg_vanish hh.1 (by omega)
    have hy (i : ℕ) : dg y i < K := by
      by_cases hi' : n + 1 ≤ i
      · rw [hy0 _ hi']; decide
      dsimp [y]; rw [dg_shift]
      exact of_decide_eq_true (hh.2 _ (List.mem_range.mpr (by omega)))
    have hx1 (i : ℕ) : dg (K * x) i = K * dg x i := by
      apply dg_scale
      intro j; have hj : dg x j < 2 * p := hx.1 j
      dsimp [B, K]; omega
    have hbound (i : ℕ) : dg (K * x) i + dg y i < 2 ^ 28 * p := by
      rw [hx1]; have hj : dg x i < 2 * p := hx.1 i; have ht := hy i
      dsimp [K] at *; omega
    have hsum := dg_add (K * x) y (by intro j; have := hbound j; dsimp [B]; omega)
    have hzero' (i : ℕ) (hi' : n + 1 ≤ i) : dg (K * x + y) i = 0 := by
      rw [hsum, hx1, hy0 i hi', hx.2 i hi', mul_zero, add_zero]
    have hred := redM_spec (m := n + 1) (x := K * x + y) hp hb
      (fun i => by rw [hsum]; exact hbound i) hzero'
    rw [packScan]
    refine ⟨hred.1, fun i => ?_⟩
    change (dg (redM (n + 1) p (K * x + y)) i : ZMod p) = _
    rw [hred.2, hsum, hx1, actual, Nat.cast_add, Nat.cast_add, Nat.cast_mul, Nat.cast_mul]
    dsimp only [x, y]
    rw [he, dg_shift]

private def layers : ℕ → ℕ
  | 0 => 0x200000000000000000200000000000000000300000000000000000580000000000000000b400000000000000018a00000000000000038700000000000000085b80000000000000144e400000000000003251200000000000007eacb0000000000001431618000000000003410f9400000000000077f31a00000000000036da0f0000000000002cc3778000000000002b623c4000000000000dfac22000000000000e561930000000000007366fd800000000000229c4740000000000016618aa000000000000e3259700000000000000845380000000000033534a4000000000001235932000000000000f4c65b00000000000035f3d980000000000019cb75400000000000009363a00000000000072c81f0000000000005e1def8000000000003f10f84000000000000057042000000000000463b2300000000000068aaf58000000000001108034000000000000aa8fca000000000000fbe3a70000000000005fe34b8000000000002104c64000000000000b8b55200000000000042a1eb0000000000001bdf51800000000000347b71400000000000127e95a00000000000065da2f0000000000006aa7678000000000001a58344000000000000dd6c62000000000000309cb30000000000007e63ed800000000000228f3f4000000000000fd86ea000000000000a24db700000000000014bd438000000000003474c24000000000000d35972000000000000f98d7b000000000000148bc9800000000000236ced4000000000001902c7a00000000000056203f00000000000070f7df8000000000003883f04000000000000abc0820000000000008e96430000000000001b29e5800000000000227dfb4000000000001771e0a0000000000005273c70000000000004daa3b8000000000000cef3e40000000000007b65920000000000004d990b00000000000026914180000000000031ebe94000000000001861f9a0000000000003daa4f00000000000077a75780000000000000e02c4000000000000cc8ca2000000000000c637d30000000000000d94dd800000000000202037400000000000057752a000000000000cc65d70000000000001142338000000000000dc03a4000000000001f0f9b20000000000003ed49b0000000000003087b9800000000000274465400000000000115e2ba000000000000ea885f0000000000000d4dcf80000000000016b8e84000000000000f3f0c20000000000005991630000000000002c3cd58000000000003ec1f3400000000000046ac4a0000000000003433e70000000000005e1d2b8000000000002e33b64000000000000ec35d200000000000039502b00000000000009073180000000000016c26140000000000015395da0000000000001eca6f000000000000688347800000000000295a2440000000000016e0ce200000000000086b2f300000000000075b9cd80000000000005af2f400000000000194e36a00000000000031edf70000000000004ad3238000000000000995b24000000000000dd39f2000000000000b51bbb0000000000001ea7a98000000000002fb1dd40000000000019b58fa000000000000b0807f00000000000007dfbf800000000000040fe040000000000015f0102000000000000e7ac8300000000000030a3c58000000000003033eb40000000000017a3a8a00000000000011a40700000000000025fc1b8000000000002f322e40000000000012c2612000000000000d6474b0000000000001801218000000000000d5ed94000000000000d14c1a000000000000a9ba8f00000000000051fb378000000000001e261c400000000000102ed22000000000000128e130000000000000b92bd8000000000003d9c27400000000000156d1aa000000000000e3661700000000000016301380000000000032552a4000000000001791a32
  | 1 => 0x400000000000000000b00000000000000001d40000000000000004de000000000000000d040000000000000022f1000000000000005e3340000000000000feede0000000000002b44e000000000000075e0b48000000000004210ebc00000000000324b14c0000000000016f2f80000000000000cf50f700000000000023cfdb0000000000001ab8c0a00000000000141960a00000000000098a15c0000000000000f91654000000000003e4181c0000000000017732e40000000000001729df80000000000061f20e800000000000180ffa60000000000004ade26000000000000f545d18000000000002c83088000000000000641f4e00000000000157bd04000000000000fb960900000000000023225dc0000000000015da4100000000000007358df00000000000033a28500000000000013077e80000000000020c5dba0000000000018565360000000000006aeb0180000000000003274c80000000000005b64e6000000000000c5c39c000000000000d312b00000000000006bc048000000000000348b8da0000000000015880ae00000000000039184b800000000000352ee800000000000034dfcfa0000000000013cf629000000000000691ac48000000000001a65c400000000000007fe7480000000000006f4a42000000000000c4821400000000000047ceb50000000000002c18940000000000001720c000000000000003b9d6d00000000000036763b0000000000003d9298e00000000000108f0ee000000000000662b0080000000000031e2ec00000000000009fd3980000000000008c8abc000000000000c4f4000000000000001390178000000000001609fa000000000000127087d000000000000aa59de800000000000335fe4c00000000000399d06000000000000147fe75000000000000c53315800000000000736704400000000000290c7d4000000000000a0147f00000000000006e79a80000000000058cab30000000000002ba262e0000000000013d5d14000000000000b746378000000000003c5ed240000000000032c664c0000000000011cfd380000000000005e47b70000000000004da5df8000000000002e4c28e00000000000042066b0000000000007f3d3a0000000000002bdfc7c00000000000093dbd6000000000001aa2a700000000000001799758000000000001e3bab4000000000002b33294000000000001a8439d0000000000007dbbcd800000000000297ed70000000000003b62afc000000000000914727000000000000577fdd800000000000288d2bc0000000000001f5cf800000000000070b5b50000000000008d373b8000000000005a14228000000000002d37b64000000000000ef84d5000000000000efdf0e800000000000011f83400000000000107af2200000000000152647d000000000000f363f30000000000006bffcdc000000000003a610ee000000000000fc93760000000000002ff78a00000000000033773f00000000000033e98bc000000000001d6a4740000000000005f3fb48000000000001f0f2740000000000035eaeec0000000000012d56e9000000000000b4749a0000000000006c045780000000000033c4c840000000000015fe08c000000000000a3569e8000000000007c1b850000000000002995a860000000000006ba01800000000000072d7808000000000001813fc0000000000001da13080000000000010d2286000000000000a4704b0000000000002b8b6a0000000000002d20bc80000000000019efb3c
  | 2 => 0x800000000000000001a00000000000000004b0000000000000000d000000000000000023ec0000000000000063480000000000000112e000000000000002fa4f8000000000000845754000000000001702608000000000000018de10000000000002ca84f000000000000355e0a000000000000033e80c0000000000004a381a000000000000b66c48000000000000472ee4c000000000001d395f200000000000089682a00000000000092376080000000000064c6c08000000000000eef3160000000000001022ac000000000000c5ea718000000000006b6939c00000000000060037200000000000150556d000000000000dad9d18000000000004975408000000000001068774000000000000e833ad000000000000bffdc48000000000006e2d424000000000000a415d8000000000001843be7000000000000a3462a00000000000007c567400000000000267c82c00000000000005d888000000000000bb75238000000000007fcc960000000000003d0c666000000000001eaace3000000000000432f0380000000000079428040000000000037fab500000000000003aa9b4000000000000b8f8370000000000004bf5ce8000000000002232d1c000000000001fb37d500000000000026f05d0000000000005557fa80000000000009cab5200000000000049a5b300000000000044e3b900000000000029127dc0000000000015632e000000000000189bbd900000000000091ed4c000000000000339de58000000000003970f28000000000001806d5f000000000000bbb18f8000000000003e1b60400000000000063e4d200000000000003570b00000000000048e9dc0000000000007926218000000000002054dfa000000000001fbe441000000000000103a3100000000000004ea91c000000000002ce611a0000000000009f93eb000000000000a572d40000000000001d15354000000000001d580dc0000000000019179a100000000000053b962000000000000361385c000000000001ddd2ac0000000000010048a00000000000009c48b900000000000077290a800000000000191911e0000000000012d113b00000000000042d4e40000000000005245ed8000000000000f74ad0000000000000f9ffae0000000000003f609800000000000053c16c8000000000002d87c3e00000000000056e61900000000000015cbda8000000000003b63d50000000000000626bf00000000000008ba773000000000000f63cec0000000000000f7373c0000000000031b6f360000000000017fa860000000000000d98c6d8000000000005354be40000000000004f0cc60000000000005de39b00000000000022663b800000000000465bf7c0000000000007cf63c000000000000f0bf3b0000000000002322f50000000000005127148000000000000f7103c0000000000000ee266000000000000ad6fb2800000000000124af980000000000031fc64e0000000000004a125900000000000093a8d80000000000001190c40000000000000ab42340000000000011d60b400000000000059b38200000000000001e22380000000000032a048c000000000000a60ccf000000000000875b2f800000000000101ae10000000000003bd79d6000000000000f7e1c9
  | 3 => 0x200000000000000000580000000000000000f80000000000000002ba0000000000000007a2000000000000001563800000000000003bff80000000000000a87440000000000001d962d0000000000005337138000000000006a3e1180000000000013e2e1e00000000000045cfd90000000000000874408000000000001835258000000000003f30e8e000000000000565ad7000000000000b332430000000000003833318000000000002eb26fe0000000000009270550000000000009da4fe00000000000032c29240000000000013fd114000000000000a84e390000000000005ac4740000000000000185a68000000000003faa3ac0000000000006ea47b0000000000001489f58000000000005fcefcc00000000000289269c00000000000018a6880000000000006c51d30000000000002c9b15c00000000000020c9ea000000000001bccbd30000000000001d29d0000000000000006f54000000000000229d89a000000000000918a76000000000000f3c461800000000000283c0e000000000000180b72a000000000000a9d17c0000000000008d889f000000000000616092800000000000145a46e000000000000abb33c000000000000ae685f00000000000073ea9a000000000000046581e000000000000e03b93000000000000115c958000000000000452a2800000000000191853e000000000000a0d658000000000000aef0218000000000001a9397800000000000118a0e600000000000147ebba0000000000004bb2c10000000000007820cac00000000000088df5e000000000000d76d86000000000000538d718000000000002a56210000000000001d730d0000000000000f9987f0000000000008366358000000000000f4c4200000000000009ab6d4000000000001372be10000000000009de61e0000000000000b0a8b800000000000294080e0000000000016383c1000000000000b9da74000000000000042a86c000000000003ff3c4a000000000000c516f700000000000052df9e0000000000004f56a74000000000000b4a286000000000001869c9a000000000000c6c2178000000000002a68d3400000000000301a4cc0000000000012180a2000000000000408a128000000000001cc7c44000000000000bb389c00000000000040b11d0000000000002943c9800000000000668cbdc000000000000e2e87c0000000000004b36c100000000000094168a00000000000007bfa740000000000035af1ea000000000000c667cf00000000000052d103800000000000107efb0000000000001d29a24000000000000280a9b000000000000c43c1200000000000064d442c000000000002161dce000000000001c713f9000000000000ab1f680000000000006749af40000000000018a6f0a000000000000db69e4000000000000f6aeea80000000000024369380000000000036d92a0000000000000e81d8e000000000000e4911a00000000000038ff5900000000000016f116000000000000094cca3
  | 4 => 0x400000000000000001400000000000000003a0000000000000000a40000000000000001cf00000000000000051c000000000000000e71d000000000000028db6000000000000073a1ec0000000000014771920000000000019fbdeb00000000000045ec7680000000000022ed744000000000002d0b1600000000000014bbf790000000000009414ea0000000000006f2619c000000000002ea32cc0000000000005d396000000000000046f75c8000000000006db2050000000000002e9994a0000000000008a084300000000000073f7718000000000004bb5dd8000000000001b818560000000000010012d000000000000083028e00000000000048d2ff4000000000002eafc160000000000011442160000000000001cc33b8000000000003c5a100000000000003994332000000000000e997a10000000000004351bc8000000000000c5ced80000000000037c050c00000000000106f9ed00000000000035e52e8000000000003ad4bc0000000000000606f6c000000000000b62afe000000000000f8f9ee80000000000000c0d080000000000024ff31a000000000000f178f1000000000000b255ad80000000000036aa0800000000000038443c2000000000000b42546000000000000b0836200000000000001a2f680000000000035c81960000000000018464f3000000000000749e3e0000000000005e42ce8000000000001be0f5a00000000000040136e00000000000053a5900000000000005cafe2c000000000002f2565a0000000000000b1c360000000000003e804380000000000072a497c0000000000021f2132000000000000ae575a00000000000025e5b000000000000035c04c8000000000001552e5e00000000000005c8210000000000004ebe970000000000001ba1fbc000000000003d0358e0000000000000b11770000000000005775360000000000004065624000000000001c3f688000000000000ec08a8000000000000dcd7488000000000005e37cc000000000000053782600000000000019d061000000000000d561978000000000000856f88000000000002799ad800000000000190e0ac0000000000000439d90000000000007ef4aec0000000000033b08900000000000015c46a1000000000000c7968d8000000000005a121dc000000000002d22b10000000000001e83e780000000000009e091800000000000027a37b40000000000011b4b4a000000000001c35576000000000000ab45ae00000000000053509c40000000000004996aa000000000001c1acbe0000000000002a762a8000000000006670b54000000000002afacb200000000000016e863000000000000ccb400000000000000171118000000000000252c4f00000000000007bd5d0
  | 5 => 0x100000000000000000500000000000000000e80000000000000002940000000000000007550000000000000014d4800000000000003b3040000000000000a83fe0000000000001de74e000000000000551228000000000000721b13c0000000000031451f2000000000000b0a0260000000000008ab6a88000000000002cc0ad400000000000386df5e0000000000018aaa6a000000000000b2686d8000000000006d8498c0000000000019a9f40000000000000fdd3bc000000000000e3dcc380000000000058b8e6c0000000000038a00da000000000001b20a2200000000000026bc678000000000000e6360c000000000002ce44b0000000000001186daf00000000000039ba4480000000000061ea620000000000003c0d58e0000000000016c8d68000000000000a326bd00000000000047a017c0000000000033c0716000000000000a8ee28000000000000168ff88000000000001c82c10000000000002356d88000000000001fb93f00000000000001be7168000000000000b789b400000000000362c3d000000000000056a0700000000000007b64bd0000000000004ad223000000000000192d536000000000001843ee1000000000000d6e4960000000000002be35f0000000000002731ffe0000000000013d39610000000000003a9e5c0000000000001932fa80000000000010db320000000000001067dbd000000000000057fe68000000000007bd7660000000000003137faa000000000001a4ded40000000000008293d8800000000000358cc740000000000027cef54000000000000fa3c490000000000001effc7800000000000653d740000000000002b45ff2000000000000d0b707000000000000258a1c0000000000003a467a0000000000003b1ecfc00000000000165c6b90000000000008a5ad68000000000006dda4f00000000000004afa3e000000000000196f840000000000002b7048800000000000207052000000000000104f8f6000000000000f249e100000000000022e84700000000000060187fc0000000000032f5bc400000000000197497e000000000000f89a38800000000000657dabc00000000000152bdd00000000000007957960000000000000c59220000000000005c49d7800000000000340dcca0000000000005b673f0000000000002952b880000000000040dda7c000000000002bc707a0000000000005f788a000000000000de229f00000000000027614d80000000000026b1a8a00000000000137ad7c
  | 6 => 0x400000000000000001400000000000000003d0000000000000000ae8000000000000001f200000000000000058be00000000000000fd1700000000000002d1fc800000000000080c3380000000000016f8872000000000000195d07000000000000b4eba30000000000007153ad0000000000000f9a9d800000000000017059c0000000000009cc5a480000000000004c20f80000000000007154d2000000000000546a130000000000007aa8aa0000000000000be9abc000000000000dcebe00000000000018cd7eb0000000000009a789f00000000000014c6d4c0000000000008dcc34000000000000963bbc0000000000007fabe50000000000004edeea8000000000002d0126200000000000147e769000000000000eebb0a00000000000009964e000000000000267046e0000000000000888e70000000000001f45d5800000000000790fb9000000000000201afe8000000000000eb3819000000000000e3b58f8000000000002aa0bf80000000000032a44a6000000000001fa57d5000000000000b9ee578000000000004e8831000000000000227d6900000000000019f1663000000000000ec41f58000000000005adc108000000000003d6031c0000000000019b152d000000000000a116fe0000000000001249698000000000002c74a220000000000003033a30000000000004adacb8000000000006ececb000000000000012900200000000000032bc8c0000000000002dec670000000000006b35db80000000000005829fc0000000000000d610700000000000014288d0000000000001b800a40000000000012927f800000000000197717100000000000054630000000000000028312ec000000000002ac6af6000000000001d302b300000000000039a1110000000000005e7353c0000000000032ccb54000000000000a13f0b000000000000e5faa00000000000002318db80000000000008690da00000000000158f0b200000000000014bc8b00000000000063ca2640000000000032a4b82000000000000b4df060000000000009bc7ab8000000000006bd0ccc000000000001b51848000000000000e66a1d000000000000ff27aa00000000000045dd808000000000002ddd9a6000000000000f06d7c
  | 7 => 0x200000000000000000580000000000000001080000000000000002fc0000000000000008890000000000000018668000000000000045c740000000000000c795800000000000023afe3000000000000661edc8000000000002449acc0000000000004c29f4000000000001bf94d4000000000000e03e52800000000000092ec0c0000000000022c14fc00000000000044ef87000000000000afdc9c800000000000043976c000000000001bba6ea000000000000ecad90000000000000116ef70000000000002629a9c000000000001ca8c0000000000000124523d000000000000aab2018000000000006b1de78000000000000d77f9c00000000000182c51b000000000000b7ec158000000000000cfb6ac000000000001526d3c000000000000089145000000000000f959be800000000000515b854000000000003670bee00000000000157475b000000000000b5573280000000000062eddfc00000000000327c7cc0000000000005ce3970000000000001f9b850000000000001bf0b04000000000000e5427e0000000000016e2f4a00000000000061574d80000000000050b71bc00000000000230c682000000000001b40812000000000000ce4b670000000000004b9b7000000000000016b94c0000000000000d193e50000000000004afbf600000000000056266b00000000000031999920000000000005eb63200000000000080103a000000000000505228c0000000000011d6b5e000000000000f603ea00000000000060e04f00000000000027fb5ec0000000000016115f0000000000000df776700000000000063ca8f0000000000003269374000000000003a7bd58000000000000a80321000000000000f2de888000000000001539364000000000002201810000000000000e752460000000000008273a2800000000000736113c000000000002b87694000000000001ac5e850000000000002a151e80000000000007643480000000000015ae882000000000001a07489
  | 8 => 0x800000000000000001a00000000000000004a0000000000000000d60000000000000002664000000000000006dfe000000000000013b360000000000000387740000000000000a1df08000000000001d01ebc00000000000132f725000000000000e97c0f000000000000472a814000000000003c998cc000000000001509033000000000000b946f20000000000004a32848000000000000527946000000000001c4a9df000000000000a770600000000000007617f240000000000013a435000000000000023b9b600000000000065162900000000000045eb890000000000003e8485c000000000001a074e3000000000000c86aeb8000000000004996e28000000000003c51efc0000000000005b7f3f000000000000cae1a20000000000002048be40000000000001e21c8000000000001804650000000000000d00f0b800000000000144ea200000000000019d67f6000000000001bce2d5000000000000fffd7b8000000000004e47664000000000003a73fcc00000000000071ec6a0000000000007f961d8000000000003d75d9c0000000000000c1b7600000000000072c00000000000000012d0fc80000000000035f4334000000000003e15b900000000000003d1a6a0000000000009aa13a800000000000017b3040000000000021daa66000000000001e87e8f0000000000008a78430000000000006c983ec00000000000289b8ec000000000001a5af7500000000000075195a0000000000005c69a68000000000000b5420a0000000000017f093e00000000000025a5658000000000004798e6000000000000207454000000000000020c5ae000000000000337a9c8000000000006bd42e40000000000019583fe000000000000e9367b
  | 9 => 0x200000000000000000700000000000000001540000000000000003d4000000000000000b01000000000000001f96800000000000005aad40000000000001045440000000000002eb7fe000000000000862a7980000000000001598840000000000012f379a000000000000c3fc6100000000000020510c800000000000454d18800000000000339229800000000000002fcbd000000000000d8592e800000000000630de6c0000000000004f4dd2000000000001efba5f00000000000001854a0000000000001fa361c00000000000344d3d800000000000092b11d0000000000008e64db000000000000654937800000000000158a6360000000000013fb17700000000000020e23f80000000000069254f400000000000214ad68000000000000c13368000000000000299968800000000000772ac88000000000001435ad6000000000001a25f49000000000000f9259e00000000000051184a00000000000008d4fd40000000000004b5393000000000000c29d4f80000000000011cfb58000000000000a664680000000000017066eb000000000000d2e8fc800000000000116c9440000000000004321e20000000000016d696a00000000000051e65880000000000031b0b3c0000000000026c2930000000000000aa4ec6000000000000eee50e0000000000004a68cc00000000000012ff1dc000000000000f2642b000000000000c797ca80000000000039adb340000000000021523dc00000000000172317a
  | 10 => 0xc00000000000000002200000000000000006300000000000000011d800000000000000334800000000000000936800000000000001a7bc00000000000004c22a8000000000000dae76400000000000275773e0000000000011243a300000000000056b1eb800000000000013d480000000000000f5f7b20000000000001d743000000000000014da3180000000000013654780000000000003310f20000000000017e003d0000000000009185f200000000000003a5b0c000000000001c8cfc60000000000004811b000000000000005647e8000000000003664a1800000000000140ede60000000000016128790000000000000392ee00000000000068ae42800000000000029e932000000000000611102000000000000a9a1468000000000000da9dd80000000000025d62fa000000000001496346000000000000a665e28000000000003e2d69400000000000218916c000000000000ce425b0000000000004535fb0000000000000afaadc00000000000367e5a0000000000001abaa7e00000000000044f3a8000000000000554e900000000000001843f6c0000000000003ceecd000000000000b9e0220000000000005a08820000000000001a2115a00000000000164ebf4
  | 11 => 0x300000000000000000a00000000000000001d4000000000000000542000000000000000f22000000000000002b8b800000000000007d504000000000000168aa000000000000040e218000000000000bac72200000000000019ba1d8000000000000c3fc2c000000000000a38ba40000000000006c6f8a00000000000008911a8000000000000ad480800000000000085c8ec00000000000058a8df0000000000005aa24fc000000000000f3b112000000000000e6eb630000000000009950740000000000006d78eac00000000000052bdd8000000000000ad54a20000000000001a57c700000000000076104400000000000021824a6000000000000c6e8990000000000004a58f28000000000004eb1cac0000000000019a55620000000000000c4a3d000000000000b58e1200000000000074acca00000000000007cc4ec000000000000a932e4000000000000462e1b8000000000003c0ce900000000000023b1a3c00000000000089e04b
  | 12 => 0x1000000000000000003000000000000000008b000000000000000191000000000000000483800000000000000d00400000000000002573600000000000006be3d000000000000136d7800000000000037fa4ec00000000000014e2690000000000000db0430000000000003bfa30800000000000192028400000000000122668c0000000000007c634700000000000063b886400000000000015fd22000000000001c5a163000000000000be212100000000000008118340000000000006fa7360000000000012f6a1f000000000000b2c12f0000000000005fdd33800000000000367df36000000000001afe996000000000000c0b9988000000000005d91d6c0000000000020722ba00000000000101a3b4
  | 13 => 0x500000000000000000e800000000000000029c00000000000000078a0000000000000015bd000000000000003eac00000000000000b4af4000000000000208f460000000000005de2330000000000000eba2f0000000000000cbd5d4000000000000bb52f4000000000001e8c0a1000000000000d63c940000000000007d90d280000000000026a6fc800000000000088382400000000000053864780000000000078670080000000000036d75740000000000009c53c2
  | 14 => 0x80000000000000000180000000000000000460000000000000000ca000000000000000249000000000000000698800000000000001307c000000000000036e7900000000000009e6a18000000000001c9192400000000000127060c000000000000de7ac7
  | 15 => 0x2000000000000000007
  | _ => 0

private def solid (n p : ℕ) : ℕ :=
  let off := Nat.mul 73 (Nat.sub 153 n)
  let v0 := 0
  let v1 := redM (Nat.add n 1) p (Nat.add (Nat.mul K v0) (Nat.shiftRight (layers 15) off))
  let v2 := redM (Nat.add n 1) p (Nat.add (Nat.mul K v1) (Nat.shiftRight (layers 14) off))
  let v3 := redM (Nat.add n 1) p (Nat.add (Nat.mul K v2) (Nat.shiftRight (layers 13) off))
  let v4 := redM (Nat.add n 1) p (Nat.add (Nat.mul K v3) (Nat.shiftRight (layers 12) off))
  let v5 := redM (Nat.add n 1) p (Nat.add (Nat.mul K v4) (Nat.shiftRight (layers 11) off))
  let v6 := redM (Nat.add n 1) p (Nat.add (Nat.mul K v5) (Nat.shiftRight (layers 10) off))
  let v7 := redM (Nat.add n 1) p (Nat.add (Nat.mul K v6) (Nat.shiftRight (layers 9) off))
  let v8 := redM (Nat.add n 1) p (Nat.add (Nat.mul K v7) (Nat.shiftRight (layers 8) off))
  let v9 := redM (Nat.add n 1) p (Nat.add (Nat.mul K v8) (Nat.shiftRight (layers 7) off))
  let v10 := redM (Nat.add n 1) p (Nat.add (Nat.mul K v9) (Nat.shiftRight (layers 6) off))
  let v11 := redM (Nat.add n 1) p (Nat.add (Nat.mul K v10) (Nat.shiftRight (layers 5) off))
  let v12 := redM (Nat.add n 1) p (Nat.add (Nat.mul K v11) (Nat.shiftRight (layers 4) off))
  let v13 := redM (Nat.add n 1) p (Nat.add (Nat.mul K v12) (Nat.shiftRight (layers 3) off))
  let v14 := redM (Nat.add n 1) p (Nat.add (Nat.mul K v13) (Nat.shiftRight (layers 2) off))
  let v15 := redM (Nat.add n 1) p (Nat.add (Nat.mul K v14) (Nat.shiftRight (layers 1) off))
  let v16 := redM (Nat.add n 1) p (Nat.add (Nat.mul K v15) (Nat.shiftRight (layers 0) off))
  v16

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1200000 in
private lemma solid_eq (n p : ℕ) : solid n p = packScan layers n p 16 := by rfl

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 20000 in
private lemma tabgood : layerCheck layers = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 20000 in
private lemma tabvals : (List.range 154).all
    (fun i => actual layers 16 i == schroderFast (153 - i)) = true := by decide +kernel

private lemma tab {i : ℕ} (hi' : i ≤ 153) : actual layers 16 i = schroder (153 - i) := by
  rw [← schroderFast_eq]
  exact beq_iff_eq.mp (List.all_eq_true.mp tabvals i (List.mem_range.mpr (by omega)))

private def witnessP : ℕ → ℕ
  | 6 => 19
  | 10 => 109
  | 14 => 13
  | 15 => 107
  | 18 => 23
  | 20 => 397
  | 21 => 281
  | 22 => 61
  | 24 => 233
  | 26 => 83
  | 28 => 509
  | 30 => 29
  | 33 => 7
  | 34 => 43
  | 35 => 1009
  | 36 => 131
  | 38 => 19
  | 39 => 199
  | 40 => 151
  | 42 => 359
  | 44 => 59
  | 45 => 101
  | 46 => 103
  | 48 => 271
  | 50 => 1571
  | 51 => 61
  | 52 => 349
  | 54 => 1109
  | 55 => 19
  | 56 => 7
  | 57 => 163
  | 58 => 127
  | 60 => 103
  | 62 => 29
  | 63 => 467
  | 65 => 173
  | 66 => 17
  | 68 => 419
  | 69 => 167
  | 70 => 127
  | 72 => 401
  | 74 => 787
  | 75 => 821
  | 76 => 293
  | 77 => 79
  | 78 => 37
  | 80 => 947
  | 82 => 191
  | 84 => 1223
  | 85 => 929
  | 86 => 223
  | 87 => 229
  | 88 => 107
  | 90 => 2017
  | 91 => 1039
  | 92 => 19
  | 93 => 1051
  | 94 => 139
  | 95 => 293
  | 96 => 53
  | 98 => 2063
  | 99 => 239
  | 100 => 271
  | 102 => 233
  | 104 => 251
  | 105 => 523
  | 106 => 719
  | 108 => 1613
  | 110 => 139
  | 111 => 179
  | 112 => 109
  | 114 => 431
  | 115 => 257
  | 116 => 1297
  | 117 => 137
  | 118 => 2213
  | 119 => 661
  | 120 => 311
  | 122 => 3361
  | 123 => 1723
  | 124 => 19
  | 126 => 607
  | 129 => 97
  | 130 => 307
  | 132 => 383
  | 133 => 827
  | 134 => 83
  | 135 => 181
  | 136 => 739
  | 138 => 367
  | 140 => 331
  | 141 => 997
  | 142 => 227
  | 143 => 149
  | 144 => 2179
  | 145 => 107
  | 146 => 1063
  | 147 => 521
  | 148 => 433
  | 150 => 127
  | 152 => 1061
  | 153 => 1063
  | _ => 0

private def checkOne (d : ℕ) : Bool :=
  let p := witnessP d
  if isPrimeB p && !Nat.beq p 2 && decide (p < d * (d + 1)) then
    let pf := canonM (d + 1) p (solid d p)
    rabinCheck d p pf
  else
    false

private lemma checkOne_sound {d : ℕ} (hd : 3 < d) (hd' : d ≤ 153) (h : checkOne d = true) :
    ∃ (prime : ℕ) (primeIs : prime.Prime), prime ≠ 2 ∧ prime < d * (d + 1) ∧
      let : Fact prime.Prime := ⟨primeIs⟩
      ¬ GCDMonoid.gcd (schroderPoly prime d) (X ^ (prime ^ d) - X) ∣
          ∏ factor ∈ d.primeFactors, (X ^ (prime ^ (d / factor)) - X) := by
  unfold checkOne at h
  dsimp only at h
  set p := witnessP d
  by_cases hcond : (isPrimeB p && !Nat.beq p 2 && decide (p < d * (d + 1))) = true
  · rw [if_pos hcond] at h
    simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hcond
    obtain ⟨⟨hpB, hp2B⟩, hplt⟩ := hcond
    have hp : p.Prime := isPrimeB_iff.mp hpB
    have hp2 : p ≠ 2 := fun heq => by rw [heq] at hp2B; simp at hp2B
    have hpb : p < 2 ^ 17 := by
      have : d * (d + 1) ≤ 153 * (153 + 1) := Nat.mul_le_mul hd' (Nat.succ_le_succ hd')
      omega
    have hsolid : solid d p = packScan layers d p 16 := solid_eq d p
    obtain ⟨hgood, hact⟩ := packSpec layers tabgood hd' hp.pos hpb 16 le_rfl
    have hcanon := canonM_spec (m := d + 1) hp hp2 hpb
      (fun i => by have := hgood.1 i; omega) hgood.2
    rw [hsolid] at h
    let pf := canonM (d + 1) p (packScan layers d p 16)
    have hpoly : coded (ZMod p) (d + 1) pf = schroderPoly p d := by
      let : Fact p.Prime := ⟨hp⟩
      ext i
      rw [coded_coeff _ hcanon.1.2]
      by_cases hi' : i ≤ d
      · rw [sch_coeff p d i hi', hcanon.2, hact, tab (by omega), show 153 - (153 - d + i) = d - i by omega]
      · rw [hcanon.1.2 i (by omega), Nat.cast_zero, coeff_eq_zero_of_natDegree_lt (by rw [schroderDegree]; omega)]
    exact ⟨p, hp, hp2, hplt, rabinCheck_sound hd (by omega) hp hp2 hpb hcanon.1 hpoly h⟩
  · rw [if_neg hcond] at h; cases h

private def degs : List ℕ := [6, 10, 14, 15, 18, 20, 21, 22, 24, 26, 28, 30, 33, 34, 35, 36, 38, 39, 40, 42, 44, 45, 46, 48, 50, 51, 52, 54, 55, 56, 57, 58, 60, 62, 63, 65, 66, 68, 69, 70, 72, 74, 75, 76, 77, 78, 80, 82, 84, 85, 86, 87, 88, 90, 91, 92, 93, 94, 95, 96, 98, 99, 100, 102, 104, 105, 106, 108, 110, 111, 112, 114, 115, 116, 117, 118, 119, 120, 122, 123, 124, 126, 129, 130, 132, 133, 134, 135, 136, 138, 140, 141, 142, 143, 144, 145, 146, 147, 148, 150, 152, 153]

private def isPrimePowB (n : ℕ) : Bool :=
  (List.range (n + 1)).any fun b =>
    isPrimeB b && (List.range 10).any fun k => 1 ≤ k && Nat.beq (b ^ k) n

private lemma isPrimePow_of_B {n : ℕ} (h : isPrimePowB n = true) : IsPrimePow n := by
  unfold isPrimePowB at h
  rw [List.any_eq_true] at h
  obtain ⟨b, _, hb⟩ := h
  rw [Bool.and_eq_true, List.any_eq_true] at hb
  obtain ⟨hbp, k, _, hk⟩ := hb
  rw [Bool.and_eq_true, decide_eq_true_eq, Nat.beq_eq] at hk
  exact (isPrimePow_nat_iff n).mpr ⟨b, k, isPrimeB_iff.mp hbp, by omega, hk.2⟩

private lemma cover_degs :
    (List.range 154).all (fun d => d ≤ 3 || Nat.beq d 12 || isPrimePowB d || degs.contains d) = true := by
  decide +kernel

private lemma mem_degs {d : ℕ} (hlo : 3 < d) (hhi : d ≤ 153) (hnpp : ¬ IsPrimePow d) (h12 : d ≠ 12) :
    d ∈ degs := by
  have h := List.all_eq_true.mp cover_degs d (List.mem_range.mpr (by omega))
  simp only [Bool.or_eq_true, decide_eq_true_eq, Nat.beq_eq, List.contains_iff_mem] at h
  rcases h with ((h1 | h2) | h3) | h4
  · omega
  · exact (h12 h2).elim
  · exact (hnpp (isPrimePow_of_B h3)).elim
  · exact h4

set_option maxHeartbeats 4000000 in
private lemma chk_0 : ([6, 10, 14, 15, 18]).all checkOne = true := by decide +kernel
set_option maxHeartbeats 4000000 in
private lemma chk_1 : ([20, 21, 22, 24, 26]).all checkOne = true := by decide +kernel
set_option maxHeartbeats 4000000 in
private lemma chk_2 : ([28, 30, 33, 34, 35]).all checkOne = true := by decide +kernel
set_option maxHeartbeats 4000000 in
private lemma chk_3 : ([36, 38, 39, 40, 42]).all checkOne = true := by decide +kernel
set_option maxHeartbeats 4000000 in
private lemma chk_4 : ([44, 45, 46, 48, 50]).all checkOne = true := by decide +kernel
set_option maxHeartbeats 4000000 in
private lemma chk_5 : ([51, 52, 54, 55, 56]).all checkOne = true := by decide +kernel
set_option maxHeartbeats 4000000 in
private lemma chk_6 : ([57, 58, 60, 62, 63]).all checkOne = true := by decide +kernel
set_option maxHeartbeats 4000000 in
private lemma chk_7 : ([65, 66, 68, 69, 70]).all checkOne = true := by decide +kernel
set_option maxHeartbeats 4000000 in
private lemma chk_8 : ([72, 74, 75, 76, 77]).all checkOne = true := by decide +kernel
set_option maxHeartbeats 4000000 in
private lemma chk_9 : ([78, 80, 82, 84, 85]).all checkOne = true := by decide +kernel
set_option maxHeartbeats 4000000 in
private lemma chk_10 : ([86, 87, 88, 90, 91]).all checkOne = true := by decide +kernel
set_option maxHeartbeats 4000000 in
private lemma chk_11 : ([92, 93, 94, 95, 96]).all checkOne = true := by decide +kernel
set_option maxHeartbeats 4000000 in
private lemma chk_12 : ([98, 99, 100, 102, 104]).all checkOne = true := by decide +kernel
set_option maxHeartbeats 4000000 in
private lemma chk_13 : ([105, 106, 108, 110, 111]).all checkOne = true := by decide +kernel
set_option maxHeartbeats 4000000 in
private lemma chk_14 : ([112, 114, 115, 116, 117]).all checkOne = true := by decide +kernel
set_option maxHeartbeats 4000000 in
private lemma chk_15 : ([118, 119, 120, 122, 123]).all checkOne = true := by decide +kernel
set_option maxHeartbeats 4000000 in
private lemma chk_16 : ([124, 126, 129, 130, 132]).all checkOne = true := by decide +kernel
set_option maxHeartbeats 4000000 in
private lemma chk_17 : ([133, 134, 135, 136, 138]).all checkOne = true := by decide +kernel
set_option maxHeartbeats 4000000 in
private lemma chk_18 : ([140, 141, 142, 143, 144]).all checkOne = true := by decide +kernel
set_option maxHeartbeats 4000000 in
private lemma chk_19 : ([145, 146, 147, 148, 150]).all checkOne = true := by decide +kernel
set_option maxHeartbeats 4000000 in
private lemma chk_20 : ([152, 153]).all checkOne = true := by decide +kernel

set_option maxHeartbeats 6000000 in
private lemma all_checked {d : ℕ} (hd : d ∈ degs) : checkOne d = true := by
  simp only [degs, List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact List.all_eq_true.mp chk_0 6 (by simp)
  · exact List.all_eq_true.mp chk_0 10 (by simp)
  · exact List.all_eq_true.mp chk_0 14 (by simp)
  · exact List.all_eq_true.mp chk_0 15 (by simp)
  · exact List.all_eq_true.mp chk_0 18 (by simp)
  · exact List.all_eq_true.mp chk_1 20 (by simp)
  · exact List.all_eq_true.mp chk_1 21 (by simp)
  · exact List.all_eq_true.mp chk_1 22 (by simp)
  · exact List.all_eq_true.mp chk_1 24 (by simp)
  · exact List.all_eq_true.mp chk_1 26 (by simp)
  · exact List.all_eq_true.mp chk_2 28 (by simp)
  · exact List.all_eq_true.mp chk_2 30 (by simp)
  · exact List.all_eq_true.mp chk_2 33 (by simp)
  · exact List.all_eq_true.mp chk_2 34 (by simp)
  · exact List.all_eq_true.mp chk_2 35 (by simp)
  · exact List.all_eq_true.mp chk_3 36 (by simp)
  · exact List.all_eq_true.mp chk_3 38 (by simp)
  · exact List.all_eq_true.mp chk_3 39 (by simp)
  · exact List.all_eq_true.mp chk_3 40 (by simp)
  · exact List.all_eq_true.mp chk_3 42 (by simp)
  · exact List.all_eq_true.mp chk_4 44 (by simp)
  · exact List.all_eq_true.mp chk_4 45 (by simp)
  · exact List.all_eq_true.mp chk_4 46 (by simp)
  · exact List.all_eq_true.mp chk_4 48 (by simp)
  · exact List.all_eq_true.mp chk_4 50 (by simp)
  · exact List.all_eq_true.mp chk_5 51 (by simp)
  · exact List.all_eq_true.mp chk_5 52 (by simp)
  · exact List.all_eq_true.mp chk_5 54 (by simp)
  · exact List.all_eq_true.mp chk_5 55 (by simp)
  · exact List.all_eq_true.mp chk_5 56 (by simp)
  · exact List.all_eq_true.mp chk_6 57 (by simp)
  · exact List.all_eq_true.mp chk_6 58 (by simp)
  · exact List.all_eq_true.mp chk_6 60 (by simp)
  · exact List.all_eq_true.mp chk_6 62 (by simp)
  · exact List.all_eq_true.mp chk_6 63 (by simp)
  · exact List.all_eq_true.mp chk_7 65 (by simp)
  · exact List.all_eq_true.mp chk_7 66 (by simp)
  · exact List.all_eq_true.mp chk_7 68 (by simp)
  · exact List.all_eq_true.mp chk_7 69 (by simp)
  · exact List.all_eq_true.mp chk_7 70 (by simp)
  · exact List.all_eq_true.mp chk_8 72 (by simp)
  · exact List.all_eq_true.mp chk_8 74 (by simp)
  · exact List.all_eq_true.mp chk_8 75 (by simp)
  · exact List.all_eq_true.mp chk_8 76 (by simp)
  · exact List.all_eq_true.mp chk_8 77 (by simp)
  · exact List.all_eq_true.mp chk_9 78 (by simp)
  · exact List.all_eq_true.mp chk_9 80 (by simp)
  · exact List.all_eq_true.mp chk_9 82 (by simp)
  · exact List.all_eq_true.mp chk_9 84 (by simp)
  · exact List.all_eq_true.mp chk_9 85 (by simp)
  · exact List.all_eq_true.mp chk_10 86 (by simp)
  · exact List.all_eq_true.mp chk_10 87 (by simp)
  · exact List.all_eq_true.mp chk_10 88 (by simp)
  · exact List.all_eq_true.mp chk_10 90 (by simp)
  · exact List.all_eq_true.mp chk_10 91 (by simp)
  · exact List.all_eq_true.mp chk_11 92 (by simp)
  · exact List.all_eq_true.mp chk_11 93 (by simp)
  · exact List.all_eq_true.mp chk_11 94 (by simp)
  · exact List.all_eq_true.mp chk_11 95 (by simp)
  · exact List.all_eq_true.mp chk_11 96 (by simp)
  · exact List.all_eq_true.mp chk_12 98 (by simp)
  · exact List.all_eq_true.mp chk_12 99 (by simp)
  · exact List.all_eq_true.mp chk_12 100 (by simp)
  · exact List.all_eq_true.mp chk_12 102 (by simp)
  · exact List.all_eq_true.mp chk_12 104 (by simp)
  · exact List.all_eq_true.mp chk_13 105 (by simp)
  · exact List.all_eq_true.mp chk_13 106 (by simp)
  · exact List.all_eq_true.mp chk_13 108 (by simp)
  · exact List.all_eq_true.mp chk_13 110 (by simp)
  · exact List.all_eq_true.mp chk_13 111 (by simp)
  · exact List.all_eq_true.mp chk_14 112 (by simp)
  · exact List.all_eq_true.mp chk_14 114 (by simp)
  · exact List.all_eq_true.mp chk_14 115 (by simp)
  · exact List.all_eq_true.mp chk_14 116 (by simp)
  · exact List.all_eq_true.mp chk_14 117 (by simp)
  · exact List.all_eq_true.mp chk_15 118 (by simp)
  · exact List.all_eq_true.mp chk_15 119 (by simp)
  · exact List.all_eq_true.mp chk_15 120 (by simp)
  · exact List.all_eq_true.mp chk_15 122 (by simp)
  · exact List.all_eq_true.mp chk_15 123 (by simp)
  · exact List.all_eq_true.mp chk_16 124 (by simp)
  · exact List.all_eq_true.mp chk_16 126 (by simp)
  · exact List.all_eq_true.mp chk_16 129 (by simp)
  · exact List.all_eq_true.mp chk_16 130 (by simp)
  · exact List.all_eq_true.mp chk_16 132 (by simp)
  · exact List.all_eq_true.mp chk_17 133 (by simp)
  · exact List.all_eq_true.mp chk_17 134 (by simp)
  · exact List.all_eq_true.mp chk_17 135 (by simp)
  · exact List.all_eq_true.mp chk_17 136 (by simp)
  · exact List.all_eq_true.mp chk_17 138 (by simp)
  · exact List.all_eq_true.mp chk_18 140 (by simp)
  · exact List.all_eq_true.mp chk_18 141 (by simp)
  · exact List.all_eq_true.mp chk_18 142 (by simp)
  · exact List.all_eq_true.mp chk_18 143 (by simp)
  · exact List.all_eq_true.mp chk_18 144 (by simp)
  · exact List.all_eq_true.mp chk_19 145 (by simp)
  · exact List.all_eq_true.mp chk_19 146 (by simp)
  · exact List.all_eq_true.mp chk_19 147 (by simp)
  · exact List.all_eq_true.mp chk_19 148 (by simp)
  · exact List.all_eq_true.mp chk_19 150 (by simp)
  · exact List.all_eq_true.mp chk_20 152 (by simp)
  · exact List.all_eq_true.mp chk_20 153 (by simp)

end SchroderRabin

open SchroderRabin

theorem OMA.solution : OMA.R_oeis_a006318_R1_H2_R1_H2_R1_H1_R1.H1 := by
  intro d hlo hhi hnpp h12
  exact checkOne_sound (by omega) hhi (all_checked (mem_degs hlo hhi hnpp h12))
