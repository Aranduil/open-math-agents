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
  | k + 1, i => K * actual L k i + dg (L (30 - k)) i

private def packScan (L : ℕ → ℕ) (n p : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => redM (n + 1) p (K * packScan L n p k + (L (30 - k) >>> (73 * (303 - n))))

private def layerCheck (L : ℕ → ℕ) : Bool :=
  (List.range 31).all fun j => L j < B ^ 304 && (List.range 304).all fun i => dg (L j) i < K

private lemma packSpec (L : ℕ → ℕ) (hl : layerCheck L = true)
    {n p : ℕ} (hn : n ≤ 303) (hp : 0 < p) (hb : p < 2 ^ 17)
    (k : ℕ) (hk : k ≤ 31) :
    Good (n + 1) p (packScan L n p k) ∧
    (∀ i, (dg (packScan L n p k) i : ZMod p) = actual L k (303 - n + i)) := by
  induction k with
  | zero =>
    refine ⟨⟨fun i => by simp [packScan, dg]; omega, fun i _ => by simp [packScan, dg]⟩,
      fun i => by simp [packScan, actual, dg]⟩
  | succ k ih =>
    obtain ⟨hx, he⟩ := ih (by omega)
    let x := packScan L n p k
    let y := L (30 - k) >>> (73 * (303 - n))
    have hh := List.all_eq_true.mp hl (30 - k) (List.mem_range.mpr (by omega))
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
  | 0 => 0x800000000000000000800000000000000000c00000000000000001600000000000000002d0000000000000000628000000000000000e1c00000000000000216e00000000000000513900000000000000c94480000000000001fab2c00000000000050c586000000000000d043e50000000000001dfcc68000000000000db683c000000000000b30dde000000000000ad88f100000000000037eb08800000000000395864c000000000001cd9bf60000000000008a711d00000000000059862a80000000000038c965c00000000000002114e000000000000cd4d2900000000000048d64c8000000000003d3196c000000000000d7cf66000000000000672dd5000000000000024d8e8000000000001cb207c0000000000017877be000000000000fc43e1000000000000015c10800000000000118ec8c000000000001a2abd600000000000044200d0000000000002aa3f28000000000003ef8e9c0000000000017f8d2e0000000000008413190000000000002e2d5480000000000010a87ac0000000000006f7d46000000000000d1edc500000000000049fa5680000000000019768bc000000000001aa9d9e0000000000006960d1000000000000375b188000000000000c272cc000000000001f98fb60000000000008a3cfd0000000000003f61ba80000000000028936dc00000000000052f50e000000000000d1d30900000000000034d65c8000000000003e635ec000000000000522f260000000000008db3b5000000000000640b1e80000000000015880fc000000000001c3df7e000000000000e20fc10000000000002af02080000000000023a590c0000000000006ca79600000000000089f7ed0000000000005dc782800000000000149cf1c00000000000136a8ee00000000000033bcf90000000000001ed964800000000000136642c0000000000009a4506000000000000c7afa50000000000006187e68000000000000f6a93c000000000001de9d5e0000000000000380b1000000000000332328800000000000318df4c0000000000003653760000000000008080dd00000000000015dd4a800000000000331975c0000000000004508ce0000000000003700e90000000000007c3e6c8000000000000fb526c000000000000c21ee60000000000009d11950000000000004578ae8000000000003aa217c00000000000035373e0000000000005ae3a10000000000003cfc30800000000000166458c000000000000b0f356000000000000fb07cd00000000000011ab128000000000000d0cf9c0000000000017874ae000000000000b8ced90000000000003b0d748000000000000e540ac000000000000241cc60000000000005b098500000000000054e57680000000000007b29bc000000000001a20d1e000000000000a568910000000000005b833880000000000021acbcc000000000001d6e73600000000000016bcbd0000000000006538da8000000000000c7b7dc0000000000012b4c8e0000000000002656c9000000000000374e7c8000000000002d46eec0000000000007a9ea6000000000000bec77500000000000066d63e8000000000002c201fc0000000000001f7efe000000000000103f8100000000000057c04080000000000039eb20c000000000000c28f16000000000000c0cfad0000000000005e8ea2800000000000046901c00000000000097f06e000000000000bcc8b90000000000004b09848000000000003591d2c000000000000600486000000000000357b650000000000003453068000000000002a6ea3c00000000000147ecde00000000000078987100000000000040bb4880000000000004a384c0000000000002e4af6000000000000f6709d00000000000055b46a80000000000038d985c00000000000058c04e000000000000c954a90000000000005e468c8000000000000338b6c000000000001ceae660000000000001c55550000000000002863ce8000000000001a2227c000000000000d5b6be000000000000aba3610000000000007b7c508000000000000e59e8c000000000000f47ad600000000000004cf8d0000000000007cb23280000000000026d109c000000000000e81c2e000000000000e92a99000000000000770d948000000000002d3f9ac000000000000a0fc460000000000000085450000000000003010968000000000002fbeabc000000000001233c9e000000000000a69051000000000000530b5880000000000032924cc0000000000008f7eb6000000000000c91c7d0000000000002f8ffa8000000000000c538dc00000000000120640e000000000000497a8900000000000049669c8000000000002daa7ec000000000001114e26000000000000df3b350000000000000a615e80000000000004c82fc000000000001aade7e000000000000d68f4100000000000008706080000000000003d0b0c00000000000199b696000000000000f0876d0000000000004455c2800000000000306511c000000000000bbf7ee000000000000e774790000000000004759a4800000000000097d62c0000000000003a040600000000000065a725000000000000185e268000000000001fc2b3c00000000000186fc5e00000000000058d03100000000000062b368800000000000339914c0000000000004d827600000000000038405d0000000000005b0b8a8000000000002b0995c000000000000d537ce000000000000d0486900000000000030eeac80000000000038bc46c000000000000957de600000000000030f9150000000000002d0eee8000000000003c3237c000000000001f1f63e0000000000003a83210000000000003edc708000000000003a6f78c000000000001054256000000000000ad774d0000000000002db9528000000000002d4519c0000000000006683ae000000000000612659000000000000242db48000000000000e6b2ac0000000000007e1bc60000000000000e61050000000000005d7bb6800000000000129abbc000000000000c62c1e000000000000b8d8110000000000001ff3788000000000003fd7dcc000000000000bb5636000000000000ed5c3d00000000000060671a800000000000091b9dc000000000000ca3b8e000000000000873e490000000000002d1ebc800000000000208e0ec000000000000ae3da60000000000003b0ef500000000000050ac7e80000000000020803fc000000000000fdfdfe00000000000080ff010000000000003f0080800000000000025640c0000000000018a1e16000000000000651f2d000000000000511ce2800000000000399121c0000000000003abf6e000000000000ffc03900000000000055c9c48000000000003028f2c000000000000c04386000000000000a432e50000000000000fa9468000000000003066c3c00000000000133cbde000000000000f027f10000000000001b0b888000000000003f6ea4c0000000000012bf9f600000000000091f01d00000000000067e2aa8000000000002aa9a5c000000000000526f4e00000000000097dc290000000000003636cc800000000000113fd6c000000000001ae8d6600000000000026fcd5000000000000557a0e80000000000021d247c00000000000021f5be0000000000005382e1000000000000091c908000000000001ba508c0000000000017b49d600000000000040ff0d00000000000066c072800000000000016929c0000000000008bab2e0000000000006cc219000000000000046dd480000000000012d6bac000000000000537b46000000000000d09cc50000000000005f26d68000000000003146cbc00000000000122db9e
  | 1 => 0x1000000000000000002c0000000000000000750000000000000001378000000000000003410000000000000008bc40000000000000178cd00000000000003fbb78000000000000ad1380000000000001d782d20000000000010843af000000000000c92c530000000000005bcbe000000000000033d43dc0000000000008f3f6c0000000000006ae30280000000000050658280000000000026285700000000000003e4595000000000000f906070000000000005dccb900000000000005ca77e00000000000187c83a000000000000603fe980000000000012b7898000000000003d51746000000000000b20c220000000000001907d380000000000055ef410000000000003ee58240000000000008c89770000000000005769040000000000001cd637c000000000000ce8a140000000000004c1dfa00000000000083176e80000000000061594d8000000000001abac060000000000000c9d3200000000000016d9398000000000003170e700000000000034c4ac0000000000001af0120000000000000d22e3680000000000056202b8000000000000e4612e000000000000d4bba0000000000000d37f3e8000000000004f3d8a4000000000001a46b120000000000006997100000000000001ff9d20000000000001bd29080000000000031208500000000000011f3ad4000000000000b062500000000000005c83000000000000000ee75b4000000000000d9d8ec000000000000f64a63800000000000423c3b800000000000198ac02000000000000c78bb000000000000027f4e60000000000002322af000000000000313d0000000000000004e405e0000000000005827e800000000000049c21f4000000000002a9677a000000000000cd7f93000000000000e6741800000000000051ff9d400000000000314cc56000000000001cd9c11000000000000a431f500000000000028051fc0000000000001b9e6a000000000001632acc000000000000ae898b8000000000004f57450000000000002dd18de000000000000f17b49000000000000cb1993000000000000473f4e0000000000001791edc00000000000136977e000000000000b930a380000000000010819ac000000000001fcf4e8000000000000af7f1f00000000000024f6f58000000000006a8a9c00000000000005e65d600000000000078eead000000000000accca50000000000006a10e74000000000001f6ef36000000000000a5fb5c000000000000ed8abf0000000000002451c9c0000000000015dff76000000000000a234af00000000000007d73e0000000000001c2d6d400000000000234dcee00000000000168508a000000000000b4ded90000000000003be1354000000000003bf7c3a000000000000047e0d00000000000041ebc880000000000054991f4000000000003cd8fcc000000000001afff37000000000000e9843b8000000000003f24dd8000000000000bfde28000000000000cddcfc000000000000cfa62f00000000000075a91d00000000000017cfed20000000000007c3c9d000000000000d7abbb0000000000004b55ba4000000000002d1d268000000000001b0115e000000000000cf132100000000000057f82300000000000028d5a7a000000000001f06e14000000000000a656a18000000000001ae8060000000000001cb5e02000000000000604ff00000000000007684c20000000000004348a1800000000000291c12c000000000000ae2da8000000000000b482f200000000000067becf0000000000000a72732000000000001f72cd10000000000007369a08000000000000b57cac000000000003952d520000000000019c6a1c0000000000008485508000000000004f5a80c00000000000197c00c000000000000e53c2a0000000000004a060b8000000000005c148cc000000000000a5113400000000000013526d00000000000016f9f30000000000000adea9c000000000003d7caba00000000000051cccb00000000000077f88000000000000017552bc00000000000137089a0000000000014d0b730000000000004ccd81800000000000780082c0000000000006ab404000000000000e56f27000000000000894afd0000000000001bd9f04000000000003a8d1960000000000005758e000000000000012709900000000000073f82d400000000000234c566000000000000c851c400000000000036f38c8000000000007f104240000000000038670f2000000000001c9dc2b0000000000000c037f80000000000044e1c080000000000012f5d4c0000000000016d5e85000000000000732053800000000000731b668000000000002712f300000000000019eaf470000000000008cddcf8000000000003acb8b40000000000036511a8000000000000f08cbb0000000000009eddd100000000000070821740000000000010bfcf000000000000156511b000000000000516e0b8000000000003b71f64000000000001f1f770000000000001a95dde000000000000136adb00000000000029843100000000000027b65080000000000005da1cd000000000000b091b1800000000000271f9d40000000000024350240000000000018a213200000000000086ec1b800000000000797acf40000000000037c73be0000000000014adfb00000000000001c95f10000000000000ee51c400000000000146bdca000000000001780834000000000000b58a9a8000000000004167524000000000001d9f0ca0000000000010d6e99000000000000db2e1900000000000021ce1d0000000000001071592000000000000e805db00000000000058ccf180000000000035a20c000000000000377d9ec0000000000006974cc000000000000b42dd88000000000002db1ef000000000000130f1640000000000007c581a0000000000005ed3700000000000002add9200000000000013ab1500000000000010f6e730000000000005d34b180000000000040f9eac0000000000003ba9900000000000007a40f3000000000000f6a3718000000000000bed0f000000000000209c1ea00000000000076f4b8000000000000fbc45c00000000000060667d40000000000006610b20000000000001d9d8d0000000000008e8f9c800000000000293e590000000000000bde0720000000000003634100000000000006b079180000000000037a78c40000000000021dc608000000000001ca11680000000000003488af0000000000006737074000000000002182d9c000000000000bc10490000000000006360640000000000007e33644000000000000698c580000000000000ff4a60000000000006236ce80000000000079f84c8000000000000b651a400000000000001080a0000000000000817620000000000003f61110000000000003d29e4e000000000000ff89d2000000000000d54d0f8000000000001e00f74000000000003d14644000000000000731f3800000000000054f5dc80000000000067b3660000000000000767c90000000000000c014210000000000006e9a348000000000004c3799c0000000000017bd690000000000000036ba000000000000061381b8000000000004edf86c000000000003642d72000000000001be3656000000000000f4792e00000000000030d7a04000000000002ea2838000000000001e2d3c4
  | 2 => 0x2000000000000000006800000000000000012c0000000000000003400000000000000008fb0000000000000018d20000000000000044b800000000000000be93e0000000000002115d50000000000005c09820000000000000063784000000000000b2a13c000000000000d578280000000000000cfa03000000000000128e068000000000002d9b1200000000000011cbb9300000000000074e57c800000000000225a0a800000000000248dd82000000000001931b020000000000003bbcc58000000000000408ab000000000000317a9c6000000000001ada4e70000000000001800dc80000000000054155b40000000000036b674600000000000125d50200000000000041a1dd0000000000003a0ceb4000000000002fff712000000000001b8b509000000000000290576000000000000610ef9c0000000000028d18a80000000000001f159d00000000000099f20b0000000000000176220000000000002edd48e000000000001ff3258000000000000f431998000000000007aab38c0000000000010cbc0e000000000001e50a01000000000000dfead40000000000000eaa6d0000000000002e3e0dc0000000000012fd73a00000000000088cb470000000000007ecdf540000000000009bc174000000000001555fea000000000000272ad480000000000012696cc000000000001138ee4000000000000a449f7000000000000558cb8000000000000626ef6400000000000247b530000000000000ce7796000000000000e5c3ca000000000000601b57c000000000002eec63e000000000000f86d8100000000000018f93480000000000000d5c2c00000000000123a770000000000001e4988600000000000081537e8000000000007ef910400000000000040e8c400000000000013aa47000000000000b3984680000000000027e4fac00000000000295cb500000000000007454d5000000000000756037000000000000645e6840000000000014ee588000000000000d84e170000000000007774ab00000000000040122800000000000027122e4000000000001dca42a0000000000006464478000000000004b444ec0000000000010b53900000000000014917b60000000000003dd2b40000000000003e7feb8000000000000fd82600000000000014f05b2000000000000b61f0f80000000000015b9864000000000000572f6a000000000000ed8f54000000000000189afc00000000000022e9dcc000000000003d8f3b00000000000003dcdcf000000000000c6dbcd8000000000005fea1800000000000036631b60000000000014d52f900000000000013c3318000000000001778e6c0000000000008998ee000000000001196fdf0000000000001f3d8f0000000000003c2fcec0000000000008c8bd4000000000001449c520000000000003dc40f00000000000003b8998000000000002b5beca000000000000492be6000000000000c7f19380000000000012849640000000000024ea3600000000000004643100000000000002ad08d00000000000047582d000000000000166ce0800000000000007888e000000000000ca8123000000000000298333c0000000000021d6cbe000000000000406b84000000000000ef5e758000000000003df87240000000000020866da0000000000015c00730000000000007f00950000000000001237e640000000000001408a000000000000160d4a50000000000000d5ad98000000000000a0225800000000000129e6b2000000000001b2216e000000000000c615cf80000000000033474900000000000008c7af0000000000000d83a0b000000000000f4e03180000000000039a1794000000000000251870000000000000d63b760000000000005f4b6300000000000066c8c6c0000000000002e38ea000000000000e9b83d00000000000043b8c300000000000031162c800000000000043d4f6000000000001d5869b0000000000002a3d000000000000007520008000000000000045ba200000000000093958a00000000000070e6ca0000000000004aa3cec00000000000147d6da000000000001e5ca4e00000000000061560080000000000013446c400000000000337d886000000000000185d1800000000000091a8c880000000000040b745c000000000003e46cfe000000000001343bc0000000000000deb8d88000000000004b36a800000000000029193d80000000000006e3c630000000000003b505c800000000000352764c000000000000595d98000000000000de48a70000000000000e518b0000000000000862d0c00000000000271235c000000000000dd71e8000000000000fac026000000000000469807c000000000000a2aba4000000000001251f5100000000000044af6280000000000006c00e0000000000001fc1224000000000000eb724900000000000065f2398000000000002a86d20000000000003fdebb40000000000001ed15a000000000000a4285a0000000000005aa048800000000000056b32e000000000000c390d600000000000053888a000000000000540593c0000000000018426420000000000016847cc000000000000c25849000000000000012780c00000000000380e8040000000000001f85ee000000000000861d5d80000000000004b4054000000000001838958000000000001df4a5a000000000000351cf60000000000006c534f8000000000000fcccbc00000000000185c61b0000000000002563c58000000000004fc4738000000000000f4276c00000000000144ae730000000000004b018b80000000000058d4d840000000000009020c8000000000000467bc5000000000000364a230000000000006b1b2d800000000000327f7fe00000000000091645200000000000038eae100000000000050e97e0000000000001bb78ce00000000000008c3c70000000000003508af80000000000064f0fa0000000000002624914000000000000e5cd7e00000000000098197e80000000000042a24d0000000000003e5f490000000000000021355000000000000f571a080000000000014edf10000000000001ff763e0000000000009b600e0000000000004f2f040000000000001c93180000000000002d5ccfa00000000000080978b000000000000dd14440000000000002375d3800000000000020739c00000000000033229600000000000036e7418000000000002a0d9dc0000000000005ecafc000000000001f471de000000000000fbd3398000000000003e91f80000000000003530a3e000000000000a2df210000000000000e221c8000000000005928c94000000000000421728000000000001d451040000000000007297e7800000000000758e0080000000000010595200000000000016c6ca800000000000071685c00000000000057a859c000000000003705e18000000000001b67ad20000000000001461a800000000000064f00d800000000000085b5580000000000000ec4280000000000008a8f0d0000000000000827d300000000000000d234a000000000000fb211b
  | 3 => 0x800000000000000001600000000000000003e0000000000000000ae8000000000000001e8800000000000000558e00000000000000effe00000000000002a1d100000000000007658b40000000000014cdc4e000000000001a8f8460000000000004f8b878000000000001173f6400000000000021d10200000000000060d496000000000000fcc3a38000000000001596b5c000000000002ccc90c000000000000e0ccc6000000000000bac9bf800000000000249c1540000000000027693f8000000000000cb0a490000000000004ff4450000000000002a138e40000000000016b11d000000000000006169a000000000000fea8eb0000000000001ba91ec0000000000005227d60000000000017f3bf3000000000000a249a70000000000000629a20000000000001b1474c000000000000b26c5700000000000008327a8000000000006f32f4c00000000000074a74000000000000001bd500000000000008a762680000000000024629d8000000000003cf1186000000000000a0f038000000000000602dca8000000000002a745f000000000000236227c00000000000185824a00000000000051691b8000000000002aeccf0000000000002b9a17c000000000001cfaa68000000000000119607800000000000380ee4c000000000000457256000000000000114a8a00000000000064614f8000000000002835960000000000002bbc0860000000000006a4e5e00000000000046283980000000000051faee80000000000012ecb04000000000001e0832b0000000000002237d780000000000035db6180000000000014e35c6000000000000a9588400000000000075cc340000000000003e661fc0000000000020d98d60000000000003d310800000000000026adb50000000000004dcaf840000000000027798780000000000002c2a2e000000000000a5020380000000000058e0f04000000000002e769d000000000000010aa1b000000000000ffcf128000000000003145bdc0000000000014b7e780000000000013d5a9d0000000000002d28a180000000000061a72680000000000031b085e000000000000a9a34d000000000000c06933000000000000486028800000000000102284a000000000000731f110000000000002ece27000000000000102c474000000000000a50f260000000000019a32f700000000000038ba1f00000000000012cdb04000000000002505a280000000000001efe9d000000000000d6bc7a8000000000003199f3c0000000000014b440e00000000000041fbec00000000000074a6890000000000000a02a6c00000000000310f04800000000000193510b00000000000085877380000000000071c4fe4000000000002ac7da00000000000019d26bd000000000000629bc280000000000036da790000000000003dabbaa00000000000090da4e000000000000db64a80000000000003a07638000000000003924468000000000000e3fd640000000000005bc458000000000000253328c000000000003f3f648000000000001a2e933000000000000b5486c800000000000696a2b80000000000028919700000000000008e7d4700000000000072c4c1800000000000618ffd0000000000003c68130000000000000cfbc8e000000000000d4bf5d800000000000457ad140000000000002f558e0000000000016059970000000000009d76e48000000000002053d0c000000000001b23e640000000000006b925b000000000000bc15238000000000007cadabc000000000000e7d292000000000000a46b1e00000000000062000900000000000005e5c70000000000002625d3c0000000000003c5ea50000000000006cc0318000000000005c1ab5c000000000001c0708e0000000000012d551d000000000000f12a3d000000000000182ffc400000000000249d0de000000000001fdd62c000000000000655e5b0000000000000de67e400000000000283856a0000000000013cbf91000000000000359eb380000000000001d1858000000000000be82c4000000000000643db00000000000004833670000000000004609dac000000000002461bae0000000000000d6f71000000000000af935780000000000060da58c00000000000035a8f6000000000000b124060000000000006db5cc8000000000004a51220000000000000e5cf5a000000000000bda1bb00000000000082ebdc80000000000065db4040000000000010a60f600000000000107d258000000000000ba99cb000000000000674242800000000000134f1bc0000000000010f51ee0000000000007dc99a0000000000006c3c848000000000001f15e32000000000001bf78750000000000003fdbd980000000000061392c0000000000001d26a6e0000000000011e313d000000000000b2046d800000000000629057800000000000297811a000000000000f7b7d50000000000004668a60000000000005da1a38000000000003d628aa000000000000bdbe570000000000003db1b380000000000044252d000000000000254cc2e0000000000016e93430000000000009ac569000000000000097c954000000000002f613320000000000013b56b9000000000000c01b078000000000000e9f678000000000000803ff0000000000001188c01000000000000dfdacd0000000000006f29d380000000000039c076c000000000001965e45000000000000c81d71000000000000184e558000000000003255940000000000000b25c2f000000000000e8c8c10000000000003c0e0ac000000000003e1c6c4000000000000d074cd000000000000a4ffea0000000000001ad87700000000000032e97ca00000000000164467b000000000000c16bfb8000000000007904380000000000000e96e2c00000000000182796e00000000000032e061800000000000481e9d8000000000000b494200000000000001461490000000000004e044600000000000045d841400000000000394ebea000000000000978860000000000000875df400000000000002f6d580000000000034dea46000000000001bf879d000000000000ad4afe000000000000319069c0000000000027a8c060000000000013cbd36000000000000d46dfe80000000000062065e40000000000021459780000000000000e66fc0000000000001878d18000000000004ca0fac000000000002031224000000000001b1d797000000000000019c2a8000000000005032958000000000002313f6400000000000160e2f7000000000000e71d980000000000004d6d3a8000000000000fc06ee0000000000012e1d4b00000000000044cf438000000000003b51ccc00000000000233f298000000000000e0cc600000000000003652ad0000000000004ef7ebc000000000001937898000000000001e26bc8
  | 4 => 0x100000000000000000500000000000000000e800000000000000029000000000000000073c0000000000000014700000000000000039c740000000000000a36d80000000000001ce87b00000000000051dc6480000000000067ef7ac00000000000117b1da0000000000008bb5d1000000000000b42c5800000000000052efde40000000000025053a8000000000001bc9867000000000000ba8cb3000000000000174e5800000000000011bdd72000000000001b6c814000000000000ba6652800000000000228210c000000000001cfddc60000000000012ed7760000000000006e06158000000000004004b400000000000020c0a38000000000001234bfd000000000000babf058000000000004510858000000000000730cee000000000000f16840000000000000e650cc8000000000003a65e840000000000010d46f20000000000003173b6000000000000df014300000000000041be7b4000000000000d794ba000000000000eb52f0000000000000181bdb0000000000002d8abf8000000000003e3e7ba00000000000003034200000000000093fcc68000000000003c5e3c4000000000002c956b6000000000000daa820000000000000e110f08000000000002d09518000000000002c20d88000000000000068bda000000000000d7206580000000000061193cc000000000001d278f8000000000001790b3a0000000000006f83d68000000000001004db80000000000014e964000000000000172bf8b000000000000bc959680000000000002c70d8000000000000fa010e000000000001ca925f00000000000087c84c8000000000002b95d680000000000009796c0000000000000d70132000000000000554b9780000000000001720840000000000013afa5c0000000000006e87ef000000000000f40d6380000000000002c45dc0000000000015dd4d800000000000101958900000000000070fda20000000000003b022a0000000000003735d2200000000000178df3000000000000014de09800000000000067418400000000000355865e000000000000215be20000000000009e66b600000000000064382b000000000000010e764000000000001fbd2bb000000000000cec2240000000000005711a840000000000031e5a36000000000001684877000000000000b48ac40000000000007a0f9e00000000000027824600000000000009e8ded00000000000046d2d280000000000070d55d8000000000002ad16b80000000000014d42710000000000001265aa800000000000706b2f8000000000000a9d8aa00000000000199c2d5000000000000abeb2c80000000000005ba18c00000000000332d0000000000000005c446000000000000094b13c0000000000001ef5740000000000003291b4800000000000188109b000000000000c9ce8780000000000027509f80000000000023efa5e0000000000007273a0000000000000f06e7e0000000000002e887b800000000000083ee2a00000000000106843a0000000000007c4c4a00000000000035b53c4000000000002d3b7280000000000017956470000000000003ea31780000000000007bf958000000000000688aba00000000000150fef00000000000003529ed8000000000007bdf2b800000000000394f4cc000000000001b1d64e000000000000c9ab9c8000000000006c8fefc000000000000a3bedc000000000001d5bb450000000000003c4930800000000000587c3e000000000000300ff020000000000016a459400000000000019640c00000000000040e71000000000000024a771c000000000000885bcb000000000000a40427000000000000618f5fc00000000000162b100000000000000bf9e540000000000000440f58000000000003d2b39c000000000002d2bc420000000000002d8a1e000000000000f0ef7300000000000068e7dec000000000003267f8a000000000001440512000000000000b969f48000000000005481dd0000000000001fa2a02000000000001f826b1000000000000cc17b58000000000003ef50040000000000000def7a0000000000008c62c4000000000000a60cd90000000000006b153ec0000000000000cf87c000000000000b57f7f0000000000007e6b9f80000000000016085c0000000000002526dbc00000000000129542b000000000000b2e63280000000000050fad9c00000000000141152c0000000000009dc288000000000000d105a9000000000000385ad600000000000037881d60000000000007945920000000000005432b60000000000002bba5a8000000000001c58efe000000000000802a8f0000000000004716d000000000000055a4e64000000000001f97ba8000000000000645c240000000000001b2b9d0000000000005f9ada0000000000002f0fa0600000000000181405b00000000000040f52c80000000000036fbacc0000000000022dfd1e00000000000199854e000000000000bbaf9a00000000000058bce0c00000000000157cb7400000000000097f7020000000000004ec53d0000000000001e51740000000000000f3d80a000000000000e15db200000000000063cc73000000000000025170c000000000000a4f2600000000000014441b100000000000030f95c00000000000000f0a20000000000002c29a560000000000009dac100000000000006968fd00000000000035aa280000000000003f57af6000000000000df261f0000000000002f5353000000000000121b5640000000000006c91e8000000000001c212c30000000000001826440000000000006c85174000000000003189532000000000001e902bd0000000000000d5e870000000000007a5e4f0000000000002a010bc00000000000129791b00000000000033cead80000000000054c11ec000000000003fa88e4000000000000153afb00000000000004a02900000000000014fbbc8000000000003c175e20000000000012eb20200000000000036231e0000000000002c7751c000000000000c1b266000000000000993f4c0000000000009152c80000000000002eaec48000000000002f2b7f000000000000128e928000000000000dd0c8e00000000000020c47fc00000000000042cf6400000000000158f6fb000000000000feacf68000000000003f8099800000000000232e6ba000000000001e977d0000000000000a864200000000000002872cbc0000000000009b5bf4000000000001fc5f19000000000000b2a6490000000000001c1e59800000000000058003a000000000001ffc1be
  | 5 => 0x400000000000000001400000000000000003a0000000000000000a50000000000000001d5400000000000000535200000000000000ecc100000000000002a0ff8000000000000779d380000000000015448a0000000000001c86c4f000000000000c5147c8000000000002c280980000000000022adaa2000000000000b302b5000000000000e1b7d780000000000062aa9a8000000000002c9a1b6000000000001b6126300000000000066a7d00000000000003f74ef00000000000038f730e00000000000162e39b000000000000e280368000000000006c828880000000000009af19e000000000000398d83000000000000b3912c000000000000461b6bc000000000000e6e91200000000000187a988000000000000f035638000000000005b235a00000000000028c9af40000000000011e805f000000000000cf01c58000000000002a3b8a00000000000005a3fe2000000000000720b040000000000008d5b620000000000007ee4fc00000000000006f9c5a0000000000002de26d000000000000d8b0f400000000000015a81c0000000000001ed92f40000000000012b488c00000000000064b54d800000000000610fb840000000000035b9258000000000000af8d7c0000000000009cc7ff8000000000004f4e584000000000000ea797000000000000064cbea000000000000436cc8000000000000419f6f400000000000015ff9a000000000001ef5d98000000000000c4dfea8000000000006937b500000000000020a4f62000000000000d6331d0000000000009f3bd50000000000003e8f1240000000000007bff1e00000000000194f5d0000000000000ad17fc800000000000342dc1c000000000000962870000000000000e919e8000000000000ec7b3f0000000000005971ae4000000000002296b5a000000000001b7693c00000000000012be8f800000000000065be10000000000000adc12200000000000081c148000000000000413e3d8000000000003c927840000000000008ba11c0000000000018061ff000000000000cbd6f100000000000065d25f8000000000003e268e200000000000195f6af00000000000054af740000000000001e55e5800000000000031648800000000000171275e000000000000d0373280000000000016d9cfc000000000000a54ae200000000000103769f000000000000af1c1e80000000000017de228000000000003788a7c0000000000009d85360000000000009ac6a28000000000004deb5f0000000000002c7e3200000000000017dc013000000000000ea220200000000000074d6c3000000000000073712c00000000000112e30100000000000049205780000000000002ef8b0000000000003dd93560000000000017b6952000000000000e4b32f00000000000028100bc000000000001c7837c0000000000019aaa310000000000004c1d2b8000000000007a75fa000000000000107b9720000000000000e3ac9000000000000483c778000000000007b11880000000000001ca836a00000000000075c083000000000000fa9803000000000000546a178000000000001fd8bf4000000000000fdbcee00000000000083c6258000000000005ec61e8000000000002bf2cba000000000000055348000000000000f6f7e500000000000027f1548000000000003accc16000000000001a9ccdf0000000000007d93148000000000007a1df60000000000003e2a43800000000000117c6d7000000000000b8c74e0000000000004d64a34000000000003cd90e2000000000001b3cc1700000000000033f1dd800000000000752c664000000000003e644ca000000000000513de600000000000081cbac0000000000004e2b6f40000000000036856740000000000016a291900000000000054665a0000000000001aad8840000000000013b3f4c0000000000005a5d530000000000003c67bf00000000000026cbbc0000000000002375d2c000000000001c4af1c00000000000021355f000000000000497936800000000000193ec5e00000000000043521200000000000071f5398000000000002c0616000000000000190a45400000000000148d645000000000000ca357d0000000000007f0d22c000000000000b4d0920000000000018569b30000000000006cea860000000000007bbd6e0000000000003066610000000000000f9c7cd000000000000eac45b8000000000007d854a00000000000039b19980000000000002a499e00000000000087907200000000000075f5014000000000002b17154000000000000efed8700000000000051a81b000000000000244d0f40000000000038bb28a000000000001c9157e000000000000d3480d8000000000004fa3c34000000000002f01220000000000000d989470000000000002cf0440000000000006c5ecb8000000000001448006000000000001a3a1ff00000000000058908d800000000000044a5f8000000000001fb705000000000000021709a00000000000000ad7c800000000000383f7d40000000000011bfa98000000000001f296e900000000000085e24e00000000000034dcef8000000000003a9c488000000000001fa9558000000000000b5b49d80000000000062c1128000000000003a650a0000000000001224f2b00000000000084b95400000000000024688700000000000003e49e20000000000017a0e46000000000000f8535480000000000026a9b1800000000000331e578000000000000ef364600000000000072ce7800000000000070dff7c0000000000017ff0fe0000000000006d0f32000000000000e49cb78000000000003d356180000000000018f0440000000000000329902000000000000c9b3f0800000000000011ead4000000000002c5cb7a000000000001addff0000000000000ef8cfa00000000000054e7b90000000000002275020000000000000f2933c00000000000070c14400000000000023817340000000000006cfe440000000000006b95f50000000000001d660280000000000021b1e58000000000000117ac20000000000001845d300000000000070159980000000000003662cc00000000000032b36a000000000000660a9e000000000000e51cf8800000000000305666000000000000197c0240000000000006a31eb
  | 6 => 0x100000000000000000500000000000000000f40000000000000002ba0000000000000007c800000000000000162f800000000000003f45c0000000000000b47f20000000000002030ce0000000000005be21c800000000000065741c000000000002d3ae8c000000000001c54eb40000000000003e6a7600000000000005c167000000000000273169200000000000013083e0000000000001c5534800000000000151a84c000000000001eaa2a80000000000002fa6af000000000000373af80000000000006335fac00000000000269e27c000000000000531b5300000000000023730d000000000000258eef0000000000001feaf940000000000013b7baa000000000000b4049880000000000051f9da4000000000003baec2800000000000026593800000000000099c11b800000000000022239c0000000000007d1756000000000001e43ee4000000000000806bfa0000000000003ace0640000000000038ed63e000000000000aa82fe000000000000ca91298000000000007e95f54000000000002e7b95e0000000000013a20c400000000000089f5a400000000000067c598c000000000003b107d60000000000016b7042000000000000f580c700000000000066c54b4000000000002845bf80000000000004925a6000000000000b1d2888000000000000c0ce8c0000000000012b6b2e000000000001bb3b2c00000000000004a4008000000000000caf230000000000000b7b19c000000000001acd76e000000000000160a7f000000000000035841c00000000000050a2340000000000006e00290000000000004a49fe00000000000065dc5c4000000000001518c00000000000000a0c4bb000000000000ab1abd80000000000074c0acc000000000000e6844400000000000179cd4f000000000000cb32d5000000000000284fc2c00000000000397ea800000000000008c636e00000000000021a436800000000000563c2c800000000000052f22c0000000000018f2899000000000000ca92e08000000000002d37c180000000000026f1eae000000000001af43330000000000006d4612000000000000399a874000000000003fc9ea8000000000001177602000000000000b776698000000000003c1b5f000000000000378f20e000000000000969ee4000000000000c692fb8000000000007954470000000000003b7835400000000000012c2b30000000000006fb3ee800000000000004a9480000000000011d281e000000000000839330000000000000d16f3280000000000016ceee8000000000000731dc0000000000001b384a8000000000000b4955100000000000028bdad400000000000102a50800000000000184c4480000000000003d3fc00000000000001f798400000000000014c834c0000000000004fd4660000000000002f4400800000000000419c3300000000000019e2fee000000000000b48a5900000000000077e61980000000000079bf5780000000000026fea44000000000001564e74000000000000046e1a000000000000413eac000000000000068cf1400000000000086150300000000000054c27380000000000056907140000000000010fc110000000000000d40bf000000000000015ce3800000000000060834480000000000034873680000000000016bdf9d0000000000003484798000000000005deb9940000000000003a15a800000000000187b371000000000000d0448e000000000000376a668000000000002cfdedc000000000000fdccce000000000000bba06900000000000044238140000000000025fbbaa00000000000067e395000000000000b82ce30000000000002be479400000000000383bd180000000000005bf020000000000000ef99190000000000002f8138400000000000329aeb00000000000000d3e49000000000000a69dd500000000000060d09240000000000034bdbe80000000000015da5b300000000000092ceaa8000000000001f3729c0000000000010a10c600000000000039172400000000000042f407800000000000137f1d40000000000030ea9b4000000000000f800a3000000000000d2a9140000000000007bad33000000000000116b20e00000000000106ec6800000000000084991b0000000000007505d3400000000000223a8ea000000000000f85cbb000000000000aaf6150000000000003e313100000000000019a529e000000000001a4d0d0000000000000f401fb8000000000005ea91a0000000000002a9f30e000000000000e21ab400000000000084bb4f00000000000042c2710000000000000e2f6fc000000000001f5be0d00000000000071d64100000000000010e0178000000000003f82df400000000000019ca36000000000000bd22a800000000000037423fc0000000000007642b80000000000003842180000000000007d9ebc00000000000019e26840000000000015346780000000000008ba44100000000000043d8860000000000002fada08000000000001aa70780000000000002fddfb0000000000001da8438000000000004d99c8c00000000000036633a000000000000c1787a0000000000007196be0000000000007f7cd2c00000000000389673200000000000076c967000000000000df5fba0000000000004b18a80000000000001f0d2040000000000013d1113000000000000036f4c8000000000005700bd8000000000001fa8bfa0000000000008b8f370000000000009d3ca88000000000005ce55540000000000028aa03200000000000101da8800000000000032bc1a0000000000005ba59540000000000030a8dfe00000000000168bb000000000000007bedbb00000000000068f1b88000000000002a61d2400000000000160f996000000000000c29932800000000000698e1980000000000022c3bda0000000000008abc8c000000000000b4c6e18000000000004ebe0a400000000000231e030000000000001f41971000000000000b5c415800000000000685106400000000000069b50a000000000000de6899
  | 7 => 0x80000000000000000160000000000000000420000000000000000bf000000000000000222400000000000000619a00000000000001171d000000000000031e5600000000000008ebf8c000000000001987b720000000000009126b3000000000000130a7d0000000000006fe535000000000000380f94a00000000000024bb030000000000008b053f000000000000113be1c000000000002bf727200000000000010e5db0000000000006ee9ba8000000000003b2b64000000000000045bbdc00000000000098a6a700000000000072a30000000000000049148f4000000000002aac806000000000001ac779e00000000000035dfe700000000000060b146c000000000002dfb05600000000000033edab000000000000549b4f0000000000000224514000000000003e566fa000000000001456e15000000000000d9c2fb80000000000055d1d6c000000000002d55cca0000000000018bb77f000000000000c9f1f30000000000001738e5c0000000000007e6e140000000000006fc2c100000000000039509f8000000000005b8bd28000000000001855d3600000000000142dc6f0000000000008c31a08000000000006d02048000000000003392d9c0000000000012e6dc00000000000005ae5300000000000003464f940000000000012befd80000000000015899ac000000000000c6666480000000000017ad8c80000000000020040e80000000000014148a3000000000000475ad78000000000003d80fa800000000000183813c0000000000009fed7b00000000000058457c00000000000037ddd9c0000000000018f2a3c000000000000c9a4dd000000000000e9ef560000000000002a00c84000000000003cb7a2200000000000054e4d900000000000088060400000000000039d491800000000000209ce8a000000000001cd844f000000000000ae1da50000000000006b17a14000000000000a8547a0000000000001d90d200000000000056ba20800000000000681d2240000000000007484e400000000000086ac410000000000003c255a0000000000007bd2854000000000003487d70000000000001cbd41c000000000000c80753000000000000537a9d8000000000001d0880e00000000000132e4e600000000000014fb6c0000000000002213a64000000000003b5ecce00000000000039509700000000000044f08f000000000000473360c000000000001ffd22e0000000000006030ca000000000000f3334c8000000000000b20720000000000001f1e80c000000000000519aa5000000000000a3c2b40000000000007b5aa94000000000002b2d3840000000000014cae8800000000000091473b80000000000079df2d8000000000002877d7c000000000000fd5b690000000000004bbdf3800000000000528f4a000000000000119b2e60000000000000c47360000000000005923dc8000000000004c59e3400000000000358769e00000000000000af24000000000000758ca58000000000004f3cd8c000000000002f710a4000000000001df962300000000000062ac98800000000000450889000000000000007fa3c0000000000019c3dd700000000000080ef0e000000000000713613c000000000002839626000000000001f31550000000000000be1cfb800000000000448da640000000000006244b60000000000008f094f000000000000b1a96a8000000000005d79120000000000003ab7990000000000000d9a7de0000000000001b66510000000000005b5fa600000000000016d973a000000000001c3677d000000000000266c3b0000000000003e7ada4000000000003eb58a20000000000010621a5000000000000567e7800000000000048001d8000000000003a9d6bc000000000001c7ac9500000000000088b56f0000000000002ca956800000000000110c2e00000000000018a142500000000000074bb78800000000000120d650000000000002224e300000000000003625d100000000000076df1380000000000065600480000000000026168be000000000000c501ee00000000000046ae55000000000000552afdc00000000000358e6f4000000000000ca39eb000000000000622a5d80000000000021496680000000000012e8162000000000000b8fc1c000000000000059b81800000000000168cbbc00000000000008eda4000000000001a07b9500000000000071eee38000000000006e69d7c0000000000033bf58e000000000000f0b25a000000000000bf80b48000000000002bff9ec0000000000013e81b000000000000095fd4900000000000052c2f100000000000008d972400000000000229b9a40000000000015c6b03000000000000d8cc2a80000000000014b6e98000000000001614230000000000001003390000000000000218ec40000000000005aac0dc000000000002addf900000000000011f1de200000000000049297f800000000000067c3d0000000000000b2dd380000000000000ecd3f0000000000008f68bc0000000000002d59d340000000000028bc94e00000000000097632800000000000052941e800000000000321c9a4000000000000ccd9ea000000000000c704f300000000000068165e0000000000005c864a0000000000003a9526c000000000000d910e90000000000004f109b0000000000002696c54000000000003171216000000000001fac530000000000000f236c0000000000000059c8bc0000000000026a20b2000000000001f811050000000000006df3ab0000000000004a22bd40000000000002ef83a0000000000006177e8000000000000a2f0e08000000000000c85b9800000000000157415200000000000172de3d000000000000d8adee80000000000039d919400000000000240aa5200000000000177b831
  | 8 => 0x20000000000000000068000000000000000128000000000000000358000000000000000999000000000000001b7f800000000000004ecd80000000000000e1dd00000000000002877c20000000000007407af0000000000004cbdc94000000000003a5f03c0000000000011caa05000000000000f2663300000000000054240cc000000000002e51bc800000000000128ca12000000000000149e51800000000000712a77c0000000000029dc180000000000001d85fc90000000000004e90d400000000000008ee6d80000000000019458a400000000000117ae24000000000000fa1217000000000000681d38c00000000000321abae000000000001265b8a000000000000f147bf00000000000016dfcfc0000000000032b86880000000000008122f90000000000000788720000000000006011940000000000003403c2e000000000000513a880000000000006759fd8000000000006f38b54000000000003fff5ee000000000001391d99000000000000e9cff30000000000001c7b1a8000000000001fe5876000000000000f5d7670000000000000306dd8000000000001cb00000000000000004b43f2000000000000d7d0cd000000000000f856e40000000000000f469a80000000000026a84ea00000000000005ecc1000000000000876a998000000000007a1fa3c00000000000229e10c000000000001b260fb000000000000a26e3b000000000000696bdd4000000000001d4656800000000000171a69a0000000000002d50828000000000005fc24f80000000000009695960000000000011e639800000000000081d15000000000000008316b8000000000000cdea72000000000001af50b90000000000006560ff8000000000003a4d9ec0000000000024e0ff20000000000007e48b6000000000000b8e12f80000000000048d50840000000000005a7450000000000000ebc0ba000000000000fc571f0000000000007688fd80000000000007511fa000000000001d8947b00000000000048d7e50000000000004d69b80000000000002210cd000000000000188ffef00000000000006258e00000000000012e4044000000000000d1f128000000000001ac0ac70000000000001cb92780000000000070acdc000000000000327e5440000000000008231910000000000006a47918000000000005d9719000000000000319127e0000000000007a77e800000000000099d20d80000000000046f97640000000000002564600000000000005ac67e0000000000007664528000000000001a7fe94000000000003736cd6000000000000ed29b40000000000007ed72e0000000000000b4a0e80000000000019829e2000000000000da7916000000000000d24e3500000000000077a565c0000000000021a3f4e0000000000011f5eb900000000000083c39b0000000000000d2e1480000000000022c706800000000000028b54a0000000000004fb3b78000000000001a6eef400000000000149eb640000000000019b7a99000000000000f6421c00000000000031cf6200000000000014e47be000000000000b2ef2f00000000000030d1ac0000000000002acd5b0000000000003dc6760000000000001fbabf6000000000000b3c4850000000000001f2b4cc0000000000007760ec000000000000135ed8000000000000a3f22980000000000067c9a980000000000011306b80000000000016dbeca000000000000aa900600000000000019618f00000000000027e0c3e0000000000008dbb7d00000000000016a176800000000000772237c0000000000018f20520000000000008521ad0000000000002fe4c880000000000026a9144000000000003dda168000000000000878964000000000000e098240000000000004924694000000000002f64f22000000000000d87fe700000000000065c13e00000000000031d4ab4000000000000eb705000000000000085dece000000000000461ced000000000000536ba900000000000008971460000000000009ff368000000000000fdd920800000000000714da40000000000001b7225000000000000044edd4000000000000e8ca998000000000000982b080000000000005893a8000000000000810925000000000000afbc9d8000000000003c584fc00000000000058a78c00000000000115da98000000000000717ff180000000000019c55ac00000000000065118a000000000001b3dea900000000000070d19b00000000000075e5eb0000000000002274a9a000000000001f1843a000000000000119ac700000000000021f5ee80000000000011db58e000000000001169af10000000000000023420000000000001ad286c000000000001c8117e000000000000b59cc90000000000007200ad0000000000004d89444000000000002e0f25a0000000000017fe08a000000000000a0f5728000000000005b94f4c000000000002083e4c000000000000975682000000000000f3a87c00000000000040a20cc000000000000b292a2000000000001fda6b800000000000035e98c8000000000003cc5368000000000002b5db2600000000000000d8110000000000003289880000000000006b5d0fc000000000002dfcf42000000000000db4440000000000000baa8278000000000004924594000000000003c644ac00000000000173cf36000000000000ea8bec800000000000283e0f0000000000003bb800c0000000000000f0c50000000000000d61ce180000000000040826d4000000000001c0c22c000000000000f8c5d4
  | 9 => 0x800000000000000001c0000000000000000550000000000000000f50000000000000002c04000000000000007e5a000000000000016ab50000000000000411510000000000000badff800000000000218a9e60000000000000566210000000000004bcde680000000000030ff184000000000000814432000000000001153462000000000000ce48a600000000000000bf2f40000000000036164ba0000000000018c379b00000000000013d3748000000000007bee97c0000000000000615280000000000007e8d87000000000000d134f600000000000024ac47400000000000239936c0000000000019524de00000000000056298d8000000000004fec5dc0000000000008388fe000000000001a4953d000000000000852b5a000000000000304cda0000000000000a665a2000000000001dcab2200000000000050d6b58000000000006897d24000000000003e496780000000000014461280000000000002353f500000000000012d4e4c0000000000030a753e000000000000473ed600000000000029991a0000000000005c19bac0000000000034ba3f200000000000045b25100000000000010c8788000000000005b5a5a8000000000001479962000000000000c6c2cf0000000000009b0a4c0000000000002a93b18000000000003bb943800000000000129a3300000000000004bfc770000000000003c990ac0000000000031e5f2a000000000000e6b6cd0000000000008548f70000000000005c8c5e800000000000201d2f00000000000005a585e0000000000009698f500000000000069588ac000000000000cdf304000000000001d9c5e200000000000099df3500000000000065af2ac000000000002138c3800000000000093653f00000000000009ce0f800000000000023814400000000000125ead40000000000016a4de4000000000000d7e233800000000000119e0d0000000000001fed082000000000001e859af0000000000002edbf18000000000006509c30000000000003ccbee2000000000001347738000000000000019bd98000000000002645b94000000000003ce69b80000000000014d6848000000000000261cf780000000000017aed50000000000001eab0ae000000000001e4cbb400000000000029e95c8000000000005e403500000000000006a5288000000000000ea1dac000000000000d780f580000000000009d2cc4000000000002ae3c700000000000016bf1e300000000000005db038000000000005d75b4c000000000002f5da98000000000000b63fb9000000000000aa2d96000000000000158d5e40000000000037644bc000000000000ddc9eb000000000000bdf6280000000000003586300000000000000a731dc00000000000100d4910000000000006c047c0000000000002852c740000000000031e2e160000000000018f3a500000000000003ff28f000000000000169af740000000000002bd7e40000000000013a5cff00000000000063f3a680000000000074c9ac80000000000023b9e90000000000001932ce5000000000000b685970000000000000c3e8ac000000000003a1b280000000000001f0e4a80000000000002d6da9800000000000042bc7c00000000000110263600000000000165f2d1000000000000ad879c000000000000205fe0000000000000356406a000000000000e4a0780000000000004c00ab000000000000765a65c000000000000d2b306000000000001326027000000000000fc86bf0000000000005ce7dec00000000000337b09c00000000000144ab0e0000000000004d896a0000000000007c1c0f400000000000294b6fa0000000000017ab911000000000000896d4b0000000000001513ec4000000000003e1883a0000000000017df2ff0000000000000ebb3f0000000000001d363640000000000008106d6000000000001a824e0000000000000a8cd6d0000000000001b67c3c00000000000358ad9a000000000000885335000000000000497f5800000000000065dba1c0000000000023a443e000000000000fa1e4b000000000000b2bd0a80000000000024b0cec00000000000043b92a00000000000085ba820000000000004f103680000000000045689e800000000000095e67a00000000000109c1c900000000000040fd84000000000000066fe800000000000029f827c000000000001157eb60000000000003f3c42800000000000658f788000000000001974fc000000000000027c9ae000000000000ce7b7300000000000079c79040000000000037971c800000000000149ebd6000000000000c0610100000000000029ab7ec0000000000022c8132000000000001ebca6e000000000000745c6f80000000000071ed57800000000000125361a0000000000013a1f1f0000000000005b7bf6800000000000568d260000000000002b7128a0000000000018e6ca10000000000005457f7800000000000485fbe00000000000014f2dea0000000000003d93b6000000000000cbf2878000000000002a4cb74000000000001282c780000000000016bab7b0000000000000122188000000000005e36660000000000001c5d262000000000000cb56320000000000008b231f800000000000241bc7c000000000002b9134a00000000000071e617
  | 10 => 0x3000000000000000008800000000000000018c000000000000000476000000000000000cd20000000000000024da0000000000000069ef00000000000001308aa00000000000036b9d90000000000009d5dcf8000000000004490e8c0000000000015ac7ae00000000000004f5200000000000003d7dec800000000000075d0c00000000000005368c60000000000004d951e0000000000000cc43c8000000000005f800f40000000000024617c80000000000000e96c30000000000007233f180000000000012046c00000000000001591fa000000000000d99286000000000000503b79800000000000584a1e40000000000000e4bb8000000000001a2b90a0000000000000a7a4c8000000000001844408000000000002a6851a00000000000036a7760000000000009758be8000000000005258d1800000000000299978a000000000000f8b5a500000000000086245b000000000000339096c00000000000114d7ec0000000000002beab7000000000000d9f9680000000000006aea9f800000000000113cea0000000000001553a40000000000000610fdb0000000000000f3bb34000000000002e78088000000000001682208000000000000688456800000000000593afd000000000000034beb6000000000000525912000000000000312001800000000000740eef40000000000011abc720000000000017d870400000000000084c66d8000000000002d0588800000000000011dcaa0000000000016834c1000000000000cd51b780000000000003072440000000000016982a0000000000001d4aa9c000000000000fd7b0680000000000012359e4000000000001097aec0000000000016eabf10000000000006171710000000000004e57b28000000000000c50d3c00000000000110451e0000000000000ad0db0000000000002e8321000000000000008ed1a000000000001528a6c00000000000055ac7f800000000000530c348000000000000c003160000000000002c37c6000000000000083ed0800000000000287fc9000000000000388c51400000000000139aaae000000000000db3f4d00000000000000b7cd0000000000000ad885600000000000059b41c000000000000c4749780000000000012667dc00000000000399e41c000000000001b3f36a000000000000e0f63080000000000043e3f440000000000034d5814000000000000779a8800000000000056d1310000000000006286a40000000000000b47f98000000000000bada4400000000000072e1368000000000006779b9c000000000002891a700000000000005cb81b0000000000000386928000000000003ccbb18000000000000a0f77a000000000000b831db0000000000005728a60000000000001d6b0200000000000026780a40000000000003cc20d000000000000db33868000000000001c0b2380000000000029c754c00000000000109ee1200000000000025eb0d80000000000072dc7dc00000000000037174800000000000095bb3a0000000000002813b80000000000001cb11cc0000000000039db98800000000000133f63e000000000000ea72a180000000000025dd9f800000000000126ff500000000000018a514400000000000019cc7f000000000000164060400000000000195fac0000000000001a13cfb0000000000004d74a7800000000000181c084000000000001bd995e000000000001b135b5000000000000554b858000000000003530ba8000000000000b1b1480000000000013742f600000000000099ce0980000000000056b5ce400000000000367a4000000000000010412db0000000000009c301d000000000000680ad1c0000000000021c8e7c00000000000030cd6700000000000008f77d80000000000010325dc00000000000244d0520000000000019a3434000000000000b271310000000000004b2278c000000000003776d4c0000000000018c5fac000000000000c2fb008000000000003efe170000000000000a7e75800000000000018d547000000000000768de70000000000006a6fb3c000000000001b2d05e00000000000157257b0000000000009803af00000000000041be2b000000000000230a82e0000000000000a457b00000000000061623200000000000001a58c8000000000002c5e096000000000001ec10810000000000003adc990000000000006bd0724000000000000f5c9500000000000012b755800000000000023a2ce0000000000003a24b54000000000002fff9e8000000000001595c89000000000000941c65000000000000257676400000000000112e5a20000000000004ac5be00000000000038d1228000000000001072e080000000000007529dc000000000001904ac100000000000079a4438000000000000417c880000000000032052c40000000000007a380200000000000070711580000000000024ec7cc00000000000115127a000000000000197b78000000000000aba26c000000000000799d6300000000000022c5b2e0000000000011cdbd1
  | 11 => 0xc0000000000000000280000000000000000750000000000000001508000000000000003c8800000000000000ae2e00000000000001f54100000000000005a2a80000000000001038860000000000002eb1c8800000000000066e87600000000000030ff0b00000000000028e2e90000000000001b1be2800000000000022446a0000000000002b520200000000000021723b000000000000162a37c0000000000016a893f0000000000003cec4480000000000039bad8c0000000000026541d0000000000001b5e3ab00000000000014af760000000000002b55288000000000000695f1c000000000001d8411000000000000086092980000000000031ba2640000000000012963ca0000000000013ac72b00000000000066955880000000000003128f4000000000002d63848000000000001d2b3280000000000001f313b0000000000002a4cb9000000000000118b86e000000000000f033a40000000000008ec68f000000000000227812c00000000000022a25a000000000001a49a150000000000006239a9800000000000205eab4000000000003d3b7d000000000000183bf7e000000000000afd7900000000000000caf5840000000000039c49700000000000016758930000000000001ad2610000000000007095e9400000000000127c3f40000000000006bee40000000000000fb51a5000000000000148ffbc000000000002e939de000000000001f228100000000000008756708000000000000ae12c000000000000083f58400000000000114ffd80000000000009104498000000000000d196000000000000016456dc000000000000c5eb650000000000006222bd8000000000001f9fc50000000000002895fc80000000000015296f4000000000000e96c0d800000000000677740c0000000000030389100000000000019f84910000000000000eb60800000000000055b6c4c000000000003375e30000000000000d94eb50000000000002259130000000000006785f40000000000001bf8d78000000000000ac4d130000000000002306dd0000000000001ce45ec000000000000464a62000000000001c34ba20000000000001f305200000000000058cff3800000000000177c596000000000001d3d32e0000000000004696a700000000000032da9f40000000000021e424a00000000000072def400000000000001840d0000000000006db1774000000000000527464000000000001c0383e0000000000007230b68000000000004992cdc000000000001ab706000000000000181df4b00000000000086aa5f00000000000057112b8000000000001970998000000000001dbf55d0000000000008bbe17000000000000417ff54000000000002d0d8ce000000000000a86d14000000000000885e158000000000006e89ee800000000000125b40600000000000058a8e9000000000000009c9b0000000000003ca4a0c000000000002324732000000000000466c6b0000000000007432b28000000000001963be80000000000025332460000000000003bdef2000000000000f56f0980000000000057a34e8000000000002c05cfa00000000000139b688000000000000518c6d00000000000070c7d900000000000008c28d80000000000006883b1000000000000b6f8d4000000000000656ae08000000000003e5dfea000000000001c46ea60000000000003f3c488000000000005fc2eec000000000001f08020000000000000480def000000000000b648a30000000000001c6f62c000000000001af7fcc000000000000cc8155000000000000e860ab0000000000001a5ca48000000000000ec80bc00000000000178b134000000000000fcff758000000000001a7065c000000000003b68b64000000000000250ef40000000000005bfe138000000000004ab466c00000000000081d848000000000000c122600000000000006a4da380000000000076a2ae8000000000000af60be000000000001f40abc0000000000007e52a78000000000007e2fbfc000000000003a89da4000000000001505c3a000000000000641d3080000000000072b4510000000000000512d30000000000001e6d6710000000000008e9e2c0000000000006d13f90000000000002c2c730000000000000c71f51000000000000553db40000000000003de81d4000000000003f172ae0000000000013f8622000000000000febf3b8000000000005794070000000000003d1cf3c00000000000097eb7100000000000023dbd2000000000000127efb4000000000002bf22b8000000000001644b3f00000000000052afed000000000000651445c0000000000000d9bfa0000000000015ae8ff000000000000afb94c0000000000005c68ae40000000000022a7c5c0000000000014ca149
  | 12 => 0x400000000000000000c000000000000000022c00000000000000064400000000000000120e0000000000000034010000000000000095cd80000000000001af8f40000000000004db5e0000000000000dfe93b00000000000005389a400000000000036c10c000000000000efe8c20000000000006480a10000000000004899a30000000000001f18d1c0000000000018ee219000000000000057f48800000000000716858c000000000002f8848400000000000020460d0000000000001be9cd8000000000004bda87c000000000002cb04bc0000000000017f74ce000000000000d9f7cd8000000000006bfa65800000000000302e66200000000000176475b00000000000081c8ae8000000000004068ed00000000000026f951c000000000001c9ebb30000000000005784380000000000000e145a000000000000145faba000000000000118211000000000000e73d1b0000000000007938140000000000003ee0b8a000000000001334dea00000000000046cfd88000000000006210fe00000000000008f95c800000000000129a602000000000000c1db0000000000000053f2a0800000000000380e3b8000000000000bc0f5a000000000000c7db160000000000002d059d8000000000003d077c60000000000007025740000000000000f81b48000000000007b8d7cc000000000003f0c2c4000000000001864a1e0000000000001e97698000000000006b94d78000000000002397bb40000000000019e2b4e0000000000006594f30000000000000a7aeb40000000000009f7058000000000001109155000000000000bad7f380000000000005558c0000000000001adcebe000000000000da588e0000000000006523a480000000000019a37ac0000000000020b87aa00000000000070477c00000000000069529c8000000000002f626ac00000000000346f3cc00000000000137ed05000000000000226ce300000000000049d81dc0000000000026a5e72000000000001f050cc0000000000001ebca38000000000005f673600000000000002030f0000000000001f19d560000000000005dc1d3800000000000088586000000000000015df52000000000000b7b322000000000000b543898000000000001af5dc000000000000024b308000000000000e68b97000000000000ace2a3000000000000722badc0000000000010fd1b4000000000001010ae40000000000001d52ae8000000000004bdfcb00000000000017fd49a0000000000018a101400000000000001040180000000000040671fc000000000002a4100a000000000001c5acf2000000000000ce06bf8000000000007f03514000000000003c172f40000000000007e6c4d0000000000009d23b20000000000001460158000000000001d4e3fc000000000001ddac2b00000000000080aa2c8000000000007a96fe800000000000326293200000000000025899900000000000051c6c3800000000000471a424000000000002a774a0000000000001338b960000000000005d01d40000000000001a8ac9c0000000000035951820000000000001383c9000000000000aa4cc10000000000007dab7f400000000000089c65400000000000011c9a10000000000006904e40000000000000dffcd0000000000000482b7200000000000011e65e0000000000006b4634000000000000388d4e000000000000327d60c0000000000018be5e5000000000000f5993280000000000071f12080000000000036918b60000000000006fa318000000000000366b83000000000000720d93c000000000000839130000000000001de390900000000000071311680000000000055c5c4c000000000002425138000000000001265032000000000000b4e6720000000000003b21cbc00000000000309cf5a00000000000158e0cd0000000000000b62b30000000000007a44164000000000001e4fa8a00000000000034b071000000000000eaf7b7800000000000448bfbc0000000000001b23fa000000000000214000000000000000eb551500000000000021edda40000000000010f2578000000000001b2e657000000000000ced8370000000000007f7d4c40000000000026598860000000000005a72d0000000000000f6909b800000000000554b5cc00000000000326199c0000000000004bad4d00000000000060368a8000000000001aa1ca400000000000254674a00000000000005ae81000000000000335a1500000000000017e2598000000000000a6db54000000000000060863
  | 13 => 0x1400000000000000003a0000000000000000a70000000000000001e280000000000000056f400000000000000fab000000000000002d2bd0000000000000823d180000000000017788cc0000000000003ae8bc00000000000032f5750000000000002ed4bd0000000000007a3028400000000000358f250000000000001f6434a0000000000009a9bf2000000000000220e0900000000000014e191e000000000001e19c02000000000000db5d5d0000000000002714f080000000000004864a40000000000001662ba000000000000c6c6908000000000002c02c9c00000000000012008a000000000000bf2844000000000000f2850d8000000000000a36eb800000000000151af02000000000001085b810000000000004f447b80000000000066e73fc0000000000031413220000000000009bfeb10000000000006f41a40000000000005cfbfac000000000002199d1600000000000042711b000000000000447be9800000000000677ead80000000000034ea6ba0000000000005f623a0000000000004ba6990000000000002e4519c000000000001b299f00000000000011b35eb000000000000c37435800000000000230ef500000000000037339a0000000000000532bc000000000000060af860000000000002829e300000000000011062e60000000000014b2fc1000000000000dfcd2980000000000066ee1f800000000000252dc00000000000001dd593e000000000000575cca0000000000001481e140000000000013da144000000000000ede27f000000000000242772000000000000520a4800000000000005bc22a000000000000b45f640000000000005a5cf10000000000004bbde4c000000000001239b1a000000000000d7fdb900000000000074d76400000000000021ca1ac00000000000319603a000000000001c9727300000000000092ab6c00000000000066e179c0000000000034377ec000000000000778001000000000000e55fc0800000000000249254400000000000261e1b6000000000001a52105000000000000ba77698000000000007ae8d8000000000000296e3900000000000000eaec7000000000000b1fa5c80000000000047c94880000000000036116e6000000000000d204bf00000000000087fc8e80000000000008861fc00000000000036a3860000000000000130dd000000000000f198cd8000000000002cb58580000000000008cf6e0000000000001a899c70000000000000fa3698000000000002501254000000000003556b9c00000000000011eb72000000000000dde75d000000000000396da5c000000000003cfe3be00000000000080eddd00000000000044068c00000000000073711f4000000000003abfda80000000000018f4497000000000000194199800000000000033e5e80000000000007d6db0000000000001ca3968000000000000dae1d28000000000004fbfc500000000000029379920000000000013c97a4000000000000c769fc80000000000010161e000000000000093fdee00000000000185c86500000000000090ca3b8000000000001b705a800000000000097d81e000000000000caa1810000000000008f26708000000000004afd8ec0000000000030df27c00000000000079c72d000000000000ee94c3000000000000397c574000000000000f6f3c40000000000009fbab0000000000000fcbaeb0000000000002c9f7c80000000000001af7d40000000000000958b8000000000000cee3558000000000005266864000000000001b98de40000000000010bf74c000000000000f1325080000000000041e7ef400000000000016f312000000000000368992000000000000344b41800000000000024d860000000000001bdbf60000000000001ef602900000000000004812300000000000014b015c0000000000012b391800000000000000700e000000000000389b190000000000006317ccc00000000000337912400000000000183ae97000000000000c20b9e00000000000032e874c00000000000208da2200000000000121492f0000000000007ee6660000000000002797cec00000000000374fc160000000000000bee5f000000000000768039800000000000738d4cc00000000000205c3da0000000000019ffbfc
  | 14 => 0x20000000000000000060000000000000000118000000000000000328000000000000000924000000000000001a62000000000000004c1f00000000000000db9e4000000000000279a8600000000000072464900000000000049c183000000000000379eb1c000000000003a637e200000000000169d015000000000000f2aa078000000000001d9c7ec0000000000009275a0000000000000f23c1f000000000000c0ac1680000000000058ee5dc000000000000bb4fca000000000000cc74c500000000000072fabe8000000000003938b900000000000007c339a000000000000350ce2000000000000276196800000000000711ba1400000000000034e67e00000000000163c0dd0000000000009d263e80000000000023b403c000000000001c149a40000000000012bff45000000000000d1335280000000000045a7f380000000000036f776a0000000000006ab2ec00000000000025934000000000000057abe0c0000000000011a6bd400000000000029d2d30000000000006fba618000000000002b7bf0c00000000000105c516000000000001ed7ff800000000000027033b8000000000006fe8740000000000002c5dfaa000000000000605879000000000000b50dff0000000000003bfe1d80000000000015c7aec000000000000b36d890000000000009582290000000000001c962100000000000002f3d940000000000015c073300000000000073492400000000000073a228c0000000000010bfd84000000000000d653dc00000000000058fb9a00000000000002ce1680000000000039d9e1c000000000000a889d8000000000000f481b280000000000002dcb040000000000005e5df000000000000064c145000000000000d794bd8000000000006066f8c00000000000317cd42000000000000d719c900000000000076d82880000000000005b48e80000000000024ca5c8000000000001d15b1d00000000000016d25400000000000024432c4000000000003faeb16000000000000ef76e3000000000000d882c000000000000024c4ec800000000000160d4a6000000000000c704a1000000000000fe901b0000000000002c8f248000000000001b9b07800000000000038fb930000000000004e6d2c800000000000793f210000000000001b3c77a000000000001f31f4e0000000000006e0bac800000000000432af18000000000001dcf14e000000000001715f62000000000000d998078000000000000d45c700000000000005991f0000000000001569eef0000000000009a20f40000000000006f26b70000000000001a7b5da00000000000165a2b000000000000052c17800000000000047e9e54000000000002946e680000000000015e69c4000000000000517a3380000000000001b617c000000000001ca503e0000000000013c1e7b000000000000478ad30000000000000bbbbb4000000000003bd1d460000000000002b95fa000000000000ca717e0000000000005962f60000000000002d09ae6000000000000e6f5450000000000004087f40000000000003f3b95c000000000001383338000000000000ec1fc10000000000009f04fc00000000000069fd11c0000000000039428aa000000000000abec7100000000000072cf488000000000005ef3f50000000000003435d8c00000000000128f7770000000000007b2294800000000000589e79c00000000000036ff9c000000000000fe1e77000000000000ae60ed0000000000006a2e1f40000000000029eadfa00000000000139cc22000000000000c9f16f000000000000441309c0000000000000ab06a000000000001bd1b220000000000007e5a090000000000007a325ac000000000000acc8bc00000000000121ad950000000000009dcddd000000000000438fbc0000000000001dd4c0e0000000000011d582d000000000000a9dfb000000000000007c45c8000000000002f117be000000000001b376e6000000000000bdd85c80000000000014ab9c80000000000036a22da000000000000f22137
  | 15 => 0x800000000000000001c0000000000000000540000000000000000f70000000000000002ca80000000000000080fc00000000000001745a0000000000000432f10000000000000c1f6e000000000000230053c00000000000251008c0000000000003d3183000000000000ab568b8000000000001a4ca78000000000000761d0000000000000193491500000000000047e399800000000000797fa04000000000002f38646000000000000adc125000000000000922abf8000000000006fc157c000000000000906792000000000000c1c1b300000000000073a2628000000000005d920180000000000035495c000000000000045326f00000000000006286400000000000049bf1d000000000000278d22e000000000000da33800000000000000ab7328000000000007ccc3c80000000000010ece980000000000019cc1910000000000002439f8800000000000233ae3c000000000003b6c1380000000000017b4343000000000000fe49bd80000000000046762cc000000000001b0ab16000000000000c8be2800000000000065467c0000000000003266ea0000000000000058606000000000000541a360000000000000c2b2300000000000023cc5f000000000000310ff860000000000006ef197000000000000b7391c0000000000005401348000000000001af584a000000000000084cb00000000000001de55100000000000017005f0000000000002054b94000000000001f511c80000000000003846658000000000005a2fb90000000000001b603d80000000000000a848f0000000000001fe1480000000000005c6380c000000000002072ab2000000000000c39a21000000000000d702c18000000000002c1c254000000000003dc3b10000000000001a07a170000000000000ae2618000000000006c1b2d40000000000029c7f24000000000001e0edf5000000000000eed04f00000000000060217240000000000005ab4cc00000000000107c64900000000000045755c8000000000007067260000000000003279a380000000000012500d800000000000000138c0000000000003a0d2800000000000024349b2000000000001134c8b0000000000007e6f3900000000000016d500c0000000000000825e00000000000016e59c0000000000000e339a28000000000002ef358c000000000003a7cc0600000000000049c89100000000000035a8510000000000007de8fd000000000000377a582000000000001d940e9000000000000d495a900000000000000083f400000000000343be72000000000000ea69e500000000000099f65e000000000000026562400000000000062ad6e000000000000e9a6ab0000000000007466a30000000000001444cf0000000000002d13466000000000001cb87d8000000000000a2bb7a000000000000005e48400000000000103e550000000000000c30042000000000000e6161f000000000000010f71c0000000000039bf47e00000000000004263c000000000000b1c6808000000000005684ecc000000000002debcec0000000000016c019b000000000000a422c880000000000066c0b700000000000008a1ca60000000000006f90d3000000000000946e4f80000000000044186ac0000000000011e8d48000000000000e2d9b60000000000002ae2b580000000000028fbaf8000000000000d943d40000000000003b822a000000000000027d700000000000004511164000000000000793f6800000000000146e960000000000000693198000000000000448175c000000000002ef84da0000000000018dd50800000000000015724400000000000064dc45c0000000000005efa820000000000019657fb000000000000242c2380000000000037b82840000000000026e1c80000000000001b03c94
  | 16 => 0x200000000000000000900000000000000001a00000000000000004c0000000000000000dba0000000000000027a5000000000000007284000000000000014ac780000000000003bb824000000000000ac846a000000000000f264b38000000000001fe7a88000000000000039ec000000000000147815a000000000000d5fa4c00000000000078f8978000000000001a9a8f8000000000000412f92000000000000f20977800000000000147e89000000000000134c3340000000000011139ea0000000000002e95ed800000000000413b43c0000000000027f2d92000000000001a1378900000000000007a2350000000000000f0d5e0000000000001a813660000000000010b05200000000000003f1074800000000000716e13c00000000000384d7ce000000000000c04bac000000000000fe8cf900000000000017f9cfc000000000000862a9a0000000000013393630000000000009cd47d8000000000003c78df8000000000003ea15120000000000014157160000000000001c473580000000000073a751c000000000000dc4f3a000000000000ed24a8000000000000c80e5380000000000013f4d6c000000000001cf246c000000000000fcbfc2000000000000e01ad18000000000002cda0b4000000000002597336000000000000d60411000000000000385e038000000000000ff0eec00000000000082c25a000000000000cb5cca000000000000ae0ffd8000000000003719a1c0000000000031826860000000000002ccda9000000000000473ca70000000000001c7f2f00000000000032b7a0e0000000000009cdfd40000000000008f3dd1800000000000583fe8c000000000000d3e3100000000000006efaa80000000000006a01a800000000000007f9f2c00000000000042633600000000000176ab0b0000000000000eef1e800000000000683c31800000000000222f94e000000000000495649000000000000f61f950000000000002730ca8000000000000bd3f180000000000000eec23000000000000af64be80000000000077ad658000000000001330098000000000001997c56000000000000ee6f878000000000002b99a540000000000002471d00000000000004674270000000000009379fb800000000000472acfc000000000002605aec000000000001b709f20000000000001f85350000000000000c518a8000000000002812898000000000000bfcbd9000000000000c3e33e00000000000044de320000000000002c1982e000000000000e298bb0000000000004d73238000000000003ee8938000000000003befa3a000000000000919ff700000000000034b6ad80000000000012dc4a8000000000002d5c7e400000000000192412d000000000000daec748000000000002a2e19800000000000227ad4600000000000157d85a0000000000006357ec800000000000587411c00000000000342e9260000000000007a8c6500000000000052a8220000000000003d1b29c000000000002ecac00000000000000dc24320000000000002dfb6880000000000028b1d8c0000000000012dd7a2000000000001b3ba390000000000000ded900000000000002fa381800000000000193fafc0000000000019df0bd00000000000036b5fd8000000000002be2f6800000000000372fee800000000000080640b00000000000078bf9400000000000043ec1a00000000000027eff2c0000000000008a45ec00000000000046097e0000000000006ed7be4000000000001428f6c000000000001f2a5b2
  | 17 => 0x800000000000000002c00000000000000008200000000000000017700000000000000043d000000000000000c40400000000000002367c00000000000006651c000000000000127b5a000000000000356a8b8000000000001a63eda000000000001e424500000000000009f33168000000000000e04c600000000000039510a600000000000161b9520000000000000a5c598000000000006f8cac400000000000365f144000000000000de3640000000000000b6108e80000000000060add48000000000002f0d3880000000000019a9a0e000000000000425d64000000000000245eab8000000000002357c72000000000001898ed10000000000006fc3ec8000000000001a22a6c000000000002abb57e00000000000150ce470000000000007e8a258000000000003f5aeec0000000000016177440000000000010a5e940000000000009c4dc480000000000039fa64000000000000015306c000000000000b16e37000000000000dc727800000000000020c87d80000000000018912b20000000000016e29c6000000000000b528378000000000004dc7f18000000000003e9533e000000000000d65b9800000000000020ae33800000000000336ec1c0000000000011c61a60000000000007b5031000000000000968d7f0000000000007e8f5780000000000027c40c600000000000137fdc3000000000000974f140000000000006bf7edc000000000001c77576000000000000045b3700000000000022a10b00000000000017607f4000000000002713ace000000000000260647000000000000e0be89000000000000013c5e40000000000016a59a800000000000026933e000000000000fded528000000000003e93918000000000000d415340000000000006c201300000000000098fd6680000000000004e24840000000000006d62760000000000013b20b50000000000008a80bc8000000000006a50a64000000000001e659ca000000000001b0d626000000000000e39d128000000000003de4924000000000001ab491c000000000001f7acfb0000000000001501cb80000000000043b0314000000000003e45e80000000000000903bd3000000000000bddec48000000000000217dd0000000000002fe54c000000000000142be7300000000000016b9df00000000000050e3d0c000000000001a6e2800000000000001a82f4000000000000be94260000000000003bf60c00000000000033b61f2000000000000f9248b000000000000ad08dc0000000000005779cf400000000000221f3ce000000000001fd4a60000000000000f15e2a80000000000052b550c000000000003dd9b120000000000009d0d96000000000000c6600600000000000051f7180000000000001529f0e000000000001e9980c000000000000798a300000000000004785c4c000000000000babe88000000000001c789c90000000000001b1e928000000000007d5caec0000000000000979ba000000000001d0ce5c0000000000008245dd80000000000011cf188000000000002918306000000000000624bc2000000000000b139f18000000000005650544000000000000471474000000000001ef02cd0000000000006d72b70000000000007f0d0dc000000000000be5d280000000000017c0849
  | 18 => 0x400000000000000000d000000000000000028000000000000000074800000000000000150c000000000000003cdd00000000000000aff800000000000001fcc300000000000005beffe00000000000109d51e00000000000000ac160000000000002ec1964000000000001bc33a4000000000001c872d8000000000000e80eb980000000000050175240000000000022fda1600000000000096c29800000000000087452080000000000060fe3bc00000000000351b86a000000000000ebae0800000000000024bd6080000000000013aa5d40000000000020d24c2000000000000223c02000000000000b604ee800000000000103c3f4000000000000b63612000000000001bceea70000000000009b871c800000000000210a830000000000003329782000000000000129d77000000000000a5166b00000000000013e39a4000000000000f0b902000000000001fc7210000000000000da7ace00000000000025d54100000000000010169200000000000003e53ad000000000000a3330d0000000000005a5f3fc000000000001fb50c00000000000008333a10000000000001cdd2680000000000069f7a3c00000000000144cc620000000000003991a6000000000000dbfd7f00000000000009bccc000000000000000ee6600000000000194ba5d0000000000002e2b088000000000001f456140000000000021a053a000000000001620d8a000000000000a227128000000000004853010000000000003913c1000000000000028cb260000000000001ddd8300000000000013a8900000000000001f07f1800000000000013926e00000000000041469b8000000000003bc52b40000000000017ea782000000000000b9a840000000000000895e990000000000002037dcc0000000000018802c00000000000015dc760000000000000c6468280000000000041decd400000000000329b5fe000000000000530bf4000000000000f7b30000000000000006fdb9400000000000339ebbe0000000000000409ae0000000000008197be8000000000005d7f6280000000000030693220000000000011aa54f0000000000002b9b1b0000000000006b25de00000000000030a201a00000000000129a36700000000000014734580000000000008e8bf4000000000000323b48000000000001c61acc00000000000007105280000000000035cfd5c000000000003dc9d660000000000012b877b0000000000005ad03080000000000071d7508000000000001538dce000000000001f3a0fb000000000000e5671980000000000048b8d58000000000000e6f538000000000001dc12db0000000000009537d98000000000003d666e00000000000026c8d6800000000000089e4b00000000000002f722a0000000000006f6891000000000000051fc2200000000000110590a0000000000002d508b0000000000005050804000000000001a3ed220000000000009813220000000000003897f200000000000066e6228000000000000bd0596000000000000d2a0cc
  | 19 => 0x180000000000000000440000000000000000c800000000000000024400000000000000068f8000000000000012fa8000000000000036e4600000000000009ec4b0000000000001cb3b78000000000005305d300000000000030288c40000000000016ba2390000000000009c52e70000000000006416b2c000000000001357fce0000000000011b877c00000000000086f4a78000000000004a46e14000000000000a8bea20000000000001c9dee0000000000005a87060000000000002fe552c000000000002d0ea5e0000000000009fb1af000000000000031a3c80000000000024ce1ac000000000002500eca000000000001de7c900000000000006a48210000000000003e098180000000000000cc8ba000000000000238e5a000000000000e518d40000000000000bdeaa40000000000005ec3de000000000001a833c000000000000032526f0000000000001d2cd08000000000003915cda00000000000096e7ae0000000000003ee39d800000000000356517400000000000192c2c0000000000000807324000000000000cdb8ff00000000000037965cc000000000003d1b28200000000000180ca410000000000008e0d7580000000000058e870c0000000000016fd8be00000000000117a9190000000000000016418000000000003045170000000000000865044000000000001a667a0000000000000b7e693000000000000735a9600000000000032379a4000000000000c4ead2000000000000af42aa0000000000003339a70000000000003f8ae7c00000000000023ac7c000000000000712f7b8000000000006805fac0000000000025e87320000000000004c70ca0000000000001f08c200000000000073b18d400000000000372653a000000000001675b7900000000000033173d00000000000041fce8c00000000000052a90a000000000000fb25f3000000000000eeb27e00000000000005c1e000000000000016df044000000000001a938b6000000000000a83df900000000000012e509c0000000000014203b4000000000000a81f760000000000000abe0180000000000038513b8000000000002a3441e0000000000012dcdf1000000000000e135cc0000000000006301570000000000001b61e360000000000011e642d0000000000007103250000000000000497fdc000000000002a2b64600000000000090be57000000000000d8547e0000000000000e66acc000000000003422cf8000000000001cc0e6e000000000000a489a980000000000048ed834000000000002381020000000000001a84fd0000000000000f951ad8000000000007471a880000000000037c6542000000000001fbf66a000000000000d66f528000000000004d666a8000000000002ecdefc000000000000d4c5b7
  | 20 => 0x600000000000000001500000000000000003e8000000000000000b580000000000000020da000000000000005f0d000000000000011304000000000000031bbb80000000000008fe73a000000000001a065d4000000000000b4ed538000000000001ecdc70000000000002a673f6000000000001166323000000000000ee998380000000000045c1f4c000000000000fbf196000000000001e4c2df000000000000edcfbd0000000000003f39374000000000003bb6f8a000000000001ca2d6f00000000000039e8770000000000005c65994000000000001d9a15e00000000000189584a000000000000d2503c80000000000075f21ec0000000000021ab8f400000000000147e5d10000000000002fd8ea0000000000004fbfe7c000000000003df6b5c000000000001afde3e000000000000a4827d00000000000068afc1400000000000382e274000000000001da49b3000000000000256da50000000000000cffcec000000000001f1880e0000000000017aaf13000000000000e0a71c0000000000001ade73400000000000063d510000000000001208abc000000000000313f710000000000004d1f868000000000000b8b07000000000000138ff4a000000000000c9c29c800000000000095b7e8000000000003318816000000000000bb3bb300000000000050807d00000000000019a6ccc0000000000020e5070000000000001f38cad0000000000007c1b7e800000000000298ad8c0000000000004e8a620000000000011d464600000000000017f5778000000000003d96aac000000000002c0d6a4000000000000431578000000000000339481800000000000022f570000000000000b7a774000000000000ff0b9e000000000000c8b5bf8000000000000b283c8000000000003b87272000000000000e289c200000000000006f5088000000000000eec2c400000000000304fcf400000000000059c6c00000000000006720a100000000000027103600000000000035113d2000000000001a1b60900000000000085c41a00000000000079c359c00000000000039926c000000000000448110000000000000d1b0a98000000000003214d5c00000000000282f80c000000000000c882f2000000000000f5648a8000000000007e65ce8000000000001204c3c000000000001918eb9000000000000f04add0000000000004b5f9400000000000000456b2000000000000531cca0000000000005c3af58000000000005e8873c0000000000015bdf7000000000000063dba6
  | 21 => 0x2000000000000000006c00000000000000013a000000000000000390000000000000000a50800000000000001ddb400000000000005669e0000000000000fa1c60000000000002d3ee200000000000002f6f0c000000000003b1781200000000000095b6b600000000000089d67f0000000000003e5542c000000000001bb4e100000000000010ab15c0000000000006290580000000000001e64f40000000000001db2d600000000000012acade000000000000b2f041800000000000292c21c00000000000390ce26000000000001234bc6000000000000e104e080000000000045260e0000000000003ec3420000000000001ba3eb200000000000087c78c800000000000279f7d400000000000033a0ba00000000000064352d000000000000fc98d380000000000061ca2a4000000000000871b380000000000019cd3d5000000000000608b2b0000000000002e261180000000000013f04ba000000000001c4024d00000000000047238c8000000000003a2871c000000000002366cd00000000000018b69a9000000000000016a7500000000000066fbf74000000000002d9fd6e000000000000e43e72000000000000d9e9fc000000000000363b9a40000000000035676980000000000014ce783000000000000daa995800000000000388e9cc0000000000000545e6000000000000c6f5c9000000000000dc24f20000000000001432e140000000000017c848c000000000001d40f5a000000000000de1de98000000000000f5930c0000000000005c3e0e0000000000012f8a60000000000000a3dc8d80000000000059b8d880000000000039e76040000000000004fd9bc000000000000eeb5dd8000000000003a04c180000000000000c9b040000000000011dbd960000000000002116298000000000006895b3800000000000038d91a0000000000013bacad000000000000d36bbe8000000000006ff11ac000000000002af04f0000000000001404a28000000000000bc543f00000000000062d96e0000000000002101940000000000000e7cbde000000000000c9c069800000000000712a29c000000000000e17de20000000000006b335a0000000000003543b300000000000035a19e4000000000003d5e5f40000000000003b6228
  | 22 => 0x400000000000000000a00000000000000002200000000000000006300000000000000011f40000000000000033fe00000000000000968700000000000001b3cd00000000000004edbc8000000000000e451840000000000009511270000000000007a16c6000000000000264f3e0000000000003062c6a00000000000072fa1e0000000000009e22b18000000000005e87ce00000000000003606080000000000011edcc5000000000000b30e0c8000000000006865a08000000000002847f9a000000000001a41b34000000000000134bb9000000000000135982400000000000116ede6000000000000e4d00f0000000000006253980000000000001f618900000000000013510380000000000014e6741000000000000d193988000000000002b006d800000000000224dc0c000000000000f2f097000000000000241cac8000000000000d71e2c000000000003b983580000000000000c4ae600000000000033247700000000000045e09d00000000000025dd80800000000000180b08c00000000000083411980000000000011d6900000000000002bc7b5e0000000000012415d500000000000048f40100000000000073912140000000000028fd27e000000000001a2fa1e0000000000007dc2da00000000000056a0bd800000000000302b384000000000001409e6e00000000000000d4fe00000000000014cde7c000000000002ebb5ae0000000000011f4d0e00000000000068cc2000000000000078779880000000000016d620a000000000001b4e7a0000000000000b558f3800000000000233c03c0000000000019801c400000000000060d7b5000000000000cb22c70000000000006d93f8c000000000002dd9ee60000000000014875b6000000000000a9baa20000000000001edcfa80000000000017de01a0000000000004774fa0000000000009d924e8000000000004dabbcc000000000003400cec000000000000b34b4b00000000000009799f800000000000676dd34000000000000425f040000000000006e2e97
  | 23 => 0x100000000000000000380000000000000000ac0000000000000001f40000000000000005ac00000000000000106d000000000000002f91c000000000000089c2600000000000018ef370000000000004836488000000000005123140000000000001db541e000000000001a4fd5600000000000092404a00000000000053eb468000000000000c0118a000000000001f11ad80000000000008237ab80000000000059e856c0000000000038f315a0000000000011562fb000000000000ba417200000000000024ec7dc000000000003d17882000000000000f94409000000000000d808c9000000000000483b408000000000002f6666a000000000001b87b67000000000000c497810000000000004af9718000000000001b19402000000000000b64f1300000000000021d361000000000000223002800000000000213873c000000000000d4786c000000000000c404a280000000000041c563c000000000003899ae6000000000000330fe100000000000093dc128000000000007655c980000000000025b3330000000000000765a310000000000000d95b680000000000005bd970000000000002ecd3ec000000000000c0fd57000000000000caff530000000000005f0a378000000000001ec4a68000000000000703200000000000000fac37c800000000000598aae8000000000000a8278c0000000000014e1115000000000000d0a7de000000000000427a0b0000000000001613344000000000001d99ce0000000000000778f9e00000000000070f6d14000000000003901b44000000000001ccb08f00000000000041e40d000000000000387692c000000000001273fbe0000000000004f2a0400000000000012a5c70000000000005db6798000000000000ccb536000000000000cae384
  | 24 => 0x400000000000000001200000000000000003600000000000000009e8000000000000001cbc00000000000000534200000000000000f12a00000000000002ba9480000000000007e79980000000000016e5f6800000000000025555a000000000000029d9c8000000000004b2d0dc000000000000cbb4920000000000007e5af40000000000002c9f6a8000000000005e6d2f00000000000011d32480000000000019c521b000000000000cb0d4380000000000038bec18000000000002d58c4c000000000000826bca000000000000d1b703800000000000260d138000000000001f7854c0000000000010e4b230000000000000a00648000000000005b03eec000000000001021d5e00000000000036435f00000000000059a2cb80000000000005f5c180000000000038d33f8000000000001dfd01f0000000000008ffd3e800000000000785c054000000000001fbdece00000000000049aeff0000000000009b4c3f80000000000077be600000000000003bbf79000000000000155a7da000000000000de97540000000000003f471080000000000037479ea00000000000155228a000000000000554dcb8000000000000df03000000000000028496fa000000000000f4fbf20000000000005dc48080000000000076accf0000000000002f065da000000000000cf00550000000000004ffdc6000000000000124d3ec00000000000372ac38000000000001ab4363000000000000c5145280000000000048b14840000000000038b0f02000000000001d22a0a
  | 25 => 0x20000000000000000060000000000000000114000000000000000326000000000000000920000000000000001a70800000000000004c9a40000000000000ddf2000000000000028310a000000000000747426800000000000516d9b80000000000011bac9e00000000000111fe910000000000001995a580000000000059eb0980000000000029268a800000000000155e5e1000000000000924eed80000000000031074200000000000037c80ba000000000001e4cadf0000000000003fddcb000000000000623dbc80000000000013b1c32000000000000f5699f000000000000ef5dc58000000000004c9cc1c000000000000d302aa000000000000658f4e00000000000037e7168000000000003119b540000000000037cd73a0000000000015def78000000000000248ea700000000000061b819800000000000338e9c4000000000001c5b644000000000000a16a8f0000000000001bdca000000000000020a8ec4000000000000cfe49f0000000000006043510000000000002557880000000000000453a060000000000017ff684000000000000f493650000000000003e042f800000000000339863a0000000000007c8682000000000000f1624380000000000059265e4000000000000c79e56000000000001db3dc6
  | 26 => 0x800000000000000001e0000000000000000580000000000000001008000000000000002e740000000000000086a4000000000000018630000000000000046ac18000000000000cccf60000000000002518e8c000000000000b8367f0000000000007986630000000000007159e6c0000000000016d344400000000000049878e00000000000059577b80000000000003e7e30000000000001d791fe000000000000143f650000000000000044ca80000000000037b56d0000000000002a787a0000000000001727f0b000000000000ece9bf8000000000003ff97780000000000023c0f3400000000000068ac9400000000000057988a00000000000017ab1ec000000000000a09cc2000000000000f723e6000000000000430ea00000000000006131ca400000000000005e39e000000000001f6cb54000000000000a501160000000000005ee81ec000000000000a6d8900000000000002848dc000000000000f08cec8000000000003fdb8b00000000000027337540000000000014b0880
  | 27 => 0x300000000000000000980000000000000001c000000000000000051c000000000000000ed1000000000000002af2000000000000007c7a8000000000000168ce8000000000000415d5f000000000000bd785280000000000025381f400000000000380f240000000000000718c3e00000000000029859500000000000079c7ed80000000000010a8e62000000000001741ee3000000000000934aab8000000000004dd6c50000000000001cf126e00000000000172cca50000000000000072c48000000000004e12ed8000000000000478f36000000000000cbb3f70000000000008207d680000000000031122940000000000035b7b26000000000001ec30a40000000000004896dc0000000000004f9a528000000000002fef926000000000001021641
  | 28 => 0x100000000000000000300000000000000000900000000000000001a20000000000000004bbc00000000000000db98000000000000027c9d00000000000007359b00000000000014e6ac4000000000003c98a20000000000000faee8c000000000000d5b8978000000000004cdc3f4000000000001d6e1e4000000000000f6ad34000000000000235b4f0000000000005694eec00000000000285a9d40000000000002633940000000000005a4e5800000000000049a07d0000000000001871b5e0000000000006a3eef
  | 29 => 0x500000000000000000f80000000000000002e000000000000000085c00000000000000183f00000000000000464e80000000000000cbdb800000000000024f1b00000000000006b1fef00000000000036a0f380000000000004be1000000000000033f62e2000000000001641f49
  | 30 => 0x800000000000000001c0000000000000000500000000000000000ec
  | _ => 0

private def solid (n p : ℕ) : ℕ :=
  let off := Nat.mul 73 (Nat.sub 303 n)
  let v0 := 0
  let v1 := redM (Nat.add n 1) p (Nat.add (Nat.mul K v0) (Nat.shiftRight (layers 30) off))
  let v2 := redM (Nat.add n 1) p (Nat.add (Nat.mul K v1) (Nat.shiftRight (layers 29) off))
  let v3 := redM (Nat.add n 1) p (Nat.add (Nat.mul K v2) (Nat.shiftRight (layers 28) off))
  let v4 := redM (Nat.add n 1) p (Nat.add (Nat.mul K v3) (Nat.shiftRight (layers 27) off))
  let v5 := redM (Nat.add n 1) p (Nat.add (Nat.mul K v4) (Nat.shiftRight (layers 26) off))
  let v6 := redM (Nat.add n 1) p (Nat.add (Nat.mul K v5) (Nat.shiftRight (layers 25) off))
  let v7 := redM (Nat.add n 1) p (Nat.add (Nat.mul K v6) (Nat.shiftRight (layers 24) off))
  let v8 := redM (Nat.add n 1) p (Nat.add (Nat.mul K v7) (Nat.shiftRight (layers 23) off))
  let v9 := redM (Nat.add n 1) p (Nat.add (Nat.mul K v8) (Nat.shiftRight (layers 22) off))
  let v10 := redM (Nat.add n 1) p (Nat.add (Nat.mul K v9) (Nat.shiftRight (layers 21) off))
  let v11 := redM (Nat.add n 1) p (Nat.add (Nat.mul K v10) (Nat.shiftRight (layers 20) off))
  let v12 := redM (Nat.add n 1) p (Nat.add (Nat.mul K v11) (Nat.shiftRight (layers 19) off))
  let v13 := redM (Nat.add n 1) p (Nat.add (Nat.mul K v12) (Nat.shiftRight (layers 18) off))
  let v14 := redM (Nat.add n 1) p (Nat.add (Nat.mul K v13) (Nat.shiftRight (layers 17) off))
  let v15 := redM (Nat.add n 1) p (Nat.add (Nat.mul K v14) (Nat.shiftRight (layers 16) off))
  let v16 := redM (Nat.add n 1) p (Nat.add (Nat.mul K v15) (Nat.shiftRight (layers 15) off))
  let v17 := redM (Nat.add n 1) p (Nat.add (Nat.mul K v16) (Nat.shiftRight (layers 14) off))
  let v18 := redM (Nat.add n 1) p (Nat.add (Nat.mul K v17) (Nat.shiftRight (layers 13) off))
  let v19 := redM (Nat.add n 1) p (Nat.add (Nat.mul K v18) (Nat.shiftRight (layers 12) off))
  let v20 := redM (Nat.add n 1) p (Nat.add (Nat.mul K v19) (Nat.shiftRight (layers 11) off))
  let v21 := redM (Nat.add n 1) p (Nat.add (Nat.mul K v20) (Nat.shiftRight (layers 10) off))
  let v22 := redM (Nat.add n 1) p (Nat.add (Nat.mul K v21) (Nat.shiftRight (layers 9) off))
  let v23 := redM (Nat.add n 1) p (Nat.add (Nat.mul K v22) (Nat.shiftRight (layers 8) off))
  let v24 := redM (Nat.add n 1) p (Nat.add (Nat.mul K v23) (Nat.shiftRight (layers 7) off))
  let v25 := redM (Nat.add n 1) p (Nat.add (Nat.mul K v24) (Nat.shiftRight (layers 6) off))
  let v26 := redM (Nat.add n 1) p (Nat.add (Nat.mul K v25) (Nat.shiftRight (layers 5) off))
  let v27 := redM (Nat.add n 1) p (Nat.add (Nat.mul K v26) (Nat.shiftRight (layers 4) off))
  let v28 := redM (Nat.add n 1) p (Nat.add (Nat.mul K v27) (Nat.shiftRight (layers 3) off))
  let v29 := redM (Nat.add n 1) p (Nat.add (Nat.mul K v28) (Nat.shiftRight (layers 2) off))
  let v30 := redM (Nat.add n 1) p (Nat.add (Nat.mul K v29) (Nat.shiftRight (layers 1) off))
  let v31 := redM (Nat.add n 1) p (Nat.add (Nat.mul K v30) (Nat.shiftRight (layers 0) off))
  v31

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1200000 in
private lemma solid_eq (n p : ℕ) : solid n p = packScan layers n p 31 := by rfl

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 20000 in
private lemma tabgood : layerCheck layers = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 20000 in
private lemma tabvals : (List.range 304).all
    (fun i => actual layers 31 i == schroderFast (303 - i)) = true := by decide +kernel

private lemma tab {i : ℕ} (hi' : i ≤ 303) : actual layers 31 i = schroder (303 - i) := by
  rw [← schroderFast_eq]
  exact beq_iff_eq.mp (List.all_eq_true.mp tabvals i (List.mem_range.mpr (by omega)))

private def witnessP : ℕ → ℕ
  | 154 => 163
  | 155 => 929
  | 156 => 557
  | 158 => 409
  | 159 => 1279
  | 160 => 157
  | 161 => 433
  | 162 => 179
  | 164 => 2293
  | 165 => 3121
  | 166 => 179
  | 168 => 1013
  | 170 => 283
  | 171 => 2663
  | 172 => 1447
  | 174 => 307
  | 175 => 1861
  | 176 => 5
  | 177 => 1019
  | 178 => 569
  | 180 => 1399
  | 182 => 17
  | 183 => 229
  | 184 => 877
  | 185 => 659
  | 186 => 227
  | 187 => 2953
  | 188 => 101
  | 189 => 313
  | 190 => 557
  | 192 => 2671
  | 194 => 433
  | 195 => 1181
  | 196 => 1129
  | 198 => 1451
  | 200 => 941
  | 201 => 937
  | 202 => 439
  | 203 => 383
  | 204 => 331
  | 205 => 599
  | 206 => 1693
  | 207 => 491
  | 208 => 593
  | 209 => 131
  | 210 => 61
  | 212 => 1181
  | 213 => 271
  | 214 => 5573
  | 215 => 1087
  | 216 => 277
  | 217 => 4337
  | 218 => 3217
  | 219 => 229
  | 220 => 593
  | 221 => 2011
  | 222 => 739
  | 224 => 251
  | 225 => 4019
  | 226 => 1439
  | 228 => 277
  | 230 => 2351
  | 231 => 937
  | 232 => 1009
  | 234 => 2663
  | 235 => 11
  | 236 => 7
  | 237 => 181
  | 238 => 2063
  | 240 => 211
  | 242 => 761
  | 244 => 1181
  | 245 => 2861
  | 246 => 2003
  | 247 => 1997
  | 248 => 1453
  | 249 => 1699
  | 250 => 223
  | 252 => 7019
  | 253 => 2207
  | 254 => 857
  | 255 => 1291
  | 258 => 233
  | 259 => 1789
  | 260 => 2069
  | 261 => 2203
  | 262 => 673
  | 264 => 6229
  | 265 => 2647
  | 266 => 3761
  | 267 => 127
  | 268 => 127
  | 270 => 953
  | 272 => 4093
  | 273 => 593
  | 274 => 1823
  | 275 => 439
  | 276 => 599
  | 278 => 277
  | 279 => 1229
  | 280 => 2269
  | 282 => 617
  | 284 => 1301
  | 285 => 59
  | 286 => 5563
  | 287 => 149
  | 288 => 151
  | 290 => 2161
  | 291 => 4751
  | 292 => 2789
  | 294 => 1151
  | 295 => 73
  | 296 => 12853
  | 297 => 1303
  | 298 => 1013
  | 299 => 937
  | 300 => 1453
  | 301 => 103
  | 302 => 2309
  | 303 => 79
  | _ => 0

private def checkOne (d : ℕ) : Bool :=
  let p := witnessP d
  if isPrimeB p && !Nat.beq p 2 && decide (p < d * (d + 1)) then
    let pf := canonM (d + 1) p (solid d p)
    rabinCheck d p pf
  else
    false

private lemma checkOne_sound {d : ℕ} (hd : 3 < d) (hd' : d ≤ 303) (h : checkOne d = true) :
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
      have : d * (d + 1) ≤ 303 * (303 + 1) := Nat.mul_le_mul hd' (Nat.succ_le_succ hd')
      omega
    have hsolid : solid d p = packScan layers d p 31 := solid_eq d p
    obtain ⟨hgood, hact⟩ := packSpec layers tabgood hd' hp.pos hpb 31 le_rfl
    have hcanon := canonM_spec (m := d + 1) hp hp2 hpb
      (fun i => by have := hgood.1 i; omega) hgood.2
    rw [hsolid] at h
    let pf := canonM (d + 1) p (packScan layers d p 31)
    have hpoly : coded (ZMod p) (d + 1) pf = schroderPoly p d := by
      let : Fact p.Prime := ⟨hp⟩
      ext i
      rw [coded_coeff _ hcanon.1.2]
      by_cases hi' : i ≤ d
      · rw [sch_coeff p d i hi', hcanon.2, hact, tab (by omega), show 303 - (303 - d + i) = d - i by omega]
      · rw [hcanon.1.2 i (by omega), Nat.cast_zero, coeff_eq_zero_of_natDegree_lt (by rw [schroderDegree]; omega)]
    exact ⟨p, hp, hp2, hplt, rabinCheck_sound hd (by omega) hp hp2 hpb hcanon.1 hpoly h⟩
  · rw [if_neg hcond] at h; cases h

private def degs : List ℕ := [154, 155, 156, 158, 159, 160, 161, 162, 164, 165, 166, 168, 170, 171, 172, 174, 175, 176, 177, 178, 180, 182, 183, 184, 185, 186, 187, 188, 189, 190, 192, 194, 195, 196, 198, 200, 201, 202, 203, 204, 205, 206, 207, 208, 209, 210, 212, 213, 214, 215, 216, 217, 218, 219, 220, 221, 222, 224, 225, 226, 228, 230, 231, 232, 234, 235, 236, 237, 238, 240, 242, 244, 245, 246, 247, 248, 249, 250, 252, 253, 254, 255, 258, 259, 260, 261, 262, 264, 265, 266, 267, 268, 270, 272, 273, 274, 275, 276, 278, 279, 280, 282, 284, 285, 286, 287, 288, 290, 291, 292, 294, 295, 296, 297, 298, 299, 300, 301, 302, 303]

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
    (List.range 304).all (fun d => d ≤ 153 || Nat.beq d 12 || isPrimePowB d || degs.contains d) = true := by
  decide +kernel

private lemma mem_degs {d : ℕ} (hlo : 153 < d) (hhi : d ≤ 303) (hnpp : ¬ IsPrimePow d) (h12 : d ≠ 12) :
    d ∈ degs := by
  have h := List.all_eq_true.mp cover_degs d (List.mem_range.mpr (by omega))
  simp only [Bool.or_eq_true, decide_eq_true_eq, Nat.beq_eq, List.contains_iff_mem] at h
  rcases h with ((h1 | h2) | h3) | h4
  · omega
  · exact (h12 h2).elim
  · exact (hnpp (isPrimePow_of_B h3)).elim
  · exact h4

set_option maxHeartbeats 4000000 in
private lemma chk_0 : ([154, 155, 156]).all checkOne = true := by decide +kernel
set_option maxHeartbeats 4000000 in
private lemma chk_1 : ([158, 159, 160]).all checkOne = true := by decide +kernel
set_option maxHeartbeats 4000000 in
private lemma chk_2 : ([161, 162, 164]).all checkOne = true := by decide +kernel
set_option maxHeartbeats 4000000 in
private lemma chk_3 : ([165, 166, 168]).all checkOne = true := by decide +kernel
set_option maxHeartbeats 4000000 in
private lemma chk_4 : ([170, 171, 172]).all checkOne = true := by decide +kernel
set_option maxHeartbeats 4000000 in
private lemma chk_5 : ([174, 175, 176]).all checkOne = true := by decide +kernel
set_option maxHeartbeats 4000000 in
private lemma chk_6 : ([177, 178, 180]).all checkOne = true := by decide +kernel
set_option maxHeartbeats 4000000 in
private lemma chk_7 : ([182, 183, 184]).all checkOne = true := by decide +kernel
set_option maxHeartbeats 4000000 in
private lemma chk_8 : ([185, 186, 187]).all checkOne = true := by decide +kernel
set_option maxHeartbeats 4000000 in
private lemma chk_9 : ([188, 189, 190]).all checkOne = true := by decide +kernel
set_option maxHeartbeats 4000000 in
private lemma chk_10 : ([192, 194, 195]).all checkOne = true := by decide +kernel
set_option maxHeartbeats 4000000 in
private lemma chk_11 : ([196, 198, 200]).all checkOne = true := by decide +kernel
set_option maxHeartbeats 4000000 in
private lemma chk_12 : ([201, 202, 203]).all checkOne = true := by decide +kernel
set_option maxHeartbeats 4000000 in
private lemma chk_13 : ([204, 205, 206]).all checkOne = true := by decide +kernel
set_option maxHeartbeats 4000000 in
private lemma chk_14 : ([207, 208, 209]).all checkOne = true := by decide +kernel
set_option maxHeartbeats 4000000 in
private lemma chk_15 : ([210, 212, 213]).all checkOne = true := by decide +kernel
set_option maxHeartbeats 4000000 in
private lemma chk_16 : ([214, 215, 216]).all checkOne = true := by decide +kernel
set_option maxHeartbeats 4000000 in
private lemma chk_17 : ([217, 218, 219]).all checkOne = true := by decide +kernel
set_option maxHeartbeats 4000000 in
private lemma chk_18 : ([220, 221, 222]).all checkOne = true := by decide +kernel
set_option maxHeartbeats 4000000 in
private lemma chk_19 : ([224, 225, 226]).all checkOne = true := by decide +kernel
set_option maxHeartbeats 4000000 in
private lemma chk_20 : ([228, 230, 231]).all checkOne = true := by decide +kernel
set_option maxHeartbeats 4000000 in
private lemma chk_21 : ([232, 234, 235]).all checkOne = true := by decide +kernel
set_option maxHeartbeats 4000000 in
private lemma chk_22 : ([236, 237, 238]).all checkOne = true := by decide +kernel
set_option maxHeartbeats 4000000 in
private lemma chk_23 : ([240, 242, 244]).all checkOne = true := by decide +kernel
set_option maxHeartbeats 4000000 in
private lemma chk_24 : ([245, 246, 247]).all checkOne = true := by decide +kernel
set_option maxHeartbeats 4000000 in
private lemma chk_25 : ([248, 249, 250]).all checkOne = true := by decide +kernel
set_option maxHeartbeats 4000000 in
private lemma chk_26 : ([252, 253, 254]).all checkOne = true := by decide +kernel
set_option maxHeartbeats 4000000 in
private lemma chk_27 : ([255, 258, 259]).all checkOne = true := by decide +kernel
set_option maxHeartbeats 4000000 in
private lemma chk_28 : ([260, 261, 262]).all checkOne = true := by decide +kernel
set_option maxHeartbeats 4000000 in
private lemma chk_29 : ([264, 265, 266]).all checkOne = true := by decide +kernel
set_option maxHeartbeats 4000000 in
private lemma chk_30 : ([267, 268, 270]).all checkOne = true := by decide +kernel
set_option maxHeartbeats 4000000 in
private lemma chk_31 : ([272, 273, 274]).all checkOne = true := by decide +kernel
set_option maxHeartbeats 4000000 in
private lemma chk_32 : ([275, 276, 278]).all checkOne = true := by decide +kernel
set_option maxHeartbeats 4000000 in
private lemma chk_33 : ([279, 280, 282]).all checkOne = true := by decide +kernel
set_option maxHeartbeats 4000000 in
private lemma chk_34 : ([284, 285, 286]).all checkOne = true := by decide +kernel
set_option maxHeartbeats 4000000 in
private lemma chk_35 : ([287, 288, 290]).all checkOne = true := by decide +kernel
set_option maxHeartbeats 4000000 in
private lemma chk_36 : ([291, 292, 294]).all checkOne = true := by decide +kernel
set_option maxHeartbeats 4000000 in
private lemma chk_37 : ([295, 296, 297]).all checkOne = true := by decide +kernel
set_option maxHeartbeats 4000000 in
private lemma chk_38 : ([298, 299, 300]).all checkOne = true := by decide +kernel
set_option maxHeartbeats 4000000 in
private lemma chk_39 : ([301, 302, 303]).all checkOne = true := by decide +kernel

set_option maxHeartbeats 6000000 in
private lemma all_checked {d : ℕ} (hd : d ∈ degs) : checkOne d = true := by
  simp only [degs, List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact List.all_eq_true.mp chk_0 154 (by simp)
  · exact List.all_eq_true.mp chk_0 155 (by simp)
  · exact List.all_eq_true.mp chk_0 156 (by simp)
  · exact List.all_eq_true.mp chk_1 158 (by simp)
  · exact List.all_eq_true.mp chk_1 159 (by simp)
  · exact List.all_eq_true.mp chk_1 160 (by simp)
  · exact List.all_eq_true.mp chk_2 161 (by simp)
  · exact List.all_eq_true.mp chk_2 162 (by simp)
  · exact List.all_eq_true.mp chk_2 164 (by simp)
  · exact List.all_eq_true.mp chk_3 165 (by simp)
  · exact List.all_eq_true.mp chk_3 166 (by simp)
  · exact List.all_eq_true.mp chk_3 168 (by simp)
  · exact List.all_eq_true.mp chk_4 170 (by simp)
  · exact List.all_eq_true.mp chk_4 171 (by simp)
  · exact List.all_eq_true.mp chk_4 172 (by simp)
  · exact List.all_eq_true.mp chk_5 174 (by simp)
  · exact List.all_eq_true.mp chk_5 175 (by simp)
  · exact List.all_eq_true.mp chk_5 176 (by simp)
  · exact List.all_eq_true.mp chk_6 177 (by simp)
  · exact List.all_eq_true.mp chk_6 178 (by simp)
  · exact List.all_eq_true.mp chk_6 180 (by simp)
  · exact List.all_eq_true.mp chk_7 182 (by simp)
  · exact List.all_eq_true.mp chk_7 183 (by simp)
  · exact List.all_eq_true.mp chk_7 184 (by simp)
  · exact List.all_eq_true.mp chk_8 185 (by simp)
  · exact List.all_eq_true.mp chk_8 186 (by simp)
  · exact List.all_eq_true.mp chk_8 187 (by simp)
  · exact List.all_eq_true.mp chk_9 188 (by simp)
  · exact List.all_eq_true.mp chk_9 189 (by simp)
  · exact List.all_eq_true.mp chk_9 190 (by simp)
  · exact List.all_eq_true.mp chk_10 192 (by simp)
  · exact List.all_eq_true.mp chk_10 194 (by simp)
  · exact List.all_eq_true.mp chk_10 195 (by simp)
  · exact List.all_eq_true.mp chk_11 196 (by simp)
  · exact List.all_eq_true.mp chk_11 198 (by simp)
  · exact List.all_eq_true.mp chk_11 200 (by simp)
  · exact List.all_eq_true.mp chk_12 201 (by simp)
  · exact List.all_eq_true.mp chk_12 202 (by simp)
  · exact List.all_eq_true.mp chk_12 203 (by simp)
  · exact List.all_eq_true.mp chk_13 204 (by simp)
  · exact List.all_eq_true.mp chk_13 205 (by simp)
  · exact List.all_eq_true.mp chk_13 206 (by simp)
  · exact List.all_eq_true.mp chk_14 207 (by simp)
  · exact List.all_eq_true.mp chk_14 208 (by simp)
  · exact List.all_eq_true.mp chk_14 209 (by simp)
  · exact List.all_eq_true.mp chk_15 210 (by simp)
  · exact List.all_eq_true.mp chk_15 212 (by simp)
  · exact List.all_eq_true.mp chk_15 213 (by simp)
  · exact List.all_eq_true.mp chk_16 214 (by simp)
  · exact List.all_eq_true.mp chk_16 215 (by simp)
  · exact List.all_eq_true.mp chk_16 216 (by simp)
  · exact List.all_eq_true.mp chk_17 217 (by simp)
  · exact List.all_eq_true.mp chk_17 218 (by simp)
  · exact List.all_eq_true.mp chk_17 219 (by simp)
  · exact List.all_eq_true.mp chk_18 220 (by simp)
  · exact List.all_eq_true.mp chk_18 221 (by simp)
  · exact List.all_eq_true.mp chk_18 222 (by simp)
  · exact List.all_eq_true.mp chk_19 224 (by simp)
  · exact List.all_eq_true.mp chk_19 225 (by simp)
  · exact List.all_eq_true.mp chk_19 226 (by simp)
  · exact List.all_eq_true.mp chk_20 228 (by simp)
  · exact List.all_eq_true.mp chk_20 230 (by simp)
  · exact List.all_eq_true.mp chk_20 231 (by simp)
  · exact List.all_eq_true.mp chk_21 232 (by simp)
  · exact List.all_eq_true.mp chk_21 234 (by simp)
  · exact List.all_eq_true.mp chk_21 235 (by simp)
  · exact List.all_eq_true.mp chk_22 236 (by simp)
  · exact List.all_eq_true.mp chk_22 237 (by simp)
  · exact List.all_eq_true.mp chk_22 238 (by simp)
  · exact List.all_eq_true.mp chk_23 240 (by simp)
  · exact List.all_eq_true.mp chk_23 242 (by simp)
  · exact List.all_eq_true.mp chk_23 244 (by simp)
  · exact List.all_eq_true.mp chk_24 245 (by simp)
  · exact List.all_eq_true.mp chk_24 246 (by simp)
  · exact List.all_eq_true.mp chk_24 247 (by simp)
  · exact List.all_eq_true.mp chk_25 248 (by simp)
  · exact List.all_eq_true.mp chk_25 249 (by simp)
  · exact List.all_eq_true.mp chk_25 250 (by simp)
  · exact List.all_eq_true.mp chk_26 252 (by simp)
  · exact List.all_eq_true.mp chk_26 253 (by simp)
  · exact List.all_eq_true.mp chk_26 254 (by simp)
  · exact List.all_eq_true.mp chk_27 255 (by simp)
  · exact List.all_eq_true.mp chk_27 258 (by simp)
  · exact List.all_eq_true.mp chk_27 259 (by simp)
  · exact List.all_eq_true.mp chk_28 260 (by simp)
  · exact List.all_eq_true.mp chk_28 261 (by simp)
  · exact List.all_eq_true.mp chk_28 262 (by simp)
  · exact List.all_eq_true.mp chk_29 264 (by simp)
  · exact List.all_eq_true.mp chk_29 265 (by simp)
  · exact List.all_eq_true.mp chk_29 266 (by simp)
  · exact List.all_eq_true.mp chk_30 267 (by simp)
  · exact List.all_eq_true.mp chk_30 268 (by simp)
  · exact List.all_eq_true.mp chk_30 270 (by simp)
  · exact List.all_eq_true.mp chk_31 272 (by simp)
  · exact List.all_eq_true.mp chk_31 273 (by simp)
  · exact List.all_eq_true.mp chk_31 274 (by simp)
  · exact List.all_eq_true.mp chk_32 275 (by simp)
  · exact List.all_eq_true.mp chk_32 276 (by simp)
  · exact List.all_eq_true.mp chk_32 278 (by simp)
  · exact List.all_eq_true.mp chk_33 279 (by simp)
  · exact List.all_eq_true.mp chk_33 280 (by simp)
  · exact List.all_eq_true.mp chk_33 282 (by simp)
  · exact List.all_eq_true.mp chk_34 284 (by simp)
  · exact List.all_eq_true.mp chk_34 285 (by simp)
  · exact List.all_eq_true.mp chk_34 286 (by simp)
  · exact List.all_eq_true.mp chk_35 287 (by simp)
  · exact List.all_eq_true.mp chk_35 288 (by simp)
  · exact List.all_eq_true.mp chk_35 290 (by simp)
  · exact List.all_eq_true.mp chk_36 291 (by simp)
  · exact List.all_eq_true.mp chk_36 292 (by simp)
  · exact List.all_eq_true.mp chk_36 294 (by simp)
  · exact List.all_eq_true.mp chk_37 295 (by simp)
  · exact List.all_eq_true.mp chk_37 296 (by simp)
  · exact List.all_eq_true.mp chk_37 297 (by simp)
  · exact List.all_eq_true.mp chk_38 298 (by simp)
  · exact List.all_eq_true.mp chk_38 299 (by simp)
  · exact List.all_eq_true.mp chk_38 300 (by simp)
  · exact List.all_eq_true.mp chk_39 301 (by simp)
  · exact List.all_eq_true.mp chk_39 302 (by simp)
  · exact List.all_eq_true.mp chk_39 303 (by simp)

end SchroderRabin

open SchroderRabin

theorem OMA.solution : OMA.R_oeis_a006318_R1_H2_R1_H2_R1_H1_R1.H2 := by
  intro d hlo hhi hnpp h12
  exact checkOne_sound (by omega) hhi (all_checked (mem_degs hlo hhi hnpp h12))
