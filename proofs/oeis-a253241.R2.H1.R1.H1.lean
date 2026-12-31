import OMAReductions.R_oeis_a253241_R2_H1_R1

-- Credit: @ordinarybob

open OMA.S_oeis_a253241

private def onesMask : ℕ → ℕ
  | 0 => 0
  | L + 1 => (onesMask L <<< 4) ||| 1

private lemma testBit_add_mul_sixteen (r q b : ℕ) (hr : r < 16) :
    (r + 16 * q).testBit b = if b < 4 then r.testBit b else q.testBit (b - 4) := by
  have h16 : 16 * q = q * 2 ^ 4 := by ring
  rw [h16]
  split_ifs with hb
  · rw [← Nat.add_zero b, ← Nat.testBit_shiftRight, ← Nat.testBit_shiftRight,
      Nat.testBit_zero, Nat.testBit_zero, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
    have hpow : 2 ^ 4 = 2 ^ b * 2 ^ (4 - b) := by rw [← pow_add, Nat.add_sub_cancel' (by omega)]
    rw [hpow, show q * (2 ^ b * 2 ^ (4 - b)) = 2 ^ b * (q * 2 ^ (4 - b)) by ring,
      Nat.add_mul_div_left _ _ (by positivity)]
    have heven : 2 ∣ 2 ^ (4 - b) := dvd_pow_self 2 (by omega)
    rcases heven with ⟨k, hk⟩
    rw [hk, show q * (2 * k) = 2 * (q * k) by ring, Nat.add_mul_mod_self_left]
  · rw [Nat.testBit, Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
    have hpow : 2 ^ b = 2 ^ 4 * 2 ^ (b - 4) := by rw [← pow_add, Nat.add_sub_cancel' (by omega)]
    rw [hpow, ← Nat.div_div_eq_div_mul, mul_comm q (2 ^ 4),
      Nat.add_mul_div_left _ _ (by decide : 0 < 2 ^ 4),
      Nat.div_eq_of_lt (by omega : r < 2 ^ 4), zero_add]

private lemma onesMask_succ (L : ℕ) : onesMask (L + 1) = 1 + 16 * onesMask L := by
  apply Nat.eq_of_testBit_eq
  intro b
  rw [onesMask, Nat.testBit_or, Nat.testBit_shiftLeft, testBit_add_mul_sixteen 1 _ b (by decide)]
  by_cases hb : b < 4
  · rw [if_pos hb, decide_eq_false (by omega : ¬ 4 ≤ b), Bool.false_and, Bool.false_or]
  · rw [if_neg hb, decide_eq_true (by omega : 4 ≤ b), Bool.true_and]
    have h1 : (1 : ℕ).testBit b = false :=
      Nat.testBit_lt_two_pow (lt_of_lt_of_le (by decide : 1 < 2 ^ 4)
        (Nat.pow_le_pow_right (by decide) (by omega)))
    rw [h1, Bool.or_false]

private lemma land_one_add_sixteen (u v : ℕ) :
    u &&& (1 + 16 * v) = u % 2 + 16 * ((u >>> 4) &&& v) := by
  apply Nat.eq_of_testBit_eq
  intro b
  rw [Nat.testBit_and, testBit_add_mul_sixteen 1 v b (by decide),
    testBit_add_mul_sixteen (u % 2) _ b (by omega)]
  by_cases hb : b < 4
  · rw [if_pos hb, if_pos hb]
    cases b with
    | zero => simp [Nat.testBit_zero]
    | succ b' =>
      have h1 : (1 : ℕ).testBit (b' + 1) = false := by
        apply Nat.testBit_lt_two_pow
        have : 2 ≤ 2 ^ (b' + 1) := by
          calc 2 = 2 ^ 1 := by decide
            _ ≤ 2 ^ (b' + 1) := Nat.pow_le_pow_right (by decide) (by omega)
        omega
      have h2 : (u % 2).testBit (b' + 1) = false := by
        apply Nat.testBit_lt_two_pow
        have : 2 ≤ 2 ^ (b' + 1) := by
          calc 2 = 2 ^ 1 := by decide
            _ ≤ 2 ^ (b' + 1) := Nat.pow_le_pow_right (by decide) (by omega)
        omega
      rw [h1, h2, Bool.and_false]
  · rw [if_neg hb, if_neg hb, Nat.testBit_and, Nat.testBit_shiftRight,
      Nat.add_sub_cancel' (by omega : 4 ≤ b)]

private def dupMask (span : ℕ) : ℕ → ℕ → ℕ
  | 0, acc => acc
  | n + 1, acc => dupMask (2 * span) n (acc ||| (acc <<< span))

private def mask (k : ℕ) : ℕ :=
  dupMask (8 <<< k) (11 - k) ((1 <<< (4 <<< k)) - 1)

private def swapLayerWith (s m x : ℕ) : ℕ :=
  ((x &&& m) <<< s) ||| ((x >>> s) &&& m)

private def revBCDWith (m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 m10 m11 L x : ℕ) : ℕ :=
  let x := swapLayerWith 4 m0 x
  let x := swapLayerWith 8 m1 x
  let x := swapLayerWith 16 m2 x
  let x := swapLayerWith 32 m3 x
  let x := swapLayerWith 64 m4 x
  let x := swapLayerWith 128 m5 x
  let x := swapLayerWith 256 m6 x
  let x := swapLayerWith 512 m7 x
  let x := swapLayerWith 1024 m8 x
  let x := swapLayerWith 2048 m9 x
  let x := swapLayerWith 4096 m10 x
  let x := swapLayerWith 8192 m11 x
  x >>> (4 * (4096 - L))

private def decode : ℕ → ℕ → List ℕ
  | 0, _ => []
  | L + 1, x => (x % 16) :: decode L (x >>> 4)

private lemma decode_length (L x : ℕ) : (decode L x).length = L := by
  induction L generalizing x with
  | zero => rfl
  | succ L ih => simp [decode, ih]

private lemma decode_getElem (L x i : ℕ) (hi : i < L) :
    (decode L x)[i]'(by rw [decode_length]; exact hi) = (x >>> (4 * i)) % 16 := by
  induction L generalizing x i with
  | zero => omega
  | succ L ih =>
    cases i with
    | zero => simp [decode]
    | succ i =>
      simp only [decode, List.getElem_cons_succ]
      rw [ih (x >>> 4) i (by omega), ← Nat.shiftRight_add]
      congr 2
      omega

private lemma dupMask_spec (s : ℕ) (hs : 0 < s) :
    ∀ (n span acc : ℕ), 2 * s ∣ span → acc < 2 ^ span →
      (∀ b < span, acc.testBit b = decide ((b / s) % 2 = 0)) →
      dupMask span n acc < 2 ^ (span * 2 ^ n) ∧
      ∀ b < span * 2 ^ n, (dupMask span n acc).testBit b = decide ((b / s) % 2 = 0) := by
  intro n
  induction n with
  | zero =>
    intro span acc _ hlt htb
    simpa [dupMask] using ⟨hlt, htb⟩
  | succ n ih =>
    intro span acc hdvd hlt htb
    unfold dupMask
    set acc' := acc ||| (acc <<< span)
    have hlt' : acc' < 2 ^ (2 * span) := by
      apply Nat.lt_pow_two_of_testBit
      intro b hb
      simp only [acc', Nat.testBit_or, Nat.testBit_shiftLeft, Bool.or_eq_false_iff,
        Bool.and_eq_false_iff, decide_eq_false_iff_not]
      constructor
      · exact Nat.testBit_lt_two_pow
          (lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by decide) (by omega)))
      · right
        exact Nat.testBit_lt_two_pow
          (lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by decide) (by omega)))
    have htb' : ∀ b < 2 * span, acc'.testBit b = decide ((b / s) % 2 = 0) := by
      intro b hb
      simp only [acc', Nat.testBit_or, Nat.testBit_shiftLeft]
      by_cases hge : span ≤ b
      · have h1 : acc.testBit b = false :=
          Nat.testBit_lt_two_pow (lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by decide) hge))
        rw [h1, Bool.false_or, decide_eq_true hge, Bool.true_and, htb (b - span) (by omega)]
        rcases hdvd with ⟨q, hq⟩
        have hdiv : b / s = (b - span) / s + 2 * q := by
          have hadd := Nat.add_mul_div_left (b - span) (2 * q) hs
          have hsub : b - span + s * (2 * q) = b := by rw [← mul_assoc, mul_comm s 2, ← hq]; omega
          rw [hsub] at hadd
          exact hadd
        rw [hdiv, Nat.add_mul_mod_self_left]
      · rw [decide_eq_false hge, Bool.false_and, Bool.or_false]
        exact htb b (by omega)
    have hres := ih (2 * span) acc' (dvd_mul_of_dvd_right hdvd 2) hlt' htb'
    simpa [pow_succ, mul_assoc, mul_comm, mul_left_comm] using hres

private lemma mask_spec {k : ℕ} (hk : k < 12) :
    mask k < 2 ^ 16384 ∧
    ∀ b < 16384, (mask k).testBit b = decide ((b / (4 <<< k)) % 2 = 0) := by
  unfold mask
  set s := 4 <<< k
  have hs_eq : s = 2 ^ (k + 2) := by
    simp only [s, Nat.shiftLeft_eq]
    rw [show (4 : ℕ) = 2 ^ 2 by decide, ← pow_add, add_comm]
  have hs_pos : 0 < s := by rw [hs_eq]; positivity
  have h8 : 8 <<< k = 2 * s := by
    simp only [s, Nat.shiftLeft_eq]
    ring
  rw [h8]
  have hacc_lt : (1 <<< s) - 1 < 2 ^ (2 * s) := by
    rw [Nat.shiftLeft_eq, one_mul]
    calc 2 ^ s - 1 < 2 ^ s := Nat.sub_lt (by positivity) (by decide)
      _ ≤ 2 ^ (2 * s) := Nat.pow_le_pow_right (by decide) (by omega)
  have hacc_tb : ∀ b < 2 * s, ((1 <<< s) - 1).testBit b = decide ((b / s) % 2 = 0) := by
    intro b hb
    rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow_sub_one]
    congr 1
    by_cases h : b < s
    · simp [h, Nat.div_eq_of_lt h]
    · have hdiv : b / s = 1 := by
        have h1 : 1 ≤ b / s := (Nat.le_div_iff_mul_le hs_pos).mpr (by omega)
        have h2 : b / s < 2 := (Nat.div_lt_iff_lt_mul hs_pos).mpr (by omega)
        omega
      simp [h, hdiv]
  have hspec := dupMask_spec s hs_pos (11 - k) (2 * s) ((1 <<< s) - 1) dvd_rfl hacc_lt hacc_tb
  have hpow : 2 * s * 2 ^ (11 - k) = 16384 := by
    rw [hs_eq]
    have h1 : 2 ^ (1 + (k + 2) + (11 - k)) = 2 * 2 ^ (k + 2) * 2 ^ (11 - k) := by
      rw [pow_add, pow_add, pow_one]
    rw [← h1, show 1 + (k + 2) + (11 - k) = 14 by omega]
    decide
  rwa [hpow] at hspec

private lemma xor_two_pow_of_even (b m : ℕ) (h : (b / 2 ^ m) % 2 = 0) :
    b ^^^ 2 ^ m = b + 2 ^ m := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_xor, Nat.testBit_two_pow]
  set s := 2 ^ m
  have hs : 0 < s := by positivity
  have hbm : b.testBit m = false := by
    rw [Nat.testBit, Nat.shiftRight_eq_div_pow]
    simp [s, h]
  have hdecomp : b = b % s + 2 * s * (b / (2 * s)) := by
    have h1 := Nat.div_add_mod b s
    have h2 : b / s = 2 * (b / (2 * s)) := by
      have := Nat.div_div_eq_div_mul b s 2
      rw [mul_comm s 2] at this
      omega
    rw [h2] at h1
    linarith
  rcases lt_trichotomy j m with hlt | rfl | hgt
  · rw [decide_eq_false (by omega), Bool.xor_false]
    rw [← Nat.add_zero j, ← Nat.testBit_shiftRight, ← Nat.testBit_shiftRight,
      Nat.testBit_zero, Nat.testBit_zero, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
    have hdiv : 2 ^ j ∣ s := pow_dvd_pow 2 (by omega)
    rcases hdiv with ⟨q, hq⟩
    have heven : 2 ∣ q := by
      have h2 : 2 ^ (j + 1) ∣ s := pow_dvd_pow 2 (by omega)
      rcases h2 with ⟨r, hr⟩
      rw [pow_succ] at hr
      have : q = 2 * r := by
        have hpos : 0 < 2 ^ j := by positivity
        nlinarith
      exact ⟨r, this⟩
    rcases heven with ⟨r, hr⟩
    rw [hq, hr, Nat.add_mul_div_left _ _ (by positivity), Nat.add_mul_mod_self_left]
  · rw [decide_eq_true rfl, hbm, Bool.false_xor]
    rw [Nat.testBit, Nat.shiftRight_eq_div_pow]
    have : (b + s) / s = b / s + 1 := Nat.add_div_right b hs
    rw [this]
    dsimp only [s] at h ⊢
    simp [Nat.add_mod, h]
  · rw [decide_eq_false (by omega), Bool.xor_false]
    rw [Nat.testBit, Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
    have hpow : 2 ^ j = 2 * s * 2 ^ (j - m - 1) := by
      rw [show 2 * s = 2 ^ (m + 1) by dsimp [s]; rw [pow_succ, mul_comm], ← pow_add,
        show m + 1 + (j - m - 1) = j by omega]
    have h2s_pos : 0 < 2 * s := by omega
    have hrem_lt : b % s + s < 2 * s := by have := Nat.mod_lt b hs; omega
    have hdiv_eq : (b + s) / (2 * s) = b / (2 * s) := by
      conv_lhs => rw [hdecomp]
      rw [show b % s + 2 * s * (b / (2 * s)) + s = (b % s + s) + 2 * s * (b / (2 * s)) by ring,
        Nat.add_mul_div_left _ _ h2s_pos, Nat.div_eq_of_lt hrem_lt, zero_add]
    have h1 : (b + s) / 2 ^ j = b / (2 * s) / 2 ^ (j - m - 1) := by
      rw [hpow, ← Nat.div_div_eq_div_mul, hdiv_eq]
    have h2 : b / 2 ^ j = b / (2 * s) / 2 ^ (j - m - 1) := by
      rw [hpow, ← Nat.div_div_eq_div_mul]
    rw [h1, h2]

private lemma xor_two_pow_of_odd (b m : ℕ) (h : (b / 2 ^ m) % 2 = 1) :
    b ^^^ 2 ^ m = b - 2 ^ m := by
  have hge : 2 ^ m ≤ b := by
    have hne : b / 2 ^ m ≠ 0 := by intro h0; rw [h0] at h; simp at h
    have h1 : 1 ≤ b / 2 ^ m := Nat.pos_of_ne_zero hne
    exact (Nat.le_div_iff_mul_le (by positivity)).mp h1 |> fun h' => by simpa using h'
  have heven : ((b - 2 ^ m) / 2 ^ m) % 2 = 0 := by
    have hadd := Nat.add_div_right (b - 2 ^ m) (by positivity : 0 < 2 ^ m)
    rw [Nat.sub_add_cancel hge] at hadd
    omega
  have h1 := xor_two_pow_of_even (b - 2 ^ m) m heven
  rw [Nat.sub_add_cancel hge] at h1
  calc b ^^^ 2 ^ m = ((b - 2 ^ m) ^^^ 2 ^ m) ^^^ 2 ^ m := by rw [h1]
    _ = b - 2 ^ m := by rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]

private lemma two_pow_le_two_pow {a b : ℕ} (h : a ≤ b) : 2 ^ a ≤ 2 ^ b :=
  Nat.pow_le_pow_right Nat.zero_lt_two h

private lemma swapLayer_spec {k x : ℕ} (hk : k < 12) (_hx : x < 2 ^ 16384) :
    swapLayerWith (4 <<< k) (mask k) x < 2 ^ 16384 ∧
    ∀ b < 16384, (swapLayerWith (4 <<< k) (mask k) x).testBit b = x.testBit (b ^^^ (4 <<< k)) := by
  set s := 4 <<< k
  have hs_eq : s = 2 ^ (k + 2) := by
    simp only [s, Nat.shiftLeft_eq]
    rw [show (4 : ℕ) = 2 ^ 2 by decide, ← pow_add, add_comm]
  have hs_pos : 0 < s := by rw [hs_eq]; positivity
  have hs_le : s ≤ 8192 := by
    rw [hs_eq]
    calc 2 ^ (k + 2) ≤ 2 ^ 13 := Nat.pow_le_pow_right (by decide) (by omega)
      _ = 8192 := by decide
  obtain ⟨hm_lt, hm_tb⟩ := mask_spec hk
  have hm_tb' : ∀ b < 16384, (mask k).testBit b = decide ((b / s) % 2 = 0) := hm_tb
  have htb_ge : ∀ b, 16384 ≤ b → (swapLayerWith s (mask k) x).testBit b = false := by
    intro b hb
    unfold swapLayerWith
    rw [Nat.testBit_or, Bool.or_eq_false_iff]
    constructor
    · rw [Nat.testBit_shiftLeft, Nat.testBit_and]
      have hmf : (mask k).testBit (b - s) = false := by
        by_cases hlt : b - s < 16384
        · have h16 : s ∣ 16384 := by
            rw [hs_eq, show (16384 : ℕ) = 2 ^ 14 by decide]
            exact pow_dvd_pow 2 (by omega)
          rcases h16 with ⟨q, hq⟩
          have hq_even : 2 ∣ q := by
            have h2s : 2 * s ∣ 16384 := by
              rw [hs_eq, show 2 * 2 ^ (k + 2) = 2 ^ (k + 3) by
                  rw [pow_succ 2 (k + 2), mul_comm],
                show (16384 : ℕ) = 2 ^ 14 by decide]
              exact pow_dvd_pow 2 (by omega)
            rcases h2s with ⟨r, hr⟩
            have : q = 2 * r := by nlinarith
            exact ⟨r, this⟩
          have hq_pos : 1 ≤ q := by nlinarith
          have hdiv : (b - s) / s = q - 1 := by
            have hlo : (q - 1) * s ≤ b - s := by
              rw [Nat.sub_mul, one_mul, mul_comm q s, ← hq]
              omega
            have hhi : b - s < q * s := by
              rw [mul_comm q s, ← hq]
              omega
            have h1 := (Nat.le_div_iff_mul_le hs_pos).mpr hlo
            have h2 := (Nat.div_lt_iff_lt_mul hs_pos).mpr hhi
            omega
          rcases hq_even with ⟨r, hr⟩
          have hr1 : 1 ≤ r := by nlinarith
          have hodd : ((b - s) / s) % 2 = 1 := by omega
          rw [hm_tb' (b - s) hlt]
          simp [hodd]
        · exact Nat.testBit_lt_two_pow
            (lt_of_lt_of_le hm_lt (two_pow_le_two_pow (Nat.le_of_not_lt hlt)))
      simp [hmf]
    · rw [Nat.testBit_and]
      have hmf : (mask k).testBit b = false :=
        Nat.testBit_lt_two_pow (lt_of_lt_of_le hm_lt (two_pow_le_two_pow hb))
      simp [hmf]
  refine ⟨by apply Nat.lt_pow_two_of_testBit; exact htb_ge, ?_⟩
  intro b hb
  unfold swapLayerWith
  simp only [Nat.testBit_or, Nat.testBit_shiftLeft, Nat.testBit_and, Nat.testBit_shiftRight]
  by_cases heven : (b / s) % 2 = 0
  · have hmb : (mask k).testBit b = true := by rw [hm_tb' b hb]; simp [heven]
    have hleft : (decide (s ≤ b) && (x.testBit (b - s) && (mask k).testBit (b - s))) = false := by
      by_cases hge : s ≤ b
      · have hdiv : b / s = (b - s) / s + 1 := by
          have := Nat.add_div_right (b - s) hs_pos
          rwa [Nat.sub_add_cancel hge] at this
        have hmb' : (mask k).testBit (b - s) = false := by
          rw [hm_tb' (b - s) (by omega)]
          simp [show ((b - s) / s) % 2 ≠ 0 by omega]
        simp [hmb']
      · simp [hge]
    rw [hleft, Bool.false_or, hmb, Bool.and_true]
    have hxor : b ^^^ s = b + s := by rw [hs_eq]; exact xor_two_pow_of_even b (k + 2) (by rwa [← hs_eq])
    rw [hxor, add_comm]
  · have hodd : (b / s) % 2 = 1 := by omega
    have hge : s ≤ b := by
      have hne : b / s ≠ 0 := by intro h0; rw [h0] at hodd; simp at hodd
      have h1 : 1 ≤ b / s := Nat.pos_of_ne_zero hne
      exact (Nat.le_div_iff_mul_le hs_pos).mp h1 |> fun h' => by simpa using h'
    have hmb : (mask k).testBit b = false := by rw [hm_tb' b hb]; simp [hodd]
    have hdiv : b / s = (b - s) / s + 1 := by
      have := Nat.add_div_right (b - s) hs_pos
      rwa [Nat.sub_add_cancel hge] at this
    have hmb' : (mask k).testBit (b - s) = true := by
      rw [hm_tb' (b - s) (by omega)]
      simp [show ((b - s) / s) % 2 = 0 by omega]
    rw [hmb, Bool.and_false, Bool.or_false, decide_eq_true hge, Bool.true_and, hmb', Bool.and_true]
    have hxor : b ^^^ s = b - s := by rw [hs_eq]; exact xor_two_pow_of_odd b (k + 2) (by rwa [← hs_eq])
    rw [hxor]

private lemma xor_4095_check : (List.range 4096).all (fun i => i ^^^ 4095 == 4095 - i) = true := by
  decide +kernel

private lemma testBit_four_mul_add (a r j : ℕ) (hr : r < 4) :
    (4 * a + r).testBit j = if j < 2 then r.testBit j else a.testBit (j - 2) := by
  split_ifs with hj
  · rw [← Nat.add_zero j, ← Nat.testBit_shiftRight, ← Nat.testBit_shiftRight,
      Nat.testBit_zero, Nat.testBit_zero, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
    have hpow : 4 = 2 ^ j * 2 ^ (2 - j) := by
      rw [← pow_add, Nat.add_sub_cancel' (by omega)]; decide
    rw [add_comm, hpow, show 2 ^ j * 2 ^ (2 - j) * a = 2 ^ j * (2 ^ (2 - j) * a) by ring,
      Nat.add_mul_div_left _ _ (by positivity)]
    have heven : 2 ∣ 2 ^ (2 - j) := dvd_pow_self 2 (by omega)
    rcases heven with ⟨q, hq⟩
    rw [hq, show 2 * q * a = 2 * (q * a) by ring, Nat.add_mul_mod_self_left]
  · rw [Nat.testBit, Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
    have hpow : 2 ^ j = 4 * 2 ^ (j - 2) := by
      rw [show (4 : ℕ) = 2 ^ 2 by decide, ← pow_add, Nat.add_sub_cancel' (by omega)]
    rw [hpow, ← Nat.div_div_eq_div_mul, add_comm,
      Nat.add_mul_div_left _ _ (by decide : 0 < 4),
      Nat.div_eq_of_lt hr, zero_add]

private lemma xor_16380 (i r : ℕ) (hi : i < 4096) (hr : r < 4) :
    (4 * i + r) ^^^ 16380 = 4 * (4095 - i) + r := by
  have hi_xor : i ^^^ 4095 = 4095 - i := by
    have h := List.all_eq_true.mp xor_4095_check i (List.mem_range.mpr hi)
    exact beq_iff_eq.mp h
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_xor, testBit_four_mul_add i r j hr, testBit_four_mul_add (4095 - i) r j hr,
    show (16380 : ℕ) = 4 * 4095 + 0 by decide, testBit_four_mul_add 4095 0 j (by decide)]
  split_ifs with hj
  · simp
  · rw [← Nat.testBit_xor, hi_xor]

private lemma revBCD_spec {L x : ℕ} (hL : L ≤ 4096) (hx : x < 16 ^ L) :
    let y := revBCDWith (mask 0) (mask 1) (mask 2) (mask 3) (mask 4) (mask 5)
      (mask 6) (mask 7) (mask 8) (mask 9) (mask 10) (mask 11) L x
    y < 16 ^ L ∧ decode L y = (decode L x).reverse := by
  intro y
  have h4L : 4 * L ≤ 16384 := by omega
  have hx16 : x < 2 ^ 16384 := by
    have hpow : 16 ^ L = 2 ^ (4 * L) := by rw [show (16 : ℕ) = 2 ^ 4 by decide, ← pow_mul]
    rw [hpow] at hx
    exact lt_of_lt_of_le hx (two_pow_le_two_pow h4L)
  obtain ⟨h0_lt, h0_tb⟩ := swapLayer_spec (k := 0) (by decide) hx16
  obtain ⟨h1_lt, h1_tb⟩ := swapLayer_spec (k := 1) (by decide) h0_lt
  obtain ⟨h2_lt, h2_tb⟩ := swapLayer_spec (k := 2) (by decide) h1_lt
  obtain ⟨h3_lt, h3_tb⟩ := swapLayer_spec (k := 3) (by decide) h2_lt
  obtain ⟨h4_lt, h4_tb⟩ := swapLayer_spec (k := 4) (by decide) h3_lt
  obtain ⟨h5_lt, h5_tb⟩ := swapLayer_spec (k := 5) (by decide) h4_lt
  obtain ⟨h6_lt, h6_tb⟩ := swapLayer_spec (k := 6) (by decide) h5_lt
  obtain ⟨h7_lt, h7_tb⟩ := swapLayer_spec (k := 7) (by decide) h6_lt
  obtain ⟨h8_lt, h8_tb⟩ := swapLayer_spec (k := 8) (by decide) h7_lt
  obtain ⟨h9_lt, h9_tb⟩ := swapLayer_spec (k := 9) (by decide) h8_lt
  obtain ⟨h10_lt, h10_tb⟩ := swapLayer_spec (k := 10) (by decide) h9_lt
  obtain ⟨h11_lt, h11_tb⟩ := swapLayer_spec (k := 11) (by decide) h10_lt
  have hrev_tb : ∀ b < 16384,
      (swapLayerWith 8192 (mask 11) (swapLayerWith 4096 (mask 10)
        (swapLayerWith 2048 (mask 9) (swapLayerWith 1024 (mask 8)
        (swapLayerWith 512 (mask 7) (swapLayerWith 256 (mask 6)
        (swapLayerWith 128 (mask 5) (swapLayerWith 64 (mask 4)
        (swapLayerWith 32 (mask 3) (swapLayerWith 16 (mask 2)
        (swapLayerWith 8 (mask 1) (swapLayerWith 4 (mask 0) x)))))))))))).testBit b =
      x.testBit (b ^^^ 16380) := by
    intro b hb
    have hxor_lt : ∀ (a s : ℕ), a < 2 ^ 14 → s < 2 ^ 14 → a ^^^ s < 2 ^ 14 := by
      intro a s ha hs
      apply Nat.lt_pow_two_of_testBit
      intro j hj
      rw [Nat.testBit_xor,
        Nat.testBit_lt_two_pow (lt_of_lt_of_le ha (Nat.pow_le_pow_right (by decide) hj)),
        Nat.testBit_lt_two_pow (lt_of_lt_of_le hs (Nat.pow_le_pow_right (by decide) hj))]
      rfl
    have hb14 : b < 2 ^ 14 := hb
    have hb11 := hxor_lt _ _ hb14 (by decide : (4 <<< 11) < 2 ^ 14)
    have hb10 := hxor_lt _ _ hb11 (by decide : (4 <<< 10) < 2 ^ 14)
    have hb9 := hxor_lt _ _ hb10 (by decide : (4 <<< 9) < 2 ^ 14)
    have hb8 := hxor_lt _ _ hb9 (by decide : (4 <<< 8) < 2 ^ 14)
    have hb7 := hxor_lt _ _ hb8 (by decide : (4 <<< 7) < 2 ^ 14)
    have hb6 := hxor_lt _ _ hb7 (by decide : (4 <<< 6) < 2 ^ 14)
    have hb5 := hxor_lt _ _ hb6 (by decide : (4 <<< 5) < 2 ^ 14)
    have hb4 := hxor_lt _ _ hb5 (by decide : (4 <<< 4) < 2 ^ 14)
    have hb3 := hxor_lt _ _ hb4 (by decide : (4 <<< 3) < 2 ^ 14)
    have hb2 := hxor_lt _ _ hb3 (by decide : (4 <<< 2) < 2 ^ 14)
    have hb1 := hxor_lt _ _ hb2 (by decide : (4 <<< 1) < 2 ^ 14)
    change (swapLayerWith (4 <<< 11) (mask 11) (swapLayerWith (4 <<< 10) (mask 10)
      (swapLayerWith (4 <<< 9) (mask 9) (swapLayerWith (4 <<< 8) (mask 8)
      (swapLayerWith (4 <<< 7) (mask 7) (swapLayerWith (4 <<< 6) (mask 6)
      (swapLayerWith (4 <<< 5) (mask 5) (swapLayerWith (4 <<< 4) (mask 4)
      (swapLayerWith (4 <<< 3) (mask 3) (swapLayerWith (4 <<< 2) (mask 2)
      (swapLayerWith (4 <<< 1) (mask 1) (swapLayerWith (4 <<< 0) (mask 0) x)))))))))))).testBit b =
      x.testBit (b ^^^ 16380)
    rw [h11_tb b hb14, h10_tb _ hb11, h9_tb _ hb10, h8_tb _ hb9, h7_tb _ hb8, h6_tb _ hb7,
      h5_tb _ hb6, h4_tb _ hb5, h3_tb _ hb4, h2_tb _ hb3, h1_tb _ hb2, h0_tb _ hb1]
    congr 1
    simp only [Nat.xor_assoc]
    rfl
  have hy_lt : y < 16 ^ L := by
    rw [show (16 : ℕ) ^ L = 2 ^ (4 * L) by rw [show (16 : ℕ) = 2 ^ 4 by decide, ← pow_mul]]
    apply Nat.lt_pow_two_of_testBit
    intro b hb
    dsimp only [y, revBCDWith]
    rw [Nat.testBit_shiftRight]
    exact Nat.testBit_lt_two_pow
      (lt_of_lt_of_le h11_lt (two_pow_le_two_pow (by omega)))
  refine ⟨hy_lt, ?_⟩
  apply List.ext_getElem
  · simp [decode_length]
  · intro i hi1 hi2
    rw [decode_length] at hi1
    simp only [List.getElem_reverse, decode_length]
    rw [decode_getElem L y i hi1, decode_getElem L x (L - 1 - i) (by omega)]
    apply Nat.eq_of_testBit_eq
    intro r
    by_cases hr : r < 4
    · rw [show (16 : ℕ) = 2 ^ 4 by decide, Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow,
        decide_eq_true hr, Bool.true_and, Bool.true_and, Nat.testBit_shiftRight, Nat.testBit_shiftRight]
      dsimp only [y, revBCDWith]
      rw [Nat.testBit_shiftRight]
      have hidx : 4 * (4096 - L) + (4 * i + r) = 4 * (4096 - L + i) + r := by omega
      rw [hidx, hrev_tb _ (by omega), xor_16380 (4096 - L + i) r (by omega) hr]
      congr 1
      omega
    · have h1 : ((y >>> (4 * i)) % 16).testBit r = false :=
        Nat.testBit_lt_two_pow (lt_of_lt_of_le (Nat.mod_lt _ (by decide))
          (by calc (16 : ℕ) = 2 ^ 4 := by decide
                _ ≤ 2 ^ r := Nat.pow_le_pow_right (by decide) (by omega)))
      have h2 : ((x >>> (4 * (L - 1 - i))) % 16).testBit r = false :=
        Nat.testBit_lt_two_pow (lt_of_lt_of_le (Nat.mod_lt _ (by decide))
          (by calc (16 : ℕ) = 2 ^ 4 := by decide
                _ ≤ 2 ^ r := Nat.pow_le_pow_right (by decide) (by omega)))
      rw [h1, h2]

private def addList12 : List ℕ → List ℕ → ℕ → List ℕ
  | [], [], c => if c = 0 then [] else [c]
  | a :: as, b :: bs, c =>
    let s := a + b + c
    if s < 12 then s :: addList12 as bs 0
    else (s - 12) :: addList12 as bs 1
  | _, _, _ => []

private lemma addList12_ofDigits :
    ∀ (as bs : List ℕ) (c : ℕ), as.length = bs.length →
      (∀ d ∈ as, d < 12) → (∀ d ∈ bs, d < 12) → c ≤ 1 →
      Nat.ofDigits 12 (addList12 as bs c) = Nat.ofDigits 12 as + Nat.ofDigits 12 bs + c ∧
      (∀ d ∈ addList12 as bs c, d < 12) ∧
      (∀ (hne_as : as ≠ []) (hne : addList12 as bs c ≠ []),
        as.getLast hne_as ≠ 0 → (addList12 as bs c).getLast hne ≠ 0) := by
  intro as
  induction as with
  | nil =>
    intro bs c hlen _ _ hc
    cases bs with
    | nil =>
      unfold addList12
      split_ifs with hc0
      · subst hc0; simp
      · refine ⟨by simp [Nat.ofDigits], by intro d hd; simp at hd; omega, by intro h; exact False.elim (h rfl)⟩
    | cons _ _ => simp at hlen
  | cons a as ih =>
    intro bs c hlen has hbs hc
    cases bs with
    | nil => simp at hlen
    | cons b bs =>
      have hlen' : as.length = bs.length := by simpa using hlen
      have ha : a < 12 := has a (by simp)
      have hb : b < 12 := hbs b (by simp)
      have has' : ∀ d ∈ as, d < 12 := fun d hd => has d (by simp [hd])
      have hbs' : ∀ d ∈ bs, d < 12 := fun d hd => hbs d (by simp [hd])
      unfold addList12
      dsimp only
      split_ifs with hs
      · obtain ⟨hof, hlt, hlast⟩ := ih bs 0 hlen' has' hbs' (by decide)
        refine ⟨?_, ?_, ?_⟩
        · simp only [Nat.ofDigits, Nat.cast_id, hof]; ring
        · intro d hd
          simp only [List.mem_cons] at hd
          rcases hd with rfl | hd
          · omega
          · exact hlt d hd
        · intro _ _ hgl
          cases as with
          | nil =>
            cases bs with
            | nil =>
              simp only [List.getLast_singleton] at hgl
              simp only [addList12, ↓reduceIte, List.getLast_singleton]
              omega
            | cons _ _ => simp at hlen'
          | cons a' as' =>
            have hne' : addList12 (a' :: as') bs 0 ≠ [] := by
              cases bs with
              | nil => simp at hlen'
              | cons b' bs' => unfold addList12; dsimp only; split_ifs <;> simp
            rw [List.getLast_cons hne']
            exact hlast (List.cons_ne_nil _ _) hne'
              (by simpa [List.getLast_cons (List.cons_ne_nil a' as')] using hgl)
      · obtain ⟨hof, hlt, hlast⟩ := ih bs 1 hlen' has' hbs' (by decide)
        refine ⟨?_, ?_, ?_⟩
        · simp only [Nat.ofDigits, Nat.cast_id, hof]; omega
        · intro d hd
          simp only [List.mem_cons] at hd
          rcases hd with rfl | hd
          · omega
          · exact hlt d hd
        · intro _ _ hgl
          cases as with
          | nil =>
            cases bs with
            | nil =>
              simp [addList12]
            | cons _ _ => simp at hlen'
          | cons a' as' =>
            have hne' : addList12 (a' :: as') bs 1 ≠ [] := by
              cases bs with
              | nil => simp at hlen'
              | cons b' bs' => unfold addList12; dsimp only; split_ifs <;> simp
            rw [List.getLast_cons hne']
            exact hlast (List.cons_ne_nil _ _) hne'
              (by simpa [List.getLast_cons (List.cons_ne_nil a' as')] using hgl)

private lemma xor3_mod_two (a b c : ℕ) (hc : c ≤ 1) :
    ((a + b + c) ^^^ a ^^^ b) % 2 = c := by
  have htb : (((a + b + c) ^^^ a ^^^ b) % 2) =
      if ((a + b + c) ^^^ a ^^^ b).testBit 0 then 1 else 0 := by
    rw [Nat.testBit_zero]
    have hmod : ((a + b + c) ^^^ a ^^^ b) % 2 = 0 ∨ ((a + b + c) ^^^ a ^^^ b) % 2 = 1 := by omega
    rcases hmod with h | h <;> simp [h]
  rw [htb, Nat.testBit_xor, Nat.testBit_xor, Nat.testBit_zero, Nat.testBit_zero, Nat.testBit_zero]
  have ha : a % 2 = 0 ∨ a % 2 = 1 := by omega
  have hb : b % 2 = 0 ∨ b % 2 = 1 := by omega
  have hc' : c = 0 ∨ c = 1 := by omega
  rcases ha with ha | ha <;> rcases hb with hb | hb <;> rcases hc' with rfl | rfl <;>
    simp [Nat.add_mod, ha, hb]

private lemma swar_add_spec :
    ∀ (L x y c : ℕ), x < 16 ^ L → y < 16 ^ L →
      (∀ d ∈ decode L x, d < 12) → (∀ d ∈ decode L y, d < 12) → c ≤ 1 →
      let M := onesMask L
      let x4 := x + 4 * M
      let s := x4 + y + c
      let carries := ((s ^^^ x4 ^^^ y) >>> 4) &&& M
      let z := s - 4 * (M - carries)
      carries ≤ M ∧ 4 * (M - carries) ≤ s ∧
      (if z >>> (4 * L) = 0 then
        z < 16 ^ L ∧ decode L z = addList12 (decode L x) (decode L y) c
       else
        z < 16 ^ (L + 1) ∧ decode (L + 1) z = addList12 (decode L x) (decode L y) c) ∧
      (c = 0 → (∀ a ∈ (decode L x).zipWith (· + ·) (decode L y), a < 12) → carries = 0) := by
  intro L
  induction L with
  | zero =>
    intro x y c hx hy _ _ hc
    have hx0 : x = 0 := by simpa using hx
    have hy0 : y = 0 := by simpa using hy
    subst hx0; subst hy0
    dsimp only [onesMask, decode, addList12]
    have hcar : ((0 + 4 * 0 + 0 + c ^^^ (0 + 4 * 0) ^^^ 0) >>> 4) &&& 0 = 0 := by simp
    rw [hcar]
    refine ⟨le_rfl, by omega, ?_, fun _ _ => rfl⟩
    have hc' : c = 0 ∨ c = 1 := by omega
    rcases hc' with rfl | rfl
    · simp
    · simp
  | succ L ih =>
    intro x y c hx hy hdx hdy hc
    set a := x % 16
    set b := y % 16
    set x' := x >>> 4
    set y' := y >>> 4
    have hx_eq : x = a + 16 * x' := by
      simp only [a, x', Nat.shiftRight_eq_div_pow]
      omega
    have hy_eq : y = b + 16 * y' := by
      simp only [b, y', Nat.shiftRight_eq_div_pow]
      omega
    have hx'_lt : x' < 16 ^ L := by
      rw [pow_succ'] at hx; omega
    have hy'_lt : y' < 16 ^ L := by
      rw [pow_succ'] at hy; omega
    have ha : a < 12 := hdx a (by simp [decode, a])
    have hb : b < 12 := hdy b (by simp [decode, b])
    have hdx' : ∀ d ∈ decode L x', d < 12 := fun d hd => hdx d (by simp [decode, x', hd])
    have hdy' : ∀ d ∈ decode L y', d < 12 := fun d hd => hdy d (by simp [decode, y', hd])
    set M' := onesMask L
    set x4' := x' + 4 * M'
    set c' := if a + b + c < 12 then 0 else 1
    have hc' : c' ≤ 1 := by dsimp [c']; split_ifs <;> decide
    set s' := x4' + y' + c'
    set carries' := ((s' ^^^ x4' ^^^ y') >>> 4) &&& M'
    set z' := s' - 4 * (M' - carries')
    obtain ⟨hcar'_le, hs'_ge, hz'_spec, hzero'⟩ := ih x' y' c' hx'_lt hy'_lt hdx' hdy' hc'
    change carries' ≤ M' at hcar'_le
    change 4 * (M' - carries') ≤ s' at hs'_ge
    change (if z' >>> (4 * L) = 0 then z' < 16 ^ L ∧ decode L z' = addList12 (decode L x') (decode L y') c'
            else z' < 16 ^ (L + 1) ∧ decode (L + 1) z' = addList12 (decode L x') (decode L y') c') at hz'_spec
    change c' = 0 → (∀ a ∈ (decode L x').zipWith (· + ·) (decode L y'), a < 12) → carries' = 0 at hzero'
    set M := onesMask (L + 1)
    have hM_eq : M = 1 + 16 * M' := onesMask_succ L
    set x4 := x + 4 * M
    have hx4_eq : x4 = (a + 4) + 16 * x4' := by
      dsimp only [x4, x4']; rw [hx_eq, hM_eq]; ring
    set s := x4 + y + c
    set d := if a + b + c < 12 then a + b + c + 4 else a + b + c - 12
    have hd_lt : d < 16 := by dsimp [d]; split_ifs <;> omega
    have hs_eq : s = d + 16 * s' := by
      dsimp only [s, s', d, c']
      rw [hx4_eq, hy_eq]
      split_ifs <;> omega
    have hs_sr : s >>> 4 = s' := by
      rw [Nat.shiftRight_eq_div_pow, hs_eq, show (2 : ℕ) ^ 4 = 16 by decide,
        Nat.add_mul_div_left _ _ (by decide), Nat.div_eq_of_lt hd_lt, zero_add]
    have hx4_sr : x4 >>> 4 = x4' := by
      rw [Nat.shiftRight_eq_div_pow, hx4_eq, show (2 : ℕ) ^ 4 = 16 by decide,
        Nat.add_mul_div_left _ _ (by decide), Nat.div_eq_of_lt (by omega : a + 4 < 16), zero_add]
    have hy_sr : y >>> 4 = y' := rfl
    set carries := ((s ^^^ x4 ^^^ y) >>> 4) &&& M
    have hcar_eq : carries = c' + 16 * carries' := by
      dsimp only [carries, carries']
      rw [Nat.shiftRight_xor_distrib, Nat.shiftRight_xor_distrib, hs_sr, hx4_sr, hy_sr,
        hM_eq, land_one_add_sixteen, xor3_mod_two x4' y' c' hc']
    have hcar_le : carries ≤ M := by rw [hcar_eq, hM_eq]; omega
    have hsub_M : M - carries = (1 - c') + 16 * (M' - carries') := by
      rw [hM_eq, hcar_eq]; omega
    have hd_ge : 4 * (1 - c') ≤ d := by dsimp [d, c']; split_ifs <;> omega
    have hs_ge : 4 * (M - carries) ≤ s := by
      rw [hsub_M, hs_eq]; omega
    set z := s - 4 * (M - carries)
    set dig := if a + b + c < 12 then a + b + c else a + b + c - 12
    have hdig_eq : d - 4 * (1 - c') = dig := by dsimp [d, c', dig]; split_ifs <;> omega
    have hdig_lt : dig < 16 := by dsimp [dig]; split_ifs <;> omega
    have hz_eq : z = dig + 16 * z' := by
      dsimp only [z, z']
      rw [hs_eq, hsub_M]
      omega
    have hz_mod : z % 16 = dig := by rw [hz_eq]; omega
    have hz_sr : z >>> 4 = z' := by
      rw [Nat.shiftRight_eq_div_pow, hz_eq, show (2 : ℕ) ^ 4 = 16 by decide,
        Nat.add_mul_div_left _ _ (by decide), Nat.div_eq_of_lt hdig_lt, zero_add]
    have hz_top : z >>> (4 * (L + 1)) = z' >>> (4 * L) := by
      rw [show 4 * (L + 1) = 4 + 4 * L by omega, Nat.shiftRight_add, hz_sr]
    change carries ≤ M ∧ 4 * (M - carries) ≤ s ∧
      (if z >>> (4 * (L + 1)) = 0 then
        z < 16 ^ (L + 1) ∧ decode (L + 1) z = addList12 (decode (L + 1) x) (decode (L + 1) y) c
       else
        z < 16 ^ (L + 1 + 1) ∧ decode (L + 1 + 1) z = addList12 (decode (L + 1) x) (decode (L + 1) y) c) ∧
      (c = 0 → (∀ a ∈ (decode (L + 1) x).zipWith (· + ·) (decode (L + 1) y), a < 12) → carries = 0)
    refine ⟨hcar_le, hs_ge, ?_, ?_⟩
    · rw [hz_top]
      have hadd_eq : addList12 (decode (L + 1) x) (decode (L + 1) y) c =
          dig :: addList12 (decode L x') (decode L y') c' := by
        simp only [decode, addList12, a, b, x', y', dig, c']
        split_ifs <;> rfl
      split_ifs at hz'_spec ⊢ with htop
      · obtain ⟨hz'_lt, hz'_dec⟩ := hz'_spec
        refine ⟨?_, ?_⟩
        · rw [hz_eq, pow_succ']; omega
        · rw [decode, hz_mod, hz_sr, hz'_dec, hadd_eq]
      · obtain ⟨hz'_lt, hz'_dec⟩ := hz'_spec
        refine ⟨?_, ?_⟩
        · rw [hz_eq, pow_succ']; omega
        · rw [decode, hz_mod, hz_sr, hz'_dec, hadd_eq]
    · intro hc0 hzip
      have hab : a + b < 12 := hzip (a + b) (by simp [decode, a, b])
      have hc'0 : c' = 0 := by dsimp [c']; rw [if_pos (by omega)]
      have hzip' : ∀ p ∈ (decode L x').zipWith (· + ·) (decode L y'), p < 12 := by
        intro p hp
        exact hzip p (by simp [decode, x', y', hp])
      have hcar'0 : carries' = 0 := hzero' hc'0 hzip'
      rw [hcar_eq, hc'0, hcar'0]

private def checkSteps (m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 m10 m11 : ℕ) :
    ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _ => true
  | n + 1, L, x, M1 =>
    if L > 4096 then false
    else
      let y := revBCDWith m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 m10 m11 L x
      let x4 := x + (M1 <<< 2)
      let s := x4 + y
      let carries := ((s ^^^ x4 ^^^ y) >>> 4) &&& M1
      if carries == 0 then false
      else
        let z := s - ((M1 - carries) <<< 2)
        if z >>> (4 * L) != 0 then
          checkSteps m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 m10 m11 n (L + 1) z ((M1 <<< 4) ||| 1)
        else
          checkSteps m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 m10 m11 n L z M1

private lemma getLast_congr {l₁ l₂ : List ℕ} (h : l₁ = l₂) (h₁ : l₁ ≠ []) (h₂ : l₂ ≠ []) :
    l₁.getLast h₁ = l₂.getLast h₂ := by
  subst h
  rfl

private lemma checkSteps_sound :
    ∀ (n L x val : ℕ) (hLpos : 0 < L),
      x < 16 ^ L →
      (∀ d ∈ decode L x, d < 12) →
      (decode L x).getLast
        (by intro h; have := congrArg List.length h; rw [decode_length, List.length_nil] at this; omega) ≠ 0 →
      Nat.ofDigits 12 (decode L x) = val →
      checkSteps (mask 0) (mask 1) (mask 2) (mask 3) (mask 4) (mask 5)
        (mask 6) (mask 7) (mask 8) (mask 9) (mask 10) (mask 11) n L x (onesMask L) = true →
      ∀ k < n,
        let d := Nat.digits 12 (step^[k] val)
        ∃ a ∈ d.zipWith (· + ·) d.reverse, 12 ≤ a := by
  intro n
  induction n with
  | zero => intro _ _ _ _ _ _ _ _ _ k hk; omega
  | succ n ih =>
    intro L x val hLpos hx hdx hlast hval hchk k hk
    unfold checkSteps at hchk
    by_cases hLgt : L > 4096
    · simp [hLgt] at hchk
    simp only [hLgt, ↓reduceIte] at hchk
    have hLle : L ≤ 4096 := by omega
    set y := revBCDWith (mask 0) (mask 1) (mask 2) (mask 3) (mask 4) (mask 5)
      (mask 6) (mask 7) (mask 8) (mask 9) (mask 10) (mask 11) L x
    obtain ⟨hy_lt, hy_dec⟩ := revBCD_spec hLle hx
    have hdy : ∀ d ∈ decode L y, d < 12 := by
      rw [hy_dec]
      intro d hd
      exact hdx d (List.mem_reverse.mp hd)
    have hdig_val : Nat.digits 12 val = decode L x := by
      rw [← hval]
      exact Nat.digits_ofDigits 12 (by decide) (decode L x) hdx (fun _ => hlast)
    set M := onesMask L
    set x4 := x + 4 * M
    set s := x4 + y
    set carries := ((s ^^^ x4 ^^^ y) >>> 4) &&& M
    set z := s - 4 * (M - carries)
    have hsh1 : M <<< 2 = 4 * M := by rw [Nat.shiftLeft_eq]; ring
    have hsh2 : (M - carries) <<< 2 = 4 * (M - carries) := by rw [Nat.shiftLeft_eq]; ring
    have hspec := swar_add_spec L x y 0 hx hy_lt hdx hdy (by decide)
    dsimp only at hspec
    rw [add_zero] at hspec
    obtain ⟨_, _, hz_spec, hzero⟩ := hspec
    have hcar_ne : carries ≠ 0 := by
      intro h0
      simp [M, x4, s, carries, hsh1, h0] at hchk
    cases k with
    | zero =>
      simp only [Function.iterate_zero, id_eq, hdig_val]
      by_contra! hall
      rw [← hy_dec] at hall
      exact hcar_ne (hzero rfl hall)
    | succ k =>
      simp only [Function.iterate_succ_apply]
      have hlen_eq : (decode L x).length = (decode L y).length := by simp [decode_length]
      obtain ⟨hof_add, hlt_add, hlast_add⟩ :=
        addList12_ofDigits (decode L x) (decode L y) 0 hlen_eq hdx hdy (by decide)
      have hne_x : decode L x ≠ [] := by
        intro h; have := congrArg List.length h; rw [decode_length, List.length_nil] at this; omega
      have hval_step : Nat.ofDigits 12 (addList12 (decode L x) (decode L y) 0) = step val := by
        rw [hof_add, add_zero, hval, hy_dec, ← hdig_val]
        rfl
      have hcar_beq : (carries == 0) = false := beq_false_of_ne hcar_ne
      have hchk' : (if z >>> (4 * L) != 0 then
          checkSteps (mask 0) (mask 1) (mask 2) (mask 3) (mask 4) (mask 5)
            (mask 6) (mask 7) (mask 8) (mask 9) (mask 10) (mask 11) n (L + 1) z (onesMask (L + 1))
        else
          checkSteps (mask 0) (mask 1) (mask 2) (mask 3) (mask 4) (mask 5)
            (mask 6) (mask 7) (mask 8) (mask 9) (mask 10) (mask 11) n L z M) = true := by
        simpa only [M, x4, s, carries, z, onesMask, hsh1, hcar_beq, Bool.false_eq_true, ↓reduceIte, hsh2] using hchk
      by_cases htop : z >>> (4 * L) = 0
      · rw [if_pos htop] at hz_spec
        obtain ⟨hz_lt, hz_dec⟩ := hz_spec
        have htop_b : (z >>> (4 * L) != 0) = false := by simp [htop]
        rw [htop_b, if_neg (by decide)] at hchk'
        have hdz : ∀ d ∈ decode L z, d < 12 := by rw [hz_dec]; exact hlt_add
        have hne_z : decode L z ≠ [] := by
          intro h; have := congrArg List.length h; rw [decode_length, List.length_nil] at this; omega
        have hlast_z : (decode L z).getLast hne_z ≠ 0 := by
          rw [getLast_congr hz_dec hne_z (by rwa [← hz_dec])]
          exact hlast_add hne_x _ hlast
        have hval_z : Nat.ofDigits 12 (decode L z) = step val := by rw [hz_dec]; exact hval_step
        exact ih L z (step val) hLpos hz_lt hdz hlast_z hval_z hchk' k (by omega)
      · rw [if_neg htop] at hz_spec
        obtain ⟨hz_lt, hz_dec⟩ := hz_spec
        have htop_b : (z >>> (4 * L) != 0) = true := by simp [htop]
        rw [htop_b, if_pos rfl] at hchk'
        have hdz : ∀ d ∈ decode (L + 1) z, d < 12 := by rw [hz_dec]; exact hlt_add
        have hne_z : decode (L + 1) z ≠ [] := by
          intro h; have := congrArg List.length h; rw [decode_length, List.length_nil] at this; omega
        have hlast_z : (decode (L + 1) z).getLast hne_z ≠ 0 := by
          rw [getLast_congr hz_dec hne_z (by rwa [← hz_dec])]
          exact hlast_add hne_x _ hlast
        have hval_z : Nat.ofDigits 12 (decode (L + 1) z) = step val := by
          rw [hz_dec]; exact hval_step
        exact ih (L + 1) z (step val) (by omega) hz_lt hdz hlast_z hval_z hchk' k (by omega)

private lemma run_10001 :
    checkSteps (mask 0) (mask 1) (mask 2) (mask 3) (mask 4) (mask 5)
      (mask 6) (mask 7) (mask 8) (mask 9) (mask 10) (mask 11)
      10001 3 0x179 (onesMask 3) = true := by
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a253241_R2_H1_R1.H1 := by
  intro k hk
  exact checkSteps_sound 10001 3 0x179 237 (by decide) (by decide) (by decide) (by decide)
    (by decide) run_10001 k (by omega)
