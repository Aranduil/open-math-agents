import OMAReductions.R_BealConjecture_beal_conjecture_R3_H1_R3_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1

private lemma coprime_mul_eq_pow {a b n : ℕ} (hcop : a.Coprime b) (hmul : a * b = n ^ 8) :
    ∃ x y : ℕ, a = x ^ 8 ∧ b = y ^ 8 ∧ x * y = n := by
  by_cases hn : n = 0
  · subst hn
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_eq_zero] at hmul
    rcases hmul with rfl | rfl
    · rw [Nat.coprime_zero_left] at hcop; exact ⟨0, 1, by simp, by simp [hcop], by simp⟩
    · rw [Nat.coprime_zero_right] at hcop; exact ⟨1, 0, by simp [hcop], by simp, by simp⟩
  · have hab_pos : 0 < a * b := by rw [hmul]; positivity
    have ha_pos : 0 < a := Nat.pos_of_mul_pos_right hab_pos
    have hb_pos : 0 < b := Nat.pos_of_mul_pos_left hab_pos
    set x := a.gcd n
    set y := b.gcd n
    have hcop_xy : x.Coprime y :=
      (hcop.coprime_dvd_left (Nat.gcd_dvd_left a n)).coprime_dvd_right (Nat.gcd_dvd_left b n)
    have hxy_dvd : x * y ∣ n :=
      hcop_xy.mul_dvd_of_dvd_of_dvd (Nat.gcd_dvd_right a n) (Nat.gcd_dvd_right b n)
    have hn_dvd_xy : n ∣ x * y := by
      have hx_pos : 0 < x := Nat.gcd_pos_of_pos_left n ha_pos
      obtain ⟨a', ha'⟩ := Nat.gcd_dvd_left a n
      obtain ⟨n', hn'⟩ := Nat.gcd_dvd_right a n
      have hcop_an : a'.Coprime n' := by
        have h := Nat.coprime_div_gcd_div_gcd (m := a) (n := n) hx_pos
        have ha_div : a / x = a' := by rw [ha', Nat.mul_div_cancel_left _ hx_pos]
        have hn_div : n / x = n' := by rw [hn', Nat.mul_div_cancel_left _ hx_pos]
        rwa [ha_div, hn_div] at h
      have hn_dvd_ab : n ∣ a * b := by rw [hmul]; exact dvd_pow_self n (by decide)
      have hn'_dvd_ab : n' ∣ a' * b := by
        have h1 : x * n' ∣ x * (a' * b) := by
          calc x * n' = n := hn'.symm
          _ ∣ a * b := hn_dvd_ab
          _ = x * (a' * b) := by rw [ha', mul_assoc]
        exact (mul_dvd_mul_iff_left (by omega)).1 h1
      have hn'_dvd_b : n' ∣ b := hcop_an.symm.dvd_of_dvd_mul_left hn'_dvd_ab
      have hn'_dvd_n : n' ∣ n := ⟨x, by rw [hn', mul_comm]⟩
      have hn'_dvd_y : n' ∣ y := Nat.dvd_gcd hn'_dvd_b hn'_dvd_n
      rw [hn']
      exact mul_dvd_mul_left x hn'_dvd_y
    have hxy : x * y = n := Nat.dvd_antisymm hxy_dvd hn_dvd_xy
    have hpow : x ^ 8 * y ^ 8 = a * b := by rw [← mul_pow, hxy, hmul]
    have ha_dvd : a ∣ x ^ 8 := by
      have hcy : a.Coprime (y ^ 8) := (hcop.coprime_dvd_right (Nat.gcd_dvd_left b n)).pow_right 8
      exact hcy.dvd_of_dvd_mul_right ⟨b, hpow⟩
    have hb_dvd : b ∣ y ^ 8 := by
      have hcx : b.Coprime (x ^ 8) := (hcop.symm.coprime_dvd_right (Nat.gcd_dvd_left a n)).pow_right 8
      exact hcx.dvd_of_dvd_mul_left ⟨a, by rw [hpow, mul_comm]⟩
    have hx8_pos : 0 < x ^ 8 := Nat.pos_of_mul_pos_right (hpow.symm ▸ hab_pos)
    have hy8_pos : 0 < y ^ 8 := Nat.pos_of_mul_pos_left (hpow.symm ▸ hab_pos)
    have ha_le : a ≤ x ^ 8 := Nat.le_of_dvd hx8_pos ha_dvd
    have hb_le : b ≤ y ^ 8 := Nat.le_of_dvd hy8_pos hb_dvd
    exact ⟨x, y, by nlinarith, by nlinarith, hxy⟩

private lemma prime_pow_dvd_or {p k a b : ℕ} (hp : p.Prime) (hcop : a.Coprime b)
    (hdvd : p ^ k ∣ a * b) : p ^ k ∣ a ∨ p ^ k ∣ b := by
  by_cases hpa : p ∣ a
  · left
    have hpb : ¬ p ∣ b := fun hpb => hp.not_dvd_one (hcop ▸ Nat.dvd_gcd hpa hpb)
    exact ((hp.coprime_iff_not_dvd.2 hpb).pow_left k).dvd_of_dvd_mul_right hdvd
  · right
    exact ((hp.coprime_iff_not_dvd.2 hpa).pow_left k).dvd_of_dvd_mul_left hdvd

private lemma even_case_reduce {a b v m : ℕ} (hcop : a.Coprime b)
    (hsum : a + b = v ^ 2) (hmul : a * b = 3888 * m ^ 8) :
    ∃ x y : ℕ, x * y = m ∧ v ^ 2 = 3888 * x ^ 8 + y ^ 8 := by
  have h243 : 3 ^ 5 ∣ a ∨ 3 ^ 5 ∣ b :=
    prime_pow_dvd_or (by decide) hcop ⟨16 * m ^ 8, by linarith⟩
  have h16 : 2 ^ 4 ∣ a ∨ 2 ^ 4 ∣ b :=
    prime_pow_dvd_or (by decide) hcop ⟨243 * m ^ 8, by linarith⟩
  have hmod8_contra : ∀ {c d : ℕ}, c.Coprime d → c + d = v ^ 2 → c * d = 3888 * m ^ 8 →
      243 ∣ c → 16 ∣ d → False := by
    intro c d hcd hcd_sum hcd_mul hc243 hd16
    obtain ⟨c', rfl⟩ := hc243
    obtain ⟨d', rfl⟩ := hd16
    have hcd' : c'.Coprime d' :=
      (hcd.coprime_dvd_left ⟨243, by ring⟩).coprime_dvd_right ⟨16, by ring⟩
    have hmul' : c' * d' = m ^ 8 := by linarith
    obtain ⟨x, y, rfl, rfl, _⟩ := coprime_mul_eq_pow hcd' hmul'
    have hx_odd : x % 2 = 1 := by
      by_contra hx
      have h2c : 2 ∣ 243 * x ^ 8 :=
        dvd_mul_of_dvd_right (dvd_pow (Nat.dvd_of_mod_eq_zero (by omega)) (by decide)) 243
      have h2d : 2 ∣ 16 * y ^ 8 := ⟨8 * y ^ 8, by ring⟩
      have : 2 ∣ 1 := hcd ▸ Nat.dvd_gcd h2c h2d
      omega
    have hx8 : x ^ 8 % 8 = 1 := by
      have : x % 8 = 1 ∨ x % 8 = 3 ∨ x % 8 = 5 ∨ x % 8 = 7 := by omega
      rcases this with h | h | h | h <;> simp [Nat.pow_mod, h]
    have hv8 : v ^ 2 % 8 ≠ 3 := by
      have hlt : v % 8 < 8 := Nat.mod_lt v (by decide)
      rw [Nat.pow_mod]
      interval_cases (v % 8) <;> decide
    apply hv8
    rw [← hcd_sum]
    omega
  have h3888_case : ∀ {c d : ℕ}, c.Coprime d → c + d = v ^ 2 → c * d = 3888 * m ^ 8 →
      3888 ∣ c → ∃ x y : ℕ, x * y = m ∧ v ^ 2 = 3888 * x ^ 8 + y ^ 8 := by
    intro c d hcd hcd_sum hcd_mul hc
    obtain ⟨c', rfl⟩ := hc
    have hcd' : c'.Coprime d := hcd.coprime_dvd_left ⟨3888, by ring⟩
    have hmul' : c' * d = m ^ 8 := by linarith
    obtain ⟨x, y, rfl, rfl, hxy⟩ := coprime_mul_eq_pow hcd' hmul'
    exact ⟨x, y, hxy, hcd_sum.symm⟩
  rcases h243 with ha3 | hb3 <;> rcases h16 with ha2 | hb2
  · exact h3888_case hcop hsum hmul
      ((by decide : Nat.Coprime (3 ^ 5) (2 ^ 4)).mul_dvd_of_dvd_of_dvd ha3 ha2)
  · exact False.elim (hmod8_contra hcop hsum hmul ha3 hb2)
  · exact False.elim (hmod8_contra hcop.symm (by linarith) (by linarith) hb3 ha2)
  · exact h3888_case hcop.symm (by linarith) (by linarith)
      ((by decide : Nat.Coprime (3 ^ 5) (2 ^ 4)).mul_dvd_of_dvd_of_dvd hb3 hb2)

private def notSqMod (n : ℕ) : Bool :=
  let r5 := n % 5
  let r7 := n % 7
  let r11 := n % 11
  let r13 := n % 13
  (r5 == 2 || r5 == 3) ||
  (r7 == 3 || r7 == 5 || r7 == 6) ||
  (r11 == 2 || r11 == 6 || r11 == 7 || r11 == 8 || r11 == 10) ||
  (r13 == 2 || r13 == 5 || r13 == 6 || r13 == 7 || r13 == 8 || r13 == 11)

private lemma notSqMod_sound {n w : ℕ} (h : notSqMod n = true) : w ^ 2 ≠ n := by
  intro hw
  subst hw
  have h5 : ∀ a < 5, !((a ^ 2 % 5 == 2) || (a ^ 2 % 5 == 3)) = true := by decide
  have h7 : ∀ a < 7, !((a ^ 2 % 7 == 3) || (a ^ 2 % 7 == 5) || (a ^ 2 % 7 == 6)) = true := by decide
  have h11 : ∀ a < 11, !((a ^ 2 % 11 == 2) || (a ^ 2 % 11 == 6) || (a ^ 2 % 11 == 7) || (a ^ 2 % 11 == 8) || (a ^ 2 % 11 == 10)) = true := by decide
  have h13 : ∀ a < 13, !((a ^ 2 % 13 == 2) || (a ^ 2 % 13 == 5) || (a ^ 2 % 13 == 6) || (a ^ 2 % 13 == 7) || (a ^ 2 % 13 == 8) || (a ^ 2 % 13 == 11)) = true := by decide
  have p5 := h5 (w % 5) (Nat.mod_lt w (by decide))
  have p7 := h7 (w % 7) (Nat.mod_lt w (by decide))
  have p11 := h11 (w % 11) (Nat.mod_lt w (by decide))
  have p13 := h13 (w % 13) (Nat.mod_lt w (by decide))
  rw [← Nat.pow_mod] at p5 p7 p11 p13
  simp only [notSqMod, Bool.or_eq_true, Bool.not_eq_true'] at h p5 p7 p11 p13
  rcases h with ((h | h) | h) | h <;> simp_all

private def newton (n r : ℕ) : ℕ → ℕ
  | 0 => if Nat.blt n (r * r) then r - 1 else r
  | k + 1 => newton n ((r + n / r) / 2) k

private def notSq (n r0 : ℕ) : Bool :=
  notSqMod n ||
  let r := newton n r0 8
  Nat.blt (r * r) n && Nat.blt n ((r + 1) * (r + 1))

private lemma notSq_sound {n r0 w : ℕ} (h : notSq n r0 = true) : w ^ 2 ≠ n := by
  simp only [notSq, Bool.or_eq_true, Bool.and_eq_true, Nat.blt_eq] at h
  rcases h with hm | ⟨h1, h2⟩
  · exact notSqMod_sound hm
  · intro hw
    by_cases hle : w ≤ newton n r0 8 <;> nlinarith

private def checkYTree (c k0 x y1 : ℕ) (oddOnly : Bool) : ℕ → ℕ → Bool
  | 0, y =>
    if Nat.blt y1 y then true
    else if oddOnly && y % 2 == 0 then true
    else notSq (c * x ^ 8 + y ^ 8) (k0 * x ^ 4 + y ^ 4)
  | d + 1, y =>
    if Nat.blt y1 y then true
    else checkYTree c k0 x y1 oddOnly d y && checkYTree c k0 x y1 oddOnly d (y + 2 ^ d)

private lemma checkYTree_sound {c k0 x y1 : ℕ} {oddOnly : Bool} {d y0 y : ℕ}
    (h : checkYTree c k0 x y1 oddOnly d y0 = true)
    (hlo : y0 ≤ y) (hhi : y < y0 + 2 ^ d) (hle : y ≤ y1)
    (hodd : oddOnly = true → y % 2 = 1) :
    notSq (c * x ^ 8 + y ^ 8) (k0 * x ^ 4 + y ^ 4) = true := by
  induction d generalizing y0 with
  | zero =>
    have hy : y = y0 := by omega
    subst hy
    simp only [checkYTree, Nat.blt_eq, Bool.and_eq_true] at h
    rw [if_neg (by omega)] at h
    rw [if_neg] at h
    · exact h
    · rintro ⟨rfl, hm⟩
      have := hodd rfl
      simp [this] at hm
  | succ d ih =>
    simp only [checkYTree, Nat.blt_eq] at h
    rw [if_neg (by omega)] at h
    simp only [Bool.and_eq_true] at h
    by_cases hmid : y < y0 + 2 ^ d
    · exact ih h.1 hlo hmid
    · exact ih h.2 (by omega) (by
        have : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by ring
        omega)

private def checkXTree (c k0 lo hi : ℕ) (oddOnly : Bool) : ℕ → ℕ → Bool
  | 0, x =>
    if Nat.blt hi x || Nat.blt x 1 then true
    else if oddOnly && x % 2 == 0 then true
    else
      let y0 := (lo + x - 1) / x
      let y1 := hi / x
      checkYTree c k0 x y1 oddOnly 9 y0
  | d + 1, x =>
    if Nat.blt hi x then true
    else checkXTree c k0 lo hi oddOnly d x && checkXTree c k0 lo hi oddOnly d (x + 2 ^ d)

private lemma checkXTree_sound {c k0 lo hi : ℕ} {oddOnly : Bool} {d x0 x y : ℕ}
    (h : checkXTree c k0 lo hi oddOnly d x0 = true)
    (hx_pos : 0 < x) (hlo_x : x0 ≤ x) (hhi_x : x < x0 + 2 ^ d) (hx_le : x ≤ hi)
    (hlo : lo ≤ x * y) (hhi : x * y ≤ hi) (hhi512 : hi < 512)
    (hodd : oddOnly = true → x % 2 = 1 ∧ y % 2 = 1) :
    notSq (c * x ^ 8 + y ^ 8) (k0 * x ^ 4 + y ^ 4) = true := by
  induction d generalizing x0 with
  | zero =>
    have hx : x = x0 := by omega
    subst hx
    simp only [checkXTree, Bool.or_eq_true, Bool.and_eq_true, Nat.blt_eq] at h
    rw [if_neg (by omega)] at h
    rw [if_neg] at h
    · have hy0 : (lo + x - 1) / x ≤ y := by
        have hsub : lo + x - 1 = lo + (x - 1) := by omega
        rw [hsub]
        have : (lo + (x - 1)) / x < y + 1 :=
          (Nat.div_lt_iff_lt_mul hx_pos).2 (by
            have h1 : (y + 1) * x = x * y + x := by ring
            omega)
        omega
      have hy1 : y ≤ hi / x :=
        (Nat.le_div_iff_mul_le hx_pos).2 (by nlinarith)
      have hy_lt : y < (lo + x - 1) / x + 2 ^ 9 := by
        calc y ≤ hi / x := hy1
        _ ≤ hi := Nat.div_le_self hi x
        _ < 2 ^ 9 := hhi512
        _ ≤ (lo + x - 1) / x + 2 ^ 9 := Nat.le_add_left _ _
      exact checkYTree_sound h hy0 hy_lt hy1 (fun ho => (hodd ho).2)
    · rintro ⟨rfl, hm⟩
      have := (hodd rfl).1
      simp [this] at hm
  | succ d ih =>
    simp only [checkXTree, Nat.blt_eq] at h
    rw [if_neg (by omega)] at h
    simp only [Bool.and_eq_true] at h
    by_cases hmid : x < x0 + 2 ^ d
    · exact ih h.1 hlo_x hmid
    · exact ih h.2 (by omega) (by
        have : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by ring
        omega)

private lemma check_odd_151_300 : checkXTree 243 16 151 300 true 9 1 = true := by decide

private lemma check_even_76_150 : checkXTree 3888 63 76 150 false 9 1 = true := by decide

theorem OMA.solution : OMA.R_BealConjecture_beal_conjecture_R3_H1_R3_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro u v t hu_gt hu_le _ hu_pos hv_pos _ _ hv_odd hv_not3 _ hcop _ hodd_u heven_u _ _ heq
  have ht_lt : t < 2 * v ^ 2 := by
    have : t ^ 2 < (2 * v ^ 2) ^ 2 := by
      have hu8 : 0 < 243 * u ^ 8 := by positivity
      nlinarith
    nlinarith
  set A := 2 * v ^ 2 - t
  set B := 2 * v ^ 2 + t
  have hAB_sum : A + B = 4 * v ^ 2 := by omega
  have hAB_mul : A * B = 243 * u ^ 8 := by
    change (2 * v ^ 2 - t) * (2 * v ^ 2 + t) = 243 * u ^ 8
    zify [show t ≤ 2 * v ^ 2 by omega] at heq ⊢
    nlinarith
  rcases Nat.even_or_odd u with hu_even | hu_odd
  · obtain ⟨ht4, _⟩ := heven_u hu_even
    have hv2_mod4 : v ^ 2 % 4 = 1 := by
      obtain ⟨k, rfl⟩ := hv_odd
      have : (2 * k + 1) ^ 2 = 4 * (k * k + k) + 1 := by ring
      omega
    have hA4 : A % 4 = 0 := by omega
    have hB4 : B % 4 = 0 := by omega
    set a := A / 4
    set b := B / 4
    set m := u / 2
    have hm_eq : u = 2 * m := by obtain ⟨k, rfl⟩ := hu_even; omega
    have hm_pos : 0 < m := by omega
    have hm_lo : 76 ≤ m := by omega
    have hm_le : m ≤ 150 := by omega
    have hab_sum : a + b = v ^ 2 := by omega
    have hab_mul : a * b = 3888 * m ^ 8 := by
      have h1 : 4 * a = A := by omega
      have h2 : 4 * b = B := by omega
      have : (4 * a) * (4 * b) = 243 * (2 * m) ^ 8 := by rw [h1, h2, hAB_mul, hm_eq]
      linarith
    have hab_cop : a.Coprime b := by
      set d := a.gcd b
      have hd_v2 : d ∣ v ^ 2 := hab_sum ▸ dvd_add (Nat.gcd_dvd_left a b) (Nat.gcd_dvd_right a b)
      have hd_not2 : ¬ 2 ∣ d := fun h2 => by
        have h2v : 2 ∣ v ^ 2 := dvd_trans h2 hd_v2
        have h2v' : 2 ∣ v := Nat.Prime.dvd_of_dvd_pow (by decide) h2v
        obtain ⟨k, rfl⟩ := hv_odd
        omega
      have hd_not3 : ¬ 3 ∣ d := fun h3 =>
        hv_not3 (Nat.Prime.dvd_of_dvd_pow (by decide) (dvd_trans h3 hd_v2))
      have hd_cop2 : d.Coprime 2 := (Nat.Prime.coprime_iff_not_dvd (by decide)).2 hd_not2 |>.symm
      have hd_cop3 : d.Coprime 3 := (Nat.Prime.coprime_iff_not_dvd (by decide)).2 hd_not3 |>.symm
      have hd_cop3888 : d.Coprime 3888 := by
        have : (3888 : ℕ) = 3 ^ 5 * 2 ^ 4 := by norm_num
        rw [this]
        exact (hd_cop3.pow_right 5).mul_right (hd_cop2.pow_right 4)
      have hd_ab : d ∣ 3888 * m ^ 8 := hab_mul ▸ dvd_mul_of_dvd_left (Nat.gcd_dvd_left a b) b
      have hd_m8 : d ∣ m ^ 8 := hd_cop3888.dvd_of_dvd_mul_left hd_ab
      have hcop_mv : m.Coprime v := hcop.coprime_dvd_left ⟨2, by omega⟩
      have hd1 : d ∣ 1 :=
        ((hcop_mv.pow_left 8).pow_right 2) ▸ Nat.dvd_gcd hd_m8 hd_v2
      exact Nat.eq_one_of_dvd_one hd1
    obtain ⟨x, y, hxy, hv2_eq⟩ := even_case_reduce hab_cop hab_sum hab_mul
    have hx_pos : 0 < x := Nat.pos_of_mul_pos_right (hxy.symm ▸ hm_pos)
    have hy_pos : 0 < y := Nat.pos_of_mul_pos_left (hxy.symm ▸ hm_pos)
    have hx_le : x ≤ 150 := by nlinarith
    have hns := checkXTree_sound check_even_76_150 hx_pos (by omega) (by omega) hx_le (by rw [hxy]; omega) (by rw [hxy]; omega) (by decide) (by simp)
    exact notSq_sound hns hv2_eq
  · obtain ⟨ht_odd, _⟩ := hodd_u hu_odd
    have hAB_cop : A.Coprime B := by
      set d := A.gcd B
      have hd_4v2 : d ∣ 4 * v ^ 2 := hAB_sum ▸ dvd_add (Nat.gcd_dvd_left A B) (Nat.gcd_dvd_right A B)
      have hd_not2 : ¬ 2 ∣ d := fun h2 => by
        have h2B : 2 ∣ B := dvd_trans h2 (Nat.gcd_dvd_right A B)
        obtain ⟨k, rfl⟩ := ht_odd
        omega
      have hd_cop2 : d.Coprime 2 := (Nat.Prime.coprime_iff_not_dvd (by decide)).2 hd_not2 |>.symm
      have hd_v2 : d ∣ v ^ 2 := (hd_cop2.pow_right 2).dvd_of_dvd_mul_left hd_4v2
      have hd_not3 : ¬ 3 ∣ d := fun h3 =>
        hv_not3 (Nat.Prime.dvd_of_dvd_pow (by decide) (dvd_trans h3 hd_v2))
      have hd_cop3 : d.Coprime 3 := (Nat.Prime.coprime_iff_not_dvd (by decide)).2 hd_not3 |>.symm
      have hd_u8 : d ∣ u ^ 8 :=
        (hd_cop3.pow_right 5).dvd_of_dvd_mul_left
          (hAB_mul ▸ dvd_mul_of_dvd_left (Nat.gcd_dvd_left A B) B)
      have hd1 : d ∣ 1 :=
        ((hcop.pow_left 8).pow_right 2) ▸ Nat.dvd_gcd hd_u8 hd_v2
      exact Nat.eq_one_of_dvd_one hd1
    have h243 : 3 ^ 5 ∣ A ∨ 3 ^ 5 ∣ B :=
      prime_pow_dvd_or (by decide) hAB_cop ⟨u ^ 8, by linarith⟩
    have hxy_ex : ∃ x y : ℕ, x * y = u ∧ (2 * v) ^ 2 = 243 * x ^ 8 + y ^ 8 := by
      rcases h243 with hA | hB
      · obtain ⟨a, ha⟩ := hA
        have ha_cop : a.Coprime B := hAB_cop.coprime_dvd_left ⟨243, by linarith⟩
        have ha_mul : a * B = u ^ 8 := by
          have : 243 * (a * B) = 243 * u ^ 8 := by
            calc 243 * (a * B) = 3 ^ 5 * a * B := by ring
            _ = A * B := by rw [← ha]
            _ = 243 * u ^ 8 := hAB_mul
          omega
        obtain ⟨x, y, hax, hBy, hxy⟩ := coprime_mul_eq_pow ha_cop ha_mul
        refine ⟨x, y, hxy, ?_⟩
        calc (2 * v) ^ 2 = 4 * v ^ 2 := by ring
        _ = A + B := hAB_sum.symm
        _ = 243 * x ^ 8 + y ^ 8 := by rw [ha, hax, hBy]; ring
      · obtain ⟨b, hb⟩ := hB
        have hb_cop : A.Coprime b := hAB_cop.coprime_dvd_right ⟨243, by linarith⟩
        have hb_mul : A * b = u ^ 8 := by
          have : 243 * (A * b) = 243 * u ^ 8 := by
            calc 243 * (A * b) = A * (3 ^ 5 * b) := by ring
            _ = A * B := by rw [← hb]
            _ = 243 * u ^ 8 := hAB_mul
          omega
        obtain ⟨y, x, hAy, hbx, hxy⟩ := coprime_mul_eq_pow hb_cop hb_mul
        refine ⟨x, y, by linarith, ?_⟩
        calc (2 * v) ^ 2 = 4 * v ^ 2 := by ring
        _ = A + B := hAB_sum.symm
        _ = 243 * x ^ 8 + y ^ 8 := by rw [hb, hAy, hbx]; ring
    obtain ⟨x, y, hxy, hv2_eq⟩ := hxy_ex
    have hx_pos : 0 < x := Nat.pos_of_mul_pos_right (hxy.symm ▸ hu_pos)
    have hy_pos : 0 < y := Nat.pos_of_mul_pos_left (hxy.symm ▸ hu_pos)
    have hx_le : x ≤ 300 := by nlinarith
    have hxy_odd : x % 2 = 1 ∧ y % 2 = 1 := by
      obtain ⟨k, hk⟩ := hu_odd
      have h1 : (x * y) % 2 = 1 := by omega
      have : x % 2 = 0 ∨ x % 2 = 1 := Nat.mod_two_eq_zero_or_one x
      have : y % 2 = 0 ∨ y % 2 = 1 := Nat.mod_two_eq_zero_or_one y
      rcases ‹x % 2 = 0 ∨ x % 2 = 1› with hx | hx <;>
        rcases ‹y % 2 = 0 ∨ y % 2 = 1› with hy | hy
      · rw [Nat.mul_mod, hx, hy] at h1; omega
      · rw [Nat.mul_mod, hx, hy] at h1; omega
      · rw [Nat.mul_mod, hx, hy] at h1; omega
      · exact ⟨hx, hy⟩
    have hns := checkXTree_sound check_odd_151_300 hx_pos (by omega) (by omega) hx_le (by rw [hxy]; omega) (by rw [hxy]; omega) (by decide) (fun _ => hxy_odd)
    exact notSq_sound hns hv2_eq
