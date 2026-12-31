import OMAReductions.R_BealConjecture_beal_conjecture_R2_H1_R1_H1_R2_H3_R1_H2_R1_H2_R1_H1_R1

theorem sub_pow_ge_aux (x d : ℕ) : ∀ n : ℕ, x ^ (n + 1) + (n + 1) * x ^ n * d ≤ (x + d) ^ (n + 1) := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    have h := Nat.mul_le_mul_right (x + d) ih
    have e : (x ^ (n + 1) + (n + 1) * x ^ n * d) * (x + d)
        = x ^ (n + 1 + 1) + (n + 1 + 1) * x ^ (n + 1) * d + (n + 1) * x ^ n * d * d := by ring
    have e2 : (x + d) ^ (n + 1) * (x + d) = (x + d) ^ (n + 1 + 1) := by ring
    rw [e, e2] at h
    exact le_trans (Nat.le_add_right _ _) h

theorem sub_pow_ge {x y n : ℕ} (hxy : x < y) (hn : 1 ≤ n) : x ^ n + n * x ^ (n - 1) * (y - x) ≤ y ^ n := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  obtain ⟨d, rfl⟩ : ∃ d, y = x + d := ⟨y - x, by omega⟩
  rw [show m + 1 - 1 = m by omega, show x + d - x = d by omega]
  exact sub_pow_ge_aux x d m

theorem p_pow_ineq {a b p : ℕ} (ha : 0 < a) (hp : 2 ≤ p) (h1 : p * a ^ (p - 1) * 2 ^ p ≤ b ^ p) (h2 : p * b ^ (p - 1) ≤ a ^ p) : p ^ (2 * p - 1) * 2 ^ (p * (p - 1)) ≤ a ^ (2 * p - 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, p = m + 1 := ⟨p - 1, by omega⟩
  rw [show 2 * (m + 1) - 1 = 2 * m + 1 by omega]
  simp only [Nat.add_sub_cancel] at h1 h2 ⊢
  have k1 := Nat.pow_le_pow_left h1 m
  have k2 := Nat.pow_le_pow_left h2 (m + 1)
  have e1 : ((m + 1) * a ^ m * 2 ^ (m + 1)) ^ m = (m + 1) ^ m * a ^ (m * m) * 2 ^ ((m + 1) * m) := by
    rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul]
  have e2 : (b ^ (m + 1)) ^ m = b ^ ((m + 1) * m) := (pow_mul b (m + 1) m).symm
  have e3 : ((m + 1) * b ^ m) ^ (m + 1) = (m + 1) ^ (m + 1) * b ^ ((m + 1) * m) := by
    rw [mul_pow, ← pow_mul, Nat.mul_comm m (m + 1)]
  have e4 : (a ^ (m + 1)) ^ (m + 1) = a ^ (m * m) * a ^ (2 * m + 1) := by
    rw [← pow_mul, ← pow_add]
    congr 1
    ring
  have e5 : (m + 1) ^ (2 * m + 1) = (m + 1) ^ (m + 1) * (m + 1) ^ m := by
    rw [← pow_add]
    congr 1
    omega
  rw [e1, e2] at k1
  rw [e3, e4] at k2
  rw [e5]
  have hX : 0 < a ^ (m * m) := pow_pos ha _
  generalize a ^ (m * m) = X at *
  generalize (m + 1) ^ (m + 1) = R at *
  generalize (m + 1) ^ m = Q at *
  generalize 2 ^ ((m + 1) * m) = Y at *
  generalize b ^ ((m + 1) * m) = Z at *
  refine Nat.le_of_mul_le_mul_left ?_ hX
  calc X * (R * Q * Y) = R * (Q * X * Y) := by ring
    _ ≤ R * Z := Nat.mul_le_mul_left _ k1
    _ ≤ X * a ^ (2 * m + 1) := k2

theorem big_p {a p : ℕ} (hp : 13 ≤ p) (ha : a ≤ 600) : a ^ (2 * p - 1) < p ^ (2 * p - 1) * 2 ^ (p * (p - 1)) := by
  have h1 : a < 64 * p := by omega
  have hn : 2 * p - 1 ≠ 0 := by omega
  have h2 : a ^ (2 * p - 1) < (64 * p) ^ (2 * p - 1) := Nat.pow_lt_pow_left h1 hn
  have h3 : 6 * (2 * p - 1) ≤ p * (p - 1) := by
    have := Nat.mul_le_mul_left p (show 12 ≤ p - 1 by omega)
    generalize p * (p - 1) = M at *
    omega
  have h64 : (64 : ℕ) ^ (2 * p - 1) = 2 ^ (6 * (2 * p - 1)) := by
    rw [pow_mul]; norm_num
  have h4 : (64 : ℕ) ^ (2 * p - 1) ≤ 2 ^ (p * (p - 1)) := by
    rw [h64]
    exact Nat.pow_le_pow_right (by norm_num) h3
  calc a ^ (2 * p - 1) < (64 * p) ^ (2 * p - 1) := h2
    _ = p ^ (2 * p - 1) * 64 ^ (2 * p - 1) := by rw [mul_pow, mul_comm]
    _ ≤ p ^ (2 * p - 1) * 2 ^ (p * (p - 1)) := Nat.mul_le_mul_left _ h4

theorem p_le_11 {a b c p : ℕ} (ha : 0 < a) (ha600 : a ≤ 600) (hpodd : Odd p) (hp5 : 5 ≤ p) (hac : a < c) (hbc : b < c) (h2p : 2 ^ p ∣ c - a) (heq : a ^ p + b ^ p = c ^ p) : p ≤ 11 := by
  by_contra hcon
  have hp13 : 13 ≤ p := by obtain ⟨k, hk⟩ := hpodd; omega
  have h2 : 2 ^ p ≤ c - a := Nat.le_of_dvd (by omega) h2p
  have hA := sub_pow_ge (n := p) hac (by omega)
  have hB := sub_pow_ge (n := p) hbc (by omega)
  have hm1 : p * a ^ (p - 1) * 2 ^ p ≤ p * a ^ (p - 1) * (c - a) := Nat.mul_le_mul_left _ h2
  have hm2 : p * b ^ (p - 1) * 1 ≤ p * b ^ (p - 1) * (c - b) := Nat.mul_le_mul_left _ (by omega)
  have h1 : p * a ^ (p - 1) * 2 ^ p ≤ b ^ p := by first | omega | linarith
  have h1' : p * b ^ (p - 1) ≤ a ^ p := by first | omega | linarith
  exact absurd (p_pow_ineq ha (by omega) h1 h1') (not_le.mpr (big_p hp13 ha600))

theorem gap_step (a e k u v w z : ℕ) (ih : u + v ≤ w + z) (hzu : z ≤ u) (hwu : u ≤ w) : u * (a + k) + v * (a + e) ≤ w * (a + e + k) + z * a := by
  nlinarith [Nat.mul_le_mul_left (a + e) ih, Nat.mul_le_mul_left e hzu, Nat.mul_le_mul_left k hwu]

theorem gap_step_lt (a e k u v w z : ℕ) (ih : u + v ≤ w + z) (hzu : z ≤ u) (hwu : u < w) (hk : 0 < k) : u * (a + k) + v * (a + e) < w * (a + e + k) + z * a := by
  have hk' : k * u < k * w := by
    first
    | exact Nat.mul_lt_mul_of_pos_left hwu hk
    | exact (Nat.mul_lt_mul_left hk).mpr hwu
    | nlinarith
  nlinarith [Nat.mul_le_mul_left (a + e) ih, Nat.mul_le_mul_left e hzu, hk']

theorem gap_aux (a e k : ℕ) : ∀ n : ℕ, (a + k) ^ n + (a + e) ^ n ≤ (a + e + k) ^ n + a ^ n := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    have hzu : a ^ n ≤ (a + k) ^ n := Nat.pow_le_pow_left (by omega) n
    have hwu : (a + k) ^ n ≤ (a + e + k) ^ n := Nat.pow_le_pow_left (by omega) n
    rw [pow_succ (a + k) n, pow_succ (a + e) n, pow_succ (a + e + k) n, pow_succ a n]
    exact gap_step a e k _ _ _ _ ih hzu hwu

theorem gap_mono_lt {D p x y : ℕ} (hD : 0 < D) (hp : 2 ≤ p) (hxy : x < y) : (x + D) ^ p + y ^ p < (y + D) ^ p + x ^ p := by
  obtain ⟨m, rfl⟩ : ∃ m, p = m + 2 := ⟨p - 2, by omega⟩
  obtain ⟨e, rfl⟩ : ∃ e, y = x + e := ⟨y - x, by omega⟩
  have ih := gap_aux x e D (m + 1)
  have hzu : x ^ (m + 1) ≤ (x + D) ^ (m + 1) := Nat.pow_le_pow_left (by omega) (m + 1)
  have hwu : (x + D) ^ (m + 1) < (x + e + D) ^ (m + 1) := Nat.pow_lt_pow_left (by omega) (by omega)
  rw [pow_succ (x + D) (m + 1), pow_succ (x + e) (m + 1), pow_succ (x + e + D) (m + 1), pow_succ x (m + 1)]
  exact gap_step_lt x e D _ _ _ _ ih hzu hwu hD

theorem gap_mono_le {D p x y : ℕ} (hD : 0 < D) (hp : 2 ≤ p) (hxy : x ≤ y) : (x + D) ^ p + y ^ p ≤ (y + D) ^ p + x ^ p := by
  rcases Nat.lt_or_ge x y with h | h
  · exact (gap_mono_lt hD hp h).le
  · have hxy' : x = y := le_antisymm hxy h
    subst hxy'
    exact le_refl _

theorem thresh_no_sol {a p D t : ℕ} (hD : 0 < D) (hp : 2 ≤ p) (h1 : a ^ p + t ^ p ≤ (t + D) ^ p) (h2 : a ^ p + t ^ p ≠ (t + D) ^ p) (h3 : t = 0 ∨ (t - 1 + D) ^ p < a ^ p + (t - 1) ^ p) (b : ℕ) : a ^ p + b ^ p ≠ (b + D) ^ p := by
  intro heq
  rcases lt_trichotomy b t with hlt | rfl | hgt
  · rcases h3 with h0 | h3
    · omega
    · have hm := gap_mono_le (p := p) hD hp (show b ≤ t - 1 by omega)
      first | omega | linarith
  · exact h2 heq
  · have hm := gap_mono_lt (p := p) hD hp hgt
    first | omega | linarith

theorem cert : ((List.range 150).all fun i =>
    decide ((451 + i) % 2 = 0) || (List.range 25).all fun w =>
      decide (w = 0) || decide ((451 + i) % w ≠ 0) || [5, 7, 11].all fun p =>
        [w, (451 + i) / w].all fun u => [u ^ p, p ^ (p - 1) * u ^ p].all fun D =>
          (fun t : ℕ => decide ((451 + i) ^ p + t ^ p ≤ (t + D) ^ p) &&
              decide ((451 + i) ^ p + t ^ p ≠ (t + D) ^ p) &&
              decide (t = 0 ∨ (t - 1 + D) ^ p < (451 + i) ^ p + (t - 1) ^ p))
            (Nat.rec (motive := fun _ => ℕ × ℕ) ((0 : ℕ), (8192 : ℕ))
              (fun _ st => bif Nat.ble ((451 + i) ^ p + ((st.1 + st.2) / 2) ^ p) (((st.1 + st.2) / 2 + D) ^ p)
                then (st.1, (st.1 + st.2) / 2) else ((st.1 + st.2) / 2 + 1, st.2)) 16 : ℕ × ℕ).1) = true := by
  decide +kernel

theorem cert_apply {a u p : ℕ} (h450 : 450 < a) (h600 : a ≤ 600) (hao : Odd a) (hu : 0 < u) (hua : u ∣ a) (hp : p = 5 ∨ p = 7 ∨ p = 11) (D : ℕ) (hD : D = u ^ p ∨ D = p ^ (p - 1) * u ^ p) : ∃ t, a ^ p + t ^ p ≤ (t + D) ^ p ∧ a ^ p + t ^ p ≠ (t + D) ^ p ∧ (t = 0 ∨ (t - 1 + D) ^ p < a ^ p + (t - 1) ^ p) := by
  obtain ⟨i, hi, rfl⟩ : ∃ i, i < 150 ∧ a = 451 + i := ⟨a - 451, by omega, by omega⟩
  obtain ⟨w, hw25, hw0, hwa, hu_mem⟩ : ∃ w, w < 25 ∧ 0 < w ∧ w ∣ 451 + i ∧ (u = w ∨ u = (451 + i) / w) := by
    by_cases hu25 : u < 25
    · exact ⟨u, hu25, hu, hua, Or.inl rfl⟩
    · obtain ⟨k, hk⟩ := hua
      have hk_pos : 0 < k := Nat.pos_of_ne_zero (by rintro rfl; rw [Nat.mul_zero] at hk; omega)
      have hk25 : k < 25 := by
        by_contra h
        have := Nat.mul_le_mul (show 25 ≤ u by omega) (show 25 ≤ k by omega)
        omega
      refine ⟨k, hk25, hk_pos, ⟨u, by rw [hk, Nat.mul_comm]⟩, Or.inr ?_⟩
      rw [hk, Nat.mul_div_cancel u hk_pos]
  have hp' : p ∈ [5, 7, 11] := by rcases hp with h | h | h <;> simp [h]
  have hu' : u ∈ [w, (451 + i) / w] := by rcases hu_mem with h | h <;> simp [h]
  have hD' : D ∈ [u ^ p, p ^ (p - 1) * u ^ p] := by rcases hD with h | h <;> simp [h]
  have c1 := List.all_eq_true.mp cert i (List.mem_range.mpr hi)
  simp only [Bool.or_eq_true, decide_eq_true_eq] at c1
  rcases c1 with c1 | c1
  · exfalso; obtain ⟨k, hk⟩ := hao; omega
  have c2 := List.all_eq_true.mp c1 w (List.mem_range.mpr hw25)
  simp only [Bool.or_eq_true, decide_eq_true_eq] at c2
  rcases c2 with (c2 | c2) | c2
  · omega
  · exact absurd (Nat.mod_eq_zero_of_dvd hwa) c2
  have c3 := List.all_eq_true.mp c2 p hp'
  have c4 := List.all_eq_true.mp c3 u hu'
  have c5 := List.all_eq_true.mp c4 D hD'
  simp only [Bool.and_eq_true, decide_eq_true_eq] at c5
  exact ⟨_, c5.1.1, c5.1.2, c5.2⟩

theorem OMA.solution : OMA.R_BealConjecture_beal_conjecture_R2_H1_R1_H1_R2_H3_R1_H2_R1_H2_R1_H1_R1.H2 := by
  intro a b c p u v r1 r2 h450 h600 ha3 hb6 hac_lt hbc_lt hc15 hao h2b hco hab hac hbc hp hpodd hp5 hr1 hr2 hr12 hr1c hr2c hrb h2p h32 hu hv huo hvo hpv huv hcases heq
  have hp11 : p ≤ 11 := p_le_11 (by omega) h600 hpodd hp5 hac_lt hbc_lt h2p heq
  have hpset : p = 5 ∨ p = 7 ∨ p = 11 := by
    interval_cases p <;> first | (left; rfl) | (right; left; rfl) | (right; right; rfl) | exact absurd hp (by norm_num)
  have hua : u ∣ a := by
    rcases hcases with ⟨_, h, _⟩ | ⟨_, h, _⟩
    · exact ⟨v, h.symm⟩
    · exact ⟨p * v, by rw [← h]; ring⟩
  have hcb : b + (c - b) = c := by omega
  rcases hcases with ⟨_, _, hD, _⟩ | ⟨_, _, hD, _⟩
  · obtain ⟨t, ht1, ht2, ht3⟩ := cert_apply h450 h600 hao hu hua hpset (u ^ p) (Or.inl rfl)
    exact thresh_no_sol (pow_pos hu p) (by omega) ht1 ht2 ht3 b (by rw [← hD, hcb]; exact heq)
  · obtain ⟨t, ht1, ht2, ht3⟩ := cert_apply h450 h600 hao hu hua hpset (p ^ (p - 1) * u ^ p) (Or.inr rfl)
    exact thresh_no_sol (Nat.mul_pos (pow_pos hp.pos _) (pow_pos hu p)) (by omega) ht1 ht2 ht3 b (by rw [← hD, hcb]; exact heq)
