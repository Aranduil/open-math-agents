import OMAReductions.R_BealConjecture_beal_conjecture_R2_H1_R1_H1_R2_H3_R1_H2_R1_H2_R1_H2_R1

def bealA1200_eList : List (ℕ × ℕ) := [(5, 1), (5, 243), (5, 625), (7, 1), (11, 1)]

def bealA1200_bsearch (p e t : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | fuel + 1, lo, hi =>
    if lo < hi then
      if (((lo + hi) / 2 + e) ^ p - ((lo + hi) / 2) ^ p) = t then true
      else if (((lo + hi) / 2 + e) ^ p - ((lo + hi) / 2) ^ p) < t then
        bealA1200_bsearch p e t fuel ((lo + hi) / 2 + 1) hi
      else bealA1200_bsearch p e t fuel lo ((lo + hi) / 2)
    else false

def bealA1200_checkA (a : ℕ) : Bool :=
  bealA1200_eList.all fun pe => !(bealA1200_bsearch pe.1 pe.2 (a ^ pe.1) 14 1 8192)

def bealA1200_checkRange (lo n : ℕ) : Bool :=
  (List.range n).all fun i => bealA1200_checkA (lo + i)

theorem bealA1200_bsearch_complete {p e t : ℕ} (hp : 1 ≤ p) :
    ∀ fuel lo hi b : ℕ, lo ≤ b → b < hi → hi - lo < 2 ^ fuel → (b + e) ^ p - b ^ p = t →
      bealA1200_bsearch p e t fuel lo hi = true := by
  have key : ∀ q x y : ℕ, x ≤ y → (x + e) ^ q - x ^ q ≤ (y + e) ^ q - y ^ q := by
    intro q
    induction q with
    | zero => intro x y _; simp
    | succ q ih =>
      intro x y hxy
      have ex : ∀ z : ℕ, (z + e) ^ (q + 1) - z ^ (q + 1) = (z + e) * ((z + e) ^ q - z ^ q) + e * z ^ q := by
        intro z
        have hz : z ^ q ≤ (z + e) ^ q := Nat.pow_le_pow_left (by omega) q
        obtain ⟨D, hD⟩ := Nat.exists_eq_add_of_le hz
        rw [pow_succ, pow_succ, hD, Nat.add_sub_cancel_left]
        have : (z ^ q + D) * (z + e) = z ^ q * z + ((z + e) * D + e * z ^ q) := by ring
        rw [this, Nat.add_sub_cancel_left]
      rw [ex x, ex y]
      have h1 := ih x y hxy
      have h2 : (x + e) ≤ (y + e) := by omega
      have h3 : x ^ q ≤ y ^ q := Nat.pow_le_pow_left hxy q
      exact Nat.add_le_add (Nat.mul_le_mul h2 h1) (Nat.mul_le_mul_left e h3)
  intro fuel
  induction fuel with
  | zero =>
    intro lo hi b h1 h2 h3 _
    rw [pow_zero] at h3
    omega
  | succ n ih =>
    intro lo hi b h1 h2 h3 h4
    simp only [bealA1200_bsearch]
    have hlt : lo < hi := by omega
    rw [if_pos hlt]
    set m := (lo + hi) / 2 with hm
    by_cases heq : (m + e) ^ p - m ^ p = t
    · rw [if_pos heq]
    rw [if_neg heq]
    by_cases hl : (m + e) ^ p - m ^ p < t
    · rw [if_pos hl]
      have hbm : m < b := by
        by_contra hc
        push_neg at hc
        have := key p b m hc
        omega
      exact ih _ _ b (by omega) h2 (by rw [pow_succ] at h3; omega) h4
    · rw [if_neg hl]
      have hbm : b < m := by
        by_contra hc
        push_neg at hc
        have := key p m b hc
        omega
      exact ih _ _ b h1 (by omega) (by rw [pow_succ] at h3; omega) h4

theorem bealA1200_checkRange_spec {lo n a : ℕ} (h : bealA1200_checkRange lo n = true) (h1 : lo ≤ a) (h2 : a < lo + n) : bealA1200_checkA a = true := by
  unfold bealA1200_checkRange at h
  rw [List.all_eq_true] at h
  have h3 := h (a - lo) (List.mem_range.mpr (by omega))
  rwa [show lo + (a - lo) = a by omega] at h3

theorem bealA1200_checkA_spec {a p e : ℕ} (h : bealA1200_checkA a = true) (he : (p, e) ∈ bealA1200_eList) : bealA1200_bsearch p e (a ^ p) 14 1 8192 = false := by
  unfold bealA1200_checkA at h
  rw [List.all_eq_true] at h
  have h3 := h (p, e) he
  simpa using h3

theorem bealA1200_chk1 : bealA1200_checkRange 601 100 = true := by
  decide +kernel

theorem bealA1200_chk2 : bealA1200_checkRange 701 100 = true := by
  decide +kernel

theorem bealA1200_chk3 : bealA1200_checkRange 801 100 = true := by
  decide +kernel

theorem bealA1200_chk4 : bealA1200_checkRange 901 100 = true := by
  decide +kernel

theorem bealA1200_chk5 : bealA1200_checkRange 1001 100 = true := by
  decide +kernel

theorem bealA1200_chk6 : bealA1200_checkRange 1101 100 = true := by
  decide +kernel

theorem bealA1200_checkA_of_range {a : ℕ} (h1 : 600 < a) (h2 : a ≤ 1200) : bealA1200_checkA a = true := by
  by_cases k1 : a < 701
  · exact bealA1200_checkRange_spec bealA1200_chk1 (by omega) (by omega)
  by_cases k2 : a < 801
  · exact bealA1200_checkRange_spec bealA1200_chk2 (by omega) (by omega)
  by_cases k3 : a < 901
  · exact bealA1200_checkRange_spec bealA1200_chk3 (by omega) (by omega)
  by_cases k4 : a < 1001
  · exact bealA1200_checkRange_spec bealA1200_chk4 (by omega) (by omega)
  by_cases k5 : a < 1101
  · exact bealA1200_checkRange_spec bealA1200_chk5 (by omega) (by omega)
  exact bealA1200_checkRange_spec bealA1200_chk6 (by omega) (by omega)

theorem bealA1200_pow_add_lt {a b : ℕ} (ha : 0 < a) (hb : 0 < b) : ∀ n : ℕ, 2 ≤ n → a ^ n + b ^ n < (a + b) ^ n := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base =>
    have hab : 0 < a * b := Nat.mul_pos ha hb
    have h2 : (a + b) ^ 2 = a ^ 2 + b ^ 2 + 2 * (a * b) := by ring
    rw [h2]
    omega
  | succ n hn ih =>
    have h1 : 0 < a ^ n * b := Nat.mul_pos (pow_pos ha n) hb
    have hexp : (a ^ n + b ^ n) * (a + b) = a ^ n * a + b ^ n * b + (a ^ n * b + b ^ n * a) := by ring
    calc a ^ (n + 1) + b ^ (n + 1) = a ^ n * a + b ^ n * b := by rw [pow_succ, pow_succ]
      _ < (a ^ n + b ^ n) * (a + b) := by rw [hexp]; omega
      _ ≤ (a + b) ^ n * (a + b) := Nat.mul_le_mul_right _ ih.le
      _ = (a + b) ^ (n + 1) := (pow_succ _ _).symm

theorem bealA1200_c_lt_add {a b c p : ℕ} (ha : 0 < a) (hb : 0 < b) (hp : 2 ≤ p) (h : a ^ p + b ^ p = c ^ p) : c < a + b := by
  by_contra hc
  push_neg at hc
  have h1 : (a + b) ^ p ≤ c ^ p := Nat.pow_le_pow_left hc p
  have h2 := bealA1200_pow_add_lt ha hb p hp
  omega

theorem bealA1200_b_pow_lt {a b c p : ℕ} (hp : 2 ≤ p) (hbc : b < c) (h : a ^ p + b ^ p = c ^ p) : b ^ (p - 1) < a ^ p := by
  obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
  rw [Nat.add_sub_cancel]
  have h1 : b ^ q < (b + 1) ^ q := Nat.pow_lt_pow_left (by omega) (by omega)
  have h2 : (b + 1) ^ (q + 1) ≤ c ^ (q + 1) := Nat.pow_le_pow_left (by omega) (q + 1)
  have h3 : (b + 1) ^ (q + 1) = (b + 1) ^ q * b + (b + 1) ^ q := by ring
  have h4 : b ^ q * b ≤ (b + 1) ^ q * b := Nat.mul_le_mul_right b h1.le
  have h5 : b ^ (q + 1) = b ^ q * b := pow_succ b q
  omega

theorem bealA1200_p_small {a b p : ℕ} (hp5 : 5 ≤ p) (hpr : p.Prime) (ha : a ≤ 1200) (h2b : 2 ^ p ≤ b) (hb : b ^ (p - 1) < a ^ p) : p = 5 ∨ p = 7 ∨ p = 11 := by
  have h1 : 2 ^ (p * (p - 1)) ≤ b ^ (p - 1) := by
    rw [pow_mul]
    exact Nat.pow_le_pow_left h2b (p - 1)
  have h2 : a ^ p ≤ 2048 ^ p := Nat.pow_le_pow_left (by omega) p
  have h3 : (2048 : ℕ) ^ p = 2 ^ (11 * p) := by
    rw [pow_mul]
    norm_num
  have hp12 : p < 12 := by
    by_contra hc
    push_neg at hc
    have hle : 11 * p ≤ p * (p - 1) := by
      have h11 : 11 ≤ p - 1 := by omega
      calc 11 * p ≤ (p - 1) * p := Nat.mul_le_mul_right p h11
        _ = p * (p - 1) := Nat.mul_comm _ _
    have h4 : 2 ^ (11 * p) ≤ 2 ^ (p * (p - 1)) := Nat.pow_le_pow_right (by norm_num) hle
    omega
  interval_cases p <;> first | omega | norm_num at hpr

theorem bealA1200_b_lt_8192 {a b p : ℕ} (hp : p = 5 ∨ p = 7 ∨ p = 11) (ha : a ≤ 1200) (hb : b ^ (p - 1) < a ^ p) : b < 8192 := by
  by_contra hc
  push_neg at hc
  rcases hp with rfl | rfl | rfl
  · have hb' : b ^ 4 < a ^ 5 := hb
    have h1 : 8192 ^ 4 ≤ b ^ 4 := Nat.pow_le_pow_left hc 4
    have h2 : a ^ 5 ≤ 1200 ^ 5 := Nat.pow_le_pow_left ha 5
    have h3 := lt_of_le_of_lt h1 (lt_of_lt_of_le hb' h2)
    norm_num at h3
  · have hb' : b ^ 6 < a ^ 7 := hb
    have h1 : 8192 ^ 6 ≤ b ^ 6 := Nat.pow_le_pow_left hc 6
    have h2 : a ^ 7 ≤ 1200 ^ 7 := Nat.pow_le_pow_left ha 7
    have h3 := lt_of_le_of_lt h1 (lt_of_lt_of_le hb' h2)
    norm_num at h3
  · have hb' : b ^ 10 < a ^ 11 := hb
    have h1 : 8192 ^ 10 ≤ b ^ 10 := Nat.pow_le_pow_left hc 10
    have h2 : a ^ 11 ≤ 1200 ^ 11 := Nat.pow_le_pow_left ha 11
    have h3 := lt_of_le_of_lt h1 (lt_of_lt_of_le hb' h2)
    norm_num at h3

theorem bealA1200_e_mem {p u e : ℕ} (hp : p = 5 ∨ p = 7 ∨ p = 11) (hu : Odd u) (hu0 : 0 < u) (he : e = u ^ p ∨ e = p ^ (p - 1) * u ^ p) (hlt : e < 1200) : (p, e) ∈ bealA1200_eList := by
  obtain ⟨k, rfl⟩ := hu
  have hp5 : 5 ≤ p := by rcases hp with rfl | rfl | rfl <;> norm_num
  have h2 : (2 * k + 1) ^ p ≤ e := by
    rcases he with rfl | rfl
    · exact le_rfl
    · exact Nat.le_mul_of_pos_left _ (pow_pos (by omega) _)
  have hk : k ≤ 1 := by
    by_contra h
    push_neg at h
    have h5 : 5 ≤ 2 * k + 1 := by omega
    have h3 : 5 ^ p ≤ (2 * k + 1) ^ p := Nat.pow_le_pow_left h5 p
    have h4 : 3125 ≤ 5 ^ p := by
      calc (3125 : ℕ) = 5 ^ 5 := by norm_num
        _ ≤ 5 ^ p := Nat.pow_le_pow_right (by norm_num) hp5
    omega
  interval_cases k <;> rcases hp with rfl | rfl | rfl <;> rcases he with rfl | rfl <;>
    first
    | decide
    | (norm_num at hlt; done)
    | (simp [bealA1200_eList] at hlt ⊢)

theorem OMA.solution : OMA.R_BealConjecture_beal_conjecture_R2_H1_R1_H1_R2_H3_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro a b c p u v r1 r2 hlo hhi ha3 hb6 hac_lt hbc_lt hc15 hao h2b hco hab hac hbc hp hpodd hp5 hr1 hr2 hr12 hr1c hr2c hodd_b h2p h32 hu hv huo hvo hpv huv hcases heq
  have ha : 0 < a := by omega
  have hb : 0 < b := by omega
  have hp2 : 2 ≤ p := by omega
  have hclt : c < a + b := bealA1200_c_lt_add ha hb hp2 heq
  have hbpow : b ^ (p - 1) < a ^ p := bealA1200_b_pow_lt hp2 hbc_lt heq
  have h2pb : 2 ^ p ≤ b := by
    have hpos : 0 < c - a := by omega
    have h1 := Nat.le_of_dvd hpos h2p
    exact h1.trans (by omega)
  have hpc : p = 5 ∨ p = 7 ∨ p = 11 := bealA1200_p_small hp5 hp hhi h2pb hbpow
  have hb8192 : b < 8192 := bealA1200_b_lt_8192 hpc hhi hbpow
  have hecase : c - b = u ^ p ∨ c - b = p ^ (p - 1) * u ^ p :=
    hcases.imp (fun h => h.2.2.1) (fun h => h.2.2.1)
  have hmem : (p, c - b) ∈ bealA1200_eList := bealA1200_e_mem hpc huo hu hecase (by omega)
  have hf : (b + (c - b)) ^ p - b ^ p = a ^ p := by
    rw [show b + (c - b) = c by omega]
    omega
  have hs := bealA1200_bsearch_complete (p := p) (e := c - b) (t := a ^ p) (by omega) 14 1 8192 b (by omega) hb8192 (by norm_num) hf
  have hck := bealA1200_checkA_spec (bealA1200_checkA_of_range hlo hhi) hmem
  rw [hs] at hck
  exact absurd hck (by decide)
