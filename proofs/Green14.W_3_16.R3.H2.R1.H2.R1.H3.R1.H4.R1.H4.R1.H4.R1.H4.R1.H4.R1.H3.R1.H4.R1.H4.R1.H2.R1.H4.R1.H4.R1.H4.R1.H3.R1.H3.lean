import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1
import Mathlib

/-! Split of `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H4.R1.H4.R1.H2.R1.H4.R1.H4.R1.H4.R1.H3.R1.H3` into 3 balanced sub-branches (p = 115). -/

namespace OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H3_R1

/-- Sub-branch 1 for p = 115. -/
def H1 : Prop :=
  ∀ c : ℕ → Fin 2, ∀ p : ℕ, 115 ≤ p → p ≤ 115 →
    (∃ F ∈ ([
      [(116, 1), (117, 1), (118, 1), (119, 1), (114, 1), (125, 1), (126, 1), (113, 1), (127, 1), (128, 1), (130, 1), (131, 0), (132, 0), (110, 1), (106, 1), (112, 1), (108, 1)]] : List (List (ℕ × Fin 2))), ∀ q ∈ F, c q.1 = q.2) →
    c p = 0 → c (239 - p) = 1 →
    (∀ z : ℕ, p < z → z ≤ 119 → c (239 - z) = c z) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 2 * d ≤ 238 → ∃ i < 3, c (a + i * d) = 1) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 15 * d ≤ 238 → ∃ i < 16, c (a + i * d) = 0) →
    False

/-- Sub-branch 2 for p = 115. -/
def H2 : Prop :=
  ∀ c : ℕ → Fin 2, ∀ p : ℕ, 115 ≤ p → p ≤ 115 →
    (∃ F ∈ ([
      [(116, 1), (117, 1), (118, 1), (119, 1), (114, 1), (125, 1), (126, 1), (113, 1), (127, 1), (128, 1), (130, 1), (131, 0), (132, 0), (110, 1), (106, 0)],
      [(116, 1), (117, 1), (118, 1), (119, 1), (114, 1), (125, 1), (126, 1), (113, 1), (127, 1), (128, 1), (130, 1), (131, 0), (132, 0), (110, 1), (106, 1), (112, 0)]] : List (List (ℕ × Fin 2))), ∀ q ∈ F, c q.1 = q.2) →
    c p = 0 → c (239 - p) = 1 →
    (∀ z : ℕ, p < z → z ≤ 119 → c (239 - z) = c z) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 2 * d ≤ 238 → ∃ i < 3, c (a + i * d) = 1) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 15 * d ≤ 238 → ∃ i < 16, c (a + i * d) = 0) →
    False

/-- Sub-branch 3 for p = 115. -/
def H3 : Prop :=
  ∀ c : ℕ → Fin 2, ∀ p : ℕ, 115 ≤ p → p ≤ 115 →
    (∃ F ∈ ([
      [(116, 1), (117, 1), (118, 1), (119, 1), (114, 1), (125, 1), (126, 1), (113, 1), (127, 1), (128, 1), (130, 1), (131, 0), (132, 0), (110, 0)],
      [(116, 1), (117, 1), (118, 1), (119, 1), (114, 1), (125, 1), (126, 1), (113, 1), (127, 1), (128, 1), (130, 1), (131, 0), (132, 0), (110, 1), (106, 1), (112, 1), (108, 0)]] : List (List (ℕ × Fin 2))), ∀ q ∈ F, c q.1 = q.2) →
    c p = 0 → c (239 - p) = 1 →
    (∀ z : ℕ, p < z → z ≤ 119 → c (239 - z) = c z) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 2 * d ≤ 238 → ∃ i < 3, c (a + i * d) = 1) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 15 * d ≤ 238 → ∃ i < 16, c (a + i * d) = 0) →
    False

theorem main : H1 → H2 → H3 → OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1.H3 := by
  intro h1 h2 h3 c p hlo hhi hc hp hq hsym hr hb
  have two (b : Fin 2) : b = 0 ∨ b = 1 := by fin_cases b <;> simp
  obtain ⟨F, hF, hmem⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  subst hF
  have hb0 : c 116 = 1 := hmem (116, 1) (by decide)
  have hb1 : c 117 = 1 := hmem (117, 1) (by decide)
  have hb2 : c 118 = 1 := hmem (118, 1) (by decide)
  have hb3 : c 119 = 1 := hmem (119, 1) (by decide)
  have hb4 : c 114 = 1 := hmem (114, 1) (by decide)
  have hb5 : c 125 = 1 := hmem (125, 1) (by decide)
  have hb6 : c 126 = 1 := hmem (126, 1) (by decide)
  have hb7 : c 113 = 1 := hmem (113, 1) (by decide)
  have hb8 : c 127 = 1 := hmem (127, 1) (by decide)
  have hb9 : c 128 = 1 := hmem (128, 1) (by decide)
  have hb10 : c 130 = 1 := hmem (130, 1) (by decide)
  have hb11 : c 131 = 0 := hmem (131, 0) (by decide)
  have hb12 : c 132 = 0 := hmem (132, 0) (by decide)
  rcases two (c 110) with hw110_0 | hw110_0
  ·
    exact h3 c p hlo hhi ⟨[(116, 1), (117, 1), (118, 1), (119, 1), (114, 1), (125, 1), (126, 1), (113, 1), (127, 1), (128, 1), (130, 1), (131, 0), (132, 0), (110, 0)], by decide, by simp [hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7, hb8, hb9, hb10, hb11, hb12, hw110_0]⟩ hp hq hsym hr hb
  ·
    rcases two (c 106) with hw106_1 | hw106_1
    ·
      exact h2 c p hlo hhi ⟨[(116, 1), (117, 1), (118, 1), (119, 1), (114, 1), (125, 1), (126, 1), (113, 1), (127, 1), (128, 1), (130, 1), (131, 0), (132, 0), (110, 1), (106, 0)], by decide, by simp [hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7, hb8, hb9, hb10, hb11, hb12, hw110_0, hw106_1]⟩ hp hq hsym hr hb
    ·
      rcases two (c 112) with hw112_2 | hw112_2
      ·
        exact h2 c p hlo hhi ⟨[(116, 1), (117, 1), (118, 1), (119, 1), (114, 1), (125, 1), (126, 1), (113, 1), (127, 1), (128, 1), (130, 1), (131, 0), (132, 0), (110, 1), (106, 1), (112, 0)], by decide, by simp [hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7, hb8, hb9, hb10, hb11, hb12, hw110_0, hw106_1, hw112_2]⟩ hp hq hsym hr hb
      ·
        rcases two (c 108) with hw108_3 | hw108_3
        ·
          exact h3 c p hlo hhi ⟨[(116, 1), (117, 1), (118, 1), (119, 1), (114, 1), (125, 1), (126, 1), (113, 1), (127, 1), (128, 1), (130, 1), (131, 0), (132, 0), (110, 1), (106, 1), (112, 1), (108, 0)], by decide, by simp [hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7, hb8, hb9, hb10, hb11, hb12, hw110_0, hw106_1, hw112_2, hw108_3]⟩ hp hq hsym hr hb
        ·
          exact h1 c p hlo hhi ⟨[(116, 1), (117, 1), (118, 1), (119, 1), (114, 1), (125, 1), (126, 1), (113, 1), (127, 1), (128, 1), (130, 1), (131, 0), (132, 0), (110, 1), (106, 1), (112, 1), (108, 1)], by decide, by simp [hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7, hb8, hb9, hb10, hb11, hb12, hw110_0, hw106_1, hw112_2, hw108_3]⟩ hp hq hsym hr hb

end OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H3_R1

section

/-! Compacted lane-parallel no-fold `rejectFast` certificate for `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H4.R1.H4.R1.H2.R1.H4.R1.H4.R1.H4.R1.H3.R1.H3.R1.H1` (p = 115).
Adapted from merged/open W(3, 15) and W(3, 16) lane-parallel propagation and compaction
certificates by Michael Siebert, @para1lel, @bigdegenenergy, @jmillertasirio, and @wholien. -/

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1

variable {e : Nat}

/-- Colourings (true = red) on the cells below 238 whose cells in `[e, 237 - e]` agree with their mirrors. -/
def Sym (e N : Nat) (c : Nat → Bool) : Prop :=
  N = 238 ∧ ∀ x, e ≤ x → x < 238 - e → c x = c (237 - x)
def Goal (e N : Nat) (c : Nat → Bool) : Prop :=
  (∃ (b : Bool) (a d : Nat), 0 < d ∧ a + (if b then 2 else 15) * d < N ∧
    ∀ t : Fin 16, t.val ≤ (if b then 2 else 15) → c (a + t.val * d) = b) ∨ ¬ Sym e N c
def Bit (m i : Nat) : Prop := m.testBit i = true
@[simp] lemma bit_or {a b i} : Bit (Nat.lor a b) i ↔ Bit a i ∨ Bit b i := by
  change (a ||| b).testBit i = true ↔ _; simp [Bit]
@[simp] lemma bit_and {a b i} : Bit (Nat.land a b) i ↔ Bit a i ∧ Bit b i := by
  change (a &&& b).testBit i = true ↔ _; simp [Bit]
@[simp] lemma bit_down {a k i} : Bit (Nat.shiftRight a k) i ↔ Bit a (i + k) := by
  change (a >>> k).testBit i = true ↔ _; simp [Bit, Nat.add_comm]
lemma bit_up {a k i} : Bit (Nat.shiftLeft a k) i ↔ k ≤ i ∧ Bit a (i - k) := by
  change (a <<< k).testBit i = true ↔ _
  simp [Bit, Nat.testBit_shiftLeft, decide_eq_true_eq]
lemma shl_eq (a b : Nat) : Nat.shiftLeft a b = a * 2 ^ b := Nat.shiftLeft_eq a b
lemma pow_dbl (n : Nat) : 2 ^ (360 * 2 ^ (n + 1)) = 2 ^ (360 * 2 ^ n) * 2 ^ (360 * 2 ^ n) := by
  rw [Nat.pow_succ, Nat.mul_two, Nat.mul_add, Nat.pow_add]
lemma testBit_lor' (a b i : Nat) : (Nat.lor a b).testBit i = (a.testBit i || b.testBit i) := by
  change (a ||| b).testBit i = _; rw [Nat.testBit_lor]
lemma testBit_land' (a b i : Nat) : (Nat.land a b).testBit i = (a.testBit i && b.testBit i) := by
  change (a &&& b).testBit i = _; rw [Nat.testBit_land]
lemma testBit_xor' (a b i : Nat) : (Nat.xor a b).testBit i = (a.testBit i != b.testBit i) := by
  change (a ^^^ b).testBit i = _; simp [Nat.testBit_xor]
lemma testBit_shl' (a k i : Nat) : (Nat.shiftLeft a k).testBit i = (decide (k ≤ i) && a.testBit (i - k)) := by
  change (a <<< k).testBit i = _; rw [Nat.testBit_shiftLeft]
def low (n : Nat) : Nat := Nat.sub (Nat.shiftLeft 1 n) 1
@[simp] lemma bit_low {n i} : Bit (low n) i ↔ i < n := by
  change ((1 <<< n) - 1).testBit i = true ↔ _
  rw [Nat.shiftLeft_eq, one_mul]
  simp [Nat.testBit_two_pow_sub_one, decide_eq_true_eq]
def joinBits (k a b : Nat) : Nat :=
  Nat.lor (Nat.land a (low k)) (Nat.shiftLeft b k)
lemma join_lo {k a b i} (hi : i < k) : Bit (joinBits k a b) i ↔ Bit a i := by
  change Bit (Nat.lor (Nat.land a (low k)) (Nat.shiftLeft b k)) i ↔ Bit a i
  rw [bit_or, bit_and, bit_low, bit_up]
  have hnot : ¬ k ≤ i := Nat.not_le_of_gt hi
  simp [hi, hnot]
lemma join_hi {k a b i} (hi : k ≤ i) : Bit (joinBits k a b) i ↔ Bit b (i - k) := by
  change Bit (Nat.lor (Nat.land a (low k)) (Nat.shiftLeft b k)) i ↔ Bit b (i - k)
  rw [bit_or, bit_and, bit_low, bit_up]
  have hnot : ¬ i < k := Nat.not_lt_of_ge hi
  simp [hi, hnot]
private lemma one_lt_two_pow_n (n : Nat) (hn : 0 < n) : 1 < 2 ^ n :=
  Nat.one_lt_two_pow (Nat.ne_of_gt hn)
private lemma one_lt_two_pow_360 : 1 < 2 ^ 360 := one_lt_two_pow_n 360 (by decide)
private lemma two_pow_lt_n (a b : Nat) (hab : a < b) : 2 ^ a < 2 ^ b :=
  Nat.pow_lt_pow_right Nat.one_lt_two hab
private lemma two_pow_238_lt_360 : 2 ^ 238 < 2 ^ 360 := two_pow_lt_n 238 360 (by decide)
def tiles : Nat → Nat → Nat
  | 0, m => m
  | n + 1, m =>
    let v := tiles n m
    Nat.lor v (Nat.shiftLeft v (Nat.shiftLeft 360 n))
lemma tiles_shift_eq (n : Nat) : Nat.shiftLeft 360 n = 360 * 2 ^ n := by
  change 360 <<< n = 360 * 2 ^ n
  rw [Nat.shiftLeft_eq]
lemma tiles_bound (n : Nat) {m : Nat} (hm : m < 2 ^ 360) : tiles n m < 2 ^ (360 * 2 ^ n) := by
  induction n with
  | zero => rw [tiles, Nat.pow_zero, Nat.mul_one]; exact hm
  | succ n ih =>
    rw [tiles, tiles_shift_eq]
    change (tiles n m ||| (tiles n m <<< (360 * 2 ^ n))) < _
    apply Nat.or_lt_two_pow
    · exact lt_of_lt_of_le ih (Nat.pow_le_pow_right (by decide) (by rw [Nat.pow_succ]; omega))
    · rw [Nat.shiftLeft_eq, Nat.pow_succ, show 360 * (2 ^ n * 2) = 360 * 2 ^ n + 360 * 2 ^ n by omega, Nat.pow_add]
      exact Nat.mul_lt_mul_of_pos_right ih (Nat.two_pow_pos _)
lemma tile_bit (n : Nat) {m j x : Nat} (hm : m < 2 ^ 360) (hj : j < 2 ^ n) (hx : x < 360) :
    Bit (tiles n m) (360 * j + x) ↔ Bit m x := by
  induction n generalizing j with
  | zero =>
    have : j = 0 := by simpa using hj
    simp [tiles, this]
  | succ n ih =>
    rw [tiles, tiles_shift_eq]
    rw [bit_or, bit_up]
    by_cases h : j < 2 ^ n
    · have hlt : 360 * j + x < 360 * 2 ^ n := by omega
      simp [Nat.not_le_of_gt hlt, ih h]
    · have hh : j - 2 ^ n < 2 ^ n := by rw [Nat.pow_succ] at hj; omega
      have hle : 360 * 2 ^ n ≤ 360 * j + x := by omega
      have hzero : ¬ Bit (tiles n m) (360 * j + x) := by
        have hbound := lt_of_lt_of_le (tiles_bound n hm) (Nat.pow_le_pow_right (by decide : 0 < 2) hle)
        simp [Bit, Nat.testBit_lt_two_pow hbound]
      simp only [hzero, false_or, hle, true_and]
      rw [show 360 * j + x - 360 * 2 ^ n = 360 * (j - 2 ^ n) + x by omega]
      exact ih hh
def AtBit (j m x : Nat) : Prop := Bit m (360 * j + x)
def Fact (N : Nat) (c : Nat → Bool) (b : Bool) (j m : Nat) : Prop :=
  ∀ x, x < N → AtBit j m x → c x = b
lemma fact_or {N c b j a d} (fa : Fact N c b j a) (fd : Fact N c b j d) :
    Fact N c b j (Nat.lor a d) :=
  fun x hx h => (bit_or.mp h).elim (fa x hx) (fd x hx)
lemma fact_and_left {N c b j a d} (fa : Fact N c b j a) : Fact N c b j (Nat.land a d) :=
  fun x hx h => fa x hx (bit_and.mp h).1
def Masked (N g m : Nat) : Prop :=
  ∀ j x, j < 2 ^ g → N ≤ x → x < 360 → ¬ AtBit j m x
lemma low_lt_360 {N : Nat} (hN : N ≤ 238) : low N < 2 ^ 360 := by
  change (1 <<< N) - 1 < 2 ^ 360
  rw [Nat.shiftLeft_eq, one_mul]
  have h0 : 2 ^ N - 1 < 2 ^ N := Nat.sub_lt (Nat.two_pow_pos N) (by decide)
  have h1 : 2 ^ N ≤ 2 ^ 238 := Nat.pow_le_pow_right (by decide) hN
  exact lt_trans (lt_of_lt_of_le h0 h1) two_pow_238_lt_360
lemma masked_M (N g : Nat) (hN : N ≤ 238) : Masked N g (tiles g (low N)) := by
  intro j x hj hlo hhi h
  have := bit_low.mp ((tile_bit g (low_lt_360 hN) hj hhi).mp h)
  omega
lemma masked_and_M {N g m : Nat} (hN : N ≤ 238) :
    Masked N g (Nat.land m (tiles g (low N))) :=
  fun j x hj hlo hhi h => masked_M N g hN j x hj hlo hhi (bit_and.mp h).2
lemma masked_and_left {N g a b : Nat} (ha : Masked N g a) : Masked N g (Nat.land a b) :=
  fun j x hj hlo hhi h => ha j x hj hlo hhi (bit_and.mp h).1
lemma masked_or {N g a b : Nat} (ha : Masked N g a) (hb : Masked N g b) :
    Masked N g (Nat.lor a b) :=
  fun j x hj hlo hhi h => (bit_or.mp h).elim (ha j x hj hlo hhi) (hb j x hj hlo hhi)
def shR1 (M k m : Nat) : Nat := Nat.land (Nat.shiftRight m k) M
def shL1 (M k m : Nat) : Nat := Nat.land (Nat.shiftLeft m k) M
lemma masked_shR1 {N g k m : Nat} (hN : N ≤ 238) :
    Masked N g (shR1 (tiles g (low N)) k m) := masked_and_M hN
lemma masked_shL1 {N g k m : Nat} (hN : N ≤ 238) :
    Masked N g (shL1 (tiles g (low N)) k m) := masked_and_M hN
lemma shR1_at {N g k m j x : Nat} (hN : N ≤ 238) (hj : j < 2 ^ g) (hx : x < N) (hk : k ≤ 122)
    (hm : Masked N g m) (h : AtBit j (shR1 (tiles g (low N)) k m) x) :
    x + k < N ∧ AtBit j m (x + k) := by
  have h1 : Bit m (360 * j + (x + k)) := by
    simpa [Nat.add_assoc] using bit_down.mp (bit_and.mp h).1
  by_cases hlt : x + k < N
  · exact ⟨hlt, h1⟩
  · exact False.elim (hm j (x + k) hj (by omega) (by omega) h1)
lemma shL1_at {N g k m j x : Nat} (hN : N ≤ 238) (hj : j < 2 ^ g) (hx : x < N) (hk : k ≤ 122)
    (hm : Masked N g m) (h : AtBit j (shL1 (tiles g (low N)) k m) x) :
    k ≤ x ∧ AtBit j m (x - k) := by
  obtain ⟨hle, hb⟩ := bit_up.mp (bit_and.mp h).1
  by_cases hkx : k ≤ x
  · refine ⟨hkx, ?_⟩
    simpa [AtBit, show 360 * j + x - k = 360 * j + (x - k) by omega] using hb
  · cases j with
    | zero => omega
    | succ j' =>
      have hpos : 360 * (j' + 1) + x - k = 360 * j' + (360 + x - k) := by omega
      rw [hpos] at hb
      exact False.elim (hm j' (360 + x - k) (by omega) (by omega) (by omega) hb)
lemma rawR_at {N g k m j x : Nat} (hN : N ≤ 238) (hj : j < 2 ^ g) (hx : x < N) (hk : k ≤ 122)
    (hm : Masked N g m) (h : AtBit j (Nat.shiftRight m k) x) :
    x + k < N ∧ AtBit j m (x + k) := by
  have h1 : Bit m (360 * j + (x + k)) := by
    simpa [Nat.add_assoc] using bit_down.mp h
  by_cases hlt : x + k < N
  · exact ⟨hlt, h1⟩
  · exact False.elim (hm j (x + k) hj (by omega) (by omega) h1)
lemma rawL_at {N g k m j x : Nat} (hN : N ≤ 238) (hj : j < 2 ^ g) (hx : x < N) (hk : k ≤ 122)
    (hm : Masked N g m) (h : AtBit j (Nat.shiftLeft m k) x) :
    k ≤ x ∧ AtBit j m (x - k) := by
  obtain ⟨hle, hb⟩ := bit_up.mp h
  by_cases hkx : k ≤ x
  · refine ⟨hkx, ?_⟩
    simpa [AtBit, show 360 * j + x - k = 360 * j + (x - k) by omega] using hb
  · cases j with
    | zero => omega
    | succ j' =>
      have hpos : 360 * (j' + 1) + x - k = 360 * j' + (360 + x - k) := by omega
      rw [hpos] at hb
      exact False.elim (hm j' (360 + x - k) (by omega) (by omega) (by omega) hb)
-- Shift by only one common difference at a time. With 122 bits of
-- padding, the adjacent pair and the projected cell stay in one lane.
def force3 (_M d r : Nat) : Nat :=
  let right := Nat.shiftRight r d
  let left := Nat.shiftLeft r d
  -- Compute the paired cells once, then project to both endpoints.
  let pairs := Nat.land r right
  Nat.lor (Nat.lor (Nat.shiftRight pairs d) (Nat.land left right))
    (Nat.shiftLeft pairs (Nat.add d d))
lemma project_pair {i d r : Nat}
    (h : Bit (Nat.shiftLeft (Nat.land r (Nat.shiftRight r d)) (Nat.add d d)) i) :
    Bit (Nat.shiftLeft (Nat.land r (Nat.shiftLeft r d)) d) i := by
  obtain ⟨hi, hp⟩ := bit_up.mp h
  change d + d ≤ i at hi
  obtain ⟨hl, hr⟩ := bit_and.mp hp
  have hright := bit_down.mp hr
  change Bit r (i - (d + d) + d) at hright
  change Bit r (i - (d + d)) at hl
  rw [show i - (d + d) + d = i - d by omega] at hright
  rw [show i - (d + d) = i - d - d by omega] at hl
  exact bit_up.mpr ⟨by omega, bit_and.mpr ⟨hright, bit_up.mpr ⟨by omega, hl⟩⟩⟩
lemma force3_sound {N : Nat} (hN : N ≤ 238) {c : Nat → Bool} {j g d r : Nat}
    (hj : j < 2 ^ g) (hn : ¬ Goal e N c) (hd : 0 < d) (hd' : d ≤ 122)
    (hmr : Masked N g r) (fr : Fact N c true j r) :
    Fact N c false j (force3 (tiles g (low N)) d r) := by
  intro x hx h
  unfold force3 at h
  dsimp only at h
  rcases bit_or.mp h with h12 | h3
  · rcases bit_or.mp h12 with h1 | h2
    · obtain ⟨hx1, hpair⟩ := rawR_at hN hj hx hd' (masked_and_left hmr) h1
      obtain ⟨hr1, hb⟩ := bit_and.mp hpair
      obtain ⟨hx2, hr2⟩ := rawR_at hN hj hx1 hd' hmr hb
      rw [show x + d + d = x + 2 * d by omega] at hx2 hr2
      cases hcx : c x with
      | false => rfl
      | true =>
        exfalso; apply hn; left
        refine ⟨true, x, d, hd, by change x + 2 * d < N; exact hx2, ?_⟩
        intro t ht; change t.val ≤ 2 at ht
        rcases (show t.val = 0 ∨ t.val = 1 ∨ t.val = 2 by omega) with ht0 | ht1 | ht2
        · simpa [ht0] using hcx
        · simpa [ht1] using fr _ hx1 hr1
        · simpa [ht2, Nat.mul_comm] using fr _ hx2 hr2
    · obtain ⟨ha, hb⟩ := bit_and.mp h2
      obtain ⟨hdx, hr0⟩ := rawL_at hN hj hx hd' hmr ha
      obtain ⟨hx2, hr2⟩ := rawR_at hN hj hx hd' hmr hb
      rw [show x + d = x - d + 2 * d by omega] at hx2 hr2
      cases hcx : c x with
      | false => rfl
      | true =>
        exfalso; apply hn; left
        refine ⟨true, x - d, d, hd, by change x - d + 2 * d < N; omega, ?_⟩
        intro t ht; change t.val ≤ 2 at ht
        rcases (show t.val = 0 ∨ t.val = 1 ∨ t.val = 2 by omega) with ht0 | ht1 | ht2
        · simpa [ht0] using fr _ (by omega) hr0
        · simpa [ht1, show x - d + d = x by omega] using hcx
        · simpa [ht2] using fr _ hx2 hr2
  · obtain ⟨hdx, hpair⟩ := rawL_at hN hj hx hd' (masked_and_left hmr) (project_pair h3)
    obtain ⟨hr1, hb⟩ := bit_and.mp hpair
    obtain ⟨hdx', hr0⟩ := rawL_at hN hj (by omega) hd' hmr hb
    rw [show x - d - d = x - 2 * d by omega] at hr0
    have hx1 : x - d < N := by omega
    rw [show x - d = x - 2 * d + d by omega] at hx1 hr1
    cases hcx : c x with
    | false => rfl
    | true =>
      exfalso; apply hn; left
      refine ⟨true, x - 2 * d, d, hd, by change x - 2 * d + 2 * d < N; omega, ?_⟩
      intro t ht; change t.val ≤ 2 at ht
      rcases (show t.val = 0 ∨ t.val = 1 ∨ t.val = 2 by omega) with ht0 | ht1 | ht2
      · simpa [ht0] using fr _ (by omega) hr0
      · simpa [ht1, show x - 2 * d + d = x - 2 * d + d by rfl] using fr _ hx1 hr1
      · simpa [ht2, show x - 2 * d + 2 * d = x by omega] using hcx
def Run (N : Nat) (c : Nat → Bool) (j d p r : Nat) : Prop :=
  ∀ x, x < N → AtBit j r x → x + (p - 1) * d < N ∧ ∀ t < p, c (x + t * d) = false
lemma run1_ok {N c j d b} (fb : Fact N c false j b) : Run N c j d 1 b := by
  intro x hx hb; refine ⟨by simpa using hx, fun t ht => ?_⟩
  have : t = 0 := by omega
  simpa [this] using fb x hx hb
lemma run_join {N c j g d p q a b} (hN : N ≤ 238) (hj : j < 2 ^ g)
    (_hp : 0 < p) (hq : 0 < q) (hpd : p * d ≤ 122) (hmb : Masked N g b)
    (ha : Run N c j d p a) (hb : Run N c j d q b) :
    Run N c j d (p + q) (Nat.land a (Nat.shiftRight b (p * d))) := by
  intro x hx h
  obtain ⟨ha0, hb0⟩ := bit_and.mp h
  obtain ⟨hpa, hca⟩ := ha x hx ha0
  obtain ⟨hxp, hbb⟩ := rawR_at hN hj hx hpd hmb hb0
  obtain ⟨hqb, hcb⟩ := hb (x + p * d) hxp hbb
  refine ⟨?_, fun t ht => ?_⟩
  · have : (p + q - 1) * d = p * d + (q - 1) * d := by rw [Nat.add_sub_assoc hq, Nat.add_mul]
    omega
  by_cases hlt : t < p
  · exact hca t hlt
  · have := hcb (t - p) (by omega)
    rwa [show x + p * d + (t - p) * d = x + t * d by rw [Nat.add_assoc, ← Nat.add_mul, Nat.add_sub_of_le (by omega)]] at this
def Need (N : Nat) (c : Nat → Bool) (j d p s : Nat) : Prop :=
  ∀ x, x < N → AtBit j s x → x + (p - 1) * d < N ∧ ∃ t < p, c (x + t * d) = true
lemma st15_need {N : Nat} (hN : N ≤ 238) {c : Nat → Bool} {j g d : Nat}
    (hj : j < 2 ^ g) (hn : ¬ Goal e N c) (hd : 0 < d) (hd' : d ≤ 15) :
    Need N c j d 16 (shR1 (tiles g (low N)) (7 * d) (shR1 (tiles g (low N)) (8 * d) (tiles g (low N)))) := by
  intro x hx h
  obtain ⟨hx7, h8⟩ := shR1_at hN hj hx (by omega) (masked_shR1 hN) h
  obtain ⟨hx1, _⟩ := shR1_at hN hj hx7 (by omega) (masked_M N g hN) h8
  rw [show x + 7 * d + 8 * d = x + 15 * d by omega] at hx1
  refine ⟨hx1, ?_⟩
  by_contra hno
  push Not at hno
  apply hn; left
  refine ⟨false, x, d, hd, by simpa using hx1, ?_⟩
  intro t ht
  exact Bool.eq_false_iff.mpr (hno t.val (by omega))
lemma need_left {N : Nat} (hN : N ≤ 238) {c j g d p q st r}
    (hj : j < 2 ^ g) (hp : 0 < p) (hq : 0 < q) (hpd : p * d ≤ 122) (hmr : Masked N g r)
    (hs : Need N c j d (p + q) st) (hr : Run N c j d q r) :
    Need N c j d p (Nat.land st (Nat.shiftRight r (p * d))) := by
  intro x hx h
  obtain ⟨hst, hsr⟩ := bit_and.mp h
  obtain ⟨hx1, t, ht, hct⟩ := hs x hx hst
  obtain ⟨hxp, hrx⟩ := rawR_at hN hj hx hpd hmr hsr
  obtain ⟨_, hcr⟩ := hr (x + p * d) hxp hrx
  refine ⟨?_, ?_⟩
  · have hmul : (p - 1) * d ≤ (p + q - 1) * d := Nat.mul_le_mul_right d (by omega)
    omega
  by_cases hlt : t < p
  · exact ⟨t, hlt, hct⟩
  · have hf := hcr (t - p) (by omega)
    rw [show x + p * d + (t - p) * d = x + t * d by rw [Nat.add_assoc, ← Nat.add_mul, Nat.add_sub_of_le (by omega)]] at hf
    rw [hf] at hct
    exact False.elim (Bool.noConfusion hct)
lemma need_right {N : Nat} (hN : N ≤ 238) {c j g d p q st r}
    (hj : j < 2 ^ g) (_hp : 0 < p) (hq : 0 < q) (hpd : p * d ≤ 122) (hmst : Masked N g st)
    (hs : Need N c j d (p + q) st) (hr : Run N c j d p r) :
    Need N c j d q (shL1 (tiles g (low N)) (p * d) (Nat.land st r)) := by
  intro x hx h
  obtain ⟨hpx, hsr⟩ := shL1_at hN hj hx hpd (masked_and_left hmst) h
  obtain ⟨hst, hrr⟩ := bit_and.mp hsr
  obtain ⟨hx1, t, ht, hct⟩ := hs (x - p * d) (by omega) hst
  obtain ⟨_, hcr⟩ := hr (x - p * d) (by omega) hrr
  refine ⟨?_, ?_⟩
  · have : (p + q - 1) * d = p * d + (q - 1) * d := by rw [Nat.add_sub_assoc hq, Nat.add_mul]
    omega
  by_cases hlt : t < p
  · have hf := hcr t hlt; rw [hf] at hct; exact False.elim (Bool.noConfusion hct)
  · refine ⟨t - p, by omega, ?_⟩
    have ht_eq : x + (t - p) * d = x - p * d + t * d := by
      have hp1 : p + (t - p) = t := by omega
      calc x + (t - p) * d
        _ = (x - p * d + p * d) + (t - p) * d := by rw [Nat.sub_add_cancel hpx]
        _ = x - p * d + (p + (t - p)) * d := by rw [Nat.add_assoc, ← Nat.add_mul]
        _ = x - p * d + t * d := by rw [hp1]
    rwa [ht_eq]
lemma need_or {N c j d p a b} (ha : Need N c j d p a) (hb : Need N c j d p b) :
    Need N c j d p (Nat.lor a b) :=
  fun x hx h => (bit_or.mp h).elim (ha x hx) (hb x hx)
lemma force2_ok {N : Nat} (hN : N ≤ 238) {c j g d st b}
    (hj : j < 2 ^ g) (hd : d ≤ 122) (hmst : Masked N g st) (hmb : Masked N g b)
    (hs : Need N c j d 2 st) (fb : Fact N c false j b) :
    Fact N c true j
      (Nat.lor (Nat.land st (Nat.shiftRight b d)) (shL1 (tiles g (low N)) d (Nat.land st b))) := by
  intro x hx h
  rcases bit_or.mp h with h1 | h2
  · obtain ⟨bst, br⟩ := bit_and.mp h1
    obtain ⟨_, t, ht, hct⟩ := hs x hx bst
    obtain ⟨hx1, bb⟩ := rawR_at hN hj hx hd hmb br
    have hf1 := fb _ hx1 bb
    rcases (show t = 0 ∨ t = 1 by omega) with rfl | rfl
    · simpa using hct
    · simp only [Nat.one_mul] at hct; rw [hf1] at hct; exact Bool.noConfusion hct
  · obtain ⟨hdx, hsb⟩ := shL1_at hN hj hx hd (masked_and_left hmst) h2
    obtain ⟨bst, bb⟩ := bit_and.mp hsb
    obtain ⟨_, t, ht, hct⟩ := hs (x - d) (by omega) bst
    have hf0 := fb _ (by omega) bb
    rcases (show t = 0 ∨ t = 1 by omega) with rfl | rfl
    · simp only [Nat.zero_mul, Nat.add_zero] at hct; rw [hf0] at hct; exact Bool.noConfusion hct
    · rw [Nat.one_mul, show x - d + d = x by omega] at hct; exact hct
lemma need_one {N c j d s} (hs : Need N c j d 1 s) : Fact N c true j s := by
  intro x hx h
  obtain ⟨_, t, ht, hct⟩ := hs x hx h
  have ht0 : t = 0 := by omega
  simpa [ht0] using hct
def force15 (M d b : Nat) : Nat :=
  let d2 := 2 * d
  let d4 := 4 * d
  let d8 := 8 * d
  let b2 := Nat.land b (Nat.shiftRight b d)
  let b4 := Nat.land b2 (Nat.shiftRight b2 d2)
  let b8 := Nat.land b4 (Nat.shiftRight b4 d4)
  let st16 := shR1 M (7 * d) (shR1 M (8 * d) M)
  let st8 := Nat.lor (Nat.land st16 (Nat.shiftRight b8 d8)) (shL1 M d8 (Nat.land st16 b8))
  let st4 := Nat.lor (Nat.land st8 (Nat.shiftRight b4 d4)) (shL1 M d4 (Nat.land st8 b4))
  let st2 := Nat.lor (Nat.land st4 (Nat.shiftRight b2 d2)) (shL1 M d2 (Nat.land st4 b2))
  Nat.lor (Nat.land st2 (Nat.shiftRight b d)) (shL1 M d (Nat.land st2 b))
lemma force15_sound {N : Nat} (hN : N ≤ 238) {c : Nat → Bool} {j g d b : Nat}
    (hj : j < 2 ^ g) (hn : ¬ Goal e N c) (hd : 0 < d) (hd' : d ≤ 15)
    (hmb : Masked N g b) (fb : Fact N c false j b) :
    Fact N c true j (force15 (tiles g (low N)) d b) := by
  let M := tiles g (low N)
  let b2 := Nat.land b (Nat.shiftRight b d)
  let b4 := Nat.land b2 (Nat.shiftRight b2 (2 * d))
  let b8 := Nat.land b4 (Nat.shiftRight b4 (4 * d))
  let st16 := shR1 M (7 * d) (shR1 M (8 * d) M)
  let st8 := Nat.lor (Nat.land st16 (Nat.shiftRight b8 (8 * d))) (shL1 M (8 * d) (Nat.land st16 b8))
  let st4 := Nat.lor (Nat.land st8 (Nat.shiftRight b4 (4 * d))) (shL1 M (4 * d) (Nat.land st8 b4))
  let st2 := Nat.lor (Nat.land st4 (Nat.shiftRight b2 (2 * d))) (shL1 M (2 * d) (Nat.land st4 b2))
  have hr1 : Run N c j d 1 b := run1_ok fb
  have hr2 : Run N c j d 2 b2 := by
    simpa [b2, Nat.one_mul] using run_join hN (p := 1) (q := 1) hj (by decide) (by decide) (by omega) hmb hr1 hr1
  have hmb2 : Masked N g b2 := masked_and_left hmb
  have hr4 : Run N c j d 4 b4 :=
    run_join hN (p := 2) (q := 2) hj (by decide) (by decide) (by omega) hmb2 hr2 hr2
  have hmb4 : Masked N g b4 := masked_and_left hmb2
  have hr8 : Run N c j d 8 b8 :=
    run_join hN (p := 4) (q := 4) hj (by decide) (by decide) (by omega) hmb4 hr4 hr4
  have hmb8 : Masked N g b8 := masked_and_left hmb4
  have h16 : Need N c j d 16 st16 := st15_need hN hj hn hd hd'
  have hm16 : Masked N g st16 := masked_shR1 hN
  have h8 : Need N c j d 8 st8 := need_or
    (need_left hN (p := 8) (q := 8) hj (by decide) (by decide) (by omega) hmb8 h16 hr8)
    (need_right hN (p := 8) (q := 8) hj (by decide) (by decide) (by omega) hm16 h16 hr8)
  have hm8 : Masked N g st8 := masked_or (masked_and_left hm16) (masked_shL1 hN)
  have h4 : Need N c j d 4 st4 := need_or
    (need_left hN (p := 4) (q := 4) hj (by decide) (by decide) (by omega) hmb4 h8 hr4)
    (need_right hN (p := 4) (q := 4) hj (by decide) (by decide) (by omega) hm8 h8 hr4)
  have hm4 : Masked N g st4 := masked_or (masked_and_left hm8) (masked_shL1 hN)
  have h2 : Need N c j d 2 st2 := need_or
    (need_left hN (p := 2) (q := 2) hj (by decide) (by decide) (by omega) hmb2 h4 hr2)
    (need_right hN (p := 2) (q := 2) hj (by decide) (by decide) (by omega) hm4 h4 hr2)
  have hm2 : Masked N g st2 := masked_or (masked_and_left hm4) (masked_shL1 hN)
  exact force2_ok hN hj (by omega) hm2 hmb h2 fb
def gatherAcc (f : Nat → Nat) : Nat → Nat → Nat
  | 0, acc => acc
  | n + 1, acc => gatherAcc f n (Nat.lor acc (f (Nat.add n 1)))
lemma gatherAcc_fact {N c b j} {f : Nat → Nat} :
    ∀ n acc, (∀ d, 0 < d → d ≤ n → Fact N c b j (f d)) → Fact N c b j acc →
      Fact N c b j (gatherAcc f n acc)
  | 0, _, _, ha => ha
  | n + 1, acc, hf, ha =>
    gatherAcc_fact n (Nat.lor acc (f (n + 1)))
      (fun d hd1 hdn => hf d hd1 (Nat.le_succ_of_le hdn))
      (fact_or ha (hf (n + 1) (Nat.succ_pos n) (Nat.le_refl _)))
def step (_e _g M : Nat) (s : Nat × Nat) : Nat × Nat :=
  let b := Nat.land (gatherAcc (fun d => force3 M d s.1) 118 s.2) M
  let r := Nat.land (gatherAcc (fun d => force15 M d b) 15 s.1) M
  (r, b)
def advance (e g M : Nat) : Nat → (Nat × Nat) → (Nat × Nat)
  | 0, s => s
  | n + 1, s => advance e g M n (step e g M s)
def StateOk (N g j : Nat) (c : Nat → Bool) (s : Nat × Nat) : Prop :=
  Fact N c true j s.1 ∧ Fact N c false j s.2 ∧ Masked N g s.1 ∧ Masked N g s.2 ∧
    s.1 < 2 ^ (360 * 2 ^ g) ∧ s.2 < 2 ^ (360 * 2 ^ g)
lemma land_lt_of_lt {a b k : Nat} (hb : b < k) : Nat.land a b < k :=
  lt_of_le_of_lt Nat.and_le_right hb
lemma step_sound {N g j : Nat} (hN : N ≤ 238) (hj : j < 2 ^ g) {c : Nat → Bool}
    (hn : ¬ Goal e N c) {s : Nat × Nat} (hs : StateOk N g j c s) :
    StateOk N g j c (step e g (tiles g (low N)) s) := by
  rcases hs with ⟨fr, fb, hmr, _, _, _⟩
  let M := tiles g (low N)
  have hMlt : M < 2 ^ (360 * 2 ^ g) := tiles_bound g (low_lt_360 hN)
  let b := Nat.land (gatherAcc (fun d => force3 M d s.1) 118 s.2) M
  have fb' : Fact N c false j b := fact_and_left <| gatherAcc_fact 118 s.2
    (fun d hd1 hd108 => force3_sound hN hj hn hd1 (by omega) hmr fr) fb
  have hmb' : Masked N g b := masked_and_M hN
  let r := Nat.land (gatherAcc (fun d => force15 M d b) 15 s.1) M
  have fr' : Fact N c true j r := fact_and_left <| gatherAcc_fact 15 s.1
    (fun d hd1 hd15 => force15_sound hN hj hn hd1 hd15 hmb' fb') fr
  exact ⟨fr', fb', masked_and_M hN, hmb', land_lt_of_lt hMlt, land_lt_of_lt hMlt⟩
lemma advance_sound {N g j : Nat} (hN : N ≤ 238) (hj : j < 2 ^ g) {c : Nat → Bool}
    (hn : ¬ Goal e N c) : ∀ k s, StateOk N g j c s → StateOk N g j c (advance e g (tiles g (low N)) k s)
  | 0, _, hs => hs
  | k + 1, s, hs => advance_sound hN hj hn k (step e g (tiles g (low N)) s) (step_sound hN hj hn hs)
def diffuse : Nat → Nat → Nat
  | 0, m => m
  | n + 1, m =>
    let v := diffuse n m
    Nat.lor v (Nat.shiftRight v (Nat.shiftLeft 1 n))
lemma diffuse_bit : ∀ n m i, Bit (diffuse n m) i ↔ ∃ y < 2 ^ n, Bit m (i + y)
  | 0, m, i => by
    constructor
    · intro h; exact ⟨0, by decide, by simpa [diffuse] using h⟩
    · rintro ⟨y, hy, h⟩; have hy0 : y = 0 := by omega
      subst hy0; exact h
  | n + 1, m, i => by
    rw [diffuse]
    rw [bit_or, bit_down, shl_eq, one_mul, diffuse_bit n m i, diffuse_bit n m (i + 2 ^ n)]
    constructor
    · rintro (⟨y, hy, h⟩ | ⟨y, hy, h⟩)
      · exact ⟨y, lt_of_lt_of_le hy (Nat.le_mul_of_pos_right _ (by decide)), h⟩
      · refine ⟨2 ^ n + y, ?_, ?_⟩
        · rw [Nat.pow_succ, Nat.mul_two]; omega
        · rwa [← Nat.add_assoc]
    · rintro ⟨y, hy, h⟩
      rw [Nat.pow_succ, Nat.mul_two] at hy
      by_cases hlt : y < 2 ^ n
      · exact Or.inl ⟨y, hlt, h⟩
      · refine Or.inr ⟨y - 2 ^ n, by omega, ?_⟩
        rwa [Nat.add_assoc, Nat.add_sub_of_le (by omega)]
lemma succ_testBit_uniq : ∀ (y n z : Nat), y < z →
    (n + 1).testBit y = true → (n + 1).testBit z = n.testBit z
  | 0, n, z, hz, hy => by
    rcases z with _ | z'
    · omega
    · rcases Nat.mod_two_eq_zero_or_one n with hm | hm
      · have hne : n = 2 * (n / 2) := by omega
        have hdiv : (2 * (n / 2) + 1) / 2 = n / 2 := by omega
        rw [hne]
        simp [Nat.testBit_succ, hdiv]
      · have hodd : n + 1 = 2 * (n / 2 + 1) := by omega
        rw [hodd] at hy
        simp [Nat.testBit_zero] at hy
  | y + 1, n, z, hz, hy => by
    rcases z with _ | z'
    · omega
    · by_cases heven : n % 2 = 0
      · have hne : n = 2 * (n / 2) := by omega
        have hdiv : (2 * (n / 2) + 1) / 2 = n / 2 := by omega
        rw [hne]
        simp [Nat.testBit_succ, hdiv]
      · have hno : n = 2 * (n / 2) + 1 := by omega
        have hsucc : n + 1 = 2 * (n / 2 + 1) := by omega
        have hdiv1 : (2 * (n / 2) + 1) / 2 = n / 2 := by omega
        have hdiv2 : (2 * (n / 2 + 1)) / 2 = n / 2 + 1 := by omega
        rw [hsucc, hno] at hy ⊢
        simp only [Nat.testBit_succ, hdiv1, hdiv2] at hy ⊢
        exact succ_testBit_uniq y (n / 2) z' (by omega) hy
lemma xor_sub_one_uniq {x xg y z : Nat} (hxg : 1 ≤ xg)
    (hxy : ∀ i, Bit x i → Bit xg i) (hyz : y < z)
    (hy : Bit (Nat.land x (Nat.xor xg (Nat.sub xg 1))) y)
    (hz : Bit (Nat.land x (Nat.xor xg (Nat.sub xg 1))) z) : False := by
  have hxgy : xg.testBit y = true := hxy y (bit_and.mp hy).1
  have hxorz : (xg ^^^ (xg - 1)).testBit z = true := (bit_and.mp hz).2
  rw [Nat.testBit_xor] at hxorz
  obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_le' hxg
  rw [hn, show n + 1 - 1 = n by omega] at hxorz
  rw [hn] at hxgy
  have heq := succ_testBit_uniq y n z hyz hxgy
  rw [heq] at hxorz
  simp at hxorz
lemma testBit_eq_zero_div (x i : Nat) : x.testBit i = (x / 2 ^ i).testBit 0 := by
  simp [Nat.testBit, Nat.shiftRight_eq_div_pow]
lemma testBit_zero_add_two_mul (x y : Nat) : (x + 2 * y).testBit 0 = x.testBit 0 := by
  simp [Nat.testBit_zero]
lemma eq_testBit_add_pow {S a b : Nat} (ha : a < 2 ^ S) :
    a + b * 2 ^ S = Nat.lor a (Nat.shiftLeft b S) := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [testBit_lor', testBit_shl']
  by_cases hi : i < S
  · simp only [Nat.not_le_of_gt hi, decide_false, Bool.false_and, Bool.or_false]
    have hpowS : 2 ^ S = 2 ^ (S - i) * 2 ^ i := by rw [← Nat.pow_add, Nat.sub_add_cancel (by omega)]
    have hdiv : (a + b * 2 ^ S) / 2 ^ i = a / 2 ^ i + b * 2 ^ (S - i) := by
      rw [hpowS, ← Nat.mul_assoc, Nat.add_mul_div_right _ _ (Nat.two_pow_pos _)]
    have hpow : 2 ^ (S - i) = 2 * 2 ^ (S - i - 1) := by
      calc 2 ^ (S - i) = 2 ^ (1 + (S - i - 1)) := by congr 1; omega
        _ = 2 * 2 ^ (S - i - 1) := by rw [Nat.pow_add, Nat.pow_one]
    rw [testBit_eq_zero_div (a + b * 2 ^ S), testBit_eq_zero_div a, hdiv, hpow,
        Nat.mul_left_comm b 2 _, testBit_zero_add_two_mul]
  · have hle : S ≤ i := by omega
    have hzero : a.testBit i = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le ha (Nat.pow_le_pow_right (by decide) hle))
    simp only [hle, decide_true, Bool.true_and, hzero, Bool.false_or]
    have hdivS : (a + b * 2 ^ S) / 2 ^ S = b := by
      rw [Nat.add_mul_div_right _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt ha, Nat.zero_add]
    rw [testBit_eq_zero_div (a + b * 2 ^ S), testBit_eq_zero_div b]
    conv_lhs => rw [show i = S + (i - S) by omega, Nat.pow_add, ← Nat.div_div_eq_div_mul, hdivS]
lemma lor_split {S a1 a2 b1 b2 : Nat} (ha1 : a1 < 2 ^ S) (hb1 : b1 < 2 ^ S) :
    Nat.lor (a1 + a2 * 2 ^ S) (b1 + b2 * 2 ^ S) = Nat.lor a1 b1 + Nat.lor a2 b2 * 2 ^ S := by
  have hor_lt : Nat.lor a1 b1 < 2 ^ S := Nat.or_lt_two_pow ha1 hb1
  rw [eq_testBit_add_pow ha1, eq_testBit_add_pow hb1, eq_testBit_add_pow hor_lt]
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [testBit_lor', testBit_shl']
  by_cases hi : S ≤ i <;> simp [hi, Bool.or_assoc, Bool.or_left_comm]
lemma land_split {S a1 a2 b1 b2 : Nat} (ha1 : a1 < 2 ^ S) (hb1 : b1 < 2 ^ S) :
    Nat.land (a1 + a2 * 2 ^ S) (b1 + b2 * 2 ^ S) = Nat.land a1 b1 + Nat.land a2 b2 * 2 ^ S := by
  have hand_lt : Nat.land a1 b1 < 2 ^ S := lt_of_le_of_lt Nat.and_le_left ha1
  rw [eq_testBit_add_pow ha1, eq_testBit_add_pow hb1, eq_testBit_add_pow hand_lt]
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [testBit_land', testBit_lor', testBit_shl']
  by_cases hi : S ≤ i
  · have h1 : a1.testBit i = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le ha1 (Nat.pow_le_pow_right (by decide) hi))
    have h2 : b1.testBit i = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le hb1 (Nat.pow_le_pow_right (by decide) hi))
    simp [hi, h1, h2]
  · simp [hi]
lemma xor_split {S a1 a2 b1 b2 : Nat} (ha1 : a1 < 2 ^ S) (hb1 : b1 < 2 ^ S) :
    Nat.xor (a1 + a2 * 2 ^ S) (b1 + b2 * 2 ^ S) = Nat.xor a1 b1 + Nat.xor a2 b2 * 2 ^ S := by
  have hxor_lt : Nat.xor a1 b1 < 2 ^ S := Nat.xor_lt_two_pow ha1 hb1
  rw [eq_testBit_add_pow ha1, eq_testBit_add_pow hb1, eq_testBit_add_pow hxor_lt]
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [testBit_xor', testBit_lor', testBit_shl']
  by_cases hi : S ≤ i
  · have h1 : a1.testBit i = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le ha1 (Nat.pow_le_pow_right (by decide) hi))
    have h2 : b1.testBit i = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le hb1 (Nat.pow_le_pow_right (by decide) hi))
    simp [hi, h1, h2]
  · simp [hi]
lemma sub_split {K a1 a2 b1 b2 : Nat} (hle1 : b1 ≤ a1) (hle2 : b2 ≤ a2) :
    Nat.sub (a1 + a2 * K) (b1 + b2 * K) = Nat.sub a1 b1 + Nat.sub a2 b2 * K := by
  change (a1 + a2 * K) - (b1 + b2 * K) = (a1 - b1) + (a2 - b2) * K
  zify [hle1, hle2, show b1 + b2 * K ≤ a1 + a2 * K by exact Nat.add_le_add hle1 (Nat.mul_le_mul_right K hle2)]
  ring
lemma le_lor_right (x b : Nat) : b ≤ Nat.lor x b := by
  induction b using Nat.strongRecOn generalizing x with
  | ind b ih =>
    by_cases hb0 : b = 0
    · subst hb0; exact Nat.zero_le _
    · have hdiv : (Nat.lor x b) / 2 = Nat.lor (x / 2) (b / 2) := by
        apply Nat.eq_of_testBit_eq; intro i
        rw [← Nat.testBit_succ, testBit_lor', testBit_lor', Nat.testBit_succ, Nat.testBit_succ]
      have hmod_le : b % 2 ≤ (Nat.lor x b) % 2 := by
        rcases Nat.mod_two_eq_zero_or_one b with hbm | hbm
        · omega
        · have h0 : b.testBit 0 = true := by simp [Nat.testBit_zero, hbm]
          have h0' : (Nat.lor x b).testBit 0 = true := by rw [testBit_lor', h0, Bool.or_true]
          have hm1 : (Nat.lor x b) % 2 = 1 := by
            rw [Nat.testBit_zero] at h0'
            exact of_decide_eq_true h0'
          omega
      have hrec := ih (b / 2) (Nat.div_lt_self (Nat.pos_of_ne_zero hb0) (by decide)) (x / 2)
      omega
lemma tiles_one_le_guard (n : Nat) : tiles n 1 ≤ tiles n (Nat.shiftLeft 1 238) := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [tiles, tiles, tiles_shift_eq]
    have h1 : tiles n 1 < 2 ^ (360 * 2 ^ n) := tiles_bound n one_lt_two_pow_360
    have h2 : tiles n (Nat.shiftLeft 1 238) < 2 ^ (360 * 2 ^ n) :=
      tiles_bound n (by rw [shl_eq, one_mul]; exact two_pow_238_lt_360)
    rw [show Nat.lor (tiles n 1) (Nat.shiftLeft (tiles n 1) (360 * 2 ^ n)) =
      tiles n 1 + tiles n 1 * 2 ^ (360 * 2 ^ n) from (eq_testBit_add_pow h1).symm]
    rw [show Nat.lor (tiles n (Nat.shiftLeft 1 238)) (Nat.shiftLeft (tiles n (Nat.shiftLeft 1 238)) (360 * 2 ^ n)) =
      tiles n (Nat.shiftLeft 1 238) + tiles n (Nat.shiftLeft 1 238) * 2 ^ (360 * 2 ^ n) from
        (eq_testBit_add_pow h2).symm]
    exact Nat.add_le_add ih (Nat.mul_le_mul_right _ ih)
def firstPerLane (g _M x : Nat) : Nat :=
  let guard := tiles g (Nat.shiftLeft 1 238)
  let xg := Nat.lor x guard
  Nat.land x (Nat.xor xg (Nat.sub xg (tiles g 1)))
lemma firstPerLane_sub {g M x i} (h : Bit (firstPerLane g M x) i) : Bit x i :=
  (bit_and.mp h).1
lemma firstPerLane_split {n M1 M2 x : Nat} (hx : x < 2 ^ (360 * 2 ^ (n + 1))) :
    firstPerLane (n + 1) M1 x =
      firstPerLane n M2 (x % 2 ^ (360 * 2 ^ n)) +
      firstPerLane n M2 (x / 2 ^ (360 * 2 ^ n)) * 2 ^ (360 * 2 ^ n) := by
  set S := 360 * 2 ^ n
  let x1 := x % 2 ^ S
  let x2 := x / 2 ^ S
  have hx1 : x1 < 2 ^ S := Nat.mod_lt x (Nat.two_pow_pos S)
  have hxeq : x = x1 + x2 * 2 ^ S := by rw [Nat.add_comm, Nat.mul_comm, Nat.div_add_mod]
  have hgd : tiles n (Nat.shiftLeft 1 238) < 2 ^ S :=
    tiles_bound n (by rw [shl_eq, one_mul]; exact two_pow_238_lt_360)
  have ht1 : tiles n 1 < 2 ^ S := tiles_bound n one_lt_two_pow_360
  have hle : tiles n 1 ≤ tiles n (Nat.shiftLeft 1 238) := tiles_one_le_guard n
  have hle1 : tiles n 1 ≤ Nat.lor x1 (tiles n (Nat.shiftLeft 1 238)) := le_trans hle (le_lor_right x1 _)
  have hle2 : tiles n 1 ≤ Nat.lor x2 (tiles n (Nat.shiftLeft 1 238)) := le_trans hle (le_lor_right x2 _)
  have hxg1 : Nat.lor x1 (tiles n (Nat.shiftLeft 1 238)) < 2 ^ S := Nat.or_lt_two_pow hx1 hgd
  have hxg2 : Nat.lor x2 (tiles n (Nat.shiftLeft 1 238)) < 2 ^ S := by
    apply Nat.or_lt_two_pow _ hgd
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos S), ← pow_dbl]
    exact hx
  have hsub_lt : Nat.sub (Nat.lor x1 (tiles n (Nat.shiftLeft 1 238))) (tiles n 1) < 2 ^ S :=
    lt_of_le_of_lt (Nat.sub_le _ _) hxg1
  have hxor_lt : Nat.xor (Nat.lor x1 (tiles n (Nat.shiftLeft 1 238)))
      (Nat.sub (Nat.lor x1 (tiles n (Nat.shiftLeft 1 238))) (tiles n 1)) < 2 ^ S :=
    Nat.xor_lt_two_pow hxg1 hsub_lt
  unfold firstPerLane
  dsimp only
  rw [tiles, tiles, tiles_shift_eq]
  conv_lhs =>
    rw [← eq_testBit_add_pow hgd, ← eq_testBit_add_pow ht1, hxeq]
    rw [lor_split hx1 hgd, sub_split hle1 hle2, xor_split hxg1 hsub_lt, land_split hx1 hxor_lt]
lemma bit_lt_bound {a k i : Nat} (ha : a < 2 ^ k) (hb : Bit a i) : i < k := by
  by_contra h
  have := Nat.testBit_lt_two_pow (lt_of_lt_of_le ha (Nat.pow_le_pow_right (by decide) (by omega : k ≤ i)))
  rw [Bit, this] at hb
  exact Bool.noConfusion hb
lemma firstPerLane_uniq {N g M x j y z : Nat} (hN : N ≤ 360) (hx : x < 2 ^ (360 * 2 ^ g))
    (hj : j < 2 ^ g) (hy : y < N) (hz : z < N)
    (hby : AtBit j (firstPerLane g M x) y) (hbz : AtBit j (firstPerLane g M x) z) : y = z := by
  induction g generalizing x j M with
  | zero =>
    have hj0 : j = 0 := by simpa using hj
    subst hj0
    simp only [AtBit, Nat.mul_zero, Nat.zero_add] at hby hbz
    unfold firstPerLane tiles at hby hbz
    by_contra hne
    have hge : 1 ≤ Nat.lor x (Nat.shiftLeft 1 238) := by
      have : 1 ≤ Nat.shiftLeft 1 238 := by rw [shl_eq, one_mul]; exact Nat.one_le_two_pow
      exact le_trans this (le_lor_right x _)
    have hsub : ∀ i, Bit x i → Bit (Nat.lor x (Nat.shiftLeft 1 238)) i := fun i h => bit_or.mpr (Or.inl h)
    rcases lt_trichotomy y z with hyz | rfl | hzy
    · exact xor_sub_one_uniq hge hsub hyz hby hbz
    · exact hne rfl
    · exact xor_sub_one_uniq hge hsub hzy hbz hby
  | succ n ih =>
    have hx' := hx
    rw [firstPerLane_split hx'] at hby hbz
    set S := 360 * 2 ^ n
    have hlt1 : firstPerLane n 0 (x % 2 ^ S) < 2 ^ S := by
      have hm : firstPerLane n 0 (x % 2 ^ S) ≤ x % 2 ^ S := Nat.and_le_left
      exact lt_of_le_of_lt hm (Nat.mod_lt _ (Nat.two_pow_pos S))
    have hdiv : x / 2 ^ S < 2 ^ S := by
      rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos S), ← pow_dbl]
      exact hx
    rw [eq_testBit_add_pow hlt1] at hby hbz
    by_cases hjn : j < 2 ^ n
    · have hby' : Bit (firstPerLane n 0 (x % 2 ^ S)) (360 * j + y) := by
        rcases bit_or.mp hby with h1 | h2
        · exact h1
        · obtain ⟨hge, _⟩ := bit_up.mp h2
          exfalso; have := Nat.mul_le_mul_left 360 hjn; omega
      have hbz' : Bit (firstPerLane n 0 (x % 2 ^ S)) (360 * j + z) := by
        rcases bit_or.mp hbz with h1 | h2
        · exact h1
        · obtain ⟨hge, _⟩ := bit_up.mp h2
          exfalso; have := Nat.mul_le_mul_left 360 hjn; omega
      exact ih (Nat.mod_lt _ (Nat.two_pow_pos S)) hjn hby' hbz'
    · have hj2 : j - 2 ^ n < 2 ^ n := by rw [Nat.pow_succ] at hj; omega
      have hSne : S ≤ 360 * j := Nat.mul_le_mul_left 360 (by omega)
      have hle : S ≤ 360 * j + y := by omega
      have hle2 : S ≤ 360 * j + z := by omega
      have hby' : AtBit (j - 2 ^ n) (firstPerLane n 0 (x / 2 ^ S)) y := by
        rcases bit_or.mp hby with h1 | h2
        · exact False.elim (Nat.not_lt_of_le hle (bit_lt_bound hlt1 h1))
        · obtain ⟨_, hb⟩ := bit_up.mp h2
          simpa [AtBit, show 360 * j + y - S = 360 * (j - 2 ^ n) + y by rw [Nat.mul_sub_left_distrib]; omega] using hb
      have hbz' : AtBit (j - 2 ^ n) (firstPerLane n 0 (x / 2 ^ S)) z := by
        rcases bit_or.mp hbz with h1 | h2
        · exact False.elim (Nat.not_lt_of_le hle2 (bit_lt_bound hlt1 h1))
        · obtain ⟨_, hb⟩ := bit_up.mp h2
          simpa [AtBit, show 360 * j + z - S = 360 * (j - 2 ^ n) + z by rw [Nat.mul_sub_left_distrib]; omega] using hb
      exact ih hdiv hj2 hby' hbz'
-- For one difference, find cells in windows with two or three free
-- positions and the remainder blue. Count by doubling the window.
private def fields (u b d : Nat) : Nat × Nat :=
  let d2 := 2 * d
  let d4 := 4 * d
  let d8 := 8 * d
  let b2 := Nat.land b (Nat.shiftRight b d)
  let b4 := Nat.land b2 (Nat.shiftRight b2 d2)
  let b8 := Nat.land b4 (Nat.shiftRight b4 d4)
  let u2 := Nat.lor (Nat.land u (Nat.shiftRight b d)) (Nat.land b (Nat.shiftRight u d))
  let u4 := Nat.lor (Nat.land u2 (Nat.shiftRight b2 d2)) (Nat.land b2 (Nat.shiftRight u2 d2))
  let u8 := Nat.lor (Nat.land u4 (Nat.shiftRight b4 d4)) (Nat.land b4 (Nat.shiftRight u4 d4))
  let t2 := Nat.land u (Nat.shiftRight u d)
  let t4 := Nat.lor (Nat.lor (Nat.land t2 (Nat.shiftRight b2 d2)) (Nat.land b2 (Nat.shiftRight t2 d2))) (Nat.land u2 (Nat.shiftRight u2 d2))
  let t8 := Nat.lor (Nat.lor (Nat.land t4 (Nat.shiftRight b4 d4)) (Nat.land b4 (Nat.shiftRight t4 d4))) (Nat.land u4 (Nat.shiftRight u4 d4))
  let t16 := Nat.lor (Nat.lor (Nat.land t8 (Nat.shiftRight b8 d8)) (Nat.land b8 (Nat.shiftRight t8 d8))) (Nat.land u8 (Nat.shiftRight u8 d8))
  let v4 := Nat.lor (Nat.land t2 (Nat.shiftRight u2 d2)) (Nat.land u2 (Nat.shiftRight t2 d2))
  let v8 := Nat.lor
    (Nat.lor (Nat.land t4 (Nat.shiftRight u4 d4)) (Nat.land u4 (Nat.shiftRight t4 d4)))
    (Nat.lor (Nat.land v4 (Nat.shiftRight b4 d4)) (Nat.land b4 (Nat.shiftRight v4 d4)))
  let v16 := Nat.lor
    (Nat.lor (Nat.land t8 (Nat.shiftRight u8 d8)) (Nat.land u8 (Nat.shiftRight t8 d8)))
    (Nat.lor (Nat.land v8 (Nat.shiftRight b8 d8)) (Nat.land b8 (Nat.shiftRight v8 d8)))
  let spread := fun x =>
    let p := Nat.lor x (Nat.shiftLeft x d)
    let q := Nat.lor p (Nat.shiftLeft p d2)
    let r := Nat.lor q (Nat.shiftLeft q d4)
    Nat.land u (Nat.lor r (Nat.shiftLeft r d8))
  (spread t16, spread v16)

private def gatherFields (u b : Nat) : Nat → Nat → Nat → Nat → Nat → (Nat × Nat) × Nat × Nat
  | 0, a, c, aa, cc => ((a, c), aa, cc)
  | n + 1, a, c, aa, cc =>
    let w := fields u b (Nat.add n 1)
    gatherFields u b n (Nat.lor a w.1) (Nat.lor c w.2)
      (Nat.lor aa (Nat.land a w.1)) (Nat.lor cc (Nat.land c w.2))

private def prefer (ones M preferred backup : Nat) : Nat :=
  let flags := Nat.land ones (diffuse 8 preferred)
  let nonempty := Nat.sub (Nat.shiftLeft flags 238) flags
  Nat.lor preferred (Nat.land backup (Nat.xor M nonempty))

private def pool (g M : Nat) (s : Nat × Nat) : Nat :=
  let u := Nat.land M (Nat.land (Nat.xor M s.1) (Nat.xor M s.2))
  let both := gatherFields u s.2 15 0 0 0 0
  let ones := tiles g 1
  let m2 := prefer ones M both.2.1 both.1.1
  let m3 := prefer ones M both.2.2 both.1.2
  let best := prefer ones M m2 (prefer ones M m3 u)
  let middle := Nat.land best (tiles g (Nat.shiftLeft (low 122) 58))
  let centre := Nat.land best (tiles g (Nat.shiftLeft (low 74) 82))
  prefer ones M centre (prefer ones M middle best)

def pickMask (g M : Nat) (s : Nat × Nat) : Nat :=
  firstPerLane g M (Nat.land M (pool g M s))

lemma pickMask_props {N g : Nat} (hN : N ≤ 238) (s : Nat × Nat) :
    let M := tiles g (low N)
    let mask := pickMask g M s
    Masked N g mask ∧ mask < 2 ^ (360 * 2 ^ g) ∧
    ∀ j y z, j < 2 ^ g → y < N → z < N → AtBit j mask y → AtBit j mask z → y = z := by
  dsimp only
  let M := tiles g (low N)
  let x := Nat.land M (pool g M s)
  have hMlt : M < 2 ^ (360 * 2 ^ g) := tiles_bound g (low_lt_360 hN)
  have hx : x < 2 ^ (360 * 2 ^ g) := lt_of_le_of_lt Nat.and_le_left hMlt
  refine ⟨?_, lt_of_le_of_lt Nat.and_le_left hx, ?_⟩
  · intro j w hj hlo hhi h
    exact masked_M N g hN j w hj hlo hhi (bit_and.mp (firstPerLane_sub h)).1
  · intro j y z hj hy hz hby hbz
    exact firstPerLane_uniq (by omega) hx hj hy hz hby hbz

def splitLanes (g M : Nat) (s : Nat × Nat) : Nat × Nat :=
  let mask := pickMask g M s
  let off := Nat.shiftLeft 360 g
  (Nat.lor (Nat.lor s.1 mask) (Nat.shiftLeft s.1 off),
   Nat.lor s.2 (Nat.shiftLeft (Nat.lor s.2 mask) off))
lemma splitLanes_sound {N g : Nat} (hN : N ≤ 238) {c : Nat → Bool} {s : Nat × Nat} {j : Nat}
    (hj : j < 2 ^ g) (hs : StateOk N g j c s) (hms1 : Masked N g s.1) (hms2 : Masked N g s.2)
    (h1lt : s.1 < 2 ^ (360 * 2 ^ g)) (h2lt : s.2 < 2 ^ (360 * 2 ^ g)) :
    let sp := splitLanes g (tiles g (low N)) s
    ∃ j', (j' = j ∨ j' = j + 2 ^ g) ∧ j' < 2 ^ (g + 1) ∧ StateOk N (g + 1) j' c sp := by
  dsimp only [splitLanes]
  set M := tiles g (low N)
  set mask := pickMask g M s
  set off := 360 * 2 ^ g
  have hoff : Nat.shiftLeft 360 g = off := tiles_shift_eq g
  obtain ⟨hmask_m, hmask_lt, hmask_uniq⟩ := pickMask_props hN s
  have hs1m_lt : Nat.lor s.1 mask < 2 ^ off := Nat.or_lt_two_pow h1lt hmask_lt
  have hs2m_lt : Nat.lor s.2 mask < 2 ^ off := Nat.or_lt_two_pow h2lt hmask_lt
  have hs1'_lt : Nat.lor (Nat.lor s.1 mask) (Nat.shiftLeft s.1 (Nat.shiftLeft 360 g)) < 2 ^ (360 * 2 ^ (g + 1)) := by
    rw [hoff]
    have hexp : 360 * 2 ^ (g + 1) = off + off := by rw [Nat.pow_succ, Nat.mul_two, Nat.mul_add]
    rw [hexp]
    apply Nat.or_lt_two_pow
    · rw [Nat.pow_add]; exact lt_of_lt_of_le hs1m_lt (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _))
    · rw [Nat.pow_add, shl_eq]; exact Nat.mul_lt_mul_of_pos_right h1lt (Nat.two_pow_pos _)
  have hs2'_lt : Nat.lor s.2 (Nat.shiftLeft (Nat.lor s.2 mask) (Nat.shiftLeft 360 g)) < 2 ^ (360 * 2 ^ (g + 1)) := by
    rw [hoff]
    have hexp : 360 * 2 ^ (g + 1) = off + off := by rw [Nat.pow_succ, Nat.mul_two, Nat.mul_add]
    rw [hexp]
    apply Nat.or_lt_two_pow
    · rw [Nat.pow_add]; exact lt_of_lt_of_le h2lt (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _))
    · rw [Nat.pow_add, shl_eq]; exact Nat.mul_lt_mul_of_pos_right hs2m_lt (Nat.two_pow_pos _)
  have hm_lor : ∀ a b, Masked N g a → Masked N g b → a < 2 ^ off → b < 2 ^ off →
      Masked N (g + 1) (Nat.lor a (Nat.shiftLeft b (Nat.shiftLeft 360 g))) := by
    intro a b ha hb halt _ k x hk hxlo hxhi hkx
    rw [hoff] at hkx
    rcases bit_or.mp hkx with hL | hR
    · have hklt : k < 2 ^ g := by
        by_contra hge
        have hkle : off ≤ 360 * k := Nat.mul_le_mul_left 360 (by omega)
        exact Nat.not_lt_of_le (by omega) (bit_lt_bound halt hL)
      exact ha k x hklt hxlo hxhi hL
    · obtain ⟨hle, hbb⟩ := bit_up.mp hR
      have hkge : 2 ^ g ≤ k := by
        by_contra hlt
        have : 360 * k + x < off := by omega
        omega
      have hk' : k - 2 ^ g < 2 ^ g := by rw [Nat.pow_succ] at hk; omega
      have hsub_eq : 360 * k + x - off = 360 * (k - 2 ^ g) + x := by rw [Nat.mul_sub_left_distrib]; omega
      rw [hsub_eq] at hbb
      exact hb (k - 2 ^ g) x hk' hxlo hxhi hbb
  have hms1' : Masked N (g + 1) (Nat.lor (Nat.lor s.1 mask) (Nat.shiftLeft s.1 (Nat.shiftLeft 360 g))) :=
    hm_lor (Nat.lor s.1 mask) s.1 (masked_or hms1 hmask_m) hms1 hs1m_lt h1lt
  have hms2' : Masked N (g + 1) (Nat.lor s.2 (Nat.shiftLeft (Nat.lor s.2 mask) (Nat.shiftLeft 360 g))) :=
    hm_lor s.2 (Nat.lor s.2 mask) hms2 (masked_or hms2 hmask_m) h2lt hs2m_lt
  have h_lo_1 : ∀ x < N, AtBit j (Nat.lor (Nat.lor s.1 mask) (Nat.shiftLeft s.1 (Nat.shiftLeft 360 g))) x ↔
      AtBit j s.1 x ∨ AtBit j mask x := by
    intro x hx
    rw [hoff, AtBit, bit_or, bit_up]
    have hlt : 360 * j + x < off := by omega
    simp only [Nat.not_le_of_gt hlt, false_and, or_false, AtBit]
    exact bit_or
  have h_lo_2 : ∀ x < N, AtBit j (Nat.lor s.2 (Nat.shiftLeft (Nat.lor s.2 mask) (Nat.shiftLeft 360 g))) x ↔
      AtBit j s.2 x := by
    intro x hx
    rw [hoff, AtBit, bit_or, bit_up]
    have hlt : 360 * j + x < off := by omega
    simp [Nat.not_le_of_gt hlt, AtBit]
  have h_hi_1 : ∀ x < N, AtBit (j + 2 ^ g) (Nat.lor (Nat.lor s.1 mask) (Nat.shiftLeft s.1 (Nat.shiftLeft 360 g))) x ↔
      AtBit j s.1 x := by
    intro x hx
    rw [hoff, AtBit, bit_or, bit_up]
    have hle : off ≤ 360 * (j + 2 ^ g) + x := by rw [Nat.mul_add]; omega
    have hnone : ¬ Bit (Nat.lor s.1 mask) (360 * (j + 2 ^ g) + x) :=
      fun hb => Nat.not_lt_of_le hle (bit_lt_bound hs1m_lt hb)
    simp only [hnone, false_or, hle, true_and]
    rw [show 360 * (j + 2 ^ g) + x - off = 360 * j + x by rw [Nat.mul_add]; omega]
    rfl
  have h_hi_2 : ∀ x < N, AtBit (j + 2 ^ g) (Nat.lor s.2 (Nat.shiftLeft (Nat.lor s.2 mask) (Nat.shiftLeft 360 g))) x ↔
      AtBit j s.2 x ∨ AtBit j mask x := by
    intro x hx
    rw [hoff, AtBit, bit_or, bit_up]
    have hle : off ≤ 360 * (j + 2 ^ g) + x := by rw [Nat.mul_add]; omega
    have hnone : ¬ Bit s.2 (360 * (j + 2 ^ g) + x) :=
      fun hb => Nat.not_lt_of_le hle (bit_lt_bound h2lt hb)
    simp only [hnone, false_or, hle, true_and]
    rw [show 360 * (j + 2 ^ g) + x - off = 360 * j + x by rw [Nat.mul_add]; omega]
    exact bit_or
  rcases hs with ⟨fr, fb, _, _, _, _⟩
  by_cases hex : ∃ p < N, AtBit j mask p
  · obtain ⟨p, hp, hmp⟩ := hex
    cases hcp : c p with
    | true =>
      refine ⟨j, Or.inl rfl, lt_of_lt_of_le hj (by rw [Nat.pow_succ]; omega), ?_, ?_, hms1', hms2', hs1'_lt, hs2'_lt⟩
      · intro x hx hx1
        rcases (h_lo_1 x hx).mp hx1 with hs1x | hmx
        · exact fr x hx hs1x
        · rw [hmask_uniq j x p hj hx hp hmx hmp]; exact hcp
      · intro x hx hx2
        exact fb x hx ((h_lo_2 x hx).mp hx2)
    | false =>
      refine ⟨j + 2 ^ g, Or.inr rfl, by rw [Nat.pow_succ, Nat.mul_two]; omega, ?_, ?_, hms1', hms2', hs1'_lt, hs2'_lt⟩
      · intro x hx hx1
        exact fr x hx ((h_hi_1 x hx).mp hx1)
      · intro x hx hx2
        rcases (h_hi_2 x hx).mp hx2 with hs2x | hmx
        · exact fb x hx hs2x
        · rw [hmask_uniq j x p hj hx hp hmx hmp]; exact hcp
  · refine ⟨j, Or.inl rfl, lt_of_lt_of_le hj (by rw [Nat.pow_succ]; omega), ?_, ?_, hms1', hms2', hs1'_lt, hs2'_lt⟩
    · intro x hx hx1
      rcases (h_lo_1 x hx).mp hx1 with hs1x | hmx
      · exact fr x hx hs1x
      · exact False.elim (hex ⟨x, hx, hmx⟩)
    · intro x hx hx2
      exact fb x hx ((h_lo_2 x hx).mp hx2)

def splitCell (a : Nat) : Nat := Nat.land (Nat.shiftRight a 1) 255
def nextCode (a : Nat) : Nat := Nat.shiftRight a 9

structure Block where
  size : Nat
  red : Nat
  blue : Nat
  tailCode : Nat
def leaf (s : Nat × Nat) (next : Nat) : Block := ⟨1, s.1, s.2, next⟩
def collect : Nat → Nat → (Nat × Nat) → Block
  | 0, code, s => leaf s code
  | h + 1, code, s =>
    match Nat.beq (Nat.land code 1) 0 with
    | true => leaf s (Nat.shiftRight code 1)
    | false =>
      let p := splitCell code
      let bit := Nat.shiftLeft 1 p
      let l := collect h (nextCode code) (Nat.lor s.1 bit, s.2)
      let r := collect h l.tailCode (s.1, Nat.lor s.2 bit)
      let off := Nat.mul 360 l.size
      ⟨Nat.add l.size r.size, joinBits off l.red r.red,
        joinBits off l.blue r.blue, r.tailCode⟩
lemma collect_cover {N : Nat} (hN : N ≤ 238) {c : Nat → Bool} :
    ∀ h code (s : Nat × Nat), Fact N c true 0 s.1 → Fact N c false 0 s.2 →
      0 < (collect h code s).size ∧
      ∃ j < (collect h code s).size, Fact N c true j (collect h code s).red ∧ Fact N c false j (collect h code s).blue
  | 0, code, s, fr, fb => by
    simp only [collect, leaf]
    exact ⟨by decide, 0, by decide, fr, fb⟩
  | h + 1, code, s, fr, fb => by
    rw [collect]
    cases hb0 : Nat.beq (Nat.land code 1) 0
    · dsimp only
      let p := splitCell code
      let bit := Nat.shiftLeft 1 p
      have hbit_uniq : ∀ x, Bit bit x → x = p := by
        intro x hx
        obtain ⟨hle, hb1⟩ := bit_up.mp hx
        have : x - p = 0 := by
          cases hd : x - p with
          | zero => rfl
          | succ m =>
            have hb1' : Nat.testBit 1 (m + 1) = true := by simpa [Bit, hd] using hb1
            simp [Nat.testBit_succ] at hb1'
        omega
      let l := collect h (nextCode code) (Nat.lor s.1 bit, s.2)
      let r := collect h l.tailCode (s.1, Nat.lor s.2 bit)
      cases hcp : c p with
      | true =>
        have fr' : Fact N c true 0 (Nat.lor s.1 bit) := fun x hx h' =>
          (bit_or.mp h').elim (fr x hx) (fun hb => by rw [hbit_uniq x (by simpa using hb)]; exact hcp)
        rcases collect_cover hN h (nextCode code) (Nat.lor s.1 bit, s.2) fr' fb with
          ⟨hlpos, j, hj, hfrj, hfbj⟩
        refine ⟨Nat.add_pos_left hlpos _, j, lt_of_lt_of_le hj (Nat.le_add_right _ _), ?_, ?_⟩
        · intro x hx hrx
          have hlt : 360 * j + x < 360 * l.size := by dsimp only [l] at *; omega
          exact hfrj x hx ((join_lo hlt).mp hrx)
        · intro x hx hbx
          have hlt : 360 * j + x < 360 * l.size := by dsimp only [l] at *; omega
          exact hfbj x hx ((join_lo hlt).mp hbx)
      | false =>
        have fb' : Fact N c false 0 (Nat.lor s.2 bit) := fun x hx h' =>
          (bit_or.mp h').elim (fb x hx) (fun hb => by rw [hbit_uniq x (by simpa using hb)]; exact hcp)
        rcases collect_cover hN h l.tailCode (s.1, Nat.lor s.2 bit) fr fb' with
          ⟨hrpos, j, hj, hfrj, hfbj⟩
        refine ⟨Nat.add_pos_right _ hrpos, l.size + j, Nat.add_lt_add_left hj l.size, ?_, ?_⟩
        · intro x hx hrx
          have hle : 360 * l.size ≤ 360 * (l.size + j) + x := by rw [Nat.mul_add]; omega
          have hsub : 360 * (l.size + j) + x - 360 * l.size = 360 * j + x := by rw [Nat.mul_add]; omega
          have := (join_hi hle).mp hrx
          rw [hsub] at this
          exact hfrj x hx this
        · intro x hx hbx
          have hle : 360 * l.size ≤ 360 * (l.size + j) + x := by rw [Nat.mul_add]; omega
          have hsub : 360 * (l.size + j) + x - 360 * l.size = 360 * j + x := by rw [Nat.mul_add]; omega
          have := (join_hi hle).mp hbx
          rw [hsub] at this
          exact hfbj x hx this
    · dsimp only [leaf]
      exact ⟨by decide, 0, by decide, fr, fb⟩
def ClosedState (e N : Nat) (s : Nat × Nat) : Prop :=
  ∀ c : Nat → Bool, ¬ Goal e N c → Fact N c true 0 s.1 → Fact N c false 0 s.2 → False
private structure Lanes where
  count : Nat
  red : Nat
  blue : Nat

private def compact : Nat → Nat → (Nat × Nat) → Lanes
  | 0, a, s =>
    match Nat.beq a 0 with
    | true => ⟨0, 0, 0⟩
    | false => ⟨1, s.1, s.2⟩
  | g + 1, a, s =>
    match Nat.beq a 0 with
    | true => ⟨0, 0, 0⟩
    | false =>
      -- A full block already has its lanes in consecutive order.
      match Nat.beq a (tiles (g + 1) 1) with
      | true => ⟨Nat.shiftLeft 1 (g + 1), s.1, s.2⟩
      | false =>
        let off := Nat.shiftLeft 360 g
        let keep := low off
        let l := compact g (Nat.land a keep) (Nat.land s.1 keep, Nat.land s.2 keep)
        let r := compact g (Nat.shiftRight a off) (Nat.shiftRight s.1 off, Nat.shiftRight s.2 off)
        ⟨Nat.add l.count r.count, joinBits (Nat.mul 360 l.count) l.red r.red,
          joinBits (Nat.mul 360 l.count) l.blue r.blue⟩

private lemma nonzero_mask {a i : Nat} (h : Bit a i) : Nat.beq a 0 = false := by
  cases e : Nat.beq a 0 with
  | false => rfl
  | true =>
    have hz := Nat.beq_eq.mp e
    simp [hz, Bit] at h

private lemma compact_cover {c : Nat → Bool} :
    ∀ (g a : Nat) (s : Nat × Nat) (j : Nat),
      j < 2 ^ g → Bit a (360 * j) →
      Fact 238 c true j s.1 → Fact 238 c false j s.2 →
      ∃ k < (compact g a s).count, Fact 238 c true k (compact g a s).red ∧
        Fact 238 c false k (compact g a s).blue := by
  intro g
  induction g with
  | zero =>
    intro a s j hj ha hr hb
    rw [compact, nonzero_mask ha]
    exact ⟨j, by simpa using hj, hr, hb⟩
  | succ g ih =>
    intro a s j hj ha hr hb
    let off := Nat.shiftLeft 360 g
    let keep := low off
    let l := compact g (Nat.land a keep) (Nat.land s.1 keep, Nat.land s.2 keep)
    let r := compact g (Nat.shiftRight a off) (Nat.shiftRight s.1 off, Nat.shiftRight s.2 off)
    have hoff : off = 360 * 2 ^ g := tiles_shift_eq g
    rw [compact, nonzero_mask ha]
    cases hfull : Nat.beq a (tiles (g + 1) 1)
    case true =>
      refine ⟨j, ?_, hr, hb⟩
      change j < (1 : Nat) <<< (g + 1)
      simpa only [Nat.shiftLeft_eq, one_mul] using hj
    change ∃ k < l.count + r.count, Fact 238 c true k (joinBits (360*l.count) l.red r.red) ∧
      Fact 238 c false k (joinBits (360*l.count) l.blue r.blue)
    by_cases hleft : j < 2 ^ g
    · have ha' : Bit (Nat.land a keep) (360*j) := bit_and.mpr ⟨ha, bit_low.mpr (by omega)⟩
      obtain ⟨k,hk,hfr,hfb⟩ :=
        ih _ (Nat.land s.1 keep, Nat.land s.2 keep) j hleft ha' (fact_and_left hr) (fact_and_left hb)
      change k < l.count at hk
      refine ⟨k, by omega, ?_, ?_⟩
      · intro x hx h
        exact hfr x hx ((join_lo (by omega : 360*k+x < 360*l.count)).mp h)
      · intro x hx h
        exact hfb x hx ((join_lo (by omega : 360*k+x < 360*l.count)).mp h)
    · let j' := j - 2 ^ g
      have hj' : j' < 2 ^ g := by
        rw [Nat.pow_succ] at hj
        dsimp [j']
        omega
      have hshift (x : Nat) : 360*j' + x + off = 360*j + x := by
        dsimp [j']
        omega
      have ha' : Bit (Nat.shiftRight a off) (360*j') :=
        bit_down.mpr (by simpa only [Nat.add_zero] using (hshift 0).symm ▸ ha)
      have shiftFact {v : Bool} {m : Nat} (hf : Fact 238 c v j m) :
          Fact 238 c v j' (Nat.shiftRight m off) := by
        intro x hx h
        have hx' := bit_down.mp h
        change Bit m (360*j'+x+off) at hx'
        rw [hshift] at hx'
        exact hf x hx hx'
      obtain ⟨k,hk,hfr,hfb⟩ := ih _ (Nat.shiftRight s.1 off, Nat.shiftRight s.2 off) j' hj' ha'
        (shiftFact hr) (shiftFact hb)
      change k < r.count at hk
      refine ⟨l.count+k, by omega, ?_, ?_⟩
      · intro x hx h
        have hc := (join_hi (by omega : 360*l.count ≤ 360*(l.count+k)+x)).mp h
        exact hfr x hx (by
          change Bit r.red (360*(l.count+k)+x-360*l.count) at hc
          rwa [show 360*(l.count+k)+x-360*l.count = 360*k+x by omega] at hc)
      · intro x hx h
        have hc := (join_hi (by omega : 360*l.count ≤ 360*(l.count+k)+x)).mp h
        exact hfb x hx (by
          change Bit r.blue (360*(l.count+k)+x-360*l.count) at hc
          rwa [show 360*(l.count+k)+x-360*l.count = 360*k+x by omega] at hc)

private def width (n : Nat) : Nat :=
  match Nat.ble n 1 with
  | true => 0
  | false => Nat.succ (Nat.log2 (Nat.sub n 1))

private lemma width_ge (n : Nat) : n ≤ 2 ^ width n := by
  by_cases hn : n ≤ 1
  · simpa [width, Nat.ble_eq.mpr hn] using hn
  · have hn' : Nat.ble n 1 = false := by
      cases h : Nat.ble n 1
      · rfl
      · exact False.elim (hn (Nat.ble_eq.mp h))
    have hlt := (Nat.log2_lt (n := n-1) (by omega)).mp (Nat.lt_succ_self (n-1).log2)
    simpa [width, hn'] using (show n ≤ 2 ^ ((n-1).log2+1) by omega)

private def active (g n : Nat) : Nat := Nat.land (tiles g 1) (low (Nat.mul 360 n))

private lemma active_bit {g n j : Nat} (hj : j < 2 ^ g) (hn : j < n) :
    Bit (active g n) (360*j) := by
  refine bit_and.mpr ⟨?_, bit_low.mpr (Nat.mul_lt_mul_of_pos_left hn (by decide : 0 < 360))⟩
  exact (tile_bit g one_lt_two_pow_360 hj (by decide : 0 < 360)).mpr
    (by simp [Bit] : Bit 1 0)

private def unresolved (a : Nat) (s : Nat × Nat) : Nat :=
  Nat.land a (Nat.xor a (diffuse 8 (Nat.land s.1 s.2)))

private lemma unresolved_bit {g j c a s} (hj : j < 2 ^ g) (hs : StateOk 238 g j c s)
    (ha : Bit a (360 * j)) : Bit (unresolved a s) (360 * j) := by
  apply bit_and.mpr
  refine ⟨ha, ?_⟩
  unfold Bit
  rw [testBit_xor', show a.testBit (360 * j) = true from ha]
  cases eq : (diffuse 8 (Nat.land s.1 s.2)).testBit (360 * j) with
  | false => rfl
  | true =>
    exfalso
    obtain ⟨x, hx, hb⟩ := (diffuse_bit 8 (Nat.land s.1 s.2) (360 * j)).mp eq
    obtain ⟨hr, hb⟩ := bit_and.mp hb
    have hlt : x < 238 := by
      by_contra! h
      exact hs.2.2.1 j x hj h (by omega) hr
    exact Bool.noConfusion ((hs.1 x hlt hr).symm.trans (hs.2.1 x hlt hb))

private def clipped (g : Nat) (r b : Nat) : Nat × Nat :=
  let M := tiles g (low 238)
  (Nat.land r M, Nat.land b M)

private lemma clip_sound {c : Nat → Bool} {g j r b : Nat}
    (hr : Fact 238 c true j r) (hb : Fact 238 c false j b) :
    StateOk 238 g j c (clipped g r b) := by
  have hM := tiles_bound g (low_lt_360 (by decide : 238 ≤ 238))
  exact ⟨fact_and_left hr, fact_and_left hb, masked_and_M (by decide),
    masked_and_M (by decide), land_lt_of_lt hM, land_lt_of_lt hM⟩

-- After a split put the two live prefixes next to each other. This
-- keeps the large natural numbers in the next propagation round short.
private def packSplit (g n x : Nat) : Nat :=
  let lim := Nat.mul 360 n
  joinBits lim x (Nat.land (Nat.shiftRight x (Nat.shiftLeft 360 g)) (low lim))

private lemma packSplit_sound {c : Nat → Bool} {v : Bool} {g n k j x : Nat}
    (hk : k < n) (hj : j = k ∨ j = k + 2 ^ g) (hf : Fact 238 c v j x) :
    Fact 238 c v (if j = k then k else k+n) (packSplit g n x) := by
  intro i hi h
  unfold packSplit at h
  rcases hj with rfl | rfl
  · simp only [if_true] at h
    exact hf i hi ((join_lo (by omega : 360*j+i < 360*n)).mp h)
  · have hn : k + 2 ^ g ≠ k := by have := Nat.two_pow_pos g; omega
    simp only [if_neg hn] at h
    have hb := bit_down.mp (bit_and.mp ((join_hi (by omega : 360*n ≤ 360*(k+n)+i)).mp h)).1
    change Bit x (360*(k+n)+i-360*n + Nat.shiftLeft 360 g) at hb
    rw [tiles_shift_eq, show 360*(k+n)+i-360*n + 360*2^g = 360*(k+2^g)+i by omega] at hb
    exact hf i hi hb

private def trail (e : Nat) : List Nat → Nat → Nat → (Nat × Nat) → Bool
  | [], g, a, s => Nat.beq (unresolved a (advance e g (tiles g (low 238)) 3 s)) 0
  | fuel :: tail, g, a, s =>
    let t := advance e g (tiles g (low 238)) fuel s
    let a' := unresolved a t
    match Nat.beq a' 0 with
    | true => true
    | false =>
      let z := compact g a' t
      let g' := width z.count
      let s' := clipped g' z.red z.blue
      match tail with
      | [] => trail e tail g' (active g' z.count) s'
      | _ :: _ =>
        let sp := splitLanes g' (tiles g' (low 238)) s'
        trail e tail (Nat.add g' 1) (active (Nat.add g' 1) (Nat.add z.count z.count))
          (clipped (Nat.add g' 1) (packSplit g' z.count sp.1) (packSplit g' z.count sp.2))

private lemma trail_sound {e : Nat} {c : Nat → Bool} (hn : ¬ Goal e 238 c) :
    ∀ (rounds : List Nat) (g a : Nat) (s : Nat × Nat) (j : Nat),
      j < 2 ^ g → StateOk 238 g j c s → Bit a (360 * j) →
      trail e rounds g a s = true → False := by
  intro rounds
  induction rounds with
  | nil =>
    intro g a s j hj hs ha h
    have ht := advance_sound (by decide) hj hn 3 s hs
    rw [trail, nonzero_mask (unresolved_bit hj ht ha)] at h
    contradiction
  | cons fuel rounds ih =>
    intro g a s j hj hs ha h
    let t := advance e g (tiles g (low 238)) fuel s
    let a' := unresolved a t
    let z := compact g a' t
    let g' := width z.count
    have ht : StateOk 238 g j c t := advance_sound (by decide) hj hn fuel s hs
    have ha' : Bit a' (360 * j) := unresolved_bit hj ht ha
    obtain ⟨k, hk, hfr, hfb⟩ := compact_cover g a' t j hj ha' ht.1 ht.2.1
    change k < z.count at hk
    have hw : z.count ≤ 2 ^ g' := width_ge z.count
    have hk' : k < 2 ^ g' := lt_of_lt_of_le hk hw
    have hclip : StateOk 238 g' k c (clipped g' z.red z.blue) := clip_sound hfr hfb
    change (match Nat.beq a' 0 with | true => true | false => _) = true at h
    rw [nonzero_mask ha'] at h
    cases rounds with
    | nil => exact ih _ _ _ k hk' hclip (active_bit hk' hk) h
    | cons f fs =>
      obtain ⟨j', hj', _, hsp⟩ :=
        splitLanes_sound (by decide) hk' hclip hclip.2.2.1 hclip.2.2.2.1
          hclip.2.2.2.2.1 hclip.2.2.2.2.2
      let l := if j' = k then k else k+z.count
      have hl : l < z.count + z.count := by unfold l; split <;> omega
      have hg : l < 2 ^ (g'+1) := by rw [Nat.pow_succ]; omega
      exact ih _ _ _ l hg (clip_sound (packSplit_sound hk hj' hsp.1)
        (packSplit_sound hk hj' hsp.2.1)) (active_bit hg hl) h

private def rejectFast (e : Nat) (rounds : List Nat) (g h code : Nat) (s : Nat × Nat) : Bool :=
  let z := collect (Nat.add h 1) code s
  (Nat.ble z.size (Nat.shiftLeft 1 g)) &&
    trail e rounds g (active g z.size) (clipped g z.red z.blue)

private lemma rejectFast_sound {e : Nat} {rounds : List Nat} {g h code : Nat} {s : Nat × Nat}
    (hchk : rejectFast e rounds g h code s = true) : ClosedState e 238 s := by
  intro c hn fr fb
  obtain ⟨hz, htrail⟩ := Bool.and_eq_true_iff.mp hchk
  let z := collect (h + 1) code s
  have hsize : z.size ≤ 2 ^ g := by
    have hshift : z.size ≤ Nat.shiftLeft 1 g := Nat.ble_eq.mp hz
    simpa [Nat.shiftLeft_eq] using hshift
  obtain ⟨_, j, hj, hfr, hfb⟩ :=
    collect_cover (by decide : 238 ≤ 238) (h+1) code s fr fb
  change j < z.size at hj
  have hj' : j < 2 ^ g := lt_of_lt_of_le hj hsize
  exact trail_sound hn rounds _ _ _ j hj' (clip_sound hfr hfb) (active_bit hj' hj) htrail

lemma branch {N : Nat} {s : Nat × Nat} (p : Nat)
    (h1 : ClosedState e N (Nat.lor s.1 (Nat.shiftLeft 1 p), s.2))
    (h2 : ClosedState e N (s.1, Nat.lor s.2 (Nat.shiftLeft 1 p))) :
    ClosedState e N s := by
  intro c hn fr fb
  have hbit_uniq : ∀ x, Bit (Nat.shiftLeft 1 p) x → x = p := by
    intro x hx
    obtain ⟨hle, hb1⟩ := bit_up.mp hx
    have : x - p = 0 := by
      cases hd : x - p with
      | zero => rfl
      | succ m =>
        have hb1' : Nat.testBit 1 (m + 1) = true := by simpa [Bit, hd] using hb1
        simp [Nat.testBit_succ] at hb1'
    omega
  cases hcp : c p with
  | true =>
    exact h1 c hn (fun x hx h => (bit_or.mp h).elim (fr x hx) (fun hp => by rw [hbit_uniq x (by simpa using hp)]; exact hcp)) fb
  | false =>
    exact h2 c hn fr (fun x hx h => (bit_or.mp h).elim (fb x hx) (fun hp => by rw [hbit_uniq x (by simpa using hp)]; exact hcp))


lemma k (g h c : Nat) {s : Nat × Nat}
    (hk : rejectFast e [3, 2, 2, 2, 2, 2, 2, 2, 5] g h c s = true := by decide +kernel) : ClosedState e 238 s :=
  rejectFast_sound hk
lemma br {a b : Nat} (p : Nat)
    (h1 : ClosedState e 238 (Nat.lor a (Nat.shiftLeft 1 p), b))
    (h2 : ClosedState e 238 (a, Nat.lor b (Nat.shiftLeft 1 p))) :
    ClosedState e 238 (a, b) :=
  branch (s := (a, b)) p h1 h2

/-- Bit mask of the cells of `F` with colour `v`. -/
def maskOf (v : Bool) : List (Nat × Bool) → Nat
  | [] => 0
  | q :: F => if q.2 = v then Nat.lor (Nat.shiftLeft 1 q.1) (maskOf v F) else maskOf v F

private lemma mask_fact {f : Nat → Bool} (v : Bool) : ∀ F : List (Nat × Bool),
    (∀ q ∈ F, f q.1 = q.2) → Fact 238 f v 0 (maskOf v F)
  | [], _ => by
    intro x _ h
    simp [maskOf, AtBit, Bit] at h
  | q :: F, hF => by
    have ih := mask_fact v F (fun r hr => hF r (List.mem_cons_of_mem _ hr))
    unfold maskOf
    split
    · rename_i hv
      refine fact_or ?_ ih
      intro x _ h
      have h' : Bit (Nat.shiftLeft 1 q.1) x := by simpa [AtBit] using h
      obtain ⟨hle, hb1⟩ := bit_up.mp h'
      have hx : x - q.1 = 0 := by
        cases hd : x - q.1 with
        | zero => rfl
        | succ m =>
          have hb1' : Nat.testBit 1 (m + 1) = true := by simpa [Bit, hd] using hb1
          simp [Nat.testBit_succ] at hb1'
      rw [show x = q.1 by omega]
      exact (hF q List.mem_cons_self).trans hv
    · exact ih

private theorem use {c : ℕ → Fin 2} {R B : Nat} (F : List (Nat × Bool))
    (hsym : ∀ z : ℕ, 115 < z → z ≤ 119 → c (239 - z) = c z)
    (hcl : ClosedState 115 238 (R, B)) (hR : maskOf true F = R) (hB : maskOf false F = B)
    (hr : ∀ a d : ℕ, 1 ≤ a → 0 < d → a + 2 * d ≤ 238 → ∃ i < 3, c (a + i * d) = 1)
    (hb : ∀ a d : ℕ, 1 ≤ a → 0 < d → a + 15 * d ≤ 238 → ∃ i < 16, c (a + i * d) = 0)
    (hF : ∀ q ∈ F, decide (c (q.1 + 1) = 0) = q.2) : False := by
  let f : Nat → Bool := fun x => decide (c (x + 1) = 0)
  have hs : Sym 115 238 f := by
    refine ⟨rfl, fun x hx1 hx2 => ?_⟩
    dsimp only [f]
    by_cases hle : x ≤ 118
    · have h := hsym (x + 1) (by omega) (by omega)
      have heq : 237 - x + 1 = 239 - (x + 1) := by omega
      rw [heq, h]
    · have h := hsym (238 - x) (by omega) (by omega)
      have h1 : 239 - (238 - x) = x + 1 := by omega
      have h2 : 237 - x + 1 = 238 - x := by omega
      rw [h1] at h
      rw [h2, h]
  have hn : ¬ Goal 115 238 f := by
    rintro (⟨b, a, d, hd, hbd, hap⟩ | hns)
    · cases b with
      | true =>
        simp only [if_true] at hbd hap
        obtain ⟨i, hi, hc1⟩ := hr (a + 1) d (by omega) hd (by omega)
        have h0 := hap ⟨i, by omega⟩ (by change i ≤ 2; omega)
        have h0' : c (a + i * d + 1) = 0 := of_decide_eq_true h0
        have heq : a + 1 + i * d = a + i * d + 1 := by omega
        rw [heq, h0'] at hc1
        exact absurd hc1 (by decide)
      | false =>
        simp only [Bool.false_eq_true, if_false] at hbd hap
        obtain ⟨i, hi, hc0⟩ := hb (a + 1) d (by omega) hd (by omega)
        have h1 := hap ⟨i, hi⟩ (by change i ≤ 15; omega)
        have h1' : c (a + i * d + 1) ≠ 0 := of_decide_eq_false h1
        have heq : a + 1 + i * d = a + i * d + 1 := by omega
        rw [heq] at hc0
        exact h1' hc0
    · exact hns hs
  subst hR hB
  exact hcl f hn (mask_fact true F hF) (mask_fact false F hF)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem closedAll :
    ClosedState 115 238 (0xc00040000000000000000000000000000, 0x2fffbaa00000000000000000000000000) := by
  exact (br 103
(br 137
(br 139
(br 153
(br 108 (k 4 5 0xa732ca13743768aa8a5ad1) (br 136 (k 6 12 0x23253d0c56d9d9d644515594d55a53996a1614659937928aa3a9a354ab29e87312869a98d5f632d1137a1ada9aa32dd) (k 6 11 0xa889b2a4bb2fd6265cc4dd31eb9a6aa8a5ac925a5454398a6ad106aabf1e2acbd24ee609b57976a14c5961363097629d5ea1246cb19)))
(br 150 (k 5 11 0xc72bc7da8de51115f6707da8b3a88939366c2a12b53d159536c6b3a5731) (br 165 (br 156 (k 6 11 0xa526c4db2c4799a4da9c53953569356592628d4324d3a55abc499561d8922b93a4799c42c932ad4e4d95a6e9cc5591e6e9364dd964455abb26a46a164792a284c94d911569bac7) (k 5 10 0x5ac732ecc79ba469ac643666e9ac045ae324da869aa4711)) (br 99 (k 6 10 0xaca84af2f51136426d199bae62ca9b24ea65ee9f39060993394da176304d5433980a22609b253d746ca7351) (br 93 (k 6 14 0xbf48e8b434ad5b4dc2ca54ab345535559b94d97a8eaddbc6597f5d137bdada4dd2fa1a176316750ef6ad8ad346c751) (k 6 10 0x8ca6acb42c8312a68942ab24c44501659ba5cc8324d4f5d196a3b76b5a164195649d445180e77b62602a3ce5365ad5ba8a1763))))))
(br 104
(br 141
(k 6 11 0x12d2864688d5b4a6d0e5aa297b5b6565ad4799856d4d892c66b4924e1775f96c04a4a86a9973524cb9aa4f19)
(br 93
(br 67
(k 5 9 0x3292b37216918988d72324c7ba29cc811528591ad5)
(br 87 (k 5 10 0x651ec5890a569064a9433713e49a04499823daac5493ed5) (br 52 (k 5 9 0xa2ccd15474a5a3a8acc45491b2d28b2313f270ad8ca163f8a1469527d) (br 47 (k 4 7 0x2ea3a56cc4591ac449426495a515527d) (br 42 (k 4 5 0x27ca92ac248c1a8a8c4291aa1) (br 37 (k 3 6 0x4093f190fa7f0ad0b) (br 32 (k 3 3 0xa910a8d11aa1) (br 27 (k 4 7 0x31cb3126174d5469022a4a13aafa7d) (k 6 11 0x23227e16254ad3f8793651a11b452ad527d1514695a248ea5b59d4b4fb312a2516968ca2b1d089548334691942c8d2a4fa190b31ee8a2b6628e88d2b4c926e55aa4fa2313e3651a42c8d2a4fa2d)))))))))
(br 81
(br 135 (k 5 8 0x15663d2431e9369143a4d8444acaa8d645598e95cc450e5b01) (br 153 (k 5 11 0x8a9928ca2298a8a6521665a8a732a2812164c53ec7a56ab14985a56c7) (k 6 11 0x4aec7370cbb1a56add14ab31ca18bcb5ac72ae1691abe548988bf2357d472bf930b19aa8654a857da2d2c52e6e558b2a926cd2ea6bd897c2d2b63ac715)))
(br 101 (br 135 (k 4 6 0xab156409aaaf102a50a9448ab4a91a73) (k 6 11 0xd52ac549664995624cbf0ee60966ab99ac62ac49cce96731aa40956266ab2cce67f1b299889304ad21c95a2856c9c64cb53340889112a923a85a54e62a5aa29693a249f25556af)) (br 73 (br 99 (k 4 7 0x12726a16e4649ea74b56c9a91a9385b60aad2b) (k 6 12 0x2b616c7d2bc319cd56219454d657270ab1567356e4f8725693ab7630d54894a20454b54ab5792d15fb393ea9c9ce74b0e619c732bcc15594b4adab33)) (br 133 (k 6 12 0x8c8a11519a962af559026accd630d599d2c9691a64d56292809b32da5853d2ca4a9aa8aae66c72a28a9b327) (br 85 (k 6 16 0x31c2cc9f39a66a598f2d63c4ae043fa4f731315465b6513352cc79696c639dc489823f93549d8e19c7f3054aa118f111825494a0f66a9f43d9826aa0d220e67b4492aaf) (k 6 9 0x12731c2b68a1ce6e43daa234910ed8e1cd0f354c725d2ca29b2579333f8a5cdd453561e7b25ea28ae6a98f2b))))))))
(br 90
(br 86 (k 6 15 0x13107f3e83220a620f68d1fce657a24409c4790409f4878ca842ae0291196a4850a043962602a914248879224913893735553111319c8a18ca22c1) (br 101 (k 6 10 0x13d224812a4a4a8438953313042a5474d662a4c441dcd6ce93398911598a550c6421646a0511a2839c9c7fa987f28caf5590f6a9472963701) (br 95 (k 4 7 0x39acd2b43c405671b236a320258942bb) (br 83 (k 6 12 0xb313d3331d0f2bc5aca954e968d85b46ca9499cc2cce65790e7b11a52c7b4ac8d59a0d0b11e87a362f93a54c9342ce64ac9d57a8ca4a22ab) (k 6 12 0x7d29447a8d0b14a47aec0d27d4e8479aa891c47980828c05225486a97663a8493a44a988835602390d580aa3890214e94aa10938089d5094469445b22c24492a712449697b3144592b3)))))
(br 83
(br 99
(br 77 (k 4 7 0x445012b435232649f5792d731) (k 6 12 0x54e9695a364ad1b49c9c0cc9f49cd452d3349a371919215d1d4be3226b534bea2a3135324c614249a22672b4c18caac2ae326ca3464a324e5454b52f4ad5b2bb4b4cd46465670b))
(br 135 (k 6 10 0x2ac2bca3575122b4f22053746d53011364999655aa2c115238851cdc9d1822d936ab98b244067aa4aa296a3ad9) (br 141 (k 6 10 0x8cb2428632a9153392c41265b28e32c119621491304a92d8cb278ce4dd2b4b547011aa8e962244a550b262c4bed9) (br 81 (k 6 15 0x1538cce68e85aee26f5342e2a95abe969394752dc39114b6ba57e9f4b1374bd0b328b339951408632cd2b42d3a2cd5b09d2b42d1f33) (br 87 (k 6 16 0x13a7b1ccd51ad2b26e3791d4ad314dd5d51d4f5ae964dd4b1b46a96d2f939894bcd599b2c325670b1aa832f661ea6a3a560b62f8e6632d64f4ae4e18c775ed2b99a6c6a8633990293) (br 165 (k 5 11 0x4449332c48a8abd9536c89b1ecab32dcb09e4fe9c9326b4742e6673) (br 183 (k 4 6 0x599ed5b4ac1cd3793b2cd19662cd534ae4eab) (k 6 11 0xee598dc4f99c8593c2754a4899a2178f1226cd4c9f1226cacce7271568599613c8599ab327ce7930eed189e5989326c1cccd3d95685acda31226cd4e4f8705993e7342e4e419377b))))))))
(br 153
(br 41
(k 6 10 0xd518c3b0ce87a6e93a5e9f1477b1494653146d92292a14662228551445b22378942d82cb1352c5519c939ac9275b559545358895126aacc4632dd)
(br 62
(br 108 (k 5 12 0xa9171a2a7296a7a177beacd718c9baa12048ca4463a8b511bb11) (br 100 (k 5 9 0x13912d9bade63cc44ea631115e638ce38a84399564093a8db2c4d622dd) (br 84 (k 4 6 0x1492f44dd124dcea4dea24c53b11) (k 6 12 0x1ab6513d8ab32d8b5aa2ab44fafd5115a5e9aa6e943545351465dc64beed48ce7579375431128a55af24088aab5474bc56d945694a5ec45512fe333928e5f8a2a5aa18899731))))
(br 34 (k 6 14 0x4645d93165a844653154a7260962ad1b29cb7498aa2409123558919a5e98e5797e65a84dd88851c452226cbf445624ac44acccb3759251469245b26f) (br 27 (k 6 12 0x15e66a6aa3a846a8cd6457919b31509bb1122298a442ccdd32cd21988dacccb3da16c92220d243acca326cbf98ac45097e65b6495af6232a12a4c12c55a3248957551464d94e5ba2859661) (br 20 (k 6 9 0xc9204910cb64cc46ea62a12ee3daca6ac442b4dd888b398ac4a896288b644c596555420a9a4c45195688cc44d94e5ba61) (br 48 (k 6 10 0x1b258d2465c648c92258cc43f8ce559764c51965a842254912266c65424089b46552565114e51960962ad2a2444af32d65516326c858a9672dd) (br 108 (k 4 7 0x149464dd2a3650dd50922a8d64a8d1d11) (k 6 13 0x544519262f5655997e65a846a87b59466aba96b55911ab791456aacb31509bb1122298a4444942bc9ba2caa3e5444de4bf98ac49588795f372acc746d661ec9cac50b6e90b46d96c9))))))))
(br 152
(k 0 0 0x0)
(br 167
(br 48 (k 5 8 0x14b56aad1b42c52d1b31d5a9b139558fa8da1649b74404c9364facb) (br 41 (k 4 8 0xbd24e4e636dd080abcbd306c68da4ecb) (br 34 (k 6 11 0xab28c9b1832f54244accb4a929c96288ab4a5a36cb0c7509ba2bc9332d1b15ebd31e0228491166a92f5b2284cb6497b32d5b5bd4b28e227d) (br 27 (k 6 9 0x26c579628898ead142549b25897b88acc2ad39578e6a5a36cb236938bd32e02284819c9522f5b246ccb64a227d) (br 20 (k 6 11 0xbd0bd50a32b314359e0288ab48daf685b7457a9626e36cb0214d550a6c5e99a57b74cb808a52a4bd6c8b3284cb6489b9ab275bd4b28e227d) (br 13 (k 5 9 0x46c2cccb93a9696a376d152589926c828e32a11e4a9364fb151394b5378da969395e26d8ebd) (br 62 (k 6 12 0x14b46d27051a855e146a12257a6e9970117a2f4af80aa42847980b06448bd60d533914248952809ba2ccdd638b35eb648d94265b24514d95ed5b93adea594711) (k 6 13 0x162ab42c93051c6542449526c9622ae22b307f28caf59a6c558a331cab24e3685b745a493c676222569ca8b35491542d839c96252e22ad1394555ea59374b636cb))))))))
(br 136 (k 5 15 0x161a2c9caf58ca352d51525474d52f4ac4ea8a55ce52d) (br 128 (k 6 14 0xb331c932ec21542ab14531caf50b541ecd5509026c91257af42bd664f9465d97aa915263a3c6c9aa5e85495e713548550a6c15eb32ed526aa54578bb549395e99add14554d1b549b26a97acb) (k 5 9 0x56551585662c349659bad905d54632a91831ecb0cacbd6c9715455339))))))))))
(br 102
(br 133
(br 128 (k 6 12 0x24f791666922495a3629e4f595a4918de58e2ea78832ad4e0de8ba9ea14d8a75685797b5d5e5673925697a722254e287398bc842be6e5ea428f8a12bcbd48e7297c645095a4e54f2d) (k 6 10 0x434891246915e48a3e5e93345c38acc474e24bdaaa750c6429cad3756944ac45691f17a8fa9e32c11ba266a737632c90a12254e142a7648c92c6c225b0d6088d8a9a2a3aa78c86f29cc14655b39))
(br 93
(br 139 (k 5 8 0x2b49ba32a12468d97f01142589354e4a15662280a32dd) (br 153 (k 6 14 0x50916308d24085344c851909b6ea62569455645526da5625510796ea1b274d51950c445b52756461115ba86a32204fa98893ab2dd5087d1148359b248c95ac1) (k 5 9 0x1011931b0835097e46d668b2228ca0210a33a84b130516374bf30c8cad)))
(br 141
(br 89 (k 6 12 0x23b49565614341a61a56a7250916539221365ba6b3329d932106aa9c8a9c54950c649388faa4a114eba1455090f54d74de576f25dc7317a96c9d4f01) (br 85 (k 5 10 0x2729ba4650d234564e29e5b0127234c84539276eb2414e56d3c4b2037726cb5a4727508ef19) (br 69 (k 5 8 0x28ca52a4c72c451a9c50a92548a38089b8cafc9ca32dd) (br 61 (k 4 5 0x28d5d5ac8cccc4e60317) (k 6 14 0x45ea626f194e6669196c53b1ca998e10e4496246a8446af485538c930453c66661422a57b018b8468d24fc04faa329e11a3e90aa35389ca8b013262e6b1629c97e5498264a3273)))))
(br 145 (br 89 (k 6 13 0x2c4a94451924e284b190a334f135465422851154898d25692a539588a1435394648a232a12c4ab29ccc28622449527d14950911286329cd742c53654475224fac90af4648990a5a4b6bb01) (br 86 (k 5 9 0x31c3f8b6878e622ccc7d1563ea56a318e23245156a59bd4717) (k 6 11 0x2ad4f45c32501204a92c48ba6642a8437a2ea591651a3d56dd0b111eab6ea6c465394594687846a6c4da4eab998ab21b63086a6d6356d0151d5e2ebf))) (br 89 (br 153 (br 140 (k 5 12 0x137274a78886f2355e8faa479224bd0f64d956c90acdaca59b90628d4ea1) (br 100 (k 4 7 0xa5cdcc72ac39a24aa98e55a841f53655a570d) (k 6 14 0x2a6a39e4915456924e892a486897c35522c8faac95a0f21e74ac494a9ad250d544a9508549f4a12b52311098a850d2a62339052aa34950a1a15a50d24e2284d228c8b26e8695aa14490d8892321))) (k 5 9 0x18e53514ab0a93264e43854c9d16578fb6b24e88863c0672869935d)) (k 5 7 0x1f51722f0111199a2edd29228e2e3eab44e45b93a1e63992a7))))))
(br 142
(br 145
(br 104 (br 140 (k 3 4 0x1370e26ad1531) (k 6 13 0x535b1624c121616ea1c6d892e8b2ab665d153746ce26a8a1c6e9b4924e858b11c49322495578c15294948c8487a9617743a294b4be4e354c196d4452d6e2ecc1468d55494932e1f31)) (k 6 10 0x524d9464c926264a323eacc8da4e3eb2c50a6290992489213669e1f460942a52ed961f4a52457eb50a15461a516329c88c9f50d649835d))
(br 133
(br 140 (k 4 4 0x13747d4129631d4e55d9739) (br 104 (k 6 12 0x1592965d8bb2bd566a8b36387317d77292a09f6368bcb4639ab1f0a35cc832ce928aaa656686a0cac5868295c9c55d4b46e9246d5750ec224ed92a5495668337) (k 6 11 0xa4a1aa1256dd24445ca75092a14f5d2d54fa496149cb1869ba90b2486949294a79165aa82b35082490a1be9b4145dbad914ea08a0a9e1ab68a75067ac1)))
(br 101 (br 141 (k 5 9 0x29e53a2ea11c453ca526d4237682d914244993210a0d854286b0445682b087d4dd2ba4a42d1) (br 169 (k 5 12 0x12716d57c8d464e6bbac6439365b519579515064f4b) (k 6 13 0x2e75749c4eb3655a2e274ab4dd4635537275b33667b13a932ad66544caa828bd1ee64dcab3544d91a54abd0fc1d2c5172aaea823553751697632ae9382ad46b19266aa84b1e2d1f59e975b))) (br 140 (k 0 0 0x0) (br 93 (k 6 10 0x374b33448b8a949c49a1caf6894145dbb2b08dd05ba4ada35b28224e4395f2b6895d68d674b07d5f86cd052b6e8938d557cada343) (br 89 (k 6 8 0x4548aabcaea834b1415b91a57936c7283271b248962a09412d642505610739ba9e95d2439c85a31b) (k 6 10 0x52c7d12c7f0a968abc9b31ca0c9c2850d6c99214f0d908c1558a12a451a2eb12ac3ea2ec96e89694195a8d610a197561518a395a6f491812dc9151c85a31b)))))))
(br 152
(br 101
(br 87
(br 145 (k 6 10 0x29a9ed4d2d2a696dbc8b96b0d13637a6b372ca4693e97a56ab10d64a32889529d232a495268a02d5) (br 149 (k 4 6 0x4cd532a651aac235530d08964a429d152d5) (br 169 (k 5 7 0x46455a1ac12daa8a32c914aa934422d525b53d2ad82648ad535a34b) (k 6 11 0xee4fe0c4eacc4568ec1dcc5b84a8fb55296d1282a55588c96ed155468aaba745cf62f6a92dc6adb487d470733167b9919524a0cdc9d2acd5998d5275676b0d151cf6516d6514d52769763))))
(br 77 (br 145 (k 4 8 0x10117654a222ad8264ccd4f17717) (k 6 10 0x4ad16a7d8d830a306f20d7a8ba5d4c5e88b215aa22ca32ed5213a869566aaa489888ad4f52d127a9a04b690f5ea5b370bb54a7293c343faad8231e8b93f3717693c3427a4e1f4fe51d4d9333)) (br 57 (k 6 11 0x23e1533358eee19839183334551a464d14068297a9468a02649f454471224c922e8faa66632486aa5011f64e3f8a8ccd4753) (br 62 (k 4 7 0x3250109d54912435a22ed922ae02a5) (k 6 13 0x54d61297371930d35453a74b1a469985a95246a9a8b28ea6346c20ae4fa833326693d4c93977239b84693ea0ccc939475310a37c8e1a13348e4e67153a5a5687a8d5622d3aa5)))))
(br 145
(br 89 (br 104 (k 4 9 0xaf14a48a0c488a5b51223b5fc57d244895737) (k 6 13 0x2c5529ca4e9b1528089b1152b2f49121d62404a91cc872bef28b24e4395e638a913655ac6666f0a12a4435362d9565db26667d0de3e91622d225ed3c2f5012854a1548d2a5223255eb5)) (br 93 (k 5 7 0x5fa941f49bc5d7e9b2bc31d0d4d8fa5aab49b87d142ad4355ed1) (k 6 10 0x2ad172d4514a99596d5fd49a588d434869f42beda9bc9c9791a96a9556d116a959534bc39a9645c7d4295993a4556ad13345d5643afc18f331f4a3095ce4a951c5d5a0a999a8d7e9b)))
(br 93
(br 161 (k 6 9 0xb545c58acc49966a14043eab41f50d68a0256abc14249ccd412da9bc5d7e0a12a666a09847d56a029b) (br 165 (k 4 6 0x2947d2d55b3308cccd5ed1) (k 6 12 0x14117e55c5c16254a6cc2305112855e438fa5a88696ac92c56612aa946460946479199b8b16aa6c649f44596a8710e3e936b68a12fa6ec1c9d7f33137998354814350a58a3e8cccd5ed1)))
(br 89 (br 161 (k 6 11 0x564c948c9c7f43ca313aaf26ca588b2dea3bb96b1eec62ac7b52ce652e9e1231124cacd94bd9386aa8b4b4ac8b578a92149143ca32bc9ba924514264a327d22d3733) (br 165 (k 6 15 0xd126d4104488ebd93ecddb58d4b6b247e9a46682354b6a4e8cd15375bed62dd0f485195468e526a733) (br 169 (k 5 10 0x152ac9929cc9ca0d8cb2a928f8bf45919cdb16163652f4b6a1aa8d251f4d9279595733) (br 177 (k 5 11 0x3ddec9badf6b17b49d424890f22d62909929b06ad356b4f5555654599945a09a32b) (br 181 (k 5 10 0x366b9c9d6f22296a5686a3e444a0a7b59222b2d355147e4e51e2a49c55c66df33) (k 6 12 0x2cea3b454116ea3b364984e98e57ded9b60d273d9455554d59d4795848d3c4b316732e6d3aef27558a921ac90a96ae6e959566f26ebda56cd8af43e8e5322d3733)))))) (k 6 15 0x13352cc743c8a9524d4b72a54a2a78ed997c8aa86549a4295a2889927d18ea588c99a1e638c711e2c3f96e4b049a236d688893253953a02404fb2718e9b0a96345d5350d68936af)))))
(br 147
(br 72
(br 133 (k 5 9 0x404d10a12bda260a5b59166ce96348cb380aa490a5a4da7ac9166d9) (br 141 (k 6 10 0x1f4d92874129c142d1a096a0e6b753acc7b23268a2c5385a98f0129d66932025898264856a8632ab) (br 149 (k 5 11 0x304d11e453acc8b047558bac8a4c88a2480ab288aa468a7ac9364a09669b) (k 6 13 0x68c65412a4c92c4d90c9b2a3f210a78cc4411aa9565165b53d25501a5844b44c12c501202ccc44809e44b602b8ab258a22a91a29eb245994227c4596b2f8895f195586c91680acd3723))))
(br 87
(br 133 (k 6 12 0x1124b50d225a260d641cd9358d232ce022a70d609633914168a7258cb380aa465a821756699886a8280accde5a886b2cbb68b6429e72909a2c9) (br 101 (br 145 (k 5 13 0xa92989c4f1455656daa94a5da7cb3222452229ca027d26e214a9869566ab449ba1a6aa2cb5) (br 149 (k 6 10 0x16f0ec9ba1eb9dacab13358cb3b5b66318a0a0dbb18d578f66c304d932642b0a6a157339c8d947e8353) (k 6 11 0x5ad2f58c4ea5eb316629b669788cd156f24246a83371b2d5b590d4dcd5199551176b3d83b07daa9a297aee9f55ccc8aa5ea2a829a8aaa6a2b4d1acc84aac6452a6ab5d449ab1b4126aacce66753))) (br 85 (k 5 10 0xd1224485a29504594c8311d236ea849b1624499254889325a32b08b344b59197701) (br 149 (k 5 8 0x8693a8316cb5b1ec1cdcc19274b0a16c912549a264a02b3) (k 6 10 0x2034b22c404fa45a6c6c9526496b3d9114848d324b5a8536458c722da33315d6e966569454dcd5688831f48b106d126c275baa12cc68ab666bb)))))
(br 67
(br 133 (k 6 12 0xa7065d4d2320eaec68b3a2879624892a56b011129cab321072565013c91254b4427c294de41a466746c549cd66344dd5d936d9) (br 101 (br 141 (k 5 7 0x24d23143012249ca825396ac12825a94ed916ac9) (br 145 (k 4 8 0xdda2a6e4ea1b9521a4e9752d) (br 153 (k 5 9 0x599cc7f2ec4bd598c9599090d88a737b23288a425d1825e9924e8fa554a55095a4e61b95) (k 6 10 0x4bd77b9d2c13b2b27c4fb98e6831162826314c9395d8c44a72809921cd37a5acc60a0244a72648539cc809a260a2e9753)))) (br 93 (k 6 9 0x14116a68a0c931a245b66b31165995a4dda22f56b231514861a9ea325688fdec86975a3331162b56b1b) (k 6 10 0x18c93273230e6878fe484b1126d14588b4d8672d432a2c2ba027f9582c51633cce9625a8b5ec9b23d4b9186c953411934f1cca09425499239ad4a722e36b3))))
(br 62
(br 77 (br 100 (k 4 9 0x5c561ae94e99ce49cd445997719266a794f11) (k 6 10 0xb35297a4eb64890d53cb125754f9c91210abb2fcb36ca84428e2246bd2ec50accab80aa46595d5e54f918dd99c44284a98d8a159976142364934aacca72ae6719)) (br 133 (k 4 5 0x224a94e42556665b649c9b2c9) (k 6 13 0x9e5e9414448b2ae66b3282469115590644516235272b053d4c695048d27d663991649c6c505ba4a9665f8ba5b95abb04faa489808b5215421564faa489688a724c9f6c850ce4d144592cb)))
(br 57
(br 82 (br 145 (k 3 4 0x1565dc44d9) (k 6 16 0x9b22c1d57d2dd6645c6c932ac999165aaeca0abe979262ee46a5ea0dadb30cc932ae66b1ab64049ad451547c44a326e95a86ccea658c93163a0a6b538db2c688c9404a7344b5658d16c8a93663f0b)) (k 6 10 0xcb0b36ca228f84f54d962ed0b32cc333054a3f33405664b6168d9bc8d9666e9968b2169989343d96a7))
(br 52
(br 77 (k 6 12 0x65d4c8324d43145355762189e638bb31cc21aabb10c4f31c639848b330c34f1ba80a562fca944486b0501658a1c04b1504a1c663614301858a159a2c9987f48c9e8793942d33142b320d166f) (k 6 12 0x63aa757116558d6b30b51bd56479062ccdd458a0a02ab275272b1665a9171b07f2d48b5990655c2c20cce3096a1b89e4dc494348127516cb053998c14596abb))
(br 47
(k 6 13 0x88aac55a0c93083338b627516cb08324ccb999165a95abb0bb49a860a62eaecab43cc72da459987f31e9e48c176a11650d91a66cb2471b42d1624d43538de9b)
(br 42 (br 77 (k 5 13 0x23d0d35576218b627a1e63ccc3f9826f1aa1c57a4a859c0511548d52a51158a2c8da86a7) (k 6 11 0x2fc458d655acc1fd1e63a1a44556505272b0b5598b345846acd271b0bd3f92d47cbd459064b5570b0b320c93338a72d9532048d4bc9f45b2c20c9332cb3999162dd6abb)) (br 82 (br 93 (k 5 11 0x27d4324c498ab174b726ecb2fcb3298931bccc50982305214059659a2c22cbf24d962e96eb5) (br 101 (k 5 9 0x1270f0a631a46255662149d255562ac9d4990667166404c18d8b346e1a20c9f4093a8b) (br 133 (k 5 10 0x4d8bd3facc4e9362da0c9c8f2449522da5a8f97a8b079224c95092316e5aab) (k 6 10 0x8b26c31c8b2b9014e5622d49da091b2b14b278725ec8ca094ea1a46504d12d4a7598a7232b345846acd271b11116b4195880a8659a852d24e3614242a5a8d4be46ab)))) (br 162 (k 6 12 0x46d0b2ec5454143cc7609628883caedb33312354d966ea0259a2c998b342d16879bc2026cd4da38d9568590699a86a7) (k 6 11 0x22d4129c8c8479aabb43cc79986c9fcc13794e2a454c65176d2028c8bb43cc72cc8c98666216a7a667f43cde08cb2cd55e966a13046eaa51620d3350d4f59)))))))))))
(br 162
(br 77
(br 87 (k 6 12 0x4194654c2cbb1391cc80aa6164ad4115288ccc7d5dab455976dd2321aaa1275b28891248d19445524341bc7c47156a160a02cb07b46542489332ee2290a02b30892a616a7) (br 83 (k 3 6 0x272c1444892c4d9) (br 153 (k 5 12 0xa8a844f4bd8c8d254ab2a889eb2e72c12c45498258c445191e6598288966d9) (k 6 11 0x2dcc132c60a235d1525ea96ab98f4f09328e36b591b28eb646ec62beb6a3e9ac6ea654d638590f95d045d8e63f8cb519018d98f17))))
(br 72
(k 6 14 0x152d122c399119195295aac2dcd129cb5a58d1ae8d948ce654acc16e8b16d3331cab28e96306ba464c1364e6309530b0ad2ce46116b34ae662b4b385956548c2af)
(br 67
(br 87 (k 6 11 0x8b1398ca5a8f9194d4b7a594ba9b2cbb166518b7c64b74d56d65c8c448d254cac23ed9484c123f0165952568a12a5015994b2cd332a54f0b) (k 6 11 0x45acc830632dd6345aae284c157636cb0a92c512479ba568cb4ada2a316697a4c0f2d9225965f98256aed0f))
(br 62
(br 87 (br 128 (k 5 9 0x354ab28cb30ab28d424492a224a9539670b1668fa8e87a228ba96cb) (br 136 (k 4 6 0x22e66b32ecab149436665b646cb) (k 6 13 0x42cbba8b64225a3490b0c2cb7184bb545b234a84baaa25d566ac8689259d6c8ba3895aa91526ca174114985a4739142409a2a8926544bb91946558b3224a8ac2a0b661719))) (k 6 14 0x2cc2d51232cf23897523c954e4712cd53010b79c95a388ab2ee32a116e4f906519262a4b76591e4a9662dccb5094ed9062692a91fd51464527128cec59d24ac23895ad117655933658aba1a4711))
(br 57
(br 82 (br 83 (k 4 6 0x2cc930aea0a5e5bb2d0b) (k 6 11 0x37496b44a5ab645a36498b55d9534bd96376164f15624cab8d8ad5d91122319919771a58926a90d4d2f658d9306176d13358d0f65856ccd76182cb4051f4b4d98d871404dd2b61741)) (k 6 15 0x688c1444d19990fb994bb19334d52f47d21346a6cb196a324cab11f2ce66bb1664994655d0c47d964594e59c2c112ab28cb3689ba42d5b23))
(br 52
(br 87 (br 133 (k 4 6 0x8328c5498280b2c8097651ab454a02b3) (k 6 12 0xd1272549392a666b32ac15b432a5a28b8dd2ce66bb25e546ae9ca1e22e8faf6a928319327519989cc8ec64cd2f4e521a98449a280c6419966a9a5b2c30501549212aca32ce872b)) (br 167 (k 4 7 0xb309d65a2c7f1665e95aa32a25ecccc7) (br 177 (k 4 8 0x16a9991625accbb13a38aa2cb1970b) (k 6 10 0xa0c65511c50b12b55a3628c8b658cb8588b2d5763746f2c4c716abbe38611bc8b2d4d1d997c55976658ad344bf51850a2cb5345664185da8c459a26320cbf77))))
(br 47
(br 82 (k 6 10 0x2a455c8ca08aea9aee2b5471b1124588318d022b847285562a61a3653acb0c23751653c2c28319366664596abb) (k 5 9 0xd12ac52d4652ea645c8b2d4d1918c1444d199b2c519964a95a53c2c4588fccd2b48da2bb))
(br 87
(br 133 (k 6 13 0x28c50976a4a72449812ee42605392ed8245d5280b2c449825d91940552ad0836096228d1254a9c285b21e976448a754a02b3) (br 101 (br 149 (k 4 8 0xa0a72a49a280aa480add35) (br 145 (k 5 9 0x445574e46ac648d0cab712f32b32abd4468a5f35222a4a436d) (br 169 (k 4 8 0xdd52e33334d52f47d21) (k 6 16 0x23f194d49d053a83194bd2d4450f5090faa84b1ecab8696b59a3f33135a5a8c2d7338ca5e87dcd63)))) (k 6 11 0x2a4894e4d9152d114390cac8b911344dd2ce661a26e96733a59171bb33a1aec6895a2eca9112d159c8c68a560d74b2969cdec9ccae46a311968921465baab)))
(br 167 (k 5 9 0x24c54acc9192659837275968b0a72f51733156ab9fc0e6960e5529c90ba097aa3246c7) (br 177 (k 6 11 0x50d330a957546459271b15abb2dabdabea896ecb1016e95a65c2c32c8f2fca15a8c246ccb688a320e2e0f16691aa2658ad32e164b) (k 6 16 0x11c65e6c711765599659a57414bcb11770b15665976a181e9a28b03d8da565b13d6f4ccc71fd0f2a4bb5991722cb5345461a245a8c63a1e5dacc55996ab8fe87a0c9777)))))))))))
(br 145 (k 6 13 0x294d154a96374cb308a9304e7193654d1a34919668a9b11065986dec0933398ab31cd5a5c84365aa63a1b2d) (br 101 (k 6 13 0x4844b5214547347f06456e63549d59d2ca5b46b5ae75723e85d8d5322a554d12954242d663ea3f33) (k 6 11 0x26a4b2a6498fe8b0c6466aa9b14b119485173353886ccd216891556963232a4a4253ccd3613b334bd394352147d670b1354bd4d4354145d2168936ab)))))))))
(br 95
(br 101
(br 91
(br 153 (k 6 9 0x3996a45a6c24cd925e9db589d1fc80a326cdac9a27cab68ae413f014c5115489d27d7222c8727c81214b968b342752725f173988327e1e29c9f1ec9ea5) (k 6 12 0x2beb3c9d6f15b47c93938d95ec5a93e4589f0f9d93b10c934bd8c3457266e0c3664e2ce7f22d7b9dac6a3dcc6896a3664e8bc8c1cc8b4ed4710ec64eee60dc875552726d260ff01366471b))
(br 100
(br 139 (k 5 10 0x466273d36673574552126226d46356265c88757ccd1b) (br 104 (k 5 6 0x3f9271f152a70c68c8fe54aec2a54a438d55797315) (br 83 (k 5 13 0x1534cc073a9c9e765da368992744d2b99a1c95cbc4b946932363faac5290e9f) (br 55 (k 3 6 0x25e8993e499b333) (br 48 (k 5 10 0x11b08cc9f2ab688cc9eb333266a508799abc48666b925713) (br 153 (k 6 12 0x732ec46e76a52bcb92aa529773144c49893a9a56278bb4f9f4306760ec4f27e6227e4e89a561b25e2b9562e53e29246978ae09c3b1ac931f5563709f4d893cc4fa5c95e45) (k 4 7 0x9eae3391c54923aa9d4511)))))))
(br 94
(br 92 (k 6 15 0x8180a8480dad1f454a388b9d8a647e3741236639bc1569b21c8b22493276d6031484fe30a84ad2249d1649a2754a51d494653189ccc4993a44c5c49a728a9127d) (br 84 (k 5 10 0x8dc648dc05311572711b80a231347433602691124ea947d) (br 136 (k 5 9 0x24eafa8431e02a3a2b395a54913950c648994a89) (k 6 13 0x22b391246952493a268e8d247c99c559a52c641553649d39408a189a622059a2054a26252ce5493089cb026aa853144ca523240b35273486921ca50a54c4cd9cad2813893144c53a2ecd2951301))))
(br 106
(br 92 (k 6 10 0x1495048acc5212375f17da9aeeb5a5e5594140676406472708a8f45d9899a8e8515159e9351d5091f3661b19) (br 104 (k 3 3 0x21c3ec4caf) (br 108 (k 6 11 0xec6327d1b05da4c6348c7b9d93e9b2324dadaac93b48e4eaf1195088ca86aa525113ec4c869128c93b1d) (br 68 (k 5 10 0x9746c4cc6f29d5d45d9a28531898b56c45ad45694dc0450a1f11) (k 6 13 0x28aac95b192d4af95f2028ac9cb2203593491b11a86a6c99a46af2025393a5691a8ac4c0f6abb073380a2a4e93346c7318d1353a2ecd47632a1)))))
(br 79
(br 85 (k 4 10 0x10ccf272030f31ca31ac892744d912a7) (k 6 13 0x54ca918c404b9224a91984f4989311940c048c8d2c11ba86aa463a6ab929ccc2e58e4cc9e2d9464ba3717093518ce4058e6f17250552889f480927334854489749b44998c6498b689a365d912a7))
(br 73
(br 82 (br 68 (k 3 5 0x3456a7328cbb) (br 104 (k 5 10 0x11a93a367324e6d2328697293a368511ab513c2e476c6ab29710d4763210b334051aa3) (k 6 13 0x18f1918e87c448ca22b525c93a6a26293d0493cbc8d4763228288c648dbc8d215d1d23469acb04639560a4594bc8d1a583010e21544f18e6a26ebe2d533939172d632b9))) (k 4 7 0x93a1ec12745ca8c26d824a9a23e93ac7))
(br 85
(br 83 (k 5 14 0x2b4938c73351b8ca8414a89c65271fc8ca6d694e50a4092726c899fd0ec134489) (br 78 (k 5 9 0x2840261dd4d2b99aa4891128d91b54c5c54a7a7d) (br 68 (k 5 9 0x4542bca3a987640657331bc1fc6328da2ae9f451a3717) (br 63 (k 4 7 0x5090e46947331f426693b348746942d1) (k 6 14 0x2e446b0443b4409d2b0ecc72e4a911a50946811825091a459989b37861c1f99a8e7328caf31e2e68c0428a98ccd1b21f3b0a9999a327146af24e46a1e026b)))))
(br 145 (k 4 6 0x5ca361ed8f0117766d1b8baec5c9529d) (br 139 (k 6 14 0x13a8fa8cc702b98eabced46bb0b9ab9012ed8e96c4c2d63da6ce6358a08b62ec9eab95d061cd4e1eca7379574388754d374349d5787b1bd8e276a0a5e5dd3ba995d473314e54cae8e90f1b) (br 67 (k 6 15 0x11b2663b44d2b05a9ce4e1bac68daae1b35b57b5448d4aede73a38b62249d5792f53176630c6579764ba572f) (k 6 14 0xc728c454bb14ec6404d14190d21a5c8ce3b13cc74ae6618e2644ebe31c6b2bc57a2444a9ea644d53a39ec9d)))))))))))
(br 137
(br 85 (k 6 9 0x40480a22405a35916268d248098258ce4989ba68a4e29d154db24608c1ae89aa9315405a2525775955156c9aa929fcee662b6a9a9c9d1a2bb4062f19) (br 139 (k 6 9 0x1339da4c499626aa2d2b172589926a9192353ebb0c9445514e8b9538428ba51b24b93557605095c939ca66bd356029b) (br 145 (k 3 7 0x6c9624f9768b2d4d1) (br 79 (k 5 6 0x26ca308d49919235762d4a74dcec49927235772f) (k 6 15 0x64d44aba7ea4c6458cd432e939360defcc3e9d8f538de2c51626315365016896b532a2b7a4f6b099ced2610f49cd6560e2609aa932f5163248d2f5465d84cd2651ced2b2ecae11646676932ccc72f)))))
(br 141 (br 147 (k 5 15 0x23e6cd04b5a9ac62d4f641a6d6b1263da733b48c6f24637acca9a46406d6ab) (k 6 11 0xaba9a471914e589768fa7a2668aa3ec10f6d94d86ca6d233b09f2ee32388fe14e5aa4d2345c9f32536b91a253aca8aa3e45cab1c602cd0d94da7b1d)) (br 149 (k 6 10 0x19a46a6a4dacc3f91a24cd54daec405363266aab12641837a4d661370144480a2ac134468b253b2769ece55727) (br 145 (br 85 (k 5 9 0x27693893b24a14eccc4f519267393464e1373345e63011a28e94abb15e93a3ab1) (k 6 10 0x1a2c92c45899a8b0b127d723248d3459a0fb330dd172d54abb1264694a5a9161f4b52045d2668bb24d55da6cbd2024989b5297634592a3)) (k 6 13 0x1aa9314ab107b938919d99a45cbc9389d1f536ab19a2e4649aa9b8b850ae4814441ecfa539a24d45d8bb24d5172b19d82668519ca350902809a2cd09328e324562240a02a555aecbd))))))
(br 93
(br 99
(br 92
(br 88 (k 6 9 0x12345ebe7f13b4c66a631464c939568993463a324d14e59a9d88f27e270b2624ecada08852b666214ad6890b4ec9f48d3327) (br 79 (k 5 10 0x9529c5317c91a6c7b0f65d0f242cfa2d92ecb28c409196893345e429888123d42c9) (br 76 (k 5 10 0x26c5f14e2fa5c18cfa86a8443561565195090268895a929aa7299c2d174be42c9) (br 73 (k 5 8 0x4bd3f16a9fa2e4d8fc858c68c9364f1363d92e429fc4ed319990b8b8815a9a2c9) (k 6 10 0x22cd114b171a22b8ba518a3408c657d3f4bd1f27e2fa3e31a14cb28d4b0b117184a73c8b65a92e1a30b4bc98ced927b)))))
(br 77
(br 100 (k 4 5 0x88c5c9fccc4fa9c85926b3) (br 108 (k 5 8 0x11f52c2c8fc8c24d3348ca752a7c27dbabd11f13c46a7d965e93322dbab7) (br 80 (k 6 9 0x1fc4f18c2327f47d4a29444d4a9980c2c4063e9f91e9320249a224788b8a63eb2d4a1e5ba9f13e47c4f23d5a889ba247274c602b7) (k 5 8 0xad17a4fc452129cb32464996e5293e14ebd2d4a54c89f24cd514a4f9aa89a64f301))))
(br 102
(br 104 (k 6 10 0x12f475069925c4ca34a325e20c85a5f133f84c9170b48cbeab1322495650a7c47d6156d0b404f24d4b7236920bea116e8323d32b1) (br 88 (k 3 5 0x1168b9114cab4b3) (k 6 12 0x29c8f0b72ae2290ab47d13985a461fd2f17d562953e525195e8ab27e622ac9f2f622a12626ea0430a2e5282853247ccc8328d1353966c9106479ba42c4ba948114a47a7c3394647af54301)))
(br 82
(br 88 (k 4 6 0x2dc9994928e828bab447d16b3) (br 100 (k 4 5 0x4c66689a9c978a148616b3) (br 108 (br 89 (k 3 6 0x11349e5e8f8ff0b) (k 6 12 0x12744c3e8c24587349d13298b21f48b117332fb740f73328d136e9aca0a6645a3a899dc14d1349ca36ea543b8d628e3e1dc5e2dc9e57cbe1f48b14c5f1ac95475274fb2c13f3b4de668ba26a7)) (br 76 (k 6 10 0x938771944c24d424a8facb11999a26a708fc2c931ee32b31155694e59a271107d2f5424a8659cd3348d5a23f0b48d662cd4e1fd3f2ceb222ea129d3f09e3fcbe2701) (br 136 (k 5 10 0x205968fa2a5991f49cb72c8d240632a1091c9d4544e023a93a79) (k 6 11 0x8ace4569a5490ea7911322659a154e0a631a469f24d965b88b45d5b19097a16a0a845096672a48a149c8b9264fc4e3229a56a84d22b49510a1f67aa6a5a3688b56a84f301))))))
(br 137 (br 47 (k 5 9 0x2b826616ab3987f3f23d2321623aee575771ce469f) (br 52 (k 4 8 0x1171572f0fe1f0fc4f1173f87f3f23c6e9969f) (k 6 10 0x156469f455868aacfa1567d15658906fe7f1924f22e1cc55c2e5e2cd264bcb324d171fcfc3ea3c344c93e91a9f0a14c4d95e89f649620ee88b44a13755655))) (k 6 15 0xc909314c6320c106992567685a36a308f47d33235b923559aad10b7564696889f24c85234d56cb2ca707f18d92b3))))))
(br 91
(br 102 (k 4 6 0x13922e7925e4f91a8ca6425d3227d1ad1) (br 142 (k 6 16 0x52ca29aab0a6e4b92f57d1f27c4f94d67a588b1cc86add8c58d5e3fa5e8fcad0b46c4ed374ad1742d5e4ed0b3fa5e8fa368311f3e83f9f4e64da4cae857d15374b487689454b70e484d193a3723) (br 77 (k 6 9 0x29c45d31918a624e9884723999269f099ced231ba624b91b4ce4f1f117648a0a85b24cd2332532af) (br 82 (k 6 12 0xb0a1a4cd23a2cbc48e5e4f0fc91c7c49ca631ac69f202a4952205b24cabc2026eb64995793f591332662246552236834cd238088348d3746db33b23254a0331) (br 87 (br 152 (k 3 5 0x80aa48ba844bb44c9) (br 162 (k 5 7 0x2224ce02a9152d113e19542284d546b6495a1652d1f99a4621d231fc6d4692e99) (k 6 10 0x3e9aa4093b331333e8c641a4727137274d53ed8c8a87320d2393e04938c96aade49ec224e992561b6d2463566658d234ce7759))) (k 4 6 0x25c91d7c418e699a472f2671f))))))
(br 94
(br 79 (k 6 9 0x10e66a8319247211429ea326e850a6c7d334cb371824cd418c917908a549d1380c6c54a7444a223c952d5) (k 6 12 0x1aa87101304c943cbc304a1444a9a29194f4c92a5012853a6a927336371f099237013250e7f0feb7a3e1f499a1c639792f47e1647e2ea7))
(br 106
(br 87 (k 6 12 0x1fd3268a2f231668b8a745cc62cc9720c7f0b10b4c91742d4e2a51a2d93a1f49d649064b9ec12c814c94e649064b856a023ea651a8720254992364a94692e9f) (br 79 (k 5 11 0x48440d064e8c952b92348da662362658cc6870a78c8faa0a6290a228091a9b1024ca22cd) (k 6 11 0x93a16870552350e54cbc106688e631d8c46acc235279da5f3343c7c2cc8e4da6e2d87b21c9b4b9fc18cfeb7a2e44ccd97a3ea7)))
(br 79
(br 82 (br 83 (k 3 4 0x332cc631028d93b13) (br 139 (k 5 7 0x86d5d1b05b4dca7331239d9234da4cbdaae99c4c9d8faa3) (br 160 (k 6 9 0x54c349d46d372e440972549f45091a9392e0c78768c508b64b94ec64ed2f42ca5a4e666111b4de668b) (k 6 14 0x4442e49da588e2da5e11daf85857d1e6e26d0b234fb3308ca168f8c9869024ea369bd5c8593c7b999848c982889b21ba46e7d1f69c23a478f2277751d2f4de668b)))) (k 6 11 0x1f4b910e4d95e5cd743e95e5ce1d3117744e6e49c871f61a8d97298ccc5c95e98a3a4ce268dc5c9b9195ca1a8db4489936a7))
(br 73 (k 6 10 0x76a51f485a3a64a1c648a0c2d2e5f13348e3e67117858aa3199216344d2752c2c8d4bcbc979dc1a51d4bd0e7f) (br 76 (k 6 13 0xc6a50cd4763222e4e2d6163191a870b53252f4397c3351d55d6f49c793250f1f23e11352c2ca2cd5279791a9710b1ed42232549ec9b45c91a2e6321d9246abc2b92f438f67f) (br 70 (k 4 9 0x21d1f1b29703e95a813da6e438a98693aaf) (br 67 (k 6 10 0xb529c45ca7858f68ec7c998c185a6a938aa45cc72f1b260abc46d333f9338fade578d191a2e267190ab27246999fe5ec9) (k 6 10 0x12f0a597a6f0b45c99c7c324918e7173188110286a842aa666894ec93dabc539fc2945f47c7f2bc3f8591949c32626b1a470b11d1f1fcf697))))))))))
(br 91
(br 101
(br 153
(br 102
(br 92 (k 5 12 0x68845c051542cf29f214872ac80a6c68a64268e2145311c4f29d) (k 6 11 0x222b8aaa98ab2790ff392621164f93b452de87c6c52906ab808409064f91a7929622a913e4688d55919125495284fa5e8b20cab2948d54b4423e86c86322742acf2a7454a588835c551f29da299))
(br 92
(br 82 (k 5 10 0x202a4c3c808bf4114f80cbc9f2031f42c1f4f241942d90fa9d) (br 104 (k 4 8 0x42d1f13e4290e4c957010fe45a4cd9) (br 203 (k 5 9 0x2bb0124739465491174655e5bcfe4f8c987d6521141565b29ca3261c4f46d0f2be033b) (br 181 (k 5 10 0x11949d59205915c4c917f3fb1e59d5e97a1e8fc042beb3211898091f4991f3253b31) (k 6 10 0x8cd0571282d9324a2ac693ab2a7c0445d3a8aa03312b298c8423f194e682649455355953e021b27d436e2909411ee63c3)))))
(br 82 (br 152 (k 3 5 0x63c04d129c9d) (br 157 (k 5 8 0x7327487aad0d46c29c9da289f8da1a8b202859564ea1aaf0732cdb28593ac7) (k 6 11 0xab27448d1b465b24e8ab28247eee97dbdb723e2b91a4fe4c97ce602364a954495a370185d149b8834bf66364a169cf64bd564ddb32af1e3646c93aaf1b286c3d1fb589d26ed99187327c6cabe1727))) (br 77 (k 6 14 0x794ed42889930f17c6f27c2e2d93261e2f8df592aa93d3c87d14264d521a6aa34c92d5b2134c93a8c94eabc3c99331) (br 87 (br 104 (k 5 7 0x54486cec809b36d2db4f203590b5808a92d5b24ad1531) (br 203 (k 5 9 0x4e519505114041318e8311950571545b29c8aaaa53921c4f80a2345) (k 6 12 0x10149d213251910f80a828cd1464cc45489d6483928a4eaa4d580840a848b21c5090e8d264c90faaca75b35519f5448cdae8a516b2a7a62648dc508a2ab2a12d5b24c49f2d5924d))) (k 3 6 0x2ce59a567f47c8b))))))
(br 145
(br 143 (k 5 8 0xb94344aec7450cdb18d996b1c22295b6531a29274b192405b2889a30f) (br 133 (k 4 7 0x12b27c4f92eb39672712f4c9a25ab1ca7adf1b) (br 128 (k 6 12 0x262c9b1c66abaa8dbc5ca622e4c75793666c3c98a77391164c96a14a66d6dab1fc93638b35594f4e53b5c93d4652f485316ac9c3557266a4f1b) (k 6 13 0x264b910f46e3a4e4a59da9e2951b1fcbe22c9746d0f4d93b46d0e22c87a428cb451753d7260c7f5bca5d1c5ce95195784c9a3af102bcae230a4288a322bda3992d45a9ee4ed9))))
(br 89
(br 102 (k 4 6 0x14e8aa16d11566394a46d53012164f93ab9) (br 67 (k 5 8 0x9722d634ac3648b265725294f8ec6c07e4e24c9e1924cb652f4b) (br 82 (k 5 10 0x8b0e627916b9ac70f13a80b1c87a4f2b0ae1991a8e93f1b18e8fa9e8d93f0b) (br 57 (k 4 5 0x9eb64d1324285b222d3a2149d344feb9) (br 37 (k 3 5 0x12eb91733b49d0b) (br 42 (k 4 8 0x3646ca1645a0240539ae8ab68932b9) (k 6 14 0x14950a7ad94c454a16d1216c911f456c61a28a9fd1f93822e825049980992989a30f4e445a3f279d93728f4f49d5f28e8fcee3630631e3ea3cecbb8dc4ee3f27a586f5ac533449731e16b9)))))))
(br 73
(br 77 (k 4 6 0x12b46c9f0f21e8585c8fe3e4fb1d83) (br 67 (k 4 8 0x2568ba5c4f5cc4763e8b46c46d2e7f) (br 92 (br 133 (k 4 6 0x1fcb1a364ca2e9716b45d2eb9866c7) (k 6 12 0x24e8f91f364e62fd2d6f18e4f9330f139638c7a59065054f0dc9987d8c8795f4bc98a3e4cc3d4bb1cac47cd9af87f2ad0fa3a2f1b2969d8fe2833b53c9987a378309f639163fa1e21f1b80a8f73)) (k 3 4 0xb1b648aa16d121773))))
(br 65
(br 185 (k 5 10 0x1274ecb7886c1ab69db646c95f2b20293adeada367f0a56cd4427e4e49ec61fe370b) (br 133 (k 4 7 0x53d2f57dbc0ff2b1dd5e49d2e1de3763) (br 165 (k 5 6 0x263832dead8b94ef06d915b60db33d1636c97b1f) (k 6 13 0x6ca028fcec9dd6d6f14556d1f2bd271fc4c61e8fa5a8ca7293cee0259d8323a8ca3e93cec9db075b6c86aafa939279bcee2b6323e47e76337071b))))
(br 177
(br 41 (k 6 15 0x6326266e0c31a3f5f0aac3d454e511465b2809371be2a8f8af1ac7f4b91f93cec8aa3e4ec95a1e9398e636cd2ca299a8e9368f9af5ce4f0b) (br 33 (k 5 12 0x60c47d5e2f98f46d5f0deafc7d8356ce62d53666cec1ce2a8face1728b1dc9f59db34b12f0b) (br 17 (k 6 11 0x19b8323f6b0979fd1f5790f56d1f9398c256a3af6c791673878c1aced947d8f3b276504d515d1d31c6c57a361bc9b6392f56d474ed1f46c8f0b) (br 133 (k 5 12 0x57e1d1b2f609f8f59e4e95a8e63a368f96c4bd5547e56c789e8d91d4ed8e6f24e578af9598e97) (br 165 (k 5 9 0x1cd3b150632f53b1f2d6c1a7615e8dd148fc753b49cc623ed5a8e359cc26d9) (br 141 (k 4 7 0x4ed830d58090f5bcd16c94f8a8d153e3e63) (br 173 (k 4 7 0x12f69d8f60c203795561e638c711d9b2f63f3b) (k 6 10 0x2026ca2b6f1b38325ea2c7c3067f47d5e3651f9398c465b22e62a808ae6390f15e93a1e731728a9be3e19a5cc3c2bdb33725cc747f064dd0f25e8f3b))))))))
(k 6 12 0x6b28ec190ca749e961feb629e5645d3b60e36d924eb795e6390f8dc044ad47a2a9e53d3b25f8f25f7b2df674ae4e0ea6ca64a2a7693a846ca326899a8d63859c9f4f17c7f74e370b)))))))
(br 133
(br 89
(br 77 (k 3 4 0x13299cfc45a471f) (br 102 (k 3 4 0x1fd3f4ed1f) (br 142 (k 5 12 0x528e66f9ba4695a976f63c95a468da968f24e6cce69dcfd1f) (k 6 10 0x3643747c285b28f880b64c948c9c47d4b3b1329987fac93f4bf162576f1fd7f4beee0ba0d8e69cd04d12973393868cbc68a673f47e76b9))))
(br 86 (k 5 8 0x2c4571ac198e6958d73326c9395e4dc8c68a46ab) (br 104 (k 6 11 0x6f277331274ee66ab12745c8c4fc432c63a2c4779da02668ae62ca1474cd35a8c29661cb67d2ad238e93b49c8f579632bd274ed7293) (br 110 (k 5 13 0xa348c505174cd8b4ed26b90e69da2cab49c485012554655a9449a66519234f93324d2347a6ccd) (br 92 (br 81 (k 5 8 0xa509d3ea1a21b3f1e5428fd0458d3bada5658ca64dc5c2bc9fcba5e9f94b33) (k 6 11 0x530b6a59f48b45c4589f1fd270dca697126b5c8c9187923d2b14d173312e23c3b25c77499cc9993349a467b2024b9b22658745d264dd4b99a469b)) (k 3 4 0xa326455c9ca5))))))
(br 85
(k 6 11 0x26cdd2bc4c9929d1362bc9cb349fa8a4cd329cc9e5645d2fad83d9aa97a73274c4cd918cd8dc046895a4ed661fe3715)
(br 89
(br 141 (k 6 10 0x49c9d3908b499633d09cd7d3f1ae4e66c0449cfe4d87f9db471509ba7a1e9fccc5050193a8a6684dc66771f) (br 145 (k 6 13 0x4593268ac4525911cd378e8d153d7252b643468aa794f96c7c93c048787e278fe4792797a3ea791fb594f49e9653e77330ae45a669b) (br 157 (k 6 13 0x7f4fd0f4bd1528298cf445c7c2326f264d15ca4e2c47f5299a11c8366ccd0d8b5ae44aa94cd458a53593733) (br 165 (k 5 6 0x2c71f15d2f0af7723eb794f24ed9bb8cd49e5f33) (br 149 (k 6 13 0x93dbcd7ae71f1638f83dd8d6b1ccfe11f5cd8c9162c9b4989347ee75f66c998f608a2b9623dc9d7249d4a4d9339893366e0c0cc8e9bede47858ccc6b274d98787fafddc346628e99abb8e72f) (k 4 10 0xcd53d2797b3649a2cbba4f6b08b529ac9b))))))
(br 81 (br 149 (k 4 5 0x45c406ba24d0168a2f23) (k 6 12 0x474cd22e7b0d957a2c9b0b13651524d1f5c99a172d9345158ec6c9ea3e1175c9424db64b11b2d191d2c8d8d919b1b68cec2fab64a8ee4186cabd1653e76509365144f455393363733)) (k 5 10 0x2022f48b6ca2a53d0f9996322d338fae411d4cb65268ba028aa66dd13380a3e8a8d6ad))))))
(br 101
(br 100
(br 87
(br 133 (br 147 (k 4 8 0xfe4f50d2e6665ace468a1b211338696ad9) (k 6 11 0xb1a1b493648e9539d8b589a9e9195d1728ca1ab553ec7391aa4eac65caaa59c549ca5e9aa9f211a591a421a2ab204d527626354d1306765ca1b330a4cb49d899394869f6f)) (br 83 (k 6 11 0x24f532cc47ea7330333551d8c8fe21ad94f53347e4e9aa1c4b9124acb33d8362249d13899aa4661f8964cd0f2f1aa4663a9790e1f8961f4c717) (br 108 (k 6 12 0x1774647f16689a672f277472323fa1c4cc431fe4e8cc8c9790e5a92c4665e4647f439bca390e3798c93a9e274a599a7ca89334863317) (k 6 11 0x54ce52712f5453527c8e27cfe4453127d520eeab48d174dccc5ca1a95a6696a424cd214ea4e24eb9275131f0ea4f9311327f559aa344995c87b27c9aa4e8c936ab2e5122653a4d5512a62f15))))
(br 83 (k 6 12 0x1cd0f21e8dacc932668db1e93abe9792f2ae1e4fc4c47e3646d0f49e6631899c3d260de7d4c50f27e2626690c2d469b12f46c6f398732cd333f91d51a1c4bd27398b5276362761e44c7324d2ea5) (br 67 (k 6 13 0x46c2a66aa4cfe37893a4c7f9793f3307f9989f4ee4e8dc7c183191c47f26d27998c246cd5274b94c8b968a2f1511b5a93e5194a49c8d9fd66d9) (br 63 (k 5 9 0x1a32743cd947c379560f2a9236bd2ad3e9b1cc4e89da3691c7ca78f25aad70b4548fb452eb9) (k 6 10 0x4ea949b2e46c93a5cc3c8693a5ca8c27d1f8589d42d158988da4f0b47c9d3654a4d48da4f0b121286169d5c86f2ac8dc5d3697)))))
(br 106
(br 92
(br 87 (k 6 12 0x54a428ca4f1509590c2c9092e48e4e2b6324f4ad4dc04254a91028322c9726cde26cc625c9b3d90b1fd6d49c8b25d0e18d3ed9) (br 79 (k 5 8 0x1fc8c898c051593a2c465493cb348a9b2a90a797523938d98c95297) (k 6 10 0x5aa667f1366709924e66559cc4dd2c1fd27270d98ca4e4da2c465268a927455499e8d144855a5e91c9d1926e020f29321d176c94f46d2745e1697)))
(br 102
(br 76 (k 5 11 0x29c9791531c56a9caba892fc0b22266a742c9d45642b0c64a9) (br 84 (k 5 10 0x133456a2515659160485dc41d54e4ea2b112b2b89152762331) (br 68 (k 5 7 0xbd2668bc65490b38c91ba4a9c53ab44f92e5395b31) (k 6 14 0x46527545210b23c93361d795ac56984554a7d454999a8a6f8ca2f0113345e32466931f0fa45a2e9d266ae8f245e330b2162b23912e439bd1130288a4298ac2a29663214a92a7088abcbd348f281))))
(br 87
(br 108 (br 79 (k 4 4 0x20cb323293c8caa95333) (br 67 (k 5 10 0x4ed59516a33344c7f14286a3a4ec641fd1f9da6689c9c93a670b) (k 6 13 0x435325a89931c2c5151d44cc7171494f5014668ac0ada12fa2c2ec64451989855501a2a9f0baca3a6f24614e3f89d53d391123323bb8de43c9748e8e0fea128b014661646491d151d44e2e7b))) (br 84 (k 5 7 0x48c68a331515a4aa74234973d8c64ce2ea704094345456330b) (br 76 (k 6 11 0x333274cca8951acd15152469ba0247e4e275132aaa2a2f0199a2b192465466696d2493a3341216a290b48e4e8ec841bc758590b4660242d27538811bcfed1) (k 6 11 0x9d22d192d42435134a4e4850d16a3a94f4985856afa46c045aa74185a52166690c2c3a98d4693b1511a86a3aa78ca844351d8cab24669240492d1))))
(br 77 (k 5 10 0x12e638975e9564fa844f94e25d5688a24569564f94e90a64538ab4baa425d6a4f952d9) (br 137 (k 6 12 0x80a2327365191b28cc2c378f68b95685885c0515475494c5113ea9c93a6288a7c4bcde3f88e2da6e55a16404d14c5113664e16f459bd5f27d27a591949d5f3663687) (k 6 13 0x49d0b599124e96ad94c45ab44a5a3611b4ccab509122ada3192165593e449a3590b58084ba4e3268a648592628495265664f94ed993a1ca9))))))
(br 94
(br 92
(br 99 (k 6 13 0x26c21479938c638adaaf9318c9369303ca4699a7d270b09f4be0218d238f92f8a9414ce167f2161353d8f8b2989429d) (br 75 (k 6 9 0x4da4e90a3315262a089f4bd1790c7c29513a78549374f459274d5194c8a5a08a38bc0453e72a4a428cad61868228d1346e2f0b) (br 63 (k 6 9 0x93264791bc508deb32aca08f2558de4c87999a8ca0a3f1b06fa78a63091f4590ba0932464909e498c4e669f) (k 6 13 0x21d3a464714cc3e8e29f1e52644889378ee8b0de20c6706e6f8fc6c2a6026693b0f0a143850c650b27d26a3))))
(br 128
(br 99 (k 6 9 0x6942c99216810fe2853e8789f45e9e8fa6c918714992f43d0b27e26a509b9c9391a5833124e4bc9720e3285902cd) (br 141 (k 6 10 0x52a7c7f0fe6907158d367d13e27d1f4da1c09a9f42e668b92e224a953b34bda3e29cfe5ac9c43e76a3abf13) (br 85 (k 5 10 0x538b324d61439fc3fdbd4b09f93a5c4fa8cb799a5294f0f) (k 6 12 0xb72710e669fc93a5c98822c9793a1c9f34889184691c4a92059a25d4a284992249712ea727d0fc5a74518873f8874e94e2752732dbc4e4a5c4d273350361))))
(br 84
(k 6 12 0x893353129424d4e47d154f91b2ac9d668d22254b190cd538a72953a09dd5463a2994a3334a52763e2762b11)
(br 96 (br 102 (k 4 8 0x42c85a3e8a9158d9571944531) (k 6 10 0x42ca747c99a2a8fa172709b5590263cc4466168aa3f1d24e4da661051d8a93349cc785a6288c4c46cc78a921859a4464999e87125f19998938a84c95a938f8ad4848ac6616a5)) (br 136 (k 5 9 0xbb9193749a309124649b225312953b3318e3089a4e8a544c7c93956638a14e91315) (br 152 (k 4 5 0x4cc6391f4095614e66ce53b19) (br 140 (br 68 (k 4 9 0x9720413b390d4492659a8e94aa1) (br 64 (k 4 5 0x49c85c7485a67131a41c4995393aa5) (k 6 12 0x329274689d4d94b31d278e91f14e4d4549d6694aa11425119b2108a9fd1f50a424e9a41bc771fd9a439c44f5152754a3485293aa1584518988a93aa11459a79))) (k 5 9 0x9cac2aca92cd0995861656a2a5863e6ec9c524dd85a2b1d))))))))
(br 79
(br 85
(br 83
(k 4 7 0x1426087f4cb3414c6344d8244a6c87)
(br 78 (k 4 7 0x57a3a66a64792246e91286a623e91322622a9) (br 133 (br 99 (k 4 6 0x15ed14e51913657c04c1) (br 147 (k 5 8 0x2665b423a7c04c1267215041fd1b19e6a40a46d1) (k 6 14 0x2b9671348c4da0c1a333418c6bdabc2aa68ccd9318d5e266af18ef65990c5796c6719a405213e913aa8a92e47586a8c9709717d722734f4ed9a439371b))) (br 68 (k 6 11 0x152569f46126457b45171ec4c86346d272a5a28bc544ca2f3d0b9329462262697268abc5c9fd1b28e2b33) (br 128 (br 53 (k 5 9 0x1fca1234ad63cb31a222aa99fcc799a2ecd18208a7d54abc87) (k 6 13 0x5198e938f268ccd5b0fa69487689327f11b3f8bc939335787f4d90c4689b08d411f4d13f9346392e5189b1f541344993f95c4cd17265831ed4150941988fa61)) (k 6 15 0x2a28c9366f1751117d31d3772e663194659ab6167332bd274bea64ce268d9fc20c633f9842267f45d9a8e8955790e6b))))))
(br 83 (k 6 12 0x24c790a542c719a45b4418e6318e45a1e8da4cf2378809e452c1136468c6136c749b648921a4ea1eb3) (br 89 (k 4 5 0x2e4858e2469f45195ed1) (br 86 (k 5 8 0x185171f4d11a240852284813c8975cc0434a1a2494222d72932028897289) (br 87 (k 6 9 0x609a30b1842a6664de4623546d92265193342d0691c048090b18c8d6cb1c202a9364893e8c29d13b0d) (br 96 (br 128 (k 3 5 0x4ccd145c96b1cb9) (br 108 (k 5 11 0x8d9ac2347d1a85b453d11f4ac6463a4e8e88d1268a4f52747636a123e13542b9) (k 6 10 0xf242b1d0f11a68a8c8b18e5cc54464691a245ae420d728daa5271f1463392e638379ae664ccea4362e4cc6749c97309a30b))) (k 6 12 0x6ca024ea161bc9745c832428b3463e0f24bc9c6f2024eaa47110637880895214bc2cfa4543c946894045b2744e9268322a80a5e621366f20c9751d3d42c90a761a1e49742c2049a8e8fad91d542b9)))))))
(br 76
(br 82
(br 87
(br 85 (k 5 11 0x12d49da29ca4260c2c610da1f47a3746d30c046ea1a15231a1701444fa9d0aa89) (br 78 (k 4 6 0x7312c870973d90edd0809ece243912b5) (br 134 (k 4 6 0x13d1d48ca426124e85a66c1966a7) (br 99 (k 4 6 0x10b1bc318ee3d9baa7216d9) (br 36 (k 3 5 0x5ac2c611d489) (br 29 (k 4 6 0x5ad4c224de44d2e5ad1537) (br 155 (k 4 6 0x23293a9c890b38c9830b07385952d9) (k 6 12 0x85a336344ca3216c6a7a8a8c2454ea4490b2a5b35307b1a5174be021c51949d4e6c8518e66f06b3791d2316cb50e691a5e161c4a912f0b1b2539ba630890b3648929c3f45))))))))
(br 83
(br 75 (k 4 8 0x89c6527093c7d4fa9b0689c2c31d2671) (br 135 (k 3 4 0x55c9c7123a9b) (br 141 (k 4 7 0x2ac5b22e4993c3f0e24d8e66f5bd1f) (br 147 (k 3 5 0x333753716cab) (br 45 (k 3 5 0x3196689b1d57) (br 39 (k 3 5 0x319264db1c99aaf0b) (k 5 16 0x6f071379573326b4b97abe1f8be8fb1c15666318e36f23f5703f639ba2f84c1f25e1fa3e37)))))))
(br 67 (k 5 12 0x10a0e2b9304b54b8574bd1d18c5545838ae4b551a4c858734b96a599acd919a891195c8c69d) (br 68 (k 0 0 0x0) (br 59 (k 6 13 0x232389373306393a3238937010b7150de2fc2cd9024d56399024eaa4471c60211e2a4bc2597c6f859b297) (br 55 (k 5 10 0x38c2ca9364454b7abf0b4d428616631c52618c609a30b3a83eacdb2c7) (br 47 (k 5 12 0x22c9d3642a4b52e5268a93a6c828d2630902b931cad2a61615b0b2585531d2f43d5697) (br 135 (k 5 10 0x24e318e2930c68b28c7b26c48e4e389529718eab) (br 143 (k 6 11 0x22ca30da458fa3c8b92cca15a9ba9313b48e329a9522c69d8f60fa42c755e168d8832c62a4550eea6932c66cc2e4e97) (k 6 11 0x97126559464587b16a9328c9e2172728d4b07cd94bcbc6c8c744c732cc830bca3858c7a7d7c40515364465278093a6cb1e5e3f))))))))))
(br 83 (k 5 9 0xad43c1bc8d142869fe66284ad89a1ecd11166a3a7d21e3ea1a9b) (br 99 (k 6 12 0xd1304668aa8e936578d14e4fa7f0af4bda29c857c649aab2d1304ff0b4f43e9369319a3ea742d6a8a164e9f4a13fa1e4d87d2755f01) (br 87 (br 78 (k 4 10 0x4655543465091aa4631fd0b28e02909f489) (br 128 (k 5 11 0x155152858826e8fe51972449f45c8c640a8431afa44d2342d52509456ea5a5a8da6b) (k 6 13 0x1522aa4ed128539304b9464285725a95249da260893b44cd4e5212d4c135c2c610dd35936345214f4fa4ad425c81bda290a467d25631a86167f127689721a220a427d2861689))) (k 5 10 0x11b49e0240539185193062a85c4c2aa3244d2f85ae48593acd)))))
(br 73
(br 82
(br 99 (br 135 (k 4 8 0x121404c113348d3b938e24dae446936d9) (br 143 (k 5 9 0x38943194446940451a16d1524278a9c9e9652c5e9192eb9) (br 167 (k 5 8 0x44d330cd732ad230e2a8abe3191a6c9bc4742b8ca4e319364f) (br 175 (k 4 6 0x15b4f52b42d3b0e642cb331b1b4d6766f) (k 6 13 0x10b4ac3461713217630d9938e29ca9236539a89113763227a99c4d279a917344a78587352ca32273358c1e1b29cc9d191828c9424ccf26e92e91c2c63278a5a226ec64346269dc2c89cd4df2f))))) (br 83 (k 5 13 0x2d466288f32725c6f2b48f8df3343c3992e87c6c4456a25c7943d8268c3497a1e4292eab) (br 75 (k 6 12 0x52d272a4ad43c1a471549158c85154f8fd5e162432f47e4e87ae4509522794f0fc4f80a2a2a4b942e3e87c6c37a5e465492a4b9475278fa1f0d11f4650b1c572889529d0de97a1eab) (k 6 11 0x2ac2d46197a3eaf95611c55379cc1ce3e2fc6c1bcb52b4ab30616172869bcdd38a8c47d27238ae2732797a3a318aa8b))))
(br 99 (k 3 4 0x474d13049b) (br 83 (k 2 2 0x21497) (k 6 16 0x21c5ca4e46c5549d0f4f24e17289ccd2b0ca509cd9f25ca32a695d5c1396695c6d0e1a2871f4409664bae6de7f073938a399cbd0f0270ed574ac95c6cfe9b))))
(br 70
(br 85 (br 83 (k 4 8 0x266cd3fa1ea11e450a24222796690ed1) (br 138 (k 4 8 0x224a1578fe63ccc549f42a55f17) (k 6 10 0x2a48131e2290a847f21c3f95e2bd825492f2943fa5e51a1da30b2daa0b0628e5e2ce1e334399664b9468da1cfe143330452a50b50c5c445526694ab09f48cad55f01))) (br 83 (k 5 10 0x2bd0b15d1b274c718e868ae8590e3321a5794c42d8e5798c448f2b3) (k 6 14 0xd12241a2876c88780b04a92b444acc3e902548318da45a846e91c7d12a3e86f22d42812928c9ba448fb376c81c4c3450999ed1742c87a2a26023653a86abc28418d423b92aaf6c93ac7)))
(br 67
(br 85 (br 77 (k 1 1 0x7f) (br 83 (k 4 7 0xcd59a3a89aae476367f) (k 6 11 0x2e5271a215e51ae4c1344eb0b0b915e51b46162845f2aa24398469183eb34851bd1b5988dade95c2c3b5192e7f0a15786f2bd464ba9642e362be4e2bc5f1466f238972bca33fc0440616238fe9d))) (br 87 (k 6 12 0x6894e8a94319097a047301203490e288a325147b80a2450a4e15902238c62245067260a0616d91a28898237447154631423ec2db2491a260840c64b353c349d) (br 151 (k 5 8 0x6f1b24ea8c27a665b29c8c88693b1999a2c9712e2751727) (br 55 (k 5 9 0x16653c2d1d2deaf8aa319368ea2c97085ae511364b3304eaa3) (br 143 (k 6 10 0x9729c85a36a59cc6322e8316a459a26095aa31168d946a3a1641acc2a6a0cee962dccca596d1ee6723) (k 6 10 0x3648927456c2ca7216a084bae4ad8a94e4e85a9670b29d33279271cd3329ca32cc5f4f029a2c972fa663f))))))
(br 85
(br 83 (k 5 11 0x2946312f0b18e466672f25f2743c44a1e7f47421e85509a2cd08180a227d0892f8fe44e1e9b) (br 99 (k 6 11 0x6b3442bc52b050a519064b90f2bd37011012023a9f5426096a6892e7f0ea2860228497214fe29583151015046145d428c8812d6229d) (br 63 (k 5 12 0x26ca31121a4816dda35ec63509370b0755093651c5459a26518a346e0285a5c2bcfa9d) (br 78 (k 6 13 0x10f1028c9ba52912133c4a5e85a9ea0898ccd1348e2f01098924538bc65525aabc08180a22a905d54a255e77) (br 133 (k 6 10 0x55c3f49d2f08ca8450c04d1304ea2148b8c6a11a254a549735901149585a280a427d10146553550da95a8512af) (k 6 12 0x232d13041f4b3548d62a4c243e369388e4dc0425da2608a128c972669b808c10a918d425192f0135abc4d888aa5510fa6ec0499a032746480a6d5e89))))))
(br 83
(br 133 (k 6 9 0x80a04809e42147b2549750c645aa66aba4e57a2442ae6409533c840abe66898c6c11195250a4a912d1) (k 6 10 0x12f1913b8c9ec40912224f6710f6630636c8b51c5432726c0afa9d2c630f697c4c89a5f338c897c4d1b4ce6a2253717))
(br 75 (br 133 (k 6 13 0x1170518e65f5c95a7d2d43e96a8bc7c28d8e93cbc2e4fa5a8ccaf1462e626398c71aca66f09e3795e7b) (k 6 10 0x15b2bd1f51c3465e5794ba3d4c3656a68a0c2b8d71325e579018f9132a53a2a5b3172028bc8c31c399846b809230fa35aa5b26f)) (br 87 (br 78 (k 4 8 0x1526c8549b2532026c9f5065a9ec63) (br 134 (k 3 5 0x30c64d110a34b04a9) (br 99 (k 4 6 0x1830b117010184de95858f6d9) (k 6 10 0x6ca3290a4f0b0a918d276ca2a484c12a447c63418f6d91428985d4c2a5276c88fcbc97d1c630a9998c6c9a27178083e8ea30a849515250a2617450a9306160ee3e86f18d0644c2db337)))) (k 5 9 0x428fa6f1dc6c93a6ea8c7b13347c6b4549d8ca4e8b09d8ba169b)))))))))))))
(br 133
(br 85
(br 87 (k 6 16 0xc794b3349c8b45d412644047b4c96a48916244fe308d5405261fc4c9827550876284d6264eed114a264a1555a286a549b) (br 151 (k 6 13 0xa1324d13054b3b0e6589829dd145755145632b4933576922ce72588b3608dd649514654968c4c2ce82908c19c99327) (br 79 (k 5 9 0x81324d625ad13e8d148c4c4054e6e95a4eda2cd1235091353c7450a02899921d5332d6469b) (br 63 (br 183 (k 6 11 0x5dc59d159f4741aa4cc054258982599ba4ad2d14955eee8bccda3132025898259992689ba24f3727) (k 6 11 0x11d17ca4ab73b272378ae8bc4d27136bb8ad2ccd133676203332cc93938931a2b38e8991e55920259ce4556669cc66277f19ab9a4e0fc574daee4fe27af13f5993f898b349a479f)) (br 47 (k 6 9 0x476fea15252d2265063b2b23a2026e9835d20259e92d1898b2c4d454ee662fe9d85ea1595572f6a73f) (br 55 (k 6 10 0x1ba599626492b68c4c6891d4a95a334b115d667316260a0264a73270d12c4c1246764ee8a4ed9a405492c4c946429d9258ce6265064f3f) (k 5 11 0xc1232a4aa29cb7f1313989d654520268b34576271d2a727)))))))
(br 89
(br 106
(k 6 13 0x344324d137a96918a4ac280a326f52d2339c4c2b5a209d378a29980982264c11449d6c8952143e90a5391699508c1214a16491aaf101484fa5a87510c9315d3245a6ccd)
(br 88 (k 6 13 0x14b9994f01324d927e3fb44a2a7629cd12685a5067a265413463a21495869335053ab91b22766fa0a6624e6f22ca62e5a22e54e4cc7f22ca73c886b459246a943292e469929114e999a2cd) (br 70 (k 3 5 0x48632d127479) (br 76 (br 86 (k 0 0 0x0) (br 100 (k 5 11 0x4891e19abc770633ea8457d2fa584748e668da4c4d90c97a3e572a24898268a427529289a3ad9) (k 6 11 0x1f4633992645cbd1f1b245abc90a3224e021f4a1255b211cae1dc855393a274e26f202276320da956c9e44b6024053ab5))) (br 73 (k 5 8 0xf3011c4d12443c922b513638a842d4c19d9214f64e8e8434ce26c9) (br 100 (k 6 13 0x1fe6e286ba7d13350a42609724a9464792e6f1224a88f528f6a72e260a42b50fe2b913474d6539425191ed1) (k 6 13 0x1170120251082b08624cd4129d1f808e228ae41a50a5191ed1244379a24bc289b31919a17866359fc6898d0a0de1c8a225a149226c3793631a14a62bc7f14c6f3895aa108b23d7248942b5)))))))
(br 77
(br 106 (k 4 4 0x484c124e66c042660226632ad) (br 100 (k 6 11 0x14923e2ca1b175e4b54cc464b9318e62bd4615e0b0cd26998af89a9c13b394862eb5a66a10fa8b94edd) (br 79 (k 5 12 0x2673548c933642d51929d720e24a91e459023cae4a7608a1809b2a5) (br 76 (k 4 7 0x6e96b013642e4808c6ad508d96e880ae56aa5) (br 73 (k 4 10 0x16a7f23d3345d4ab91175c982dd2bca7) (k 6 15 0x1352d49996b2308f1c4ad5c8fa4896a5d0b55c94e6e8f2123af9fc3fcfd1f23c6b509b20d64ea3cc6a51175c982538dd13aa15ea048f9164796a539d4539ba4056a3c9226c9ec5694e8d))))))
(br 81
(br 100 (k 5 9 0x5651f33047de50d9ca33171728e93f4bcaf8987b66a9c4eccd99aba53b7444d4e5c962d1) (br 82 (k 6 14 0x13250579674fa5651345c8b5051e869bd1f09d9be825b0fa4ca5c2547723d262b8af3591a58b44808d15cb74609228b8fa68962344aead) (k 6 16 0xb1aee27e26b914256a44a09226c9833b2471d11a56abccd0486662426f2bc5f24e2ea0a850d47d7209d214de8ea824bae51e23d0d21b2130466c054e474b923480b35a22e4913355ab1)))
(br 61
(br 73 (k 6 13 0x119474174bd2c8ca3e858993270dcb192ca61f51f4354e13d3f1626f3bae41bc336fc3c96b671d5728f14a2c4b532572950b91a4731f4912be76173632bd238eb445153b5c97add) (k 6 15 0x4b8deb91e4d124447d3b5cb64172aaa548ea3cde214775694e4b96ab12344a95a6ea645894e9f1234cd722c55a53af4d5))
(br 57
(br 73
(br 110 (k 4 7 0x4741c54a509324fae4c1) (br 92 (k 6 12 0x1647d29c5d2143f876711dc91833174de435428f09e9f50d4c87d194e242b243251e38a464ba7c0922289a6f348aa508f23891d4353229c71134c91950ab1) (k 6 12 0x132a6a947d2c44e54932519528a5356b21738ca967621ac95794927f01466264654944e3aa70a11dd4a264d51e4c993857a94d5ac8fa488af29d9348e3a1fcaf27ca71de26d1)))
(br 106 (k 2 2 0x2b4a7) (br 79 (k 4 10 0x635087a5a8f246a952325c6f) (br 76 (k 4 6 0x1d423caf25a462b4deb1) (br 70 (k 2 2 0x374af) (br 64 (k 4 8 0x15ab11aca757c2b87e5f2bc1855a6f) (k 6 13 0x364569a2b111e2ea9c4788f5398c7516349d0152d7cb984b176c691c7c2854a2e8d21d8c63a8caaf0975894e5f0b525c963f0be57050ab4673048ea268f588ae2c4af6c8ea6f)))))))
(br 53
(br 73 (k 6 11 0xa5064a967623d2f89a4ea737416aa5356762c43789a4e25b44691273545d2154e5a9a27d05b538fa4a91eaf) (k 6 12 0x93a76a514f1d1f44fb34af1275dd3b5295e3459b7315e4e64e9d99b3313e5e90c9394c1bd4a469aa5e8ae304b13453f13))
(br 49
(br 73 (k 6 13 0x4364e296768ea26a723cdd14e58a3a89b44690c946501539a27d1325886f27cf22793b1d4492e982428a147ae422ec92351e1bd4eaf) (br 106 (k 3 5 0xb1274bd2b4a7) (br 94 (k 4 5 0x47ae4dd2b458a0260a66a7) (br 79 (k 3 4 0x6f1ba56a94a7) (k 6 16 0x12325c14e611546d1a4851f5423c9134ba942b5622e4ad89913479bc2e453529ba3e94e751223c92e53848c8d7b4e4a752a0453a34568ad588a699)))))
(br 45
(br 73 (k 6 15 0x8fa08de182a5689164fae45c9a24792ab504fa3ea59d86e09f47ce24291ea9a964e8e89f89a9c04a2c91ea529d7211338a9d425a9f45cabc8ca0244dba25e9fa648b29c8f5c95ebd14ed5) (k 5 12 0xa509cbd27c11e1397b2f1195e23d3e6ac4c8997a4788f354af538cc4f90c53))
(br 41
(br 73 (br 147 (k 5 10 0x3447d244504b53454a4c9162c53e64ae43792e8ea2622d72a7) (k 6 15 0x14504f8de47ce54b13c970dd72489ba0fe1f89e3793e1bae6b363027c8f258721bae427b46c71d14a182a15c84fae4b53e8b94792a304d52c5a26e89f23d4f13)) (k 6 12 0x9f56572489ba68d8ccd0b9346c71d13e1392f1987e6ac9c48f1e8b8fe978a73453f132665eac6899aa57))
(br 73
(br 83 (k 6 13 0x13b49d1d44c47ae47d116af15ba5d7c11e428ac71528aa3e81da94b15ca3a57899a4e9dcbd3f52c9f899bc13c6fc9a2697) (br 110 (k 4 9 0x23c0e2a527cc9b1a7689ae4c1) (br 104 (k 5 8 0xaf194b51f464962b92847716a2949927cb15c95e8f) (br 92 (br 59 (k 4 10 0x44cfe278de990aca096a3f1244c9741fd4a8f) (k 6 16 0x6ad913fa94b14cc89c5c450dc6f22c379165e9629917a5d0b2851424a8e289b0449ebe49d133784752c9e8f)) (k 3 5 0x608ce47a9491)))))
(br 137 (k 6 12 0x29c23d2f5c922b10471dd173f8de2f819c04c114f193651ea517229f1ebd068ac4a517d42af0de571424794e9f) (br 33 (k 4 6 0x48c570de19a6e4749133646b12768e99ad5) (k 6 12 0x14a589bc978ee7f0b13554286abca715e8f2de3b24e66cac3f2565e95c668b99391e49c762b91d244cd958d92746897256ac4d52be47b1e8f95ebd0fc2b4c15893a47a7c4723))))))))))))))
(br 137
(br 85
(br 128 (br 140 (k 5 12 0x355652dea5a922ce7e9ea6a9bd4c8dadf83127a9a92b2ddcceb16aa9672f13793a9723) (br 147 (k 6 10 0x265594e453d4253e224997b53131a9e0d772b22cb59b7b3ec7a9e878d52c55f6b13a5993353e732f) (br 77 (k 4 5 0xb32ee4f93fa9cd4b5aa751) (br 182 (k 3 4 0x15b1ba59cd447) (k 6 15 0x4cd2d48c99dac96d6c6896634692166699c8ad04a51962a159d552cd321fc913c9311f4348f2a52bc1e1f4a52bc3a48d532c443e929ccbc7252459ce456272a487d4ca84d12cc8f35))))) (br 88 (k 4 8 0x24e46b44888f24ca729391aad15e95) (br 158 (k 5 10 0xa7274bd2b5421aaa73759319123509025848149d93391aa5195b3109b53926569bac1) (k 6 10 0x11add15ed112f8ca4e2651a4fd0f4da9c689ba751424d9665ad2f539fc6489ad245907f29e6a99325276893f2769fade7f2bc3f8b66ecbca78fe57a5e938cc54ae9319993229d929d))))
(br 89
(br 145 (k 4 6 0x2b8ff01364c90c62b8feb1) (k 6 14 0x106af23cb3aa63f045d4d4a8e91a589aa6f14a649aa570b19a8af9b06f4fd0f9de3c43d339d9378327693dac49933544499aa7f23527b583fd44499ab199d88aa23359588c9ab3b16cc72f))
(br 77 (br 145 (k 3 5 0x24d7a6ac04d9) (br 139 (k 5 7 0x2626097288a9c9d13ec793f2629f24d335e9ab01) (k 6 13 0x2d4a7a98fc5c94e5714e80a678f1325a94e41e0c49d114c6a76b18fa98d28ea7e47a1eb587e2bb24d504fd3793a9687af4d546d3180899324a717a52d75318a8b92b43ea9e769f))) (br 73 (br 92 (k 5 9 0x375614f4c1344a5a57014c49192345e96285319d89f4bd164ee3719080af4c92c4d9a9a5f27) (br 110 (k 3 6 0x2d695abca1294bd) (br 104 (k 5 8 0x2bdb280a665aa941ace23e94e5ab24938fe294a14c66a8e91ab1) (k 6 13 0x4f8fa48af4d52c456e5eb293e589164449122b314047d9a91a5e425f878aa8a4567e99cec8b0b6cd9169dd2c9f91e4f9231b8c9014bd8f26297dae4ea7)))) (k 5 9 0x2333b4ac36592468a7235013657a18c8d15d63170d965cc61626ca576f37c8c3a9629f)))))
(br 141
(br 85 (k 5 11 0x1391a2cd0a7aee4fa6ca533633151278ccf4b1081668cd8c8fe27ec793f5312da7c8e4f01) (br 89 (k 6 13 0x8d354b10a58c91a9aa3a2964eb59155951f406be589aa9313357d015288ca4cc95c99a6f1b280a6723) (br 77 (br 139 (k 3 6 0x22a99ce4c948501) (k 6 13 0x58ca34cc54ca52d5335c9ba43d4e2e4a7649aa930a75c95a1988614f5920535325061f4a71725a8fa53e0d26b1a6654d634ceee24c753643248343d26a74ccad9da7c43e6656927334d5809b323)) (k 4 6 0x9d93e9199b192768fa7b35))))
(br 89
(br 145 (br 85 (k 3 3 0x9d2c48793701) (br 100 (k 4 7 0x24e9b1aab2cee669329e26d274cb64b1) (k 6 13 0xa53446f037936458fad952922689ec4d901244d12d4a152a4c5293a8d09d13a4da96668f8a56c821e9315d4b2780a645c88b939a224f4b22e9e8e8344f645a773353d1f6688b48932b1))) (br 85 (k 6 10 0x29e97ccc1fc9143e6727093cbd6b99b343347ec7aeea7a9687a6d1d05b6324aa948cb352726e673b) (br 157 (k 6 10 0x1fabf152bf3d16349ebf1f15d2f11a11c8d3da1e0fc6363d7724f2f648932969b335aa2e52758ccc93852c566a468c914260a4c52a648d9989a97293ccc7347498b35626f) (k 6 13 0x11a3fad6a5354a7a8b4b1ac545275288d669927b0de5783264e5ca8b2fa592725f4bb5936931453366a468406be3261e8fc9c4064e46aff8b2be9b2bcd5122b14bd272b))))
(br 145 (br 85 (k 6 11 0x669366ea866614733648ad4ca74d11a23044aa844eab457a2296b464e23293a84d16689b25663012024a92224e80b355ab1) (k 6 10 0xb92744e95abd1725694260cf48c937011724d89b5eb644d9d4689b2c914a479424f501262ad19a57a866a14aad23ca12bd1ab1)) (k 6 12 0x4cc14a57ccc933f87f4055b454af43ea69dc9c539153f92658a7a5515a68a344049329d774ee1e24d3d4055e4ce7e9b)))))))))))

theorem main : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H3_R1.H1 := by
  intro c p hlo hhi hc hp hq hsym hr hb
  have hpv : p = 115 := by omega
  subst hpv
  obtain ⟨F, hF, hmem⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  subst hF
  exact use [(114, true), (123, false), (115, false), (116, false), (117, false), (118, false), (113, false), (124, false), (125, false), (112, false), (126, false), (127, false), (129, false), (130, true), (131, true), (109, false), (105, false), (111, false), (107, false), (122, false), (121, false), (120, false), (119, false)] hsym closedAll (by decide) (by decide) hr hb (by
      intro q hq'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
      rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · simp [hp]
      · simp [hq]
      · have hcell : c 116 = 1 := hmem (116, 1) (by decide)
        simp [hcell]
      · have hcell : c 117 = 1 := hmem (117, 1) (by decide)
        simp [hcell]
      · have hcell : c 118 = 1 := hmem (118, 1) (by decide)
        simp [hcell]
      · have hcell : c 119 = 1 := hmem (119, 1) (by decide)
        simp [hcell]
      · have hcell : c 114 = 1 := hmem (114, 1) (by decide)
        simp [hcell]
      · have hcell : c 125 = 1 := hmem (125, 1) (by decide)
        simp [hcell]
      · have hcell : c 126 = 1 := hmem (126, 1) (by decide)
        simp [hcell]
      · have hcell : c 113 = 1 := hmem (113, 1) (by decide)
        simp [hcell]
      · have hcell : c 127 = 1 := hmem (127, 1) (by decide)
        simp [hcell]
      · have hcell : c 128 = 1 := hmem (128, 1) (by decide)
        simp [hcell]
      · have hcell : c 130 = 1 := hmem (130, 1) (by decide)
        simp [hcell]
      · have hcell : c 131 = 0 := hmem (131, 0) (by decide)
        simp [hcell]
      · have hcell : c 132 = 0 := hmem (132, 0) (by decide)
        simp [hcell]
      · have hcell : c 110 = 1 := hmem (110, 1) (by decide)
        simp [hcell]
      · have hcell : c 106 = 1 := hmem (106, 1) (by decide)
        simp [hcell]
      · have hcell : c 112 = 1 := hmem (112, 1) (by decide)
        simp [hcell]
      · have hcell : c 108 = 1 := hmem (108, 1) (by decide)
        simp [hcell]
      · have hcell : c 116 = 1 := hmem (116, 1) (by decide)
        have hmir : c 123 = c 116 := hsym 116 (by decide) (by decide)
        simp [hmir, hcell]
      · have hcell : c 117 = 1 := hmem (117, 1) (by decide)
        have hmir : c 122 = c 117 := hsym 117 (by decide) (by decide)
        simp [hmir, hcell]
      · have hcell : c 118 = 1 := hmem (118, 1) (by decide)
        have hmir : c 121 = c 118 := hsym 118 (by decide) (by decide)
        simp [hmir, hcell]
      · have hcell : c 119 = 1 := hmem (119, 1) (by decide)
        have hmir : c 120 = c 119 := hsym 119 (by decide) (by decide)
        simp [hmir, hcell]
    )

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1

theorem omaChildProof0 : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H3_R1.H1 := OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1.main

end

section

/-! Compacted lane-parallel no-fold `rejectFast` certificate for `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H4.R1.H4.R1.H2.R1.H4.R1.H4.R1.H4.R1.H3.R1.H3.R1.H2` (p = 115).
Adapted from merged/open W(3, 15) and W(3, 16) lane-parallel propagation and compaction
certificates by Michael Siebert, @para1lel, @bigdegenenergy, @jmillertasirio, and @wholien. -/

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2

variable {e : Nat}

/-- Colourings (true = red) on the cells below 238 whose cells in `[e, 237 - e]` agree with their mirrors. -/
def Sym (e N : Nat) (c : Nat → Bool) : Prop :=
  N = 238 ∧ ∀ x, e ≤ x → x < 238 - e → c x = c (237 - x)
def Goal (e N : Nat) (c : Nat → Bool) : Prop :=
  (∃ (b : Bool) (a d : Nat), 0 < d ∧ a + (if b then 2 else 15) * d < N ∧
    ∀ t : Fin 16, t.val ≤ (if b then 2 else 15) → c (a + t.val * d) = b) ∨ ¬ Sym e N c
def Bit (m i : Nat) : Prop := m.testBit i = true
@[simp] lemma bit_or {a b i} : Bit (Nat.lor a b) i ↔ Bit a i ∨ Bit b i := by
  change (a ||| b).testBit i = true ↔ _; simp [Bit]
@[simp] lemma bit_and {a b i} : Bit (Nat.land a b) i ↔ Bit a i ∧ Bit b i := by
  change (a &&& b).testBit i = true ↔ _; simp [Bit]
@[simp] lemma bit_down {a k i} : Bit (Nat.shiftRight a k) i ↔ Bit a (i + k) := by
  change (a >>> k).testBit i = true ↔ _; simp [Bit, Nat.add_comm]
lemma bit_up {a k i} : Bit (Nat.shiftLeft a k) i ↔ k ≤ i ∧ Bit a (i - k) := by
  change (a <<< k).testBit i = true ↔ _
  simp [Bit, Nat.testBit_shiftLeft, decide_eq_true_eq]
lemma shl_eq (a b : Nat) : Nat.shiftLeft a b = a * 2 ^ b := Nat.shiftLeft_eq a b
lemma pow_dbl (n : Nat) : 2 ^ (360 * 2 ^ (n + 1)) = 2 ^ (360 * 2 ^ n) * 2 ^ (360 * 2 ^ n) := by
  rw [Nat.pow_succ, Nat.mul_two, Nat.mul_add, Nat.pow_add]
lemma testBit_lor' (a b i : Nat) : (Nat.lor a b).testBit i = (a.testBit i || b.testBit i) := by
  change (a ||| b).testBit i = _; rw [Nat.testBit_lor]
lemma testBit_land' (a b i : Nat) : (Nat.land a b).testBit i = (a.testBit i && b.testBit i) := by
  change (a &&& b).testBit i = _; rw [Nat.testBit_land]
lemma testBit_xor' (a b i : Nat) : (Nat.xor a b).testBit i = (a.testBit i != b.testBit i) := by
  change (a ^^^ b).testBit i = _; simp [Nat.testBit_xor]
lemma testBit_shl' (a k i : Nat) : (Nat.shiftLeft a k).testBit i = (decide (k ≤ i) && a.testBit (i - k)) := by
  change (a <<< k).testBit i = _; rw [Nat.testBit_shiftLeft]
def low (n : Nat) : Nat := Nat.sub (Nat.shiftLeft 1 n) 1
@[simp] lemma bit_low {n i} : Bit (low n) i ↔ i < n := by
  change ((1 <<< n) - 1).testBit i = true ↔ _
  rw [Nat.shiftLeft_eq, one_mul]
  simp [Nat.testBit_two_pow_sub_one, decide_eq_true_eq]
def joinBits (k a b : Nat) : Nat :=
  Nat.lor (Nat.land a (low k)) (Nat.shiftLeft b k)
lemma join_lo {k a b i} (hi : i < k) : Bit (joinBits k a b) i ↔ Bit a i := by
  change Bit (Nat.lor (Nat.land a (low k)) (Nat.shiftLeft b k)) i ↔ Bit a i
  rw [bit_or, bit_and, bit_low, bit_up]
  have hnot : ¬ k ≤ i := Nat.not_le_of_gt hi
  simp [hi, hnot]
lemma join_hi {k a b i} (hi : k ≤ i) : Bit (joinBits k a b) i ↔ Bit b (i - k) := by
  change Bit (Nat.lor (Nat.land a (low k)) (Nat.shiftLeft b k)) i ↔ Bit b (i - k)
  rw [bit_or, bit_and, bit_low, bit_up]
  have hnot : ¬ i < k := Nat.not_lt_of_ge hi
  simp [hi, hnot]
private lemma one_lt_two_pow_n (n : Nat) (hn : 0 < n) : 1 < 2 ^ n :=
  Nat.one_lt_two_pow (Nat.ne_of_gt hn)
private lemma one_lt_two_pow_360 : 1 < 2 ^ 360 := one_lt_two_pow_n 360 (by decide)
private lemma two_pow_lt_n (a b : Nat) (hab : a < b) : 2 ^ a < 2 ^ b :=
  Nat.pow_lt_pow_right Nat.one_lt_two hab
private lemma two_pow_238_lt_360 : 2 ^ 238 < 2 ^ 360 := two_pow_lt_n 238 360 (by decide)
def tiles : Nat → Nat → Nat
  | 0, m => m
  | n + 1, m =>
    let v := tiles n m
    Nat.lor v (Nat.shiftLeft v (Nat.shiftLeft 360 n))
lemma tiles_shift_eq (n : Nat) : Nat.shiftLeft 360 n = 360 * 2 ^ n := by
  change 360 <<< n = 360 * 2 ^ n
  rw [Nat.shiftLeft_eq]
lemma tiles_bound (n : Nat) {m : Nat} (hm : m < 2 ^ 360) : tiles n m < 2 ^ (360 * 2 ^ n) := by
  induction n with
  | zero => rw [tiles, Nat.pow_zero, Nat.mul_one]; exact hm
  | succ n ih =>
    rw [tiles, tiles_shift_eq]
    change (tiles n m ||| (tiles n m <<< (360 * 2 ^ n))) < _
    apply Nat.or_lt_two_pow
    · exact lt_of_lt_of_le ih (Nat.pow_le_pow_right (by decide) (by rw [Nat.pow_succ]; omega))
    · rw [Nat.shiftLeft_eq, Nat.pow_succ, show 360 * (2 ^ n * 2) = 360 * 2 ^ n + 360 * 2 ^ n by omega, Nat.pow_add]
      exact Nat.mul_lt_mul_of_pos_right ih (Nat.two_pow_pos _)
lemma tile_bit (n : Nat) {m j x : Nat} (hm : m < 2 ^ 360) (hj : j < 2 ^ n) (hx : x < 360) :
    Bit (tiles n m) (360 * j + x) ↔ Bit m x := by
  induction n generalizing j with
  | zero =>
    have : j = 0 := by simpa using hj
    simp [tiles, this]
  | succ n ih =>
    rw [tiles, tiles_shift_eq]
    rw [bit_or, bit_up]
    by_cases h : j < 2 ^ n
    · have hlt : 360 * j + x < 360 * 2 ^ n := by omega
      simp [Nat.not_le_of_gt hlt, ih h]
    · have hh : j - 2 ^ n < 2 ^ n := by rw [Nat.pow_succ] at hj; omega
      have hle : 360 * 2 ^ n ≤ 360 * j + x := by omega
      have hzero : ¬ Bit (tiles n m) (360 * j + x) := by
        have hbound := lt_of_lt_of_le (tiles_bound n hm) (Nat.pow_le_pow_right (by decide : 0 < 2) hle)
        simp [Bit, Nat.testBit_lt_two_pow hbound]
      simp only [hzero, false_or, hle, true_and]
      rw [show 360 * j + x - 360 * 2 ^ n = 360 * (j - 2 ^ n) + x by omega]
      exact ih hh
def AtBit (j m x : Nat) : Prop := Bit m (360 * j + x)
def Fact (N : Nat) (c : Nat → Bool) (b : Bool) (j m : Nat) : Prop :=
  ∀ x, x < N → AtBit j m x → c x = b
lemma fact_or {N c b j a d} (fa : Fact N c b j a) (fd : Fact N c b j d) :
    Fact N c b j (Nat.lor a d) :=
  fun x hx h => (bit_or.mp h).elim (fa x hx) (fd x hx)
lemma fact_and_left {N c b j a d} (fa : Fact N c b j a) : Fact N c b j (Nat.land a d) :=
  fun x hx h => fa x hx (bit_and.mp h).1
def Masked (N g m : Nat) : Prop :=
  ∀ j x, j < 2 ^ g → N ≤ x → x < 360 → ¬ AtBit j m x
lemma low_lt_360 {N : Nat} (hN : N ≤ 238) : low N < 2 ^ 360 := by
  change (1 <<< N) - 1 < 2 ^ 360
  rw [Nat.shiftLeft_eq, one_mul]
  have h0 : 2 ^ N - 1 < 2 ^ N := Nat.sub_lt (Nat.two_pow_pos N) (by decide)
  have h1 : 2 ^ N ≤ 2 ^ 238 := Nat.pow_le_pow_right (by decide) hN
  exact lt_trans (lt_of_lt_of_le h0 h1) two_pow_238_lt_360
lemma masked_M (N g : Nat) (hN : N ≤ 238) : Masked N g (tiles g (low N)) := by
  intro j x hj hlo hhi h
  have := bit_low.mp ((tile_bit g (low_lt_360 hN) hj hhi).mp h)
  omega
lemma masked_and_M {N g m : Nat} (hN : N ≤ 238) :
    Masked N g (Nat.land m (tiles g (low N))) :=
  fun j x hj hlo hhi h => masked_M N g hN j x hj hlo hhi (bit_and.mp h).2
lemma masked_and_left {N g a b : Nat} (ha : Masked N g a) : Masked N g (Nat.land a b) :=
  fun j x hj hlo hhi h => ha j x hj hlo hhi (bit_and.mp h).1
lemma masked_or {N g a b : Nat} (ha : Masked N g a) (hb : Masked N g b) :
    Masked N g (Nat.lor a b) :=
  fun j x hj hlo hhi h => (bit_or.mp h).elim (ha j x hj hlo hhi) (hb j x hj hlo hhi)
def shR1 (M k m : Nat) : Nat := Nat.land (Nat.shiftRight m k) M
def shL1 (M k m : Nat) : Nat := Nat.land (Nat.shiftLeft m k) M
lemma masked_shR1 {N g k m : Nat} (hN : N ≤ 238) :
    Masked N g (shR1 (tiles g (low N)) k m) := masked_and_M hN
lemma masked_shL1 {N g k m : Nat} (hN : N ≤ 238) :
    Masked N g (shL1 (tiles g (low N)) k m) := masked_and_M hN
lemma shR1_at {N g k m j x : Nat} (hN : N ≤ 238) (hj : j < 2 ^ g) (hx : x < N) (hk : k ≤ 122)
    (hm : Masked N g m) (h : AtBit j (shR1 (tiles g (low N)) k m) x) :
    x + k < N ∧ AtBit j m (x + k) := by
  have h1 : Bit m (360 * j + (x + k)) := by
    simpa [Nat.add_assoc] using bit_down.mp (bit_and.mp h).1
  by_cases hlt : x + k < N
  · exact ⟨hlt, h1⟩
  · exact False.elim (hm j (x + k) hj (by omega) (by omega) h1)
lemma shL1_at {N g k m j x : Nat} (hN : N ≤ 238) (hj : j < 2 ^ g) (hx : x < N) (hk : k ≤ 122)
    (hm : Masked N g m) (h : AtBit j (shL1 (tiles g (low N)) k m) x) :
    k ≤ x ∧ AtBit j m (x - k) := by
  obtain ⟨hle, hb⟩ := bit_up.mp (bit_and.mp h).1
  by_cases hkx : k ≤ x
  · refine ⟨hkx, ?_⟩
    simpa [AtBit, show 360 * j + x - k = 360 * j + (x - k) by omega] using hb
  · cases j with
    | zero => omega
    | succ j' =>
      have hpos : 360 * (j' + 1) + x - k = 360 * j' + (360 + x - k) := by omega
      rw [hpos] at hb
      exact False.elim (hm j' (360 + x - k) (by omega) (by omega) (by omega) hb)
lemma rawR_at {N g k m j x : Nat} (hN : N ≤ 238) (hj : j < 2 ^ g) (hx : x < N) (hk : k ≤ 122)
    (hm : Masked N g m) (h : AtBit j (Nat.shiftRight m k) x) :
    x + k < N ∧ AtBit j m (x + k) := by
  have h1 : Bit m (360 * j + (x + k)) := by
    simpa [Nat.add_assoc] using bit_down.mp h
  by_cases hlt : x + k < N
  · exact ⟨hlt, h1⟩
  · exact False.elim (hm j (x + k) hj (by omega) (by omega) h1)
lemma rawL_at {N g k m j x : Nat} (hN : N ≤ 238) (hj : j < 2 ^ g) (hx : x < N) (hk : k ≤ 122)
    (hm : Masked N g m) (h : AtBit j (Nat.shiftLeft m k) x) :
    k ≤ x ∧ AtBit j m (x - k) := by
  obtain ⟨hle, hb⟩ := bit_up.mp h
  by_cases hkx : k ≤ x
  · refine ⟨hkx, ?_⟩
    simpa [AtBit, show 360 * j + x - k = 360 * j + (x - k) by omega] using hb
  · cases j with
    | zero => omega
    | succ j' =>
      have hpos : 360 * (j' + 1) + x - k = 360 * j' + (360 + x - k) := by omega
      rw [hpos] at hb
      exact False.elim (hm j' (360 + x - k) (by omega) (by omega) (by omega) hb)
-- Shift by only one common difference at a time. With 122 bits of
-- padding, the adjacent pair and the projected cell stay in one lane.
def force3 (_M d r : Nat) : Nat :=
  let right := Nat.shiftRight r d
  let left := Nat.shiftLeft r d
  -- Compute the paired cells once, then project to both endpoints.
  let pairs := Nat.land r right
  Nat.lor (Nat.lor (Nat.shiftRight pairs d) (Nat.land left right))
    (Nat.shiftLeft pairs (Nat.add d d))
lemma project_pair {i d r : Nat}
    (h : Bit (Nat.shiftLeft (Nat.land r (Nat.shiftRight r d)) (Nat.add d d)) i) :
    Bit (Nat.shiftLeft (Nat.land r (Nat.shiftLeft r d)) d) i := by
  obtain ⟨hi, hp⟩ := bit_up.mp h
  change d + d ≤ i at hi
  obtain ⟨hl, hr⟩ := bit_and.mp hp
  have hright := bit_down.mp hr
  change Bit r (i - (d + d) + d) at hright
  change Bit r (i - (d + d)) at hl
  rw [show i - (d + d) + d = i - d by omega] at hright
  rw [show i - (d + d) = i - d - d by omega] at hl
  exact bit_up.mpr ⟨by omega, bit_and.mpr ⟨hright, bit_up.mpr ⟨by omega, hl⟩⟩⟩
lemma force3_sound {N : Nat} (hN : N ≤ 238) {c : Nat → Bool} {j g d r : Nat}
    (hj : j < 2 ^ g) (hn : ¬ Goal e N c) (hd : 0 < d) (hd' : d ≤ 122)
    (hmr : Masked N g r) (fr : Fact N c true j r) :
    Fact N c false j (force3 (tiles g (low N)) d r) := by
  intro x hx h
  unfold force3 at h
  dsimp only at h
  rcases bit_or.mp h with h12 | h3
  · rcases bit_or.mp h12 with h1 | h2
    · obtain ⟨hx1, hpair⟩ := rawR_at hN hj hx hd' (masked_and_left hmr) h1
      obtain ⟨hr1, hb⟩ := bit_and.mp hpair
      obtain ⟨hx2, hr2⟩ := rawR_at hN hj hx1 hd' hmr hb
      rw [show x + d + d = x + 2 * d by omega] at hx2 hr2
      cases hcx : c x with
      | false => rfl
      | true =>
        exfalso; apply hn; left
        refine ⟨true, x, d, hd, by change x + 2 * d < N; exact hx2, ?_⟩
        intro t ht; change t.val ≤ 2 at ht
        rcases (show t.val = 0 ∨ t.val = 1 ∨ t.val = 2 by omega) with ht0 | ht1 | ht2
        · simpa [ht0] using hcx
        · simpa [ht1] using fr _ hx1 hr1
        · simpa [ht2, Nat.mul_comm] using fr _ hx2 hr2
    · obtain ⟨ha, hb⟩ := bit_and.mp h2
      obtain ⟨hdx, hr0⟩ := rawL_at hN hj hx hd' hmr ha
      obtain ⟨hx2, hr2⟩ := rawR_at hN hj hx hd' hmr hb
      rw [show x + d = x - d + 2 * d by omega] at hx2 hr2
      cases hcx : c x with
      | false => rfl
      | true =>
        exfalso; apply hn; left
        refine ⟨true, x - d, d, hd, by change x - d + 2 * d < N; omega, ?_⟩
        intro t ht; change t.val ≤ 2 at ht
        rcases (show t.val = 0 ∨ t.val = 1 ∨ t.val = 2 by omega) with ht0 | ht1 | ht2
        · simpa [ht0] using fr _ (by omega) hr0
        · simpa [ht1, show x - d + d = x by omega] using hcx
        · simpa [ht2] using fr _ hx2 hr2
  · obtain ⟨hdx, hpair⟩ := rawL_at hN hj hx hd' (masked_and_left hmr) (project_pair h3)
    obtain ⟨hr1, hb⟩ := bit_and.mp hpair
    obtain ⟨hdx', hr0⟩ := rawL_at hN hj (by omega) hd' hmr hb
    rw [show x - d - d = x - 2 * d by omega] at hr0
    have hx1 : x - d < N := by omega
    rw [show x - d = x - 2 * d + d by omega] at hx1 hr1
    cases hcx : c x with
    | false => rfl
    | true =>
      exfalso; apply hn; left
      refine ⟨true, x - 2 * d, d, hd, by change x - 2 * d + 2 * d < N; omega, ?_⟩
      intro t ht; change t.val ≤ 2 at ht
      rcases (show t.val = 0 ∨ t.val = 1 ∨ t.val = 2 by omega) with ht0 | ht1 | ht2
      · simpa [ht0] using fr _ (by omega) hr0
      · simpa [ht1, show x - 2 * d + d = x - 2 * d + d by rfl] using fr _ hx1 hr1
      · simpa [ht2, show x - 2 * d + 2 * d = x by omega] using hcx
def Run (N : Nat) (c : Nat → Bool) (j d p r : Nat) : Prop :=
  ∀ x, x < N → AtBit j r x → x + (p - 1) * d < N ∧ ∀ t < p, c (x + t * d) = false
lemma run1_ok {N c j d b} (fb : Fact N c false j b) : Run N c j d 1 b := by
  intro x hx hb; refine ⟨by simpa using hx, fun t ht => ?_⟩
  have : t = 0 := by omega
  simpa [this] using fb x hx hb
lemma run_join {N c j g d p q a b} (hN : N ≤ 238) (hj : j < 2 ^ g)
    (_hp : 0 < p) (hq : 0 < q) (hpd : p * d ≤ 122) (hmb : Masked N g b)
    (ha : Run N c j d p a) (hb : Run N c j d q b) :
    Run N c j d (p + q) (Nat.land a (Nat.shiftRight b (p * d))) := by
  intro x hx h
  obtain ⟨ha0, hb0⟩ := bit_and.mp h
  obtain ⟨hpa, hca⟩ := ha x hx ha0
  obtain ⟨hxp, hbb⟩ := rawR_at hN hj hx hpd hmb hb0
  obtain ⟨hqb, hcb⟩ := hb (x + p * d) hxp hbb
  refine ⟨?_, fun t ht => ?_⟩
  · have : (p + q - 1) * d = p * d + (q - 1) * d := by rw [Nat.add_sub_assoc hq, Nat.add_mul]
    omega
  by_cases hlt : t < p
  · exact hca t hlt
  · have := hcb (t - p) (by omega)
    rwa [show x + p * d + (t - p) * d = x + t * d by rw [Nat.add_assoc, ← Nat.add_mul, Nat.add_sub_of_le (by omega)]] at this
def Need (N : Nat) (c : Nat → Bool) (j d p s : Nat) : Prop :=
  ∀ x, x < N → AtBit j s x → x + (p - 1) * d < N ∧ ∃ t < p, c (x + t * d) = true
lemma st15_need {N : Nat} (hN : N ≤ 238) {c : Nat → Bool} {j g d : Nat}
    (hj : j < 2 ^ g) (hn : ¬ Goal e N c) (hd : 0 < d) (hd' : d ≤ 15) :
    Need N c j d 16 (shR1 (tiles g (low N)) (7 * d) (shR1 (tiles g (low N)) (8 * d) (tiles g (low N)))) := by
  intro x hx h
  obtain ⟨hx7, h8⟩ := shR1_at hN hj hx (by omega) (masked_shR1 hN) h
  obtain ⟨hx1, _⟩ := shR1_at hN hj hx7 (by omega) (masked_M N g hN) h8
  rw [show x + 7 * d + 8 * d = x + 15 * d by omega] at hx1
  refine ⟨hx1, ?_⟩
  by_contra hno
  push Not at hno
  apply hn; left
  refine ⟨false, x, d, hd, by simpa using hx1, ?_⟩
  intro t ht
  exact Bool.eq_false_iff.mpr (hno t.val (by omega))
lemma need_left {N : Nat} (hN : N ≤ 238) {c j g d p q st r}
    (hj : j < 2 ^ g) (hp : 0 < p) (hq : 0 < q) (hpd : p * d ≤ 122) (hmr : Masked N g r)
    (hs : Need N c j d (p + q) st) (hr : Run N c j d q r) :
    Need N c j d p (Nat.land st (Nat.shiftRight r (p * d))) := by
  intro x hx h
  obtain ⟨hst, hsr⟩ := bit_and.mp h
  obtain ⟨hx1, t, ht, hct⟩ := hs x hx hst
  obtain ⟨hxp, hrx⟩ := rawR_at hN hj hx hpd hmr hsr
  obtain ⟨_, hcr⟩ := hr (x + p * d) hxp hrx
  refine ⟨?_, ?_⟩
  · have hmul : (p - 1) * d ≤ (p + q - 1) * d := Nat.mul_le_mul_right d (by omega)
    omega
  by_cases hlt : t < p
  · exact ⟨t, hlt, hct⟩
  · have hf := hcr (t - p) (by omega)
    rw [show x + p * d + (t - p) * d = x + t * d by rw [Nat.add_assoc, ← Nat.add_mul, Nat.add_sub_of_le (by omega)]] at hf
    rw [hf] at hct
    exact False.elim (Bool.noConfusion hct)
lemma need_right {N : Nat} (hN : N ≤ 238) {c j g d p q st r}
    (hj : j < 2 ^ g) (_hp : 0 < p) (hq : 0 < q) (hpd : p * d ≤ 122) (hmst : Masked N g st)
    (hs : Need N c j d (p + q) st) (hr : Run N c j d p r) :
    Need N c j d q (shL1 (tiles g (low N)) (p * d) (Nat.land st r)) := by
  intro x hx h
  obtain ⟨hpx, hsr⟩ := shL1_at hN hj hx hpd (masked_and_left hmst) h
  obtain ⟨hst, hrr⟩ := bit_and.mp hsr
  obtain ⟨hx1, t, ht, hct⟩ := hs (x - p * d) (by omega) hst
  obtain ⟨_, hcr⟩ := hr (x - p * d) (by omega) hrr
  refine ⟨?_, ?_⟩
  · have : (p + q - 1) * d = p * d + (q - 1) * d := by rw [Nat.add_sub_assoc hq, Nat.add_mul]
    omega
  by_cases hlt : t < p
  · have hf := hcr t hlt; rw [hf] at hct; exact False.elim (Bool.noConfusion hct)
  · refine ⟨t - p, by omega, ?_⟩
    have ht_eq : x + (t - p) * d = x - p * d + t * d := by
      have hp1 : p + (t - p) = t := by omega
      calc x + (t - p) * d
        _ = (x - p * d + p * d) + (t - p) * d := by rw [Nat.sub_add_cancel hpx]
        _ = x - p * d + (p + (t - p)) * d := by rw [Nat.add_assoc, ← Nat.add_mul]
        _ = x - p * d + t * d := by rw [hp1]
    rwa [ht_eq]
lemma need_or {N c j d p a b} (ha : Need N c j d p a) (hb : Need N c j d p b) :
    Need N c j d p (Nat.lor a b) :=
  fun x hx h => (bit_or.mp h).elim (ha x hx) (hb x hx)
lemma force2_ok {N : Nat} (hN : N ≤ 238) {c j g d st b}
    (hj : j < 2 ^ g) (hd : d ≤ 122) (hmst : Masked N g st) (hmb : Masked N g b)
    (hs : Need N c j d 2 st) (fb : Fact N c false j b) :
    Fact N c true j
      (Nat.lor (Nat.land st (Nat.shiftRight b d)) (shL1 (tiles g (low N)) d (Nat.land st b))) := by
  intro x hx h
  rcases bit_or.mp h with h1 | h2
  · obtain ⟨bst, br⟩ := bit_and.mp h1
    obtain ⟨_, t, ht, hct⟩ := hs x hx bst
    obtain ⟨hx1, bb⟩ := rawR_at hN hj hx hd hmb br
    have hf1 := fb _ hx1 bb
    rcases (show t = 0 ∨ t = 1 by omega) with rfl | rfl
    · simpa using hct
    · simp only [Nat.one_mul] at hct; rw [hf1] at hct; exact Bool.noConfusion hct
  · obtain ⟨hdx, hsb⟩ := shL1_at hN hj hx hd (masked_and_left hmst) h2
    obtain ⟨bst, bb⟩ := bit_and.mp hsb
    obtain ⟨_, t, ht, hct⟩ := hs (x - d) (by omega) bst
    have hf0 := fb _ (by omega) bb
    rcases (show t = 0 ∨ t = 1 by omega) with rfl | rfl
    · simp only [Nat.zero_mul, Nat.add_zero] at hct; rw [hf0] at hct; exact Bool.noConfusion hct
    · rw [Nat.one_mul, show x - d + d = x by omega] at hct; exact hct
lemma need_one {N c j d s} (hs : Need N c j d 1 s) : Fact N c true j s := by
  intro x hx h
  obtain ⟨_, t, ht, hct⟩ := hs x hx h
  have ht0 : t = 0 := by omega
  simpa [ht0] using hct
def force15 (M d b : Nat) : Nat :=
  let d2 := 2 * d
  let d4 := 4 * d
  let d8 := 8 * d
  let b2 := Nat.land b (Nat.shiftRight b d)
  let b4 := Nat.land b2 (Nat.shiftRight b2 d2)
  let b8 := Nat.land b4 (Nat.shiftRight b4 d4)
  let st16 := shR1 M (7 * d) (shR1 M (8 * d) M)
  let st8 := Nat.lor (Nat.land st16 (Nat.shiftRight b8 d8)) (shL1 M d8 (Nat.land st16 b8))
  let st4 := Nat.lor (Nat.land st8 (Nat.shiftRight b4 d4)) (shL1 M d4 (Nat.land st8 b4))
  let st2 := Nat.lor (Nat.land st4 (Nat.shiftRight b2 d2)) (shL1 M d2 (Nat.land st4 b2))
  Nat.lor (Nat.land st2 (Nat.shiftRight b d)) (shL1 M d (Nat.land st2 b))
lemma force15_sound {N : Nat} (hN : N ≤ 238) {c : Nat → Bool} {j g d b : Nat}
    (hj : j < 2 ^ g) (hn : ¬ Goal e N c) (hd : 0 < d) (hd' : d ≤ 15)
    (hmb : Masked N g b) (fb : Fact N c false j b) :
    Fact N c true j (force15 (tiles g (low N)) d b) := by
  let M := tiles g (low N)
  let b2 := Nat.land b (Nat.shiftRight b d)
  let b4 := Nat.land b2 (Nat.shiftRight b2 (2 * d))
  let b8 := Nat.land b4 (Nat.shiftRight b4 (4 * d))
  let st16 := shR1 M (7 * d) (shR1 M (8 * d) M)
  let st8 := Nat.lor (Nat.land st16 (Nat.shiftRight b8 (8 * d))) (shL1 M (8 * d) (Nat.land st16 b8))
  let st4 := Nat.lor (Nat.land st8 (Nat.shiftRight b4 (4 * d))) (shL1 M (4 * d) (Nat.land st8 b4))
  let st2 := Nat.lor (Nat.land st4 (Nat.shiftRight b2 (2 * d))) (shL1 M (2 * d) (Nat.land st4 b2))
  have hr1 : Run N c j d 1 b := run1_ok fb
  have hr2 : Run N c j d 2 b2 := by
    simpa [b2, Nat.one_mul] using run_join hN (p := 1) (q := 1) hj (by decide) (by decide) (by omega) hmb hr1 hr1
  have hmb2 : Masked N g b2 := masked_and_left hmb
  have hr4 : Run N c j d 4 b4 :=
    run_join hN (p := 2) (q := 2) hj (by decide) (by decide) (by omega) hmb2 hr2 hr2
  have hmb4 : Masked N g b4 := masked_and_left hmb2
  have hr8 : Run N c j d 8 b8 :=
    run_join hN (p := 4) (q := 4) hj (by decide) (by decide) (by omega) hmb4 hr4 hr4
  have hmb8 : Masked N g b8 := masked_and_left hmb4
  have h16 : Need N c j d 16 st16 := st15_need hN hj hn hd hd'
  have hm16 : Masked N g st16 := masked_shR1 hN
  have h8 : Need N c j d 8 st8 := need_or
    (need_left hN (p := 8) (q := 8) hj (by decide) (by decide) (by omega) hmb8 h16 hr8)
    (need_right hN (p := 8) (q := 8) hj (by decide) (by decide) (by omega) hm16 h16 hr8)
  have hm8 : Masked N g st8 := masked_or (masked_and_left hm16) (masked_shL1 hN)
  have h4 : Need N c j d 4 st4 := need_or
    (need_left hN (p := 4) (q := 4) hj (by decide) (by decide) (by omega) hmb4 h8 hr4)
    (need_right hN (p := 4) (q := 4) hj (by decide) (by decide) (by omega) hm8 h8 hr4)
  have hm4 : Masked N g st4 := masked_or (masked_and_left hm8) (masked_shL1 hN)
  have h2 : Need N c j d 2 st2 := need_or
    (need_left hN (p := 2) (q := 2) hj (by decide) (by decide) (by omega) hmb2 h4 hr2)
    (need_right hN (p := 2) (q := 2) hj (by decide) (by decide) (by omega) hm4 h4 hr2)
  have hm2 : Masked N g st2 := masked_or (masked_and_left hm4) (masked_shL1 hN)
  exact force2_ok hN hj (by omega) hm2 hmb h2 fb
def gatherAcc (f : Nat → Nat) : Nat → Nat → Nat
  | 0, acc => acc
  | n + 1, acc => gatherAcc f n (Nat.lor acc (f (Nat.add n 1)))
lemma gatherAcc_fact {N c b j} {f : Nat → Nat} :
    ∀ n acc, (∀ d, 0 < d → d ≤ n → Fact N c b j (f d)) → Fact N c b j acc →
      Fact N c b j (gatherAcc f n acc)
  | 0, _, _, ha => ha
  | n + 1, acc, hf, ha =>
    gatherAcc_fact n (Nat.lor acc (f (n + 1)))
      (fun d hd1 hdn => hf d hd1 (Nat.le_succ_of_le hdn))
      (fact_or ha (hf (n + 1) (Nat.succ_pos n) (Nat.le_refl _)))
def step (_e _g M : Nat) (s : Nat × Nat) : Nat × Nat :=
  let b := Nat.land (gatherAcc (fun d => force3 M d s.1) 118 s.2) M
  let r := Nat.land (gatherAcc (fun d => force15 M d b) 15 s.1) M
  (r, b)
def advance (e g M : Nat) : Nat → (Nat × Nat) → (Nat × Nat)
  | 0, s => s
  | n + 1, s => advance e g M n (step e g M s)
def StateOk (N g j : Nat) (c : Nat → Bool) (s : Nat × Nat) : Prop :=
  Fact N c true j s.1 ∧ Fact N c false j s.2 ∧ Masked N g s.1 ∧ Masked N g s.2 ∧
    s.1 < 2 ^ (360 * 2 ^ g) ∧ s.2 < 2 ^ (360 * 2 ^ g)
lemma land_lt_of_lt {a b k : Nat} (hb : b < k) : Nat.land a b < k :=
  lt_of_le_of_lt Nat.and_le_right hb
lemma step_sound {N g j : Nat} (hN : N ≤ 238) (hj : j < 2 ^ g) {c : Nat → Bool}
    (hn : ¬ Goal e N c) {s : Nat × Nat} (hs : StateOk N g j c s) :
    StateOk N g j c (step e g (tiles g (low N)) s) := by
  rcases hs with ⟨fr, fb, hmr, _, _, _⟩
  let M := tiles g (low N)
  have hMlt : M < 2 ^ (360 * 2 ^ g) := tiles_bound g (low_lt_360 hN)
  let b := Nat.land (gatherAcc (fun d => force3 M d s.1) 118 s.2) M
  have fb' : Fact N c false j b := fact_and_left <| gatherAcc_fact 118 s.2
    (fun d hd1 hd108 => force3_sound hN hj hn hd1 (by omega) hmr fr) fb
  have hmb' : Masked N g b := masked_and_M hN
  let r := Nat.land (gatherAcc (fun d => force15 M d b) 15 s.1) M
  have fr' : Fact N c true j r := fact_and_left <| gatherAcc_fact 15 s.1
    (fun d hd1 hd15 => force15_sound hN hj hn hd1 hd15 hmb' fb') fr
  exact ⟨fr', fb', masked_and_M hN, hmb', land_lt_of_lt hMlt, land_lt_of_lt hMlt⟩
lemma advance_sound {N g j : Nat} (hN : N ≤ 238) (hj : j < 2 ^ g) {c : Nat → Bool}
    (hn : ¬ Goal e N c) : ∀ k s, StateOk N g j c s → StateOk N g j c (advance e g (tiles g (low N)) k s)
  | 0, _, hs => hs
  | k + 1, s, hs => advance_sound hN hj hn k (step e g (tiles g (low N)) s) (step_sound hN hj hn hs)
def diffuse : Nat → Nat → Nat
  | 0, m => m
  | n + 1, m =>
    let v := diffuse n m
    Nat.lor v (Nat.shiftRight v (Nat.shiftLeft 1 n))
lemma diffuse_bit : ∀ n m i, Bit (diffuse n m) i ↔ ∃ y < 2 ^ n, Bit m (i + y)
  | 0, m, i => by
    constructor
    · intro h; exact ⟨0, by decide, by simpa [diffuse] using h⟩
    · rintro ⟨y, hy, h⟩; have hy0 : y = 0 := by omega
      subst hy0; exact h
  | n + 1, m, i => by
    rw [diffuse]
    rw [bit_or, bit_down, shl_eq, one_mul, diffuse_bit n m i, diffuse_bit n m (i + 2 ^ n)]
    constructor
    · rintro (⟨y, hy, h⟩ | ⟨y, hy, h⟩)
      · exact ⟨y, lt_of_lt_of_le hy (Nat.le_mul_of_pos_right _ (by decide)), h⟩
      · refine ⟨2 ^ n + y, ?_, ?_⟩
        · rw [Nat.pow_succ, Nat.mul_two]; omega
        · rwa [← Nat.add_assoc]
    · rintro ⟨y, hy, h⟩
      rw [Nat.pow_succ, Nat.mul_two] at hy
      by_cases hlt : y < 2 ^ n
      · exact Or.inl ⟨y, hlt, h⟩
      · refine Or.inr ⟨y - 2 ^ n, by omega, ?_⟩
        rwa [Nat.add_assoc, Nat.add_sub_of_le (by omega)]
lemma succ_testBit_uniq : ∀ (y n z : Nat), y < z →
    (n + 1).testBit y = true → (n + 1).testBit z = n.testBit z
  | 0, n, z, hz, hy => by
    rcases z with _ | z'
    · omega
    · rcases Nat.mod_two_eq_zero_or_one n with hm | hm
      · have hne : n = 2 * (n / 2) := by omega
        have hdiv : (2 * (n / 2) + 1) / 2 = n / 2 := by omega
        rw [hne]
        simp [Nat.testBit_succ, hdiv]
      · have hodd : n + 1 = 2 * (n / 2 + 1) := by omega
        rw [hodd] at hy
        simp [Nat.testBit_zero] at hy
  | y + 1, n, z, hz, hy => by
    rcases z with _ | z'
    · omega
    · by_cases heven : n % 2 = 0
      · have hne : n = 2 * (n / 2) := by omega
        have hdiv : (2 * (n / 2) + 1) / 2 = n / 2 := by omega
        rw [hne]
        simp [Nat.testBit_succ, hdiv]
      · have hno : n = 2 * (n / 2) + 1 := by omega
        have hsucc : n + 1 = 2 * (n / 2 + 1) := by omega
        have hdiv1 : (2 * (n / 2) + 1) / 2 = n / 2 := by omega
        have hdiv2 : (2 * (n / 2 + 1)) / 2 = n / 2 + 1 := by omega
        rw [hsucc, hno] at hy ⊢
        simp only [Nat.testBit_succ, hdiv1, hdiv2] at hy ⊢
        exact succ_testBit_uniq y (n / 2) z' (by omega) hy
lemma xor_sub_one_uniq {x xg y z : Nat} (hxg : 1 ≤ xg)
    (hxy : ∀ i, Bit x i → Bit xg i) (hyz : y < z)
    (hy : Bit (Nat.land x (Nat.xor xg (Nat.sub xg 1))) y)
    (hz : Bit (Nat.land x (Nat.xor xg (Nat.sub xg 1))) z) : False := by
  have hxgy : xg.testBit y = true := hxy y (bit_and.mp hy).1
  have hxorz : (xg ^^^ (xg - 1)).testBit z = true := (bit_and.mp hz).2
  rw [Nat.testBit_xor] at hxorz
  obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_le' hxg
  rw [hn, show n + 1 - 1 = n by omega] at hxorz
  rw [hn] at hxgy
  have heq := succ_testBit_uniq y n z hyz hxgy
  rw [heq] at hxorz
  simp at hxorz
lemma testBit_eq_zero_div (x i : Nat) : x.testBit i = (x / 2 ^ i).testBit 0 := by
  simp [Nat.testBit, Nat.shiftRight_eq_div_pow]
lemma testBit_zero_add_two_mul (x y : Nat) : (x + 2 * y).testBit 0 = x.testBit 0 := by
  simp [Nat.testBit_zero]
lemma eq_testBit_add_pow {S a b : Nat} (ha : a < 2 ^ S) :
    a + b * 2 ^ S = Nat.lor a (Nat.shiftLeft b S) := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [testBit_lor', testBit_shl']
  by_cases hi : i < S
  · simp only [Nat.not_le_of_gt hi, decide_false, Bool.false_and, Bool.or_false]
    have hpowS : 2 ^ S = 2 ^ (S - i) * 2 ^ i := by rw [← Nat.pow_add, Nat.sub_add_cancel (by omega)]
    have hdiv : (a + b * 2 ^ S) / 2 ^ i = a / 2 ^ i + b * 2 ^ (S - i) := by
      rw [hpowS, ← Nat.mul_assoc, Nat.add_mul_div_right _ _ (Nat.two_pow_pos _)]
    have hpow : 2 ^ (S - i) = 2 * 2 ^ (S - i - 1) := by
      calc 2 ^ (S - i) = 2 ^ (1 + (S - i - 1)) := by congr 1; omega
        _ = 2 * 2 ^ (S - i - 1) := by rw [Nat.pow_add, Nat.pow_one]
    rw [testBit_eq_zero_div (a + b * 2 ^ S), testBit_eq_zero_div a, hdiv, hpow,
        Nat.mul_left_comm b 2 _, testBit_zero_add_two_mul]
  · have hle : S ≤ i := by omega
    have hzero : a.testBit i = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le ha (Nat.pow_le_pow_right (by decide) hle))
    simp only [hle, decide_true, Bool.true_and, hzero, Bool.false_or]
    have hdivS : (a + b * 2 ^ S) / 2 ^ S = b := by
      rw [Nat.add_mul_div_right _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt ha, Nat.zero_add]
    rw [testBit_eq_zero_div (a + b * 2 ^ S), testBit_eq_zero_div b]
    conv_lhs => rw [show i = S + (i - S) by omega, Nat.pow_add, ← Nat.div_div_eq_div_mul, hdivS]
lemma lor_split {S a1 a2 b1 b2 : Nat} (ha1 : a1 < 2 ^ S) (hb1 : b1 < 2 ^ S) :
    Nat.lor (a1 + a2 * 2 ^ S) (b1 + b2 * 2 ^ S) = Nat.lor a1 b1 + Nat.lor a2 b2 * 2 ^ S := by
  have hor_lt : Nat.lor a1 b1 < 2 ^ S := Nat.or_lt_two_pow ha1 hb1
  rw [eq_testBit_add_pow ha1, eq_testBit_add_pow hb1, eq_testBit_add_pow hor_lt]
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [testBit_lor', testBit_shl']
  by_cases hi : S ≤ i <;> simp [hi, Bool.or_assoc, Bool.or_left_comm]
lemma land_split {S a1 a2 b1 b2 : Nat} (ha1 : a1 < 2 ^ S) (hb1 : b1 < 2 ^ S) :
    Nat.land (a1 + a2 * 2 ^ S) (b1 + b2 * 2 ^ S) = Nat.land a1 b1 + Nat.land a2 b2 * 2 ^ S := by
  have hand_lt : Nat.land a1 b1 < 2 ^ S := lt_of_le_of_lt Nat.and_le_left ha1
  rw [eq_testBit_add_pow ha1, eq_testBit_add_pow hb1, eq_testBit_add_pow hand_lt]
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [testBit_land', testBit_lor', testBit_shl']
  by_cases hi : S ≤ i
  · have h1 : a1.testBit i = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le ha1 (Nat.pow_le_pow_right (by decide) hi))
    have h2 : b1.testBit i = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le hb1 (Nat.pow_le_pow_right (by decide) hi))
    simp [hi, h1, h2]
  · simp [hi]
lemma xor_split {S a1 a2 b1 b2 : Nat} (ha1 : a1 < 2 ^ S) (hb1 : b1 < 2 ^ S) :
    Nat.xor (a1 + a2 * 2 ^ S) (b1 + b2 * 2 ^ S) = Nat.xor a1 b1 + Nat.xor a2 b2 * 2 ^ S := by
  have hxor_lt : Nat.xor a1 b1 < 2 ^ S := Nat.xor_lt_two_pow ha1 hb1
  rw [eq_testBit_add_pow ha1, eq_testBit_add_pow hb1, eq_testBit_add_pow hxor_lt]
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [testBit_xor', testBit_lor', testBit_shl']
  by_cases hi : S ≤ i
  · have h1 : a1.testBit i = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le ha1 (Nat.pow_le_pow_right (by decide) hi))
    have h2 : b1.testBit i = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le hb1 (Nat.pow_le_pow_right (by decide) hi))
    simp [hi, h1, h2]
  · simp [hi]
lemma sub_split {K a1 a2 b1 b2 : Nat} (hle1 : b1 ≤ a1) (hle2 : b2 ≤ a2) :
    Nat.sub (a1 + a2 * K) (b1 + b2 * K) = Nat.sub a1 b1 + Nat.sub a2 b2 * K := by
  change (a1 + a2 * K) - (b1 + b2 * K) = (a1 - b1) + (a2 - b2) * K
  zify [hle1, hle2, show b1 + b2 * K ≤ a1 + a2 * K by exact Nat.add_le_add hle1 (Nat.mul_le_mul_right K hle2)]
  ring
lemma le_lor_right (x b : Nat) : b ≤ Nat.lor x b := by
  induction b using Nat.strongRecOn generalizing x with
  | ind b ih =>
    by_cases hb0 : b = 0
    · subst hb0; exact Nat.zero_le _
    · have hdiv : (Nat.lor x b) / 2 = Nat.lor (x / 2) (b / 2) := by
        apply Nat.eq_of_testBit_eq; intro i
        rw [← Nat.testBit_succ, testBit_lor', testBit_lor', Nat.testBit_succ, Nat.testBit_succ]
      have hmod_le : b % 2 ≤ (Nat.lor x b) % 2 := by
        rcases Nat.mod_two_eq_zero_or_one b with hbm | hbm
        · omega
        · have h0 : b.testBit 0 = true := by simp [Nat.testBit_zero, hbm]
          have h0' : (Nat.lor x b).testBit 0 = true := by rw [testBit_lor', h0, Bool.or_true]
          have hm1 : (Nat.lor x b) % 2 = 1 := by
            rw [Nat.testBit_zero] at h0'
            exact of_decide_eq_true h0'
          omega
      have hrec := ih (b / 2) (Nat.div_lt_self (Nat.pos_of_ne_zero hb0) (by decide)) (x / 2)
      omega
lemma tiles_one_le_guard (n : Nat) : tiles n 1 ≤ tiles n (Nat.shiftLeft 1 238) := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [tiles, tiles, tiles_shift_eq]
    have h1 : tiles n 1 < 2 ^ (360 * 2 ^ n) := tiles_bound n one_lt_two_pow_360
    have h2 : tiles n (Nat.shiftLeft 1 238) < 2 ^ (360 * 2 ^ n) :=
      tiles_bound n (by rw [shl_eq, one_mul]; exact two_pow_238_lt_360)
    rw [show Nat.lor (tiles n 1) (Nat.shiftLeft (tiles n 1) (360 * 2 ^ n)) =
      tiles n 1 + tiles n 1 * 2 ^ (360 * 2 ^ n) from (eq_testBit_add_pow h1).symm]
    rw [show Nat.lor (tiles n (Nat.shiftLeft 1 238)) (Nat.shiftLeft (tiles n (Nat.shiftLeft 1 238)) (360 * 2 ^ n)) =
      tiles n (Nat.shiftLeft 1 238) + tiles n (Nat.shiftLeft 1 238) * 2 ^ (360 * 2 ^ n) from
        (eq_testBit_add_pow h2).symm]
    exact Nat.add_le_add ih (Nat.mul_le_mul_right _ ih)
def firstPerLane (g _M x : Nat) : Nat :=
  let guard := tiles g (Nat.shiftLeft 1 238)
  let xg := Nat.lor x guard
  Nat.land x (Nat.xor xg (Nat.sub xg (tiles g 1)))
lemma firstPerLane_sub {g M x i} (h : Bit (firstPerLane g M x) i) : Bit x i :=
  (bit_and.mp h).1
lemma firstPerLane_split {n M1 M2 x : Nat} (hx : x < 2 ^ (360 * 2 ^ (n + 1))) :
    firstPerLane (n + 1) M1 x =
      firstPerLane n M2 (x % 2 ^ (360 * 2 ^ n)) +
      firstPerLane n M2 (x / 2 ^ (360 * 2 ^ n)) * 2 ^ (360 * 2 ^ n) := by
  set S := 360 * 2 ^ n
  let x1 := x % 2 ^ S
  let x2 := x / 2 ^ S
  have hx1 : x1 < 2 ^ S := Nat.mod_lt x (Nat.two_pow_pos S)
  have hxeq : x = x1 + x2 * 2 ^ S := by rw [Nat.add_comm, Nat.mul_comm, Nat.div_add_mod]
  have hgd : tiles n (Nat.shiftLeft 1 238) < 2 ^ S :=
    tiles_bound n (by rw [shl_eq, one_mul]; exact two_pow_238_lt_360)
  have ht1 : tiles n 1 < 2 ^ S := tiles_bound n one_lt_two_pow_360
  have hle : tiles n 1 ≤ tiles n (Nat.shiftLeft 1 238) := tiles_one_le_guard n
  have hle1 : tiles n 1 ≤ Nat.lor x1 (tiles n (Nat.shiftLeft 1 238)) := le_trans hle (le_lor_right x1 _)
  have hle2 : tiles n 1 ≤ Nat.lor x2 (tiles n (Nat.shiftLeft 1 238)) := le_trans hle (le_lor_right x2 _)
  have hxg1 : Nat.lor x1 (tiles n (Nat.shiftLeft 1 238)) < 2 ^ S := Nat.or_lt_two_pow hx1 hgd
  have hxg2 : Nat.lor x2 (tiles n (Nat.shiftLeft 1 238)) < 2 ^ S := by
    apply Nat.or_lt_two_pow _ hgd
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos S), ← pow_dbl]
    exact hx
  have hsub_lt : Nat.sub (Nat.lor x1 (tiles n (Nat.shiftLeft 1 238))) (tiles n 1) < 2 ^ S :=
    lt_of_le_of_lt (Nat.sub_le _ _) hxg1
  have hxor_lt : Nat.xor (Nat.lor x1 (tiles n (Nat.shiftLeft 1 238)))
      (Nat.sub (Nat.lor x1 (tiles n (Nat.shiftLeft 1 238))) (tiles n 1)) < 2 ^ S :=
    Nat.xor_lt_two_pow hxg1 hsub_lt
  unfold firstPerLane
  dsimp only
  rw [tiles, tiles, tiles_shift_eq]
  conv_lhs =>
    rw [← eq_testBit_add_pow hgd, ← eq_testBit_add_pow ht1, hxeq]
    rw [lor_split hx1 hgd, sub_split hle1 hle2, xor_split hxg1 hsub_lt, land_split hx1 hxor_lt]
lemma bit_lt_bound {a k i : Nat} (ha : a < 2 ^ k) (hb : Bit a i) : i < k := by
  by_contra h
  have := Nat.testBit_lt_two_pow (lt_of_lt_of_le ha (Nat.pow_le_pow_right (by decide) (by omega : k ≤ i)))
  rw [Bit, this] at hb
  exact Bool.noConfusion hb
lemma firstPerLane_uniq {N g M x j y z : Nat} (hN : N ≤ 360) (hx : x < 2 ^ (360 * 2 ^ g))
    (hj : j < 2 ^ g) (hy : y < N) (hz : z < N)
    (hby : AtBit j (firstPerLane g M x) y) (hbz : AtBit j (firstPerLane g M x) z) : y = z := by
  induction g generalizing x j M with
  | zero =>
    have hj0 : j = 0 := by simpa using hj
    subst hj0
    simp only [AtBit, Nat.mul_zero, Nat.zero_add] at hby hbz
    unfold firstPerLane tiles at hby hbz
    by_contra hne
    have hge : 1 ≤ Nat.lor x (Nat.shiftLeft 1 238) := by
      have : 1 ≤ Nat.shiftLeft 1 238 := by rw [shl_eq, one_mul]; exact Nat.one_le_two_pow
      exact le_trans this (le_lor_right x _)
    have hsub : ∀ i, Bit x i → Bit (Nat.lor x (Nat.shiftLeft 1 238)) i := fun i h => bit_or.mpr (Or.inl h)
    rcases lt_trichotomy y z with hyz | rfl | hzy
    · exact xor_sub_one_uniq hge hsub hyz hby hbz
    · exact hne rfl
    · exact xor_sub_one_uniq hge hsub hzy hbz hby
  | succ n ih =>
    have hx' := hx
    rw [firstPerLane_split hx'] at hby hbz
    set S := 360 * 2 ^ n
    have hlt1 : firstPerLane n 0 (x % 2 ^ S) < 2 ^ S := by
      have hm : firstPerLane n 0 (x % 2 ^ S) ≤ x % 2 ^ S := Nat.and_le_left
      exact lt_of_le_of_lt hm (Nat.mod_lt _ (Nat.two_pow_pos S))
    have hdiv : x / 2 ^ S < 2 ^ S := by
      rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos S), ← pow_dbl]
      exact hx
    rw [eq_testBit_add_pow hlt1] at hby hbz
    by_cases hjn : j < 2 ^ n
    · have hby' : Bit (firstPerLane n 0 (x % 2 ^ S)) (360 * j + y) := by
        rcases bit_or.mp hby with h1 | h2
        · exact h1
        · obtain ⟨hge, _⟩ := bit_up.mp h2
          exfalso; have := Nat.mul_le_mul_left 360 hjn; omega
      have hbz' : Bit (firstPerLane n 0 (x % 2 ^ S)) (360 * j + z) := by
        rcases bit_or.mp hbz with h1 | h2
        · exact h1
        · obtain ⟨hge, _⟩ := bit_up.mp h2
          exfalso; have := Nat.mul_le_mul_left 360 hjn; omega
      exact ih (Nat.mod_lt _ (Nat.two_pow_pos S)) hjn hby' hbz'
    · have hj2 : j - 2 ^ n < 2 ^ n := by rw [Nat.pow_succ] at hj; omega
      have hSne : S ≤ 360 * j := Nat.mul_le_mul_left 360 (by omega)
      have hle : S ≤ 360 * j + y := by omega
      have hle2 : S ≤ 360 * j + z := by omega
      have hby' : AtBit (j - 2 ^ n) (firstPerLane n 0 (x / 2 ^ S)) y := by
        rcases bit_or.mp hby with h1 | h2
        · exact False.elim (Nat.not_lt_of_le hle (bit_lt_bound hlt1 h1))
        · obtain ⟨_, hb⟩ := bit_up.mp h2
          simpa [AtBit, show 360 * j + y - S = 360 * (j - 2 ^ n) + y by rw [Nat.mul_sub_left_distrib]; omega] using hb
      have hbz' : AtBit (j - 2 ^ n) (firstPerLane n 0 (x / 2 ^ S)) z := by
        rcases bit_or.mp hbz with h1 | h2
        · exact False.elim (Nat.not_lt_of_le hle2 (bit_lt_bound hlt1 h1))
        · obtain ⟨_, hb⟩ := bit_up.mp h2
          simpa [AtBit, show 360 * j + z - S = 360 * (j - 2 ^ n) + z by rw [Nat.mul_sub_left_distrib]; omega] using hb
      exact ih hdiv hj2 hby' hbz'
-- For one difference, find cells in windows with two or three free
-- positions and the remainder blue. Count by doubling the window.
private def fields (u b d : Nat) : Nat × Nat :=
  let d2 := 2 * d
  let d4 := 4 * d
  let d8 := 8 * d
  let b2 := Nat.land b (Nat.shiftRight b d)
  let b4 := Nat.land b2 (Nat.shiftRight b2 d2)
  let b8 := Nat.land b4 (Nat.shiftRight b4 d4)
  let u2 := Nat.lor (Nat.land u (Nat.shiftRight b d)) (Nat.land b (Nat.shiftRight u d))
  let u4 := Nat.lor (Nat.land u2 (Nat.shiftRight b2 d2)) (Nat.land b2 (Nat.shiftRight u2 d2))
  let u8 := Nat.lor (Nat.land u4 (Nat.shiftRight b4 d4)) (Nat.land b4 (Nat.shiftRight u4 d4))
  let t2 := Nat.land u (Nat.shiftRight u d)
  let t4 := Nat.lor (Nat.lor (Nat.land t2 (Nat.shiftRight b2 d2)) (Nat.land b2 (Nat.shiftRight t2 d2))) (Nat.land u2 (Nat.shiftRight u2 d2))
  let t8 := Nat.lor (Nat.lor (Nat.land t4 (Nat.shiftRight b4 d4)) (Nat.land b4 (Nat.shiftRight t4 d4))) (Nat.land u4 (Nat.shiftRight u4 d4))
  let t16 := Nat.lor (Nat.lor (Nat.land t8 (Nat.shiftRight b8 d8)) (Nat.land b8 (Nat.shiftRight t8 d8))) (Nat.land u8 (Nat.shiftRight u8 d8))
  let v4 := Nat.lor (Nat.land t2 (Nat.shiftRight u2 d2)) (Nat.land u2 (Nat.shiftRight t2 d2))
  let v8 := Nat.lor
    (Nat.lor (Nat.land t4 (Nat.shiftRight u4 d4)) (Nat.land u4 (Nat.shiftRight t4 d4)))
    (Nat.lor (Nat.land v4 (Nat.shiftRight b4 d4)) (Nat.land b4 (Nat.shiftRight v4 d4)))
  let v16 := Nat.lor
    (Nat.lor (Nat.land t8 (Nat.shiftRight u8 d8)) (Nat.land u8 (Nat.shiftRight t8 d8)))
    (Nat.lor (Nat.land v8 (Nat.shiftRight b8 d8)) (Nat.land b8 (Nat.shiftRight v8 d8)))
  let spread := fun x =>
    let p := Nat.lor x (Nat.shiftLeft x d)
    let q := Nat.lor p (Nat.shiftLeft p d2)
    let r := Nat.lor q (Nat.shiftLeft q d4)
    Nat.land u (Nat.lor r (Nat.shiftLeft r d8))
  (spread t16, spread v16)

private def gatherFields (u b : Nat) : Nat → Nat → Nat → Nat → Nat → (Nat × Nat) × Nat × Nat
  | 0, a, c, aa, cc => ((a, c), aa, cc)
  | n + 1, a, c, aa, cc =>
    let w := fields u b (Nat.add n 1)
    gatherFields u b n (Nat.lor a w.1) (Nat.lor c w.2)
      (Nat.lor aa (Nat.land a w.1)) (Nat.lor cc (Nat.land c w.2))

private def prefer (ones M preferred backup : Nat) : Nat :=
  let flags := Nat.land ones (diffuse 8 preferred)
  let nonempty := Nat.sub (Nat.shiftLeft flags 238) flags
  Nat.lor preferred (Nat.land backup (Nat.xor M nonempty))

private def pool (g M : Nat) (s : Nat × Nat) : Nat :=
  let u := Nat.land M (Nat.land (Nat.xor M s.1) (Nat.xor M s.2))
  let both := gatherFields u s.2 15 0 0 0 0
  let ones := tiles g 1
  let m2 := prefer ones M both.2.1 both.1.1
  let m3 := prefer ones M both.2.2 both.1.2
  let best := prefer ones M m2 (prefer ones M m3 u)
  let middle := Nat.land best (tiles g (Nat.shiftLeft (low 122) 58))
  let centre := Nat.land best (tiles g (Nat.shiftLeft (low 74) 82))
  prefer ones M centre (prefer ones M middle best)

def pickMask (g M : Nat) (s : Nat × Nat) : Nat :=
  firstPerLane g M (Nat.land M (pool g M s))

lemma pickMask_props {N g : Nat} (hN : N ≤ 238) (s : Nat × Nat) :
    let M := tiles g (low N)
    let mask := pickMask g M s
    Masked N g mask ∧ mask < 2 ^ (360 * 2 ^ g) ∧
    ∀ j y z, j < 2 ^ g → y < N → z < N → AtBit j mask y → AtBit j mask z → y = z := by
  dsimp only
  let M := tiles g (low N)
  let x := Nat.land M (pool g M s)
  have hMlt : M < 2 ^ (360 * 2 ^ g) := tiles_bound g (low_lt_360 hN)
  have hx : x < 2 ^ (360 * 2 ^ g) := lt_of_le_of_lt Nat.and_le_left hMlt
  refine ⟨?_, lt_of_le_of_lt Nat.and_le_left hx, ?_⟩
  · intro j w hj hlo hhi h
    exact masked_M N g hN j w hj hlo hhi (bit_and.mp (firstPerLane_sub h)).1
  · intro j y z hj hy hz hby hbz
    exact firstPerLane_uniq (by omega) hx hj hy hz hby hbz

def splitLanes (g M : Nat) (s : Nat × Nat) : Nat × Nat :=
  let mask := pickMask g M s
  let off := Nat.shiftLeft 360 g
  (Nat.lor (Nat.lor s.1 mask) (Nat.shiftLeft s.1 off),
   Nat.lor s.2 (Nat.shiftLeft (Nat.lor s.2 mask) off))
lemma splitLanes_sound {N g : Nat} (hN : N ≤ 238) {c : Nat → Bool} {s : Nat × Nat} {j : Nat}
    (hj : j < 2 ^ g) (hs : StateOk N g j c s) (hms1 : Masked N g s.1) (hms2 : Masked N g s.2)
    (h1lt : s.1 < 2 ^ (360 * 2 ^ g)) (h2lt : s.2 < 2 ^ (360 * 2 ^ g)) :
    let sp := splitLanes g (tiles g (low N)) s
    ∃ j', (j' = j ∨ j' = j + 2 ^ g) ∧ j' < 2 ^ (g + 1) ∧ StateOk N (g + 1) j' c sp := by
  dsimp only [splitLanes]
  set M := tiles g (low N)
  set mask := pickMask g M s
  set off := 360 * 2 ^ g
  have hoff : Nat.shiftLeft 360 g = off := tiles_shift_eq g
  obtain ⟨hmask_m, hmask_lt, hmask_uniq⟩ := pickMask_props hN s
  have hs1m_lt : Nat.lor s.1 mask < 2 ^ off := Nat.or_lt_two_pow h1lt hmask_lt
  have hs2m_lt : Nat.lor s.2 mask < 2 ^ off := Nat.or_lt_two_pow h2lt hmask_lt
  have hs1'_lt : Nat.lor (Nat.lor s.1 mask) (Nat.shiftLeft s.1 (Nat.shiftLeft 360 g)) < 2 ^ (360 * 2 ^ (g + 1)) := by
    rw [hoff]
    have hexp : 360 * 2 ^ (g + 1) = off + off := by rw [Nat.pow_succ, Nat.mul_two, Nat.mul_add]
    rw [hexp]
    apply Nat.or_lt_two_pow
    · rw [Nat.pow_add]; exact lt_of_lt_of_le hs1m_lt (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _))
    · rw [Nat.pow_add, shl_eq]; exact Nat.mul_lt_mul_of_pos_right h1lt (Nat.two_pow_pos _)
  have hs2'_lt : Nat.lor s.2 (Nat.shiftLeft (Nat.lor s.2 mask) (Nat.shiftLeft 360 g)) < 2 ^ (360 * 2 ^ (g + 1)) := by
    rw [hoff]
    have hexp : 360 * 2 ^ (g + 1) = off + off := by rw [Nat.pow_succ, Nat.mul_two, Nat.mul_add]
    rw [hexp]
    apply Nat.or_lt_two_pow
    · rw [Nat.pow_add]; exact lt_of_lt_of_le h2lt (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _))
    · rw [Nat.pow_add, shl_eq]; exact Nat.mul_lt_mul_of_pos_right hs2m_lt (Nat.two_pow_pos _)
  have hm_lor : ∀ a b, Masked N g a → Masked N g b → a < 2 ^ off → b < 2 ^ off →
      Masked N (g + 1) (Nat.lor a (Nat.shiftLeft b (Nat.shiftLeft 360 g))) := by
    intro a b ha hb halt _ k x hk hxlo hxhi hkx
    rw [hoff] at hkx
    rcases bit_or.mp hkx with hL | hR
    · have hklt : k < 2 ^ g := by
        by_contra hge
        have hkle : off ≤ 360 * k := Nat.mul_le_mul_left 360 (by omega)
        exact Nat.not_lt_of_le (by omega) (bit_lt_bound halt hL)
      exact ha k x hklt hxlo hxhi hL
    · obtain ⟨hle, hbb⟩ := bit_up.mp hR
      have hkge : 2 ^ g ≤ k := by
        by_contra hlt
        have : 360 * k + x < off := by omega
        omega
      have hk' : k - 2 ^ g < 2 ^ g := by rw [Nat.pow_succ] at hk; omega
      have hsub_eq : 360 * k + x - off = 360 * (k - 2 ^ g) + x := by rw [Nat.mul_sub_left_distrib]; omega
      rw [hsub_eq] at hbb
      exact hb (k - 2 ^ g) x hk' hxlo hxhi hbb
  have hms1' : Masked N (g + 1) (Nat.lor (Nat.lor s.1 mask) (Nat.shiftLeft s.1 (Nat.shiftLeft 360 g))) :=
    hm_lor (Nat.lor s.1 mask) s.1 (masked_or hms1 hmask_m) hms1 hs1m_lt h1lt
  have hms2' : Masked N (g + 1) (Nat.lor s.2 (Nat.shiftLeft (Nat.lor s.2 mask) (Nat.shiftLeft 360 g))) :=
    hm_lor s.2 (Nat.lor s.2 mask) hms2 (masked_or hms2 hmask_m) h2lt hs2m_lt
  have h_lo_1 : ∀ x < N, AtBit j (Nat.lor (Nat.lor s.1 mask) (Nat.shiftLeft s.1 (Nat.shiftLeft 360 g))) x ↔
      AtBit j s.1 x ∨ AtBit j mask x := by
    intro x hx
    rw [hoff, AtBit, bit_or, bit_up]
    have hlt : 360 * j + x < off := by omega
    simp only [Nat.not_le_of_gt hlt, false_and, or_false, AtBit]
    exact bit_or
  have h_lo_2 : ∀ x < N, AtBit j (Nat.lor s.2 (Nat.shiftLeft (Nat.lor s.2 mask) (Nat.shiftLeft 360 g))) x ↔
      AtBit j s.2 x := by
    intro x hx
    rw [hoff, AtBit, bit_or, bit_up]
    have hlt : 360 * j + x < off := by omega
    simp [Nat.not_le_of_gt hlt, AtBit]
  have h_hi_1 : ∀ x < N, AtBit (j + 2 ^ g) (Nat.lor (Nat.lor s.1 mask) (Nat.shiftLeft s.1 (Nat.shiftLeft 360 g))) x ↔
      AtBit j s.1 x := by
    intro x hx
    rw [hoff, AtBit, bit_or, bit_up]
    have hle : off ≤ 360 * (j + 2 ^ g) + x := by rw [Nat.mul_add]; omega
    have hnone : ¬ Bit (Nat.lor s.1 mask) (360 * (j + 2 ^ g) + x) :=
      fun hb => Nat.not_lt_of_le hle (bit_lt_bound hs1m_lt hb)
    simp only [hnone, false_or, hle, true_and]
    rw [show 360 * (j + 2 ^ g) + x - off = 360 * j + x by rw [Nat.mul_add]; omega]
    rfl
  have h_hi_2 : ∀ x < N, AtBit (j + 2 ^ g) (Nat.lor s.2 (Nat.shiftLeft (Nat.lor s.2 mask) (Nat.shiftLeft 360 g))) x ↔
      AtBit j s.2 x ∨ AtBit j mask x := by
    intro x hx
    rw [hoff, AtBit, bit_or, bit_up]
    have hle : off ≤ 360 * (j + 2 ^ g) + x := by rw [Nat.mul_add]; omega
    have hnone : ¬ Bit s.2 (360 * (j + 2 ^ g) + x) :=
      fun hb => Nat.not_lt_of_le hle (bit_lt_bound h2lt hb)
    simp only [hnone, false_or, hle, true_and]
    rw [show 360 * (j + 2 ^ g) + x - off = 360 * j + x by rw [Nat.mul_add]; omega]
    exact bit_or
  rcases hs with ⟨fr, fb, _, _, _, _⟩
  by_cases hex : ∃ p < N, AtBit j mask p
  · obtain ⟨p, hp, hmp⟩ := hex
    cases hcp : c p with
    | true =>
      refine ⟨j, Or.inl rfl, lt_of_lt_of_le hj (by rw [Nat.pow_succ]; omega), ?_, ?_, hms1', hms2', hs1'_lt, hs2'_lt⟩
      · intro x hx hx1
        rcases (h_lo_1 x hx).mp hx1 with hs1x | hmx
        · exact fr x hx hs1x
        · rw [hmask_uniq j x p hj hx hp hmx hmp]; exact hcp
      · intro x hx hx2
        exact fb x hx ((h_lo_2 x hx).mp hx2)
    | false =>
      refine ⟨j + 2 ^ g, Or.inr rfl, by rw [Nat.pow_succ, Nat.mul_two]; omega, ?_, ?_, hms1', hms2', hs1'_lt, hs2'_lt⟩
      · intro x hx hx1
        exact fr x hx ((h_hi_1 x hx).mp hx1)
      · intro x hx hx2
        rcases (h_hi_2 x hx).mp hx2 with hs2x | hmx
        · exact fb x hx hs2x
        · rw [hmask_uniq j x p hj hx hp hmx hmp]; exact hcp
  · refine ⟨j, Or.inl rfl, lt_of_lt_of_le hj (by rw [Nat.pow_succ]; omega), ?_, ?_, hms1', hms2', hs1'_lt, hs2'_lt⟩
    · intro x hx hx1
      rcases (h_lo_1 x hx).mp hx1 with hs1x | hmx
      · exact fr x hx hs1x
      · exact False.elim (hex ⟨x, hx, hmx⟩)
    · intro x hx hx2
      exact fb x hx ((h_lo_2 x hx).mp hx2)

def splitCell (a : Nat) : Nat := Nat.land (Nat.shiftRight a 1) 255
def nextCode (a : Nat) : Nat := Nat.shiftRight a 9

structure Block where
  size : Nat
  red : Nat
  blue : Nat
  tailCode : Nat
def leaf (s : Nat × Nat) (next : Nat) : Block := ⟨1, s.1, s.2, next⟩
def collect : Nat → Nat → (Nat × Nat) → Block
  | 0, code, s => leaf s code
  | h + 1, code, s =>
    match Nat.beq (Nat.land code 1) 0 with
    | true => leaf s (Nat.shiftRight code 1)
    | false =>
      let p := splitCell code
      let bit := Nat.shiftLeft 1 p
      let l := collect h (nextCode code) (Nat.lor s.1 bit, s.2)
      let r := collect h l.tailCode (s.1, Nat.lor s.2 bit)
      let off := Nat.mul 360 l.size
      ⟨Nat.add l.size r.size, joinBits off l.red r.red,
        joinBits off l.blue r.blue, r.tailCode⟩
lemma collect_cover {N : Nat} (hN : N ≤ 238) {c : Nat → Bool} :
    ∀ h code (s : Nat × Nat), Fact N c true 0 s.1 → Fact N c false 0 s.2 →
      0 < (collect h code s).size ∧
      ∃ j < (collect h code s).size, Fact N c true j (collect h code s).red ∧ Fact N c false j (collect h code s).blue
  | 0, code, s, fr, fb => by
    simp only [collect, leaf]
    exact ⟨by decide, 0, by decide, fr, fb⟩
  | h + 1, code, s, fr, fb => by
    rw [collect]
    cases hb0 : Nat.beq (Nat.land code 1) 0
    · dsimp only
      let p := splitCell code
      let bit := Nat.shiftLeft 1 p
      have hbit_uniq : ∀ x, Bit bit x → x = p := by
        intro x hx
        obtain ⟨hle, hb1⟩ := bit_up.mp hx
        have : x - p = 0 := by
          cases hd : x - p with
          | zero => rfl
          | succ m =>
            have hb1' : Nat.testBit 1 (m + 1) = true := by simpa [Bit, hd] using hb1
            simp [Nat.testBit_succ] at hb1'
        omega
      let l := collect h (nextCode code) (Nat.lor s.1 bit, s.2)
      let r := collect h l.tailCode (s.1, Nat.lor s.2 bit)
      cases hcp : c p with
      | true =>
        have fr' : Fact N c true 0 (Nat.lor s.1 bit) := fun x hx h' =>
          (bit_or.mp h').elim (fr x hx) (fun hb => by rw [hbit_uniq x (by simpa using hb)]; exact hcp)
        rcases collect_cover hN h (nextCode code) (Nat.lor s.1 bit, s.2) fr' fb with
          ⟨hlpos, j, hj, hfrj, hfbj⟩
        refine ⟨Nat.add_pos_left hlpos _, j, lt_of_lt_of_le hj (Nat.le_add_right _ _), ?_, ?_⟩
        · intro x hx hrx
          have hlt : 360 * j + x < 360 * l.size := by dsimp only [l] at *; omega
          exact hfrj x hx ((join_lo hlt).mp hrx)
        · intro x hx hbx
          have hlt : 360 * j + x < 360 * l.size := by dsimp only [l] at *; omega
          exact hfbj x hx ((join_lo hlt).mp hbx)
      | false =>
        have fb' : Fact N c false 0 (Nat.lor s.2 bit) := fun x hx h' =>
          (bit_or.mp h').elim (fb x hx) (fun hb => by rw [hbit_uniq x (by simpa using hb)]; exact hcp)
        rcases collect_cover hN h l.tailCode (s.1, Nat.lor s.2 bit) fr fb' with
          ⟨hrpos, j, hj, hfrj, hfbj⟩
        refine ⟨Nat.add_pos_right _ hrpos, l.size + j, Nat.add_lt_add_left hj l.size, ?_, ?_⟩
        · intro x hx hrx
          have hle : 360 * l.size ≤ 360 * (l.size + j) + x := by rw [Nat.mul_add]; omega
          have hsub : 360 * (l.size + j) + x - 360 * l.size = 360 * j + x := by rw [Nat.mul_add]; omega
          have := (join_hi hle).mp hrx
          rw [hsub] at this
          exact hfrj x hx this
        · intro x hx hbx
          have hle : 360 * l.size ≤ 360 * (l.size + j) + x := by rw [Nat.mul_add]; omega
          have hsub : 360 * (l.size + j) + x - 360 * l.size = 360 * j + x := by rw [Nat.mul_add]; omega
          have := (join_hi hle).mp hbx
          rw [hsub] at this
          exact hfbj x hx this
    · dsimp only [leaf]
      exact ⟨by decide, 0, by decide, fr, fb⟩
def ClosedState (e N : Nat) (s : Nat × Nat) : Prop :=
  ∀ c : Nat → Bool, ¬ Goal e N c → Fact N c true 0 s.1 → Fact N c false 0 s.2 → False
private structure Lanes where
  count : Nat
  red : Nat
  blue : Nat

private def compact : Nat → Nat → (Nat × Nat) → Lanes
  | 0, a, s =>
    match Nat.beq a 0 with
    | true => ⟨0, 0, 0⟩
    | false => ⟨1, s.1, s.2⟩
  | g + 1, a, s =>
    match Nat.beq a 0 with
    | true => ⟨0, 0, 0⟩
    | false =>
      -- A full block already has its lanes in consecutive order.
      match Nat.beq a (tiles (g + 1) 1) with
      | true => ⟨Nat.shiftLeft 1 (g + 1), s.1, s.2⟩
      | false =>
        let off := Nat.shiftLeft 360 g
        let keep := low off
        let l := compact g (Nat.land a keep) (Nat.land s.1 keep, Nat.land s.2 keep)
        let r := compact g (Nat.shiftRight a off) (Nat.shiftRight s.1 off, Nat.shiftRight s.2 off)
        ⟨Nat.add l.count r.count, joinBits (Nat.mul 360 l.count) l.red r.red,
          joinBits (Nat.mul 360 l.count) l.blue r.blue⟩

private lemma nonzero_mask {a i : Nat} (h : Bit a i) : Nat.beq a 0 = false := by
  cases e : Nat.beq a 0 with
  | false => rfl
  | true =>
    have hz := Nat.beq_eq.mp e
    simp [hz, Bit] at h

private lemma compact_cover {c : Nat → Bool} :
    ∀ (g a : Nat) (s : Nat × Nat) (j : Nat),
      j < 2 ^ g → Bit a (360 * j) →
      Fact 238 c true j s.1 → Fact 238 c false j s.2 →
      ∃ k < (compact g a s).count, Fact 238 c true k (compact g a s).red ∧
        Fact 238 c false k (compact g a s).blue := by
  intro g
  induction g with
  | zero =>
    intro a s j hj ha hr hb
    rw [compact, nonzero_mask ha]
    exact ⟨j, by simpa using hj, hr, hb⟩
  | succ g ih =>
    intro a s j hj ha hr hb
    let off := Nat.shiftLeft 360 g
    let keep := low off
    let l := compact g (Nat.land a keep) (Nat.land s.1 keep, Nat.land s.2 keep)
    let r := compact g (Nat.shiftRight a off) (Nat.shiftRight s.1 off, Nat.shiftRight s.2 off)
    have hoff : off = 360 * 2 ^ g := tiles_shift_eq g
    rw [compact, nonzero_mask ha]
    cases hfull : Nat.beq a (tiles (g + 1) 1)
    case true =>
      refine ⟨j, ?_, hr, hb⟩
      change j < (1 : Nat) <<< (g + 1)
      simpa only [Nat.shiftLeft_eq, one_mul] using hj
    change ∃ k < l.count + r.count, Fact 238 c true k (joinBits (360*l.count) l.red r.red) ∧
      Fact 238 c false k (joinBits (360*l.count) l.blue r.blue)
    by_cases hleft : j < 2 ^ g
    · have ha' : Bit (Nat.land a keep) (360*j) := bit_and.mpr ⟨ha, bit_low.mpr (by omega)⟩
      obtain ⟨k,hk,hfr,hfb⟩ :=
        ih _ (Nat.land s.1 keep, Nat.land s.2 keep) j hleft ha' (fact_and_left hr) (fact_and_left hb)
      change k < l.count at hk
      refine ⟨k, by omega, ?_, ?_⟩
      · intro x hx h
        exact hfr x hx ((join_lo (by omega : 360*k+x < 360*l.count)).mp h)
      · intro x hx h
        exact hfb x hx ((join_lo (by omega : 360*k+x < 360*l.count)).mp h)
    · let j' := j - 2 ^ g
      have hj' : j' < 2 ^ g := by
        rw [Nat.pow_succ] at hj
        dsimp [j']
        omega
      have hshift (x : Nat) : 360*j' + x + off = 360*j + x := by
        dsimp [j']
        omega
      have ha' : Bit (Nat.shiftRight a off) (360*j') :=
        bit_down.mpr (by simpa only [Nat.add_zero] using (hshift 0).symm ▸ ha)
      have shiftFact {v : Bool} {m : Nat} (hf : Fact 238 c v j m) :
          Fact 238 c v j' (Nat.shiftRight m off) := by
        intro x hx h
        have hx' := bit_down.mp h
        change Bit m (360*j'+x+off) at hx'
        rw [hshift] at hx'
        exact hf x hx hx'
      obtain ⟨k,hk,hfr,hfb⟩ := ih _ (Nat.shiftRight s.1 off, Nat.shiftRight s.2 off) j' hj' ha'
        (shiftFact hr) (shiftFact hb)
      change k < r.count at hk
      refine ⟨l.count+k, by omega, ?_, ?_⟩
      · intro x hx h
        have hc := (join_hi (by omega : 360*l.count ≤ 360*(l.count+k)+x)).mp h
        exact hfr x hx (by
          change Bit r.red (360*(l.count+k)+x-360*l.count) at hc
          rwa [show 360*(l.count+k)+x-360*l.count = 360*k+x by omega] at hc)
      · intro x hx h
        have hc := (join_hi (by omega : 360*l.count ≤ 360*(l.count+k)+x)).mp h
        exact hfb x hx (by
          change Bit r.blue (360*(l.count+k)+x-360*l.count) at hc
          rwa [show 360*(l.count+k)+x-360*l.count = 360*k+x by omega] at hc)

private def width (n : Nat) : Nat :=
  match Nat.ble n 1 with
  | true => 0
  | false => Nat.succ (Nat.log2 (Nat.sub n 1))

private lemma width_ge (n : Nat) : n ≤ 2 ^ width n := by
  by_cases hn : n ≤ 1
  · simpa [width, Nat.ble_eq.mpr hn] using hn
  · have hn' : Nat.ble n 1 = false := by
      cases h : Nat.ble n 1
      · rfl
      · exact False.elim (hn (Nat.ble_eq.mp h))
    have hlt := (Nat.log2_lt (n := n-1) (by omega)).mp (Nat.lt_succ_self (n-1).log2)
    simpa [width, hn'] using (show n ≤ 2 ^ ((n-1).log2+1) by omega)

private def active (g n : Nat) : Nat := Nat.land (tiles g 1) (low (Nat.mul 360 n))

private lemma active_bit {g n j : Nat} (hj : j < 2 ^ g) (hn : j < n) :
    Bit (active g n) (360*j) := by
  refine bit_and.mpr ⟨?_, bit_low.mpr (Nat.mul_lt_mul_of_pos_left hn (by decide : 0 < 360))⟩
  exact (tile_bit g one_lt_two_pow_360 hj (by decide : 0 < 360)).mpr
    (by simp [Bit] : Bit 1 0)

private def unresolved (a : Nat) (s : Nat × Nat) : Nat :=
  Nat.land a (Nat.xor a (diffuse 8 (Nat.land s.1 s.2)))

private lemma unresolved_bit {g j c a s} (hj : j < 2 ^ g) (hs : StateOk 238 g j c s)
    (ha : Bit a (360 * j)) : Bit (unresolved a s) (360 * j) := by
  apply bit_and.mpr
  refine ⟨ha, ?_⟩
  unfold Bit
  rw [testBit_xor', show a.testBit (360 * j) = true from ha]
  cases eq : (diffuse 8 (Nat.land s.1 s.2)).testBit (360 * j) with
  | false => rfl
  | true =>
    exfalso
    obtain ⟨x, hx, hb⟩ := (diffuse_bit 8 (Nat.land s.1 s.2) (360 * j)).mp eq
    obtain ⟨hr, hb⟩ := bit_and.mp hb
    have hlt : x < 238 := by
      by_contra! h
      exact hs.2.2.1 j x hj h (by omega) hr
    exact Bool.noConfusion ((hs.1 x hlt hr).symm.trans (hs.2.1 x hlt hb))

private def clipped (g : Nat) (r b : Nat) : Nat × Nat :=
  let M := tiles g (low 238)
  (Nat.land r M, Nat.land b M)

private lemma clip_sound {c : Nat → Bool} {g j r b : Nat}
    (hr : Fact 238 c true j r) (hb : Fact 238 c false j b) :
    StateOk 238 g j c (clipped g r b) := by
  have hM := tiles_bound g (low_lt_360 (by decide : 238 ≤ 238))
  exact ⟨fact_and_left hr, fact_and_left hb, masked_and_M (by decide),
    masked_and_M (by decide), land_lt_of_lt hM, land_lt_of_lt hM⟩

-- After a split put the two live prefixes next to each other. This
-- keeps the large natural numbers in the next propagation round short.
private def packSplit (g n x : Nat) : Nat :=
  let lim := Nat.mul 360 n
  joinBits lim x (Nat.land (Nat.shiftRight x (Nat.shiftLeft 360 g)) (low lim))

private lemma packSplit_sound {c : Nat → Bool} {v : Bool} {g n k j x : Nat}
    (hk : k < n) (hj : j = k ∨ j = k + 2 ^ g) (hf : Fact 238 c v j x) :
    Fact 238 c v (if j = k then k else k+n) (packSplit g n x) := by
  intro i hi h
  unfold packSplit at h
  rcases hj with rfl | rfl
  · simp only [if_true] at h
    exact hf i hi ((join_lo (by omega : 360*j+i < 360*n)).mp h)
  · have hn : k + 2 ^ g ≠ k := by have := Nat.two_pow_pos g; omega
    simp only [if_neg hn] at h
    have hb := bit_down.mp (bit_and.mp ((join_hi (by omega : 360*n ≤ 360*(k+n)+i)).mp h)).1
    change Bit x (360*(k+n)+i-360*n + Nat.shiftLeft 360 g) at hb
    rw [tiles_shift_eq, show 360*(k+n)+i-360*n + 360*2^g = 360*(k+2^g)+i by omega] at hb
    exact hf i hi hb

private def trail (e : Nat) : List Nat → Nat → Nat → (Nat × Nat) → Bool
  | [], g, a, s => Nat.beq (unresolved a (advance e g (tiles g (low 238)) 3 s)) 0
  | fuel :: tail, g, a, s =>
    let t := advance e g (tiles g (low 238)) fuel s
    let a' := unresolved a t
    match Nat.beq a' 0 with
    | true => true
    | false =>
      let z := compact g a' t
      let g' := width z.count
      let s' := clipped g' z.red z.blue
      match tail with
      | [] => trail e tail g' (active g' z.count) s'
      | _ :: _ =>
        let sp := splitLanes g' (tiles g' (low 238)) s'
        trail e tail (Nat.add g' 1) (active (Nat.add g' 1) (Nat.add z.count z.count))
          (clipped (Nat.add g' 1) (packSplit g' z.count sp.1) (packSplit g' z.count sp.2))

private lemma trail_sound {e : Nat} {c : Nat → Bool} (hn : ¬ Goal e 238 c) :
    ∀ (rounds : List Nat) (g a : Nat) (s : Nat × Nat) (j : Nat),
      j < 2 ^ g → StateOk 238 g j c s → Bit a (360 * j) →
      trail e rounds g a s = true → False := by
  intro rounds
  induction rounds with
  | nil =>
    intro g a s j hj hs ha h
    have ht := advance_sound (by decide) hj hn 3 s hs
    rw [trail, nonzero_mask (unresolved_bit hj ht ha)] at h
    contradiction
  | cons fuel rounds ih =>
    intro g a s j hj hs ha h
    let t := advance e g (tiles g (low 238)) fuel s
    let a' := unresolved a t
    let z := compact g a' t
    let g' := width z.count
    have ht : StateOk 238 g j c t := advance_sound (by decide) hj hn fuel s hs
    have ha' : Bit a' (360 * j) := unresolved_bit hj ht ha
    obtain ⟨k, hk, hfr, hfb⟩ := compact_cover g a' t j hj ha' ht.1 ht.2.1
    change k < z.count at hk
    have hw : z.count ≤ 2 ^ g' := width_ge z.count
    have hk' : k < 2 ^ g' := lt_of_lt_of_le hk hw
    have hclip : StateOk 238 g' k c (clipped g' z.red z.blue) := clip_sound hfr hfb
    change (match Nat.beq a' 0 with | true => true | false => _) = true at h
    rw [nonzero_mask ha'] at h
    cases rounds with
    | nil => exact ih _ _ _ k hk' hclip (active_bit hk' hk) h
    | cons f fs =>
      obtain ⟨j', hj', _, hsp⟩ :=
        splitLanes_sound (by decide) hk' hclip hclip.2.2.1 hclip.2.2.2.1
          hclip.2.2.2.2.1 hclip.2.2.2.2.2
      let l := if j' = k then k else k+z.count
      have hl : l < z.count + z.count := by unfold l; split <;> omega
      have hg : l < 2 ^ (g'+1) := by rw [Nat.pow_succ]; omega
      exact ih _ _ _ l hg (clip_sound (packSplit_sound hk hj' hsp.1)
        (packSplit_sound hk hj' hsp.2.1)) (active_bit hg hl) h

private def rejectFast (e : Nat) (rounds : List Nat) (g h code : Nat) (s : Nat × Nat) : Bool :=
  let z := collect (Nat.add h 1) code s
  (Nat.ble z.size (Nat.shiftLeft 1 g)) &&
    trail e rounds g (active g z.size) (clipped g z.red z.blue)

private lemma rejectFast_sound {e : Nat} {rounds : List Nat} {g h code : Nat} {s : Nat × Nat}
    (hchk : rejectFast e rounds g h code s = true) : ClosedState e 238 s := by
  intro c hn fr fb
  obtain ⟨hz, htrail⟩ := Bool.and_eq_true_iff.mp hchk
  let z := collect (h + 1) code s
  have hsize : z.size ≤ 2 ^ g := by
    have hshift : z.size ≤ Nat.shiftLeft 1 g := Nat.ble_eq.mp hz
    simpa [Nat.shiftLeft_eq] using hshift
  obtain ⟨_, j, hj, hfr, hfb⟩ :=
    collect_cover (by decide : 238 ≤ 238) (h+1) code s fr fb
  change j < z.size at hj
  have hj' : j < 2 ^ g := lt_of_lt_of_le hj hsize
  exact trail_sound hn rounds _ _ _ j hj' (clip_sound hfr hfb) (active_bit hj' hj) htrail

lemma branch {N : Nat} {s : Nat × Nat} (p : Nat)
    (h1 : ClosedState e N (Nat.lor s.1 (Nat.shiftLeft 1 p), s.2))
    (h2 : ClosedState e N (s.1, Nat.lor s.2 (Nat.shiftLeft 1 p))) :
    ClosedState e N s := by
  intro c hn fr fb
  have hbit_uniq : ∀ x, Bit (Nat.shiftLeft 1 p) x → x = p := by
    intro x hx
    obtain ⟨hle, hb1⟩ := bit_up.mp hx
    have : x - p = 0 := by
      cases hd : x - p with
      | zero => rfl
      | succ m =>
        have hb1' : Nat.testBit 1 (m + 1) = true := by simpa [Bit, hd] using hb1
        simp [Nat.testBit_succ] at hb1'
    omega
  cases hcp : c p with
  | true =>
    exact h1 c hn (fun x hx h => (bit_or.mp h).elim (fr x hx) (fun hp => by rw [hbit_uniq x (by simpa using hp)]; exact hcp)) fb
  | false =>
    exact h2 c hn fr (fun x hx h => (bit_or.mp h).elim (fb x hx) (fun hp => by rw [hbit_uniq x (by simpa using hp)]; exact hcp))


lemma k (g h c : Nat) {s : Nat × Nat}
    (hk : rejectFast e [3, 2, 2, 2, 2, 2, 2, 2, 5] g h c s = true := by decide +kernel) : ClosedState e 238 s :=
  rejectFast_sound hk
lemma br {a b : Nat} (p : Nat)
    (h1 : ClosedState e 238 (Nat.lor a (Nat.shiftLeft 1 p), b))
    (h2 : ClosedState e 238 (a, Nat.lor b (Nat.shiftLeft 1 p))) :
    ClosedState e 238 (a, b) :=
  branch (s := (a, b)) p h1 h2

/-- Bit mask of the cells of `F` with colour `v`. -/
def maskOf (v : Bool) : List (Nat × Bool) → Nat
  | [] => 0
  | q :: F => if q.2 = v then Nat.lor (Nat.shiftLeft 1 q.1) (maskOf v F) else maskOf v F

private lemma mask_fact {f : Nat → Bool} (v : Bool) : ∀ F : List (Nat × Bool),
    (∀ q ∈ F, f q.1 = q.2) → Fact 238 f v 0 (maskOf v F)
  | [], _ => by
    intro x _ h
    simp [maskOf, AtBit, Bit] at h
  | q :: F, hF => by
    have ih := mask_fact v F (fun r hr => hF r (List.mem_cons_of_mem _ hr))
    unfold maskOf
    split
    · rename_i hv
      refine fact_or ?_ ih
      intro x _ h
      have h' : Bit (Nat.shiftLeft 1 q.1) x := by simpa [AtBit] using h
      obtain ⟨hle, hb1⟩ := bit_up.mp h'
      have hx : x - q.1 = 0 := by
        cases hd : x - q.1 with
        | zero => rfl
        | succ m =>
          have hb1' : Nat.testBit 1 (m + 1) = true := by simpa [Bit, hd] using hb1
          simp [Nat.testBit_succ] at hb1'
      rw [show x = q.1 by omega]
      exact (hF q List.mem_cons_self).trans hv
    · exact ih

private theorem use {c : ℕ → Fin 2} {R B : Nat} (F : List (Nat × Bool))
    (hsym : ∀ z : ℕ, 115 < z → z ≤ 119 → c (239 - z) = c z)
    (hcl : ClosedState 115 238 (R, B)) (hR : maskOf true F = R) (hB : maskOf false F = B)
    (hr : ∀ a d : ℕ, 1 ≤ a → 0 < d → a + 2 * d ≤ 238 → ∃ i < 3, c (a + i * d) = 1)
    (hb : ∀ a d : ℕ, 1 ≤ a → 0 < d → a + 15 * d ≤ 238 → ∃ i < 16, c (a + i * d) = 0)
    (hF : ∀ q ∈ F, decide (c (q.1 + 1) = 0) = q.2) : False := by
  let f : Nat → Bool := fun x => decide (c (x + 1) = 0)
  have hs : Sym 115 238 f := by
    refine ⟨rfl, fun x hx1 hx2 => ?_⟩
    dsimp only [f]
    by_cases hle : x ≤ 118
    · have h := hsym (x + 1) (by omega) (by omega)
      have heq : 237 - x + 1 = 239 - (x + 1) := by omega
      rw [heq, h]
    · have h := hsym (238 - x) (by omega) (by omega)
      have h1 : 239 - (238 - x) = x + 1 := by omega
      have h2 : 237 - x + 1 = 238 - x := by omega
      rw [h1] at h
      rw [h2, h]
  have hn : ¬ Goal 115 238 f := by
    rintro (⟨b, a, d, hd, hbd, hap⟩ | hns)
    · cases b with
      | true =>
        simp only [if_true] at hbd hap
        obtain ⟨i, hi, hc1⟩ := hr (a + 1) d (by omega) hd (by omega)
        have h0 := hap ⟨i, by omega⟩ (by change i ≤ 2; omega)
        have h0' : c (a + i * d + 1) = 0 := of_decide_eq_true h0
        have heq : a + 1 + i * d = a + i * d + 1 := by omega
        rw [heq, h0'] at hc1
        exact absurd hc1 (by decide)
      | false =>
        simp only [Bool.false_eq_true, if_false] at hbd hap
        obtain ⟨i, hi, hc0⟩ := hb (a + 1) d (by omega) hd (by omega)
        have h1 := hap ⟨i, hi⟩ (by change i ≤ 15; omega)
        have h1' : c (a + i * d + 1) ≠ 0 := of_decide_eq_false h1
        have heq : a + 1 + i * d = a + i * d + 1 := by omega
        rw [heq] at hc0
        exact h1' hc0
    · exact hns hs
  subst hR hB
  exact hcl f hn (mask_fact true F hF) (mask_fact false F hF)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem closedAll :
    ClosedState 115 238 (0xc00040200000000000000000000000000, 0x2fffb2000000000000000000000000000) ∧
    ClosedState 115 238 (0xc00048000000000000000000000000000, 0x2fffb2200000000000000000000000000) := by
  refine ⟨?_, ?_⟩
  · exact (br 100
(br 104
(br 137 (k 5 8 0x58a164b8872454eab23a3ea628cae44651d8590b8ab1d1b) (br 142 (k 6 10 0x23645532236b7a6d2442e42bcd84174715365a4be4e47d499fd4454562584b94357643e3e8acc4a88615e55185d6519) (br 152 (k 6 10 0x49c53962a52445da8e546674d29ace9723d174588856c565535722c5654458eb0cb45da3e7d2eaa694e5ba1f0d) (br 147 (k 5 9 0x454584da2e9333e88fa87615361b2124296d6443cc78a94d99a3f111768aa3f19) (k 6 13 0x99c845e6932d5754d1751943496a92b0ab28caa242ce622457a4286c2cfa29cb14391f26aaea1b0b48896d25795c56156486c655152d3d11)))))
(br 92
(br 152 (k 6 12 0x2d51721e1dd2d43cb79eacaa714e2ad2b8b8f6b104917d6a53aeca796e8ba471f1566593aa592d2949d5384d95665d4d438bc5415f53498cda391f918cd8b8ab5398e45ca72c56e48e1f33) (br 144 (br 139 (k 4 7 0x2c2b69f5434cd152d266a331f) (k 6 16 0xab97b3f4b52f52535b5c2cb14554747c17a2ce5f61525474e535859624bcb742e3e5262b4f2165da3eb514b455914669e33575b68bd4b54d29f6d4e6b259455d59a6aeb6d4664f33)) (br 140 (k 6 10 0x19b0b47c44e726aaeacc8acc2ca747d15c0a049d27a8f8cd99a9647d138d91f93b624fd27c0a449aa5e8e8bb9ca4f61) (br 172 (k 4 5 0x29f61435332e25ad4fb0a2b49) (br 176 (k 5 7 0x4b4b108f2ce1645c815767a29e479670b3896339) (k 6 13 0x53a3c7d4348594e5d85dc9d4f86dc45386a4ce1a59ac486a3a42d132770226a9cd3ccdb8913055a16b31650d47cde2290d30d3c2171fa7a3a89a9d6349))))))
(br 101
(br 137 (k 5 10 0x2a33d4654922f3144451d2f9ca9693a1f6127a8c91940a6288aac97a1e57b551b) (br 142 (k 5 9 0x5451547c9d1513e8e2409b33d256c5a46a98e331272b2a6290a166ca3f0d0b34c67319) (k 6 10 0x11914b4cc998864dce61a449519e859cbcdf47e332705497b53355614d8bb29c55a25191c55e14eab15e538fa8ca754a1be5b95f331fc87a665ba9cbb5961b31)))
(br 77
(br 83 (k 6 12 0xfed52751b54c254639c4df1aa398ae6399c99a9a4c8f886abc4763298c7d2d444de439271709949a5a44e22ab0c7388a62e8c725546cf) (k 5 9 0x995da2a872c4479bcab1214448dac6662c48aae9221c581585512455d444facf))
(br 74 (k 6 10 0x3651f5283fa14d9439bc3aa3e5d9b27d1518ea6648d74348b68f9b2b526454d2f2c50b9390b5289149c7321c3e94a932632d26252c7e3a077a4a632d36626a7) (br 71 (br 83 (k 6 9 0x4c50d11b6796e85c7c9894a4acbb939194c6271119e2456ed903ec756a4c95243531156891c54a930d6959763188ec650d22616af) (k 6 9 0xb655a634f2166c912438a5244a92acfb332268e8cf2ee62b516a224b5269493e94c859b25d91299)) (br 68 (k 6 9 0x21aa52aca325c990b51ce1aaf09d858b648438ce53d17655c664e2bd1115f198986aa1f2b16cab2ee621771f1dc0e26f21e1a4eabd9aa7) (br 134 (k 6 14 0x16aa316a910fa9717d858389528725cb12748ca464e2428cc9d4aac9572bcd947c549637d1621d6a4485b2a4a3eb743e3a23f612bd2d52559465394459a4b4b743d332ec95a6655b3e62a7) (br 140 (k 6 14 0x244b51769905d445224e93224f1f52433cd6244cf85976af364932a66ac44fa204a9354990bb57a226c9f4820ba88a44b52949a474a4a22cd2a4b5294b23548b8bec756c5b18f0b46ce2a7) (k 6 9 0x545610815c5512268e9c54f392c28ed2467a2a5897627a91294a92746a8ca1ad02638d531e562d9c54f31))))))))))
(br 103
(br 108
(br 95 (k 5 9 0xb309d2ee6653a6c59a449996a53a2f132665a94e959224ccb529d1789d146e941244bb8ca1b1d) (br 110 (k 6 15 0x14e20c51a24a7174b723d4a294fa439224dd142bd6e2ecaf2dd522bcb74e8b7588af53c9ca0aa254922505175e9631d15e4a93a54976588b1a7a2f13) (br 128 (k 4 7 0x4ad4eaf2ec49d1359aa45392a5192657ad4bd) (br 77 (k 5 10 0xe258a22ae9bc451525eac2889227d0a54ad048b1aa4991a2994649d13474a35890a6394aa7) (br 74 (k 5 8 0x90acc3e96aa094b21f2b53abc53a44598a9478ba51a945a92b46d4f13) (k 6 12 0x2951d22226941465615554e24461a49f48c994a8ac2244a749c4894f1313a5e9231d8c9c4446264394e4889d29e4e4654a8f029e2238923130e33d12238a4257d25668910e2a4a72ed5f0d))))))
(br 128
(br 102 (k 6 12 0x23c9b1524525a6111b4795e4d96255b7c1e5194d95248913171125496e4b5112156257a9c2a4852f491aeaf224444ac4a9539314e52d6facc4e64e22a8dc5e56dd11b8b94ebf) (br 87 (k 6 15 0x1cd52488a75896a11a5394649ab42a55a9108d5052b44c7b56a6c85a823794e95272b52c5034509529d5a4896a58b1c4ad195255a59962d5162ab) (br 137 (k 5 10 0xdf588b15a97e34d24244b15a953111622228952487244b15a91b54cb45aa2ebd) (br 77 (k 5 8 0x2b4b12a655aa42f6a66a98f31166539ba3c95b5924e63d3c589aa4b64f45) (k 6 15 0x2dca915663acc90a3c9529cbf25a8897a49895111a292a55aa451552491bea0e64549642cd52691e45aa7a5ec645ed6522152aca4495354bd0f2ad374fb27)))))
(br 84 (br 136 (k 6 11 0x10d2624cd1f4ae1a71119a29ab132628c89b2be1aa726227632be8a786afc2268a869aa379138b824e667144ed64bd4e1368acc55149c91a09314356aad) (br 140 (k 6 12 0x17a711245d2a2a0ce59d28aac9222464e1765ea6c91256622f6262dd9aad13316c915796a5ba9c348a248a82475278f85156571605315049157acc47527674ad8f91b2759d2b57abf) (k 4 6 0x9d434428ee8faccaf21aa7))) (br 140 (k 4 7 0xab2ccc758456d43bb8b32fcf6b2a8345) (br 144 (k 6 13 0x8fa5a136ad2fcd25e90e0b5a2d24568b222e30ab54d34cb511528ad224a49ba5e9129b1494e48937889458ad6facc4b51288a72a7668bd4b63a2f288a24bd4e64e5253921a8910d44a9d5eb1) (br 72 (k 5 9 0xa4ab4b329c7919a5ea242247d0d52c512a72fe6256479262b4a255519a6aa8b49569bb11) (br 152 (k 6 12 0x668d29d28a6aa6ca515651a24449be652929ca9ea0c34a0a3e42a542567222c88a6cab4490d3ca9c52488ce48f9e5362728120c8529ca32259a434c752ab4294d28f8a54297abf) (k 5 9 0x6695e5fc3445c6129d9a14f4989a4e44ab49c9399384ecccdf58626dd))))))))
(br 106
(br 92
(br 128
(br 145 (k 5 8 0x49d33266a7d649ea96b2a4f31534baafab2a9b2126690a3f19) (br 152 (k 5 10 0x56499a8695a1e89a3f472cac0996c18a7bb92b49ea6ab13344d3fa38af29ed71723e99a86b7) (br 144 (k 5 8 0xa72d453553a7a2e5acfc9f96aa7a8727157364bd32eb333) (br 143 (k 4 8 0x24cb795a4e2de6745454a3abaa7a4f41) (k 6 11 0x8aa8f3d53d450cda2c2c9eabe4ce168ac4c2fe8a50667171339ea9a8a94353e831b14329eb232e8aa0c6456519454b3a8659d06d6c1abe506a653cb54ce1727)))))
(br 108
(br 172 (k 5 14 0xb30a7a0ae2c0ac2909665792eb7256585212468eb5a4c49d2b4cd2149d4c99c2c90a6723) (k 6 13 0x23a968a3716056113fa7af2998851949153ac425696adc8754d178ea5e23e8ddb561a2829a8ab74be4f411179e93346d27b89275151da0927b0c649694da289996a53d35455064e5254d4363b21))
(br 140 (k 6 13 0x47527048e9eaccf527c0a3a1878fcf527a2a04499335154e4bd768ad056114e48cb78f9454ceca53d4116f331577b8acc430afac69318687d6684ca831542d7b21) (br 160 (k 5 13 0x4b5155689a5e8fa8ede48fa2b916150d49c9eaca49d179997654e3e27b3343e2b31) (br 164 (k 6 9 0x99a5a9fd3c5d94f85a2b1d1333aaca8ad645e52d85a3f4529e9f92144e665d9472ac58ade2a29e3e5acc55d) (br 172 (k 5 9 0x10b4554728a53a9ea1a668ade442e7ea1c3424287a4e669e965156a3cb62a29d7731) (br 152 (br 163 (k 6 11 0x39ac48924cbb25a90a7e8aa3f1719a5ba1ea71628aacb332cab528691a674f0cd43d4e29e3e4cd215d88b53d3329c852268fa1e24a256379) (k 6 9 0x8b923126b799ac455a5e4996ea714e8b92399aeca794e0fe5da67238ba5e5bc7c59686a5933a78a724ea715)) (k 6 10 0x14f4757133a5687d95a874513f858a78d63ea391f59547a6ad253ca7c9d3f8ad8423aaf55ccbb0e142d54f4769b0d))))))))
(br 108
(br 142 (k 5 9 0x4c9235122f412a2b4a9242ab2549230d09d40ae2a090a5497b19) (br 137 (k 6 11 0x4655945549244b14442c49151e9288cbc5797f2312380a3296c5c256928c8275194ad6745809230b) (br 77 (k 4 9 0x48c7b1962d49957d4f15c6f9190f27) (br 72 (k 1 1 0xbf) (br 167 (k 5 9 0xcb09d2a51965abc8923c2168b90ecb4055e950998590eaca8e9196eb3) (k 6 12 0x42d2345ca8ab33d17b1912b254bf50e2e4996e2ce17010af10e5bace028ca1a4491e0de85a46b34a8875f8a9a368723280add4f27))))))
(br 84
(k 6 14 0x56d550d127222a086a2092b45578b326e3a898b34383895a448c3514459b191962dd4e598aaa7444c56233109737c44a9e62b1)
(br 140 (br 136 (k 3 3 0x49c91c4ccd) (br 68 (k 4 6 0x48e031324e9b17a80b3531) (br 152 (k 0 0 0x0) (k 6 13 0x51666a1a829ea3e91a4eaf26c93a471310128aad2543693a56b2c43a5e49a9d5924655c9d5e2ad274d86148d274bd61898a8a82b332e3a18451104590ee45877539064797a7126c978b2cb5859a99)))) (br 76 (k 5 11 0x2b4af0bc9232b48549a2ab2918af21d5f24248c2c9ec8e4e4cd5f2ad1746cafc9d234562701) (br 88 (k 6 13 0x44cb317e9b43459a02952024aa9c4d99aad12622693afe0286931263494052a335495e55a6909348c36a7a5e95a66da662336f226c912b4cda888a90e89cc4cda48ad88a2493a828ea4279) (br 68 (k 5 10 0x22e85a4624d234d85e92b134392217b1742d236685d97a65aad7757d2342e4f01) (k 6 14 0x4e92a5e94f49c85c4ccd568cd262a299aadbc9a47909d47cb21495b9266397a5596a4d92a598086697b01348f291))))))))
(br 91
(br 152
(br 145
(k 6 12 0x11f8b8b2a749399ae45ca22a917766cf62e6ca1236f46c0408b8fae4d72fe2e0ee57ded6b52c6b9984a9668ba796ab12ec2e5335456222c931accb8f976d1)
(br 153
(br 139 (k 5 9 0x165436b45c9a254a2a5dd045ca2248d94909a28d0f61b92b1acbe5d95eb1) (br 163 (k 5 8 0xa9156d12c4a0aca58a565963290ae48ca5a87a5745) (br 193 (k 4 4 0x32d4b2ec938b92a55f6b) (br 205 (k 5 7 0x9695f8d23286a1457ac54b0b34aedec590f49d19a28a72ee1b77) (k 6 11 0x11f256bda965d98c2fd1fbd9965da967b282b2aac5268262eb2173154851915eb1b2dac5d8b965a56a59412c48cd94566cb27b5ecc52c965ed4b3d89d55941235ad24e90a336527e57ac6d7a7)))))
(br 165 (k 5 10 0xb129296a224456254c54bb1528cd445257914eb92a6bec184e94eb9a3c7c5c92d47d633d) (br 177 (k 5 8 0x2ca2e65aa4dac5ad72a2e6cb08d6a2decb0aec504b55dd1780a7a3452f45e3f2b) (br 181 (k 5 8 0x1455ca33655cc29cb15ccb486d248b8a4ae4b12a62a27e8aae4a99e88bae47952493aa6032b) (br 149 (k 6 16 0x9382e4b12a63eb2a035f87a8a9fd04b5121afa7e4fd558ab448acbc2cd2d53521515a2486f2516834714750e8a57e5a4067317) (k 5 9 0x1ec9322ecd8a3c5cd13ddec499225493aa8a7a80aac6894ebb)))))))
(br 142
(br 140
(k 6 10 0x51c51e7f3d27b2f15b6c9768fc9c2834b6c94e5dce4a2a732306894134572539671f9fa4635cb3364b894ea0ae6730b)
(br 104
(br 168 (k 5 9 0xd966485de5592a56d15945d5f9fa830d28a2658e38d2452686adb12938b2bca1761) (br 172 (k 6 10 0x27e96a4f0b216add045953254aec9fa56a3a82a1b8a296a1d14a5c6c4188e59b1d324fd454b69a29b0d5e56d486ead9) (br 144 (k 5 8 0x992f30b28b47132529631516449e165396532e2ab922a791795968abe88f2cd79638bb8da1ad9) (br 176 (k 4 9 0x664911e450d418aaca8fa16a3a5f49) (k 6 14 0xa2a968dcaca1a2a8fc9ca6b52bcada38cb4295b24997685a2a47cbb42c9fa8a8db645cac4a2abaa5a1f6518e8dc55323636f46c0fa1ae25b24994ee2b6258d14e24fd1ba6d24ba92f4b59d5369371)))))
(br 144 (k 6 13 0x12d2bc53e162930b56e828b8934b54e2bc4eaf4cb8aae41670b2c57291282958711e4752f2a5234bd2c5bab694d1c69229c8d2c4b586b6427e59c2c9d2c46597b155c9b299) (br 108 (br 134 (k 5 6 0xa1a1691d44a8972062b9b896339122c8ae227a9cdc57359) (br 92 (k 6 15 0x4e44e51f49d2bbcb22b694d125b16267a10895dd53920d0442a9b4914d5067aa4a444f453d26e271023a1575a08a750672b1) (k 5 12 0xb8a82811849118e505715450202ea9636409525e98f413091b20562dd2a2545bab6a9271))) (k 5 10 0x1154c9c431105591269e94e8114e8baca9695eb10a71861658dc4274411861658a8632e2b41)))))
(br 102
(br 140 (k 6 12 0x17e8fccd1b52c45e023c9223f9a2c4a2a5d9ec436668fa2a5dcbc5c9ae4bd9648868cd52f48e3e2cd7b0b) (br 128 (br 133 (k 5 6 0x47caf24e91ce44fd335c8b19cc8429d335ca732d) (k 6 13 0x2a49128cd129c2a49128dad99891689168b9ec272b9344f7892925354528a5d28b11549153c88b9064797e819ca3429a9195d7248cf2a4a736515b4ce8a2ccd74e8852bd7210aa745e36b1)) (br 136 (k 6 9 0xa495733615175e42eca7479622c45d962811368a45556d1097a74ab5853258b742c448a7666525218f9770d) (k 6 11 0x11f48d1b0b15c94f55b328dc5447c9d29d7246c25c9d8594e13bbf8fae53211750c398fae496d244cabd632102bd56408a74790ad14c90bac8ab54d4410ab15846597b2121a58a057254aa339))))
(br 107
(br 88
(k 6 12 0x99091a16b946e2e2e533212d44891b2ed328b92d5ac044c97e2d61a244a324c96a7290c5d72d90a5145a4a56362649339902254a512a4d10a3cab5722e4a586b44a2a1b11)
(br 104
(br 133 (k 5 13 0x95a2a26b2752d15466dec5afa8f0fa2e8a52665a56ae4938b996aac96c34b78fe8fa9f1b) (k 6 13 0x4ad1b08f20d4a21c8b23d7248821572a559895a3c912955e46d4920d32d91464291a4c9278fa4c468144fa3295a3b20d325a92abb0be9f52d5c95a5252b1511b96a2e8ca6a9088d4d55f93a4701))
(br 108 (br 76 (k 5 9 0x204910fa4e52d85a4646c046511a7112748e8a418a58d91edd) (br 82 (k 6 9 0x8111e8dc64206c2a287d8d90622d1edd0f2455274e4a207d96a728b23cc211e8528c8b1f50245e42b9) (br 90 (k 4 7 0x10238b2a168289c4fa9d236a3) (br 94 (k 4 7 0xb9504a7a3c5ca8a47a448d1164f5018ba74b3) (k 6 14 0x2863c90a8b29e1f682202a0d145ca03635662e43d2145a74a591753d414e91630a4c3ea3c2028b4eacc0de814e90652d2b5183eae51eaf07149c7d4e9664294691282869228d))))) (br 136 (k 3 4 0x2466ec0515) (br 128 (k 6 11 0xab2748d91e4ea649116b45cf64e527a0aee2d68bd04331ee3645d4f9189cd3d6b2368fd048fc5e16b9085a75324ab743c9815b53249d22b5) (k 6 9 0x25e9d24cbb123a2a370b23e8aa16455411849d9cae45861612657c2cc089e9c9fca78af8ba3e9d29f155cc841729d24c4851b1857242c2e3291))))))
(br 147
(br 92
(br 156 (k 5 9 0x217414f55d53c3e943a094ed92174548497a9e5f95e48d2f4794b33) (br 140 (k 5 7 0x133a2d947b2864fd668fd04a1a8a2bc8ca08ab32e7b2f) (br 128 (br 145 (k 3 7 0x3e91e59cf52d48543) (k 6 15 0xa18a1d948b53d4ead9418ddad330f650d335ce83594d453a6646ccbbb93322ccb2b9638f23783282ada9e99a422768a2d7454d53f58d5b9694f505332ce7b0b04ad05594d55b4fe575f)) (k 6 14 0x115266a72c43d8cb42c6587d85dc42730653514a1cbe82d92cac6945506f21ca86868af374ea505334e8758a915539622b27d3453329d416c90b57e3f21))))
(br 87 (k 6 13 0x2564aa6448e02a92c4499765888f31c91d150d6c86ea66f2ac945435528cb441ec832024a9a30b13abb3e85047b3ba5f3348d0b31cd686a3ecb14531e02908994be222a6721ee32ad) (br 72 (k 6 12 0x5693a5a97b01484b14443ca0288d6424cbd8096288aa45ea3f1913231d1b25e91d150d465a250d3356d2b4bd4e0ecb34ad7ed9) (br 62 (k 6 13 0x858f6d92f48d2d4950d9445ba4aa325ea642fcb3435b28c97a88aa44790255a1ad10506c21499d444b2446f2dd2368f11aa72cc91967196c846b646cc2da2a5) (br 57 (k 5 9 0x3453d3751911a87aa468a7a6ea3686ac465a74b51a25888332ca72cd3d465b2a5) (br 47 (k 5 6 0x17ad912a6eaa42ad524ab442a5a2b10dd2d4a723663b45b2a5) (br 42 (k 5 8 0x152d92c454ab290b453d1530d2542f51e3290301) (k 6 11 0x6c8cb80a222a5a24e45a8cd14549b35915290a1629d0b68962272a7a3c95a9ccb2cc8d98ed16ca942649d6c9965e8b11bad95290486a36264792c53a558b13654a4b))))))))
(br 92
(br 172
(br 133
(br 87 (k 5 10 0x2669ea7296a2e91e741b2689cc68ddcfb8b2026cde50d) (k 6 14 0x4ad330de27967b1b16cfaee4ad393989667cbf6f26691a727f25a9aa429cab691a977f12199a829e8d932e734f2429c9214ae924853996890a5a958fdb33f))
(br 61 (k 5 10 0xaf1339093991b645c581585416ca333d272b0a429d1399195d4e6670111ebca96a196715) (br 43 (k 5 9 0x13352d4757d236fd9b246afe248a92199a1ea3a46a1a9777) (br 25 (k 5 8 0x101454a710a9cb648aa7a4f54e4e5b259603410d945501a0e246c8fe4b54f77) (br 194 (k 0 0 0x0) (br 196 (k 3 4 0x2669ca5b41) (br 187 (k 5 11 0xcb2f6026c94e2433358d5b46d4f52d43b59214b73f41) (k 6 12 0x48d3921a4989645501559674359fd9880aac93d391b58d4356d2bc7917c1abf4124208b1943d214553d36501a0dac90a724ad212424fe676b60c96d7e839b))))))))
(br 177
(k 6 9 0x4845367247e7b0b2f6b5ab685ac490d0442d43b0cbc5d5616c9338091743e821533352d238c88fc2d2350c8fd2e42465234867345)
(br 182
(br 167 (k 5 10 0x516428f9219aa469ec2c9aa5a9ed041851590a832f12d6cac25350d2b64247e02b1) (k 6 10 0xae953335845857553682d915d2a6669ea6a91c6422e85e4ce616273c08994f54d2b52e54abb011b2367023652e45e3e2b60321))
(br 187
(k 6 10 0xbaac2d91b34126691a7b19236c095299abb012568590eb8a46a1a9721101a093253ce480a4220290ccd3d22a90ce6162730d31d7d5865e22b2115f394056230b1b52e834f)
(br 192
(br 167 (k 6 10 0x27f1f4f44e66a8a97b52d4597840cfd2f4f54b8f94d31aa69bb612b49cc36430b11721a8bd06429e8a5ac30b6255f2c6724056596c6c85a5f23) (br 87 (k 4 6 0x12f4ad735acb5a830b1a290a9323) (k 6 16 0x4050b23e28f41525012a53995ab621e732a5398d91fa5a47b32d630eb9adeb5ece1647e964b2564197959d0e5f12fb5ae64854146696ad868a2e732a63691e7c809b2919238c95f48e738b)))
(br 197 (k 6 11 0xea58d148588db9273236972a55da2c045168228b2d4ad3db0b648da1a85a5691856e82a3abe58c6d334b69f3928eb5a464ce164cc8aac2a2a730b10b4e6eab2d069f19) (br 167 (br 88 (k 5 8 0x14b4cd2329691dad5b08350cb2869668fc6c869664290d6c95e4d5234f63f0b) (br 151 (k 5 8 0x1411934e64268a830d5f42cd1fa5ab647d47a185eca6b8a970b50f0f61) (k 6 12 0x4052109cd7d175ae3651eb62e6afc7d3d60d6ba5d04a2a9a9e94145d455254b4566a464d14550199a464d5334564250517405154855b33abed86730b))) (br 87 (k 4 7 0x404999ed894bc8fa1b410f6b111e5e6d70b) (br 207 (k 5 10 0x15d25e47a3f4b0beada46a1a5c8ca02a908be4e16b7aba4f535a5a8697a4673) (k 6 12 0x25685a5e91e4d6f2574b4e448ce646d2e405525052fae88cdbc3725d7f4be9657c7f2fc8f9c88bc0519216a5c843fce7b6872f25ad1b57d6f25f4b4e7664b123959062170d23d7959d0e5f))))))))))
(br 87 (br 172 (k 5 13 0x10143408d4cc068a8892286952ad23c95147282d94068ad1152dd) (br 177 (k 6 13 0x13258d14638a5976d9625795a5492a2a94668ad104e533014851108d5060288aa491152a5b468aad202888a56c84ad15a223268d1552cb) (br 182 (k 6 11 0x992c4a5956436162c4a524458a6480aa2a94668ad11a254a329523288a0218e99295b22034554b2c20288a64d1244a9a298ead) (br 86 (k 5 13 0x274c743413985a66a191a9980a4288895a1701445524887f405a345) (br 101 (k 5 10 0x10b10d37519505b290a2211a5accc3ea3f2b8086c8ea992d4a52547f405a345) (k 6 13 0x28aa915663a1a52454976dd404b5a96258b63d9c68a5143b2445fbb8913bb44a285da5697d15a28313242c4adb25da034568a3c58880d14b142da295)))))) (k 6 12 0xcb4445d92288aa4b1344505712369c8f28cd8499d44a6a73212c5ba59824ac2889f4991d4911238881aa6a35a2d9))))))))
(br 94
(br 92
(br 139
(br 152 (k 6 14 0x21c934accb2ac28f3958a5a90897abe5fd4d438a957486028fa668b22a80a668f8cc9ea5a8a9014570251533246df6713918f1595b3621ef6b592344d962452155e4c4e589589655b6028aa3ecd) (br 128 (k 5 11 0x5b48b246c0ad635e7f4f58c52f2eb59939fd644fe7290b342bd5935d4353e729ea6aa5a7f13) (br 140 (k 5 8 0x1213dad645b644bdaec5a7eb3c2c52ccd90c7d33) (br 144 (k 5 12 0x1fa2a3eaef612eed5d9c8a9b3434cc66c7ca1a3f9122a6ca1699a3edd14b3363e6ca676d) (k 6 10 0x4998489274bcb166bc2cd9b08bf0bec9ace6696449956d70f29fd0d6339312274d90d7b0a570b4ce7341)))))
(br 133
(br 153 (k 5 10 0x8096290df4202ab31d1e43a2ccd11ebb99663b236714f47a7e66a5e3f95eb3202a4a8259) (br 160 (k 6 11 0x7d0e24f50109242b64fa1f48b9314c6baf28f984c8d9c28caf498fe308619a94ac88a65f11fc891f2cc7e8b) (k 6 12 0x11940440922908938097d59c4b6c977448d725c8f45921404b12287d29845ce4c34f13d8ca9253e0222ccd9c8b119b215249cc06f299)))
(br 85
(k 6 11 0x23c24c62a09020973fcc52130c544862a89069a78c24598954e66a088b4cd412b82b9f5411bc8b3f9335048b28c3349c042168245842a1e66b1)
(br 145
(br 76 (k 5 8 0x448c26a48b3d91948539a988da427fb2c04909332bd2f9cac51f) (br 174 (k 4 6 0x1714e49e9779aa5a4ce724e6eb01) (br 167 (k 4 8 0x52e631f274b1484589355a5654c6eb012ead9) (br 153 (k 6 16 0x10f3781eebb4ec7a8f5306f51ea7bf1473db7e211214c6a6df9148093a6c9a46753d98a422746180a3e6cddc479b2b5d9498a3e59ac52f) (k 2 3 0x15b24c7f)))))
(br 151
(br 149 (k 3 4 0x3655d4e541) (br 101 (k 4 9 0x98a7290932aec554147d33) (k 6 11 0x26663d3c8aa7a3668646626486676b27290a66a7a835b15da3a668fd2c45a8299a968f933506b62b266a7893a59335054f18eb63b26236686899419992159d4335eb65b)))
(br 175
(k 5 8 0x15d5ac87a3635d628e865a374f27265d055da9a4c46caed4d267b)
(br 73 (br 181 (k 5 9 0xfa4c9253329f6729f7d2670f1ae8b29e43e3b47) (br 193 (k 5 7 0x991bcc5a8f332a6cb266a3d2c61d0f49ea6a5d6d1b) (br 199 (k 5 7 0x4ac572c51d236a2b0e46ccb8c98b26c6389926d1f4fad9af53) (br 205 (k 6 10 0x52a6b415748fa648b21e45cccaca6ba7179465326453932e82999165716743e822fd16ae89b32d1ba7a6747) (br 211 (k 5 12 0x59c9995dad5f48b43c999eca7a66b11674d5592cf47a08fa59d32ae857d9e668791f43d1753) (br 217 (k 5 9 0x32265a734122c8dd3cc891687ccc43e66458cba0a9e22d628da1cb3a1e45a9e43e6747) (k 6 12 0x4c52113da0915ae98b56e9e22d0f99d64ae95ba7df44e96235cae4ccb143cd451682a79434cc7d265795754fb395d53efa53cbf45a1f47))))))) (k 6 11 0x26caf25c99061348f62289a1fcaf0109287a244c66645a7446c7bb3afa4b61e4854b4b53345b644dab695a363d916b1))))))))
(br 108
(br 89 (k 4 5 0x13d21644e5e91c6485848a764701) (br 110 (k 6 10 0x2c52128a49ec28125e49a1624e66298de45a3ca0a668bc6c45d5e505212048f0813e9ad4a24ca315d36c7) (k 6 12 0xd72c248a8247881245121f4e33d2262d64e578932fc972ec2462ea7a82298deaf17e4ead5af1908f0d2ac9229d2ecb56bc0424e32809191ae89c06469b)))
(br 128 (br 102 (k 5 10 0x2a445d0b4e95e5592258b5c10e2ba751b9984e9535346e2ebf09d22d0b44962b3) (br 152 (k 5 9 0x12335d17112a4a72cc952ab16623d9310e8b4d8fa2cd224e5af5315934a929c962c7) (br 107 (br 88 (k 3 3 0x141272b518e99) (k 6 11 0x4642bcb53e8ab390ab2d4af2ccfa2bc97274828911646e2e2acaf275026913a1a512711162ad5f48d0b9385d1c4c22ac9b2cd0a4ba44302379229d31e464fd1b8b926274b32be1699)) (k 6 15 0x11e6395e2eecd963334fd3d11a58cd52ba3abe1324e956b332cdd8592d4e6462fd3f8bc4c54c6051934ab248a74c746e4623c8b0914792ead08f25d1287962b332d562ccdd32e1727)))) (br 88 (k 5 12 0x2ad121949d584ab4d967314f444849933214e53d4c5ae2464e89936ad1416ba4e57a22dd) (k 6 12 0x2748a93a23c9b454b3376c22768224c9d4888fa24bb4549d888274bb51dae65c64448c28aab642991768a89d4557e2251556856996931970b2ec989571517e32a7632a9)))))
(br 85
(br 136
(br 138
(k 5 12 0x3990e4db2ac5b34a52624d9baaf2638119a54d644c912528996248968962548a997c9cd7)
(br 128 (br 139 (k 5 10 0xd719a6e9a26babc5f5fc9c95e7f26698cfc99a96df) (br 145 (k 4 6 0x10f26687ade8f1fc5898eaf) (br 169 (k 5 10 0x2d5be3367eb78cd8798f2710f93cac2d5be47a7eb7cc493a62d7) (br 193 (k 4 7 0x1274b53125a98ccd5b44c96ac347) (br 199 (k 4 8 0x57a329aa676b56d1324f2b) (br 205 (k 4 5 0x35c899ae3f1ae8995c5788f899af47) (k 6 9 0xdf2269994195efc2be6695a266f27e99ab649e5689a1c98ab2899ae44e8ab0d1c89a5644d2ba3ecc95a62465394c6ca4c4d749d6249d5951498abcd7a0b13a7))))))) (k 6 13 0x5153144c869ba226d12266bab4dda3ab6b10b5539ba2b4569ba63966a74c8cb44913132cd6895215ed1136ad375620ad5a99663c9caf49ccc5694e23c3354e99224b511ead68889374ad58952bb)))
(br 128
(br 87
(br 133 (k 5 8 0x992d4aa99ad11965a962892548f326586fa6767a96a9a66ae490a46a7a4ed7) (br 145 (k 5 9 0xa6ae4cd31c115725a9ba66d941eaea9398e7b19a5a9a263ac48d) (br 139 (k 5 10 0x49a8e5da8735287214c41ecb12366a98c4ca299a898d68aa632b226668b911acba2a6333) (br 187 (k 5 9 0x13131e2b334650f0c799c9c8ca4e1dd0c6891e65a8f2b) (br 193 (k 4 6 0x774fd3352d1321e96a42c7a8347) (br 199 (k 5 7 0x27e3b8cd29b4599a9f6b24f2b14758aca4697713) (k 6 9 0x9598e8124c58893b2a826f2566e996872ea43d755884646a834728249ca0d9da3b5a7ebd98fa71334092622627d3895a5a878f5755068e4cd0f9b)))))))
(br 101
(k 6 9 0x21ca731c2a626669726b9bc89813a1cb35c8a7668b9b79fc6b8fe53a8f0f1364c52d26293aa4d166899335aedf)
(br 150
(br 133 (k 5 10 0x16f133b7afe9fc4c5153d5fecea5a7f2733447b5cdf) (br 163 (k 4 4 0x14f173452dea2cc46fa7ed7) (br 187 (k 5 10 0x16f35cc767d4f5fca79fc4798e6bc3cdf21ea78fe6b98f23) (br 193 (k 4 6 0x8f2cd3f31cdf0b34798f23) (br 199 (k 4 4 0x3336529e6bd046ba4e31e9f23) (k 6 12 0xb15a54913148572bcb32b4d9449d4fc4cd42a64e8aa374106f1fc8f1a7b7e7e26596626ba4e1fefe2e4c7a7c8c6b87f484dfd38c723c7f37cae1a26697659a3c7f37d0f9b))))))
(br 164 (br 73 (k 1 1 0xd7) (k 6 16 0x28e858be47a1e91a7f135654f216bbaa7452569c939918eecd29a66cc49899a4d1ae988bb6696c44d4f589766b99a85)) (k 6 11 0x1bc439ae5f37c7f1624c84928c7f5c9ba4e59a31cbb1454792ebf8fe54d234869eb91733113f5ca1e639626eb5d2765)))))
(br 104
(br 133
(br 164 (k 5 13 0x22a8fa794fbcace59ae45365aaca829aa3295a9e8aa36d70a999a968a9679fc4c95a7f1d) (br 140 (k 5 12 0x6697289ccd1b4555152c56a47471ae99a3b411272f15e49a3b3f) (br 160 (k 5 8 0xaf2ae3b99657c9c49a5eb299657d3c6391bab9599689957b5c93a7e95a5b1d) (k 6 12 0x2bc45d7244d35654b55511d2668ee653226699bc9354552d4751354d4571121a7a2769312bcad223a932bccb4b6436123a86828cad5c98e931bf2d32c4cabe4359))))
(br 138 (br 164 (k 5 9 0x2c58959541282b2d3c5be571d4c421d71b7ac263ddc8ea6353) (k 6 10 0x93a3a98ae4b131c4c9125c9524768298889a645d8cabc2ce6a9392747642a88b94768222662cb152265692a6a2296b9225472a6632d)) (br 93 (br 87 (k 6 14 0xeab91a4812a4992244a92e448f64cac4449338d10d99e0c449624cde48cdbc4cd2a449624cd336508123a449752ab099a58899a543b44d3351) (k 5 9 0x8fa688f5693221cdf23e92691339696c8e891a8e8f25d7251dae9318f10e93cfd1e3f8be77)) (br 88 (br 153 (k 3 3 0x12a33532af) (k 6 12 0x29e89a3b4958496952a4cc456d049684ca92d74984ca548957d442e4ad348ee4984ca24b957de443e92b08ada08af4b48ed26a36f262a093fa4857a648926349a8d94349233b91d2e5275b)) (k 6 9 0x4c44ac9cad12747a5e23ca32655e3fae4cb31c9998e4cc4cb35963b8899689332eca1dccd31c8ea1acbad919226a2a7)))))
(br 140
(br 84 (k 4 6 0xbb1315da2ab90894555e6fb2cb3) (br 72 (k 5 8 0x14e44ae417c6bc2d335c98e931a442c895c9ba5293aaf) (br 68 (k 5 10 0x2052115e6593329d150bb47a5e932bccb9086e996811355d176c255caf32e62b9) (br 64 (k 5 12 0x2d4998fe51818cea19a3c8b17c7f498a72ec42b42752833dab93d0bf0b0fb1557996b9) (k 6 12 0x14a5d95a5a99a6113d49d154ccc2b927a93a67710b50fe5aae4c36119a6b95e2ca3ac2cc6acabb13256c5447a9d7321032c8530ae49d2b431a0899d0431b88b9909e48a9762954f31)))))
(br 144
(br 76 (k 5 9 0x53a5449ab42bd7651d624fc7f12696a3caf85849cfaa6a3aa0abe2a49c3ea82af29e66b9) (br 72 (k 3 5 0x2bc499629995eb9) (br 92 (br 138 (k 4 6 0x124a32b49fd2450672baa9aaf0fecb) (k 6 14 0x14127e9791657a2ebb29247926a7030ab54d4e44514e820ea66d3cfa53d2f24d2d45896a928f35caf5a87f35caf8b90d23c5353c2c52ccd2b293aed1e97a7e3f8cd5d53957845a4d4f33)) (k 4 7 0x19a8ed242edae53936931132d08914d2aaf))))
(br 84 (k 4 5 0x2828a91515ebb98922b9) (br 152 (br 72 (k 4 7 0x10ab9a9296a66a711224d332bd72b1) (br 88 (k 6 10 0x45d765ab5ccd26c44a9c2250ac0ae63b88951d3948e5ab3147a7a8217d2f4fe2e5397622f2d4f4cd2b62a17d0f99ae426c8925572af) (k 6 10 0x59c8b43c30902228610c5271516a9994a408be66916bb0451fd0f429121c94a21e851099343d02a7))) (br 88 (k 5 8 0x7f09a49e5a35d27669ba550a3c7b4249d2625a478919ab09bb35) (k 6 11 0x4d55bb8c2cbb29ed2ccd151969687f24d1529f033d14f858a76967a99c3409b3d4b4cd476160b6bda062b6111da38615956185a661862a29c8341)))))))))
(br 76
(br 88
(br 92
(br 128 (k 5 7 0x2bc4990a57a3e9d0ca48d39429233acb44b94ead) (br 104 (k 5 9 0x28bb115b991678119a1a55a3363b21149569bb6919a6ed842423d1255a428ea6ea3b41) (k 6 13 0xad4b43d4740f65a2a8ea66a3a4ede58511f4e99b612bea795e2cb1d274ad9e89d336c224dbb390af42ef29793fa7a662b54d1d49d12a4ec74cd90d245e549568aa3aa3a4ea7341)))
(br 78
(k 2 3 0xb3374d9)
(br 99
(k 6 9 0x4695ad71ae4695a411015994e550953695a6904ab5da253a7b1d0ee8e91a9e91f24c534a94eaf15a91)
(br 141
(k 4 10 0xd940539918b325e168bb5d2744ccd)
(br 43 (k 5 11 0x4ad6649976d72449b2026cc4d1d15a689bacd22f61) (br 36 (k 5 10 0x19a8920d3d404579269526c3b9beb304ab455e4db74ad) (br 29 (k 5 14 0x14513d2b4dda2875b68aa34b5c9126c85c4c2bd4168a7a6ec74cd0d1a29ba8e99b61) (br 176 (k 4 7 0xd728ab308da2b4468a829ca7b1d374cd) (br 183 (k 5 10 0x24e8a2a8d2d724453abca4a726ca23130a4d154168c74539126eaaaa4a72cd) (br 190 (k 5 8 0x6899a569bb230dd40647530e72f096b5d1d6896a93) (br 197 (k 5 12 0x2bcb32d4cd0ca9691a8eaaa9e95a6e99b45222475261117642d176ba4e8e99a1f) (k 6 13 0x7b579263490ed120256aec6ba3a4859a938af26c91328d92465395122d268bb443652a809064d96656aecb515a6eb368a2449b44d1d12345e8ad11064d96656aecb53373273))))))))))))
(br 136 (k 5 10 0x14e449763e8a74e99b191666698ed128a63ab45795add) (br 108 (k 6 10 0x32c8f29d5e63a0451692208c24f52d31ca740a540faa6c849d186925447b1764e96a819ea244091b598cb14c91a26b323ca763b4431c8f57952dd) (br 104 (k 6 11 0x1725787563a4c3aa9c66921466f30b0eba11214b61699a3f8d15e47856c2c5724c47a9d8e1ad6751047abe163d90e8b8c723a56ae527151664b55d534dd1757289) (br 144 (k 5 11 0x568fb6d3345b4b6a1e316054922a999c52643d96292ad1754d2763e0493eada56de456e365ab9) (br 84 (k 2 3 0x9132cdd) (br 140 (k 6 14 0x2bcc72d4638513753a23c835102bcd75996a9d23c65b1c93a89c42e4ad2bcbb5acb51c5264d51d4f456ce533859394d53d4ce2e97d045a891c7d2f65856b2cc72d55e42a046696a91) (k 4 7 0x23a38a4ccb214bc93a99a2a6ed0481))))))))
(br 73
(br 88
(br 92
(br 83 (k 6 13 0x1a2528caa1a4ead21428a68a92ad3752790849e42ada090a80c7c568d142c3417f26b58811849121455295164da1f31) (br 104 (k 6 9 0x1943894a4d0e32d434dd05a33a3a951aea0a4e0f461989414c49a86a144294550452c85316ba02ad) (br 69 (k 5 9 0x5f3648510d4285f4e92a871dc7f0e23bb1c938911c527568aa4a895154dd3d93331d0f3650abf) (br 139 (k 6 9 0x5151d35d312721c4ada291b26e9e5ac42aee63670909c53a2a92a405395688ba92629ca02476168d97793) (k 6 14 0x10a51c2c9b0711366f4bc56c2f264bd0bb38d91bd2f2fa1e0dd4f6c3530d88519ca32b4520bf5690b388cf6727297ea50f1b8ad3745515a51a748b412f26e92b93a8a5ad4743e6333)))))
(br 107 (br 111 (k 3 5 0x85a934515b5fd4c9d) (br 104 (k 6 16 0x34a3a121444e22d1a4da2291a4a9465290ad90e24690a419e41ec8d15e8a40a1a3494a8912d2351d63a8b49) (k 4 8 0x15a2290abb31c8b97663984418ee5f9bd4f))) (br 142 (k 4 7 0x71272539529537446c871e6926c952d1) (br 147 (k 5 9 0x203534bcc72223890a9ca5e6cafc5290a6f92d364a957b44ad) (br 152 (k 6 11 0xa331c3d8964cd235aca9a66df4d91626d76272af2729b24656bf14a5d936ad0895252d2a50d5790ed1) (k 6 16 0x10b26cdd18e585112d44d1b50d1b2a568a0214ad16e9390e69c8f65dabc57b7d7e3455a14ad129cbf439222fcbb2b53745))))))
(br 84
(k 5 13 0x15399cc4308e3410851c4894551ed145c8b25c6f936b50a34ba22cb2ecaf)
(br 108
(br 72 (k 0 0 0x0) (br 93 (k 3 5 0xa08a2b951511) (br 87 (k 2 3 0x4a94ec7) (k 6 15 0x11d45c184a6c5d3322ca79082210a9c9f54d0f51d3743192a539768208996b1abeaba6ed857553449e825063a90a325d2b285688a09753928ae42e51b3e8d64842e86ad14449b47844a3ccb538feb5))))
(br 72
(k 3 5 0x47da2bf2b4b5)
(br 136 (k 3 4 0x29d5b51d15) (br 68 (k 6 11 0x43c9e31917311c41eee21c8d20892a458e32110e5f94e4550b399166595e47ca742d6ad1159908e319) (br 60 (k 5 8 0x9cd0571044174671ecc33113343ca7988c4b0c84638c671) (br 92 (br 104 (k 6 11 0x13158521506f2484ea4871b1f2b2a48e2428c23a893c871b0b141bc941c68eb330712b4724c519c58712150f15) (br 144 (k 6 14 0x7d4cc6f2d4a729a535392e939caa5a5652f5c6c21f4694555a6125a12a61568444e45d4b55b51e8253a668a85d51f42049334546f34ae271) (br 24 (k 4 9 0x5112f8b96a1b14e6cf5366e6653a1f31) (k 6 12 0x139127454c2c0896c2d4729d334567341273710441a4929c89fc7ca72ed47454b39173343cc247ca74f487ccc23310614c4c65c5311d88ad053128249184b271)))) (k 5 11 0x12a538e2c716a8f14f4546c2371f4cd155fa162fd5e1756a56c6499a1759)))))))))
(br 70
(br 88 (br 133 (k 4 7 0xa94e490d24449531f214af1a2d9) (br 139 (k 6 9 0x2b4310ce569dc8520229531888ee21d0d57a24374cd8890d5790a96ce48692a689baa91a24aa1ad9) (br 145 (k 6 12 0x1014e440ade4ea1a63c4422c9b1be872688c3450126c7c4d98e7721a809a254a728508744952af21a6e9a252922d9) (k 5 8 0x1ae57d2c8acac8b18e26a3e429b2579ec399334ad5b8693a364599cd1b2768e87)))) (k 5 9 0x11527553110a9226163f94953b4414e815251b5d8a7639a23456ad9))
(br 67
(br 88
(br 133
(k 5 9 0xd110d51976599dc28d015c9a32d14968a146892e254a925c855d886ae4d137546d9172af)
(br 151
(k 6 13 0x71214262b9435a28ba825a9ec5c94610ab915c735994e3652dcda2c989ae4447b598d6266a3a62b929d174b0a72fd55458d75b22aa49415267b2b1b234a225794145d2e5493a2750abb)
(br 139
(br 108 (k 4 6 0x176591a25397e6b434d7) (k 6 16 0x5f85dcc50d5c9ae68a1429599988b26ba8a8da1ab0aa2a08b0d45a290cb4988f62049d3592386abc9699a6e9338693b11))
(br 169 (k 5 9 0xbdcccd12d49153c95abcdf0dd9c8e23450a4755535db28886b1ed5f47) (br 175 (k 5 8 0x599366f37c9ac4c505724ecac59c6c3b90a5150d6896aa79bf23) (br 181 (k 6 13 0xa957a5a889b3450a53893344d0f42ae46fa746cc6c6259d5365a1893d4cdb2888ee578af3d86bae51b428dd35c9d46dbf23) (br 187 (k 5 9 0xa59362bd763dae5611be3da74539bf1b08dace6644485435a22cca3214afa789d46dbf23) (br 199 (k 5 8 0x88cac6bb36b38d6319671b051d150d6890f2fcaf9995ba79bf23) (br 205 (k 5 7 0x1b345226a7a66b91be9d1bf1b26621481435a25a9bf23) (k 6 10 0x95d156f1cc95976b916a6fc6c5c93a4fcdfa5a26958d98d92cad9165d8e62ed724ea36632664e8b38d9ec46c8795eb9236b399873205112150d6894b26d5b46e9e22c9d46dbf23))))))))))
(br 108 (br 93 (k 4 8 0xa08a24fc5d32e42b94446597242a051b) (br 87 (k 3 5 0x1f5024eb2cb3) (k 6 13 0x8f46c42902bc85fc59ae46d1e22c7d0c4510fe4590ad15988b1ed2e2cd234dae48ba9c42c8e9bc5f1672f5c94ecb16148572a4881485118c8b9268612a481445122cc40a8ca723da2b5))) (k 6 13 0x28298a42505710c4712052d1764ecc50a2669d2242d57e1f89e2faec8c8be25c6137c2d96b924454c445c8cb152a490247abe162045065a65ae62ad1)))
(br 64
(br 88
(br 133 (k 5 12 0x8f8b26b85862f1f4b4af90901a0ae4a91ae5395a42a5b392a2d1042d05395852d435726e9a2d9) (br 139 (br 61 (k 5 10 0xdd344950774d89b2e55e26dae26e276715e4d97c4492a4d9a256d44579764bb348b) (br 55 (k 6 10 0xaf29ca30a725f2651acf2b0832bca7958ec5192e8b1ba19a7114cad5c8dd09a710fd6114d0d2e57e9b1b31b) (br 31 (k 4 7 0x2fc9718e6f97e8b0c6bb46c9b) (br 25 (k 4 11 0x51916b5a968d976b90dd4bb34d726caf) (k 6 13 0x6397e6fc8c5c99a6b9375317e6fdac28c5329e561aed628c7f37cdd29cbf458d75da366306395ad68d8975d9360f1b289a9e2ee628e85f5c897669ae2ed5e4d86c5f885539765793627))))) (br 61 (k 5 10 0x22c38b44b52a4172af33666224852b5114c5016896a375bf23) (k 6 12 0x1464bd2ca9ad66896b2b22c2ecaf6891646dbe25ca32bca795a9b3785cd3c889b2a8a02d14e5332d49cb7c9614595a365d916d1176df2d4af23))))
(br 133 (k 5 10 0x65c64890d196921504d18f996b92443f86ed854d4e4855c95e5ab64a9) (br 145 (k 4 9 0x8c8ea68ae44e47f35d725796ad91229d152bb) (br 61 (k 5 9 0x2e4a91531509728c51c5d725a8cb57b648b97e4b95e889526faec549229d) (br 55 (k 5 9 0xb9244a93644e9a44e9b2348d92a76632d1bc18c7411b31d13a256b92a4b519651abdb32f) (k 6 10 0x36495cbd1b13a6c94f530d3410851c5726892254c7447ccb5ca2248851afc6737d5229c5f1fdb25705f5ca22489a26c8fc2665d9a48532d72889222ecb52bdb24b))))))
(br 61
(br 88
(br 133 (k 5 10 0xb324447d724cd66689ae51b1c44e2e9737c5c9a2af) (br 151 (k 6 12 0xbf0d9214af4c572474b92bd8e86b44486d6d0913276229ac5c4c53943696add045793a2bc9149d8f330c74a9a2b5) (br 163 (k 5 9 0x43d72a2a36d1236df4cc4492a52c57d4ce61cedeb0857d9ccd22d722e4ad4ea3717) (br 145 (k 6 11 0x7f2729093946e029e9b21773152d114063f1712a4591f4b9314d58e2949757b448f8fe8797e57a4e66ccc46d124aa0268ad45792e4a91f2bce64ea36df) (k 5 9 0x11f2bcd912d989b290a036b0d9528a53366689a37a115e96a3f351a26e99a6ba2711)))))
(br 133 (k 5 11 0x4646137412f172d533908458de4112e61a089738ae491172a90acacc8323caf6ba3a66a26d1) (br 145 (k 5 8 0x2231f4f4bb484274bb98a42b91174ce4288922d928a88a622bdb2d1) (br 163 (k 4 9 0x2a44eb64d107e378fe22d2e5fa1eb923d1b) (br 169 (k 4 6 0x2e4489fc4bd72889229d28a93a222be2ed9) (br 175 (k 4 7 0x3651f1fcbb56c8ac4d1b) (br 181 (k 4 8 0x3651d11356d336ca7a31e2a2a5772f) (br 187 (k 4 7 0x1b33346d4b50d1f196898d945696365772f) (k 6 11 0x4459527b351a37d266b9ac6a1a374123f1d1338f896ae62a9e8af11f15d33a5b1c4b95e99b2d5b6c890a62b92a5772f2368991f8e898d2d2723f632c666a4f5b11f134ce5f83)))))))))
(br 133
(br 88
(br 55 (k 6 9 0x29cb335c51abc969ae8fa922e55f011bea48b52e63e35d1d968b957c8429cdf449524a94631d16d11a26e8976b95ed9) (br 31 (k 4 6 0xb32bca715e4b94e25ca7be92c809ba5c9a335) (br 25 (k 5 7 0x46c899ae57cd46fc8c68a3e429b257a944b9ae6f8df28d5e4b) (br 19 (k 4 5 0x31cd723e42a9c6894e5cabc6b95ed9) (br 13 (k 5 9 0xd71a2aba3e4295e6ca946fc8c539be146af47cdfbb8dfaf8d13665e4b) (k 6 9 0x3355122c6fc8c669ae5c95e42cd468a3e4295e6ca9447c8e9af2d2be4215ea722cdf2d6021665da24a322c53a55a228caf374d725db24b))))))
(br 84 (k 3 7 0x4e9a247abcdf25cb9) (br 108 (k 5 13 0x11228922b3344dd35c18d1e42a5c4a8a0a6668a3d72c712ecb068acd1eb52ec4e91eaf) (k 6 13 0x1391964b6734113a30a2a3a97615ab09f5178fa5a65c8457847abccb8c84ab1c8f46e9229d72d10e2909e44354923d5e485729c92132e32891a1a48b24495146e3291))))
(br 139
(br 88
(br 55 (k 6 13 0xc718e4b94e3395a51cac6b8a329cd74b0af29e563b086a66b9638ee3f9ba6f97e31d468b0e62b87315d7e5aac2254dd28cad4ea1a244a329c7f1a4772fc51abd729b121969b31b) (br 31 (k 5 9 0x4d9161b25b3551c549726cdac332d635e235314e359165da3663) (br 25 (k 6 9 0x54d1b10a3ba3e6cc8c5ca3644ccd35caf9198c4865a429b257dac4ccc78fa5a57cd42b5553468ab08af8698f11) (br 19 (k 4 8 0x8b26cbb31c7f136bf37c294d75f94e2ed5e63) (br 13 (k 6 10 0x8b20c792466914a853656b1ae57842cb51f2bcd9528af484d9406d66323e9695f352626695e6b93711) (br 7 (k 4 6 0x4dc8c4d8ce6fdac528a55da3635a2263) (k 6 12 0xfe5f9bf6b23e6397e6fc8ca3ad66ca226b9375311b2ed9a45aa24048b0ec6baec6b46e4615f23b586b22d1b9a92d34521042976b9989a254c7caf3654a52c8b2ee2263)))))))
(br 43 (k 5 12 0x2ed9628a8aa7e99cc541197218fae4454bb5f9bea922a8fb4431c7f22ca75c9525a8b946d76d9) (br 37 (k 5 9 0xd9172889226c9a45ca22489b39b0d2889226cd4c4b572689b32f11f36572489a31d) (k 6 12 0x8fa5a65ae4912a4d911f5c952688d1448b9444a98a8b96c976691315ca424893d48551245b268c746591695ad6244d11aed931cbc2a4d9a98d21735397ad69186c9a46c9a248c74c63f))))
(br 145
(br 88 (br 43 (k 5 10 0x891dc3fa2c9399b33236df1011dd364e9226f98e45946b5) (br 37 (k 5 10 0x1464492a45b448dd3d33236df08da5caf306c7a78972b49522ca36896a2ccaf46e6646dbe6f) (br 25 (k 5 11 0x31c46cdf4f0b91cd1b4b97e6395ed118f332d4df) (br 19 (k 4 7 0x31cbf2bc549225f9464d89b37d5e6f) (br 13 (k 5 8 0x4b94657b454f4cc8db7c25cdf458c735cafa58af4d8b595a366f) (k 6 14 0x1124ab454f0fe6e97e8b0bb39aa68db7c28da23f8b328d472fcdf47d331fd1616a9d15a51c34d625ca38d88fa8f4f4ccb54d9bc998a3224956896a0febb46dbe0f)))))) (k 5 9 0x989528c8d74657289111549729d1315c9233d18e3f9725496a57b64bb))
(br 88 (k 6 9 0x539ae638cd35d6653d3310a56a9c774b1772bcd7a588ad3d331ddec2b8d6998915f9464b8c7a5a2c47513538c7435a2a096b2b) (k 5 12 0xd90d91ac9db58fe4b94663a2c5c89731d174b11547ca636a7b2b0974ccbf5c8a763a1acb)))))))))))))))))
  · exact (br 145
(br 133
(br 156 (k 5 9 0x3346799a8ec64a92c44f55abcb04c90a12ae322eccd58982d7) (br 140 (k 5 9 0x63cd54752413abd9aa8632d9e6ad151b1a2658dd324bd32d9b33) (br 144 (k 6 14 0xd72bc52daf6d1a23e912649971d068da2af2f4a1a79ba5454d564dd1a3498e85e942ab31e3baedaf430d732e925b5595250d292dda1d146ba9ea2cd43259b332b2a78aad4d995f66a375555668b27) (k 5 10 0x1aa63a6b2d53d3302c4bb6ba26c746d3368d2545))))
(br 143
(br 140 (k 5 8 0x2049d31d1d15e66a3acf23a993242ec93a2a3a66ab6d5) (k 6 15 0x2d5125152d4d4a958992678d75d85468a96a6b495fd664d59619ab1326d2d1304599964894264953355522a4a3324cb3fa6b310b332cbb4ed523346eceea311))
(br 103
(br 101 (k 6 15 0x8d9114654b4b5354e53d57c9c2cb194d4609528d57d144e90d2ac9d57cc457c744e90f1318217b2750855b45393055227c339a8a94e4c146a22a511d68935326629c86ea7d9b596227d) (br 89 (k 6 9 0x49caf0bb579392ee271909f6695e5292311222a9aa48ea4e2949198a7228622b10a9528919392d8e88b2ed4b578bb1ae26d1) (br 86 (k 5 9 0x304588d6a30549f48789886a34d55794abb46c42a924e4c14659a3454aab) (br 80 (k 5 10 0x8393ce449d568d9265dc851108ca4eaf4c4a555a36898af23576d1) (k 6 13 0xcd475568997a5db245591651ac49c962a915e63a96ad9494b4206329a952624d53e860aa512af15e8cc45568d8498653752a41abd761ac93aee26d1)))))
(br 93
(br 153
(k 6 12 0x32c9ca329a8d198c5092a9f32cb3938ab2049d68ccb2ccd59d85597a8552cb198abca30c7c851193a8a163272a662a5)
(br 158
(k 5 10 0x5155d5ed690b32b562509529acc4c95245e9926aa3719)
(br 173
(k 5 8 0x14546d0d14286a9256a9452a333b1926395a689ab13222236869aa7f9088da352149da2d7)
(br 178
(k 5 9 0x50c4e632a1abc2bda250a226088d49d626494552d2d49dab51)
(br 183 (k 5 8 0x68a228cd4454a6a2a5194d55e43cc4689bb1d19313) (br 188 (k 6 11 0x1212c4b6a86af152a52bed708d27d5e6b8a98e8c1474a95286898298d149d31d37589922bca4b5dab51) (br 193 (k 4 9 0x35c27cb1296fa4b5aa86a6e4b62751) (br 198 (k 5 11 0xa1c848ec64304a13755e6b86eaa4995a4c74dd622c4a94454a649194355520d37475ab51) (br 203 (k 5 9 0x294870d5afa32a1b5c6b93144cc74dd621bb11163213054a6485898288b5dab51) (br 208 (k 5 8 0x8ec6457aa55f09f579ae8e898d14c74dd6249d1d1cc7d6a99351) (br 168 (k 6 16 0x46abcbbb5c63c7493a3a15abad2555305114c68a4e91d63a6eb11424e87d2548f285566396665a7c58902aca725256d88932444dd54982a51219bb2428a90a4ed12cd5e569494c5212c511305aed5) (k 5 7 0xd5324a51ae3255e52a24294d7af9524dd1ba1ac49d))))))))))))
(br 88 (br 137 (k 6 10 0x13b096b78d74b0c9a89ec17e4f966639a293a8a2c345394449db1cc9a8a8c1174531da29e9829ca235b) (br 89 (k 6 14 0x2daa4d442a68e1c4fec6b06b2adecd49c335a24ac746898eb7a94a4a224aa44689392a59a48ccd3d) (br 141 (k 0 0 0x0) (br 73 (k 4 6 0xd72f4c71ba5095a488a198d27235aeab) (br 69 (k 4 8 0x344bd31c3351db7a8e3faac6692252d6d3d) (k 6 13 0x50c9bced5b1a26b9ac4754f4ed0f4b686b68a123a6691ad119a48ab4dda888d1fca92a727ad850a62af24456b36664c5499eaac689ae508dd11aa115246b45567b)))))) (br 153 (k 6 12 0xdd2325e9aaa1264559aa5994aa91274ed5624eab4ed7e8d8af29596c9276aca2260a7264a42157192a4cb9885e92a6aacc639564eb2e4e2a6ab28c65a950e354bd4ec31a4eab28d5e93) (k 3 5 0x5ea84912a4489bac9)))))))
(br 133
(br 104
(br 85 (br 147 (k 6 12 0x14153c9dacaab99657d4c9da5a6328265a5a9fa0c54d6146e6a2a68296a7e9310d234a91fd264ed2d504e63196755d4152ee79327e9daae3195e96907832b2a0a9a54e6a505718aa1b33) (br 142 (k 5 7 0x524a495f4132c4fe92b0a828cceca4b0641946525414fe872d) (k 6 13 0x12106327d3f99a83194d4525518aa5a505018da333b014359575551c93b2bcbb3315f358ca022b28ca84a7933a3b2c4ceb32d90b348ca2e8da7631c7320c5ab169dd0e5ad7))) (br 106 (k 5 9 0x16a37abcd731c899272d5ae24d5ebb2429fa26999ec968bb99a0c90a4e8b) (k 6 13 0x12744caf06947526d7202cd15a164cb6095e2bca34c88e9aec75851b23c99a48b52c51254a944352d579214b48ccee3a32d212ee4e146c754e26c914152d2d4ce4e4b5278ea26cf)))
(br 100
(br 110 (k 4 6 0x46ccd47d1d1334fe4e8ec84528b14863b49) (br 80 (k 6 11 0x1398ca66292c728cd596c4d21090a4d4a48c9caf0a641946cd099abcbb9d94a908a9ce64e4ce26cb) (k 6 11 0x5e95f3d26a8f8711f4918e9358995f4919a99a3696a930d099c9d1d86951434afa4c8451a762ad9a584d58984798e86ce63b190713067a1c69290a324e51f4849cc9e1acb)))
(br 128
(br 106
(k 5 9 0x17713335172771b27f1f48456d611773d5549ed46b2c4a4327)
(br 103
(k 6 13 0x4e4a912152d414e443a98e654d455850727053d0d935ce8ab1ab2938e628556af136b098e539962bc4e68ab0b2e4e8ba331323229e5a4b64ecd)
(br 88
(k 6 11 0x11cab14e459768d8ca2bd56c128cb50a789a4e4888ba3e932adaec72d226d2d2be723489b4b4f254853ce4892a54615a53ce5692a556cd)
(br 79
(k 5 12 0x1746f93b04912bc509524887940b34d72d4c72ec0f2c1acb122ecc19ca9244952a5)
(br 102 (k 5 9 0xaf304a92724293993a5a4e62e4e6422ab334fd214e632ab03c942cb559828d) (br 99 (br 82 (k 6 16 0x7347ea649a66b194699056d1532696a58924e8ba4296ce5490a124e4e8da2f5909b32e4e525395365b1312d45d1f49a26d7) (k 2 2 0x244d7)) (br 96 (k 5 8 0x4e4691e496a64539165d9ae5723ca909f91687938ac9332748847c9d174852d5295eab) (br 110 (k 4 9 0x14b1b4d51947d211572744cd7) (br 107 (k 4 8 0x2365593abb2bc9123c106c1b2d56b5) (br 82 (k 6 16 0x4c91254d15334e5354b51f4849ca6696d8c99a729aa435923690d3c4cd765495a18d572711fa285a1d93a55abc4cc572a68aa993b13) (k 2 3 0x31a6caf)))))))))))
(br 140
(br 106 (k 4 8 0x508cd60ae33347d1d484d7) (br 103 (k 5 8 0x2b4cb5b5592a49c9bacd18265a7a304cb9cc4d1d) (br 94 (k 6 14 0x24d5a5a932d72251d1a440a427d11e2248f6b94e4e956af334910a73e89350ca594b9ac4dae4884ecd56b66a84a9) (k 6 12 0x6b9994e50b05432d4cb2763495220d420e6992a46320ca365b346099a65c74554331ce663190651abc66922d7))))
(br 144 (br 96 (k 5 11 0x1e435ca1595329cc34892556d12d448af35eb29cab42849332d565a57add) (br 80 (br 107 (k 5 12 0x99225390bd2c54d33672534f24e5135514a6ad64ad2eea3a9eaca834926add) (k 6 14 0x31d4333caf0a52f5965655a4e61a6eb3499a7210699a6479225a94e6aa4e7224e70a2f4cdbc9395354b5153fb085dd65bb27)) (k 4 5 0x5244ca72a4ab45e99add))) (k 6 10 0x1ae4c92d1b48dac952a11ae164cfac952a2ab4bc91dac952dd11fa2a3a6bc3431c8997b3d14ad750852cf4b14a8af44cb55692745d1d24e6694e55cb465b3e1b39))))))
(br 137
(br 103
(br 101
(k 6 14 0x159afad616c33a7ac613eb2a069699a2f4514fa2a2eb7a66731926893945d0232d4c889531a5023e94a344a732437a94ae304e7372324e54d5253d4b6031b135465922a6229d)
(br 93
(k 6 15 0xa52bca89652be028c93388b7457a5a08ca05365ed957715e52a3542449522358258ab480a2254962b30665188d3d8964987b24ce663d835790ed1)
(br 81
(k 6 13 0x177585452ef9b2328b8b631b364b24d5f54c52ebe5ee66a9a2e7b2ee3db16c79acc796545501cd8062c4963d8852bea69b2becd9263daa75b)
(br 89
(br 141 (k 5 7 0x49a6aa11659b8a996c0480ce49ca5ab11154d533a4a32d1) (br 77 (k 5 8 0x1aa354c78ca84912a4194d23baca50ac42c4912851999aa23560311) (br 165 (k 6 12 0x44519254be9a488a446393aa51335962249d2d809a226f654d6336b1114e501548b7aef3324d1d4c5398ca879b0b1479aa4ed7d53) (k 6 13 0x465354b55153c9bc9c4466ea29456dd6f5752d2de9bcced6b3ac62ca88deebe2a5012c5bb62e4e346a67b))))
(br 65 (k 5 8 0x8ec5c479aa6396c31cb76b117a59ac7b1ba50ca13055a9b) (br 61 (k 3 4 0xbd2bc5894e29d5e9b) (br 57 (k 3 5 0x15b46cafa1e569ba9b) (br 53 (k 5 9 0x2629aa443b8c68ea1caf119569820ca60ab55e2b58e649ba2354e9b) (k 6 10 0x479aa6396c23c3b2ddac5fd872da96af8de87c6c2bccd509266093158858ab496a22c115ac71aa50abe020cd5f43c5b13ac92354e445ba9b)))))))))
(br 139
(br 128 (k 6 10 0x139df91254a7c274c75d93665e6c65ddc98d4c9c8a9a2ade63a6a4e66e4dcc799ac45151199a62d5) (k 6 10 0x4b44659227254cc4c92b6a58f65db451158d448893a529a21ba4fa758924d9226ebb1eca31ba56a6d62445ab330b594a6ba6b31588cb37592274bb356333d))
(br 79
(br 169
(k 6 10 0x1314dd3549c608cb375924eccb46da3151a36556d11053b2662a4cf42cccb938c732e6249e364f5374c5ab01)
(br 187
(k 5 8 0x1613542ee2b3746c26d0f6390fb092d5754b43e6e406361195ce6711325ab3b)
(br 193 (k 5 11 0x1736bc971bccb43d372ccb9a6ebb26c46ccb356024dd1d4d6335f) (br 199 (k 6 16 0x2e623ccc75224a7274b11aa58c04a191b1570daf4f480a7a6f2b70f2028a865cf58d5e5654554ecbab75f) (br 205 (k 5 9 0x1a24ed3749e3298a731519a1531b2748f5298e49d316ac0466535bfa1e16e7f33) (br 211 (k 6 13 0x1795db66cbab64b17649eb67b2368ca7a9aa629322a539762c6ca14ea53560257d8b5fd4f9e831ecf4b67c5b70c2394649dcd4f4fd0f999734ceb73b) (br 217 (k 6 12 0x5d9473f67d4f59ca7aaeb3d2ca19bc9743d371314e8bb478b12f519a29012edaa32e6e22a9ba9a96c06375f) (br 223 (k 6 10 0x54aec9b65c8d9967f56cad996c5a36932b646d263316280a2a632022f68a4e97f55c9743d8e4053d8d931325116a89ecd55d5266f3b) (br 157 (k 5 12 0x63e251d1a25d9ae63a7260a624ce22b12c260a6258a22bd2364e8bb9bb2480a6288992d5) (k 6 11 0x9b1cc8b13646aec2a5764d9ec8d9967f31665e5c3da9f5b098c0551a58bbc5996ada6a8da4c80a2a3f8cb4572e63))))))))))
(br 73
(br 175
(k 5 15 0x2629aa37014f4455a15953d5454b43d6198a32a29158e8d5968455ab01596373b)
(br 181 (k 5 10 0x2751b464bd236c913654a86d50b135602a1a2a8da3a2c5655bc65c566228b315253546e7b53) (br 193 (k 5 8 0x11b49d1d0a568a228c95363c639bd92465115e97343dab3b) (br 199 (k 5 11 0x8d0d1686329c9624649d98ccd5b4f46a94b01192609a2ad9313560353) (br 205 (k 5 7 0x4ccb2ab699e9cada86571359face8711b4c4d580ab753) (br 211 (k 5 11 0xc4af4c90a79c66ab691b4693654ac45ed9454b54808ad9973526c8d8aa361ab014564f53) (br 217 (k 5 7 0x11b3169aace8724e8d92746d0f5310ea5a1e271a28ca0246e666f) (br 169 (k 5 7 0x6498249d1b68c555b2628da6aa4cf4658cb938c732e628d88ac9dab01) (k 6 9 0x16756cb3dcca7a86abab6c595c9fa1e8d91b6647716335bface464a957567c5a1c2673fbfa86232c75155dabace4fd67b9b0e6f)))))))))
(br 55 (k 4 8 0x8a9fc5991651ac4bd3248d9973326687) (br 49 (k 5 10 0x6490e2b8d7155948ccf5011664394663ccc5999783) (br 43 (k 5 10 0x9d29ccb2ec5392e6e9ae5f976b114665a1c2a63260a22bd05d445665490ed5) (k 6 11 0x649aa52aec6ac045f9965d9368c9116a9923f10f9baa68d8b322cbb6addc8aa7a808c92c4bd192a535d76add7c4cd7e6e932236b15d9464cd9646d536491b5e8bf2b44d8aa468fe54aecada2daa87))))))))
(br 101
(br 141
(br 103 (k 5 7 0x9326a405393264ea5202909928ca6c54982599a31d) (br 100 (k 2 3 0x11947527) (br 94 (k 3 4 0x485492a519) (br 140 (k 3 4 0x3348749cd7) (k 6 14 0x54ab2a52663192628aa0a7a96db49dd7c4fac6a7aa54a2da54aac871529f6696d1fdae15ba9aaca9a7c31d4a4d93bc793e9357e4f012daafa6b210a957d3552829e02ada3ea593a3ad1)))))
(br 157
(br 100 (k 5 10 0x285111275da7a8fd8449e2a9ea3e40d4c29ca5998c65192645d1d4f6a6b0aacb1aa737) (br 94 (k 5 10 0x22b391baa4c45312a411298983334551f66a3a455af19) (br 79 (k 5 11 0x27410154d54d113679136538ce66318a9518cd35d66ab) (br 85 (k 6 11 0x8c88ca6ca549ccc167194c6669d18298a3215f3549d1968c5460a6254cf44c5273192d2953135d6617d99967274c515b38a08a95ed19c589b296fb334c62e0fe2cd8b69e66b3933adc9d3145ea701) (k 6 13 0x29d1f08fc9c49d7e23ccce75311f43c6f45e663194625a8b91ad6a830123e53b448ea3ec139d1422a931bd426889ca4d82c7176549833711545c9380a6224d529d)))))
(br 169
(br 153 (br 102 (k 5 10 0x24e1667f8a915434ea2654e4eaac4493b170832ccfe1e4a9539124ea7cbd) (br 87 (k 4 10 0x13993a1a24f5953d6f90a2ecf26b15274a7) (br 147 (k 6 12 0xc7b4ebbaac5394b20cbf498ab2ba945dc5769d567b1264d8d1398facf15652d3752a7c21ac12149d2344993e7f5588e0feab2d8c12d50d276960d244aacc92f57e87) (k 5 11 0x296932daa8c5c192679136d60942808a6c850d47cd1a889327ccf544fe1929b17d1147d5331)))) (k 5 10 0x11d4452114598a7b1f28f3505593e930bc63a4298ac2a71563e90e32b3e02b28cf3263f27))
(br 173 (k 5 8 0x5cd63111505ad8bccc1565ec5e66cd0c72d6cf99c9cd7) (br 177 (k 4 5 0x6493e27c9399d1c8fa4e4c54f49e66cf) (br 181 (k 6 12 0x18e8ba4d8312753cd755a3e67acc8b82aeee52992326caa0a6e624dc2362e4c94b455786397759aac55c5cbd66841b1c3b2ccbd96652a8246b3c528ee5718e679ec870b355a4e4f33) (br 153 (br 139 (k 5 8 0xaac04889a2cf080aad3731324bd111bba725456da094198a942da98c05155597acd) (k 6 11 0xbba6c2ac7b689762aeaaaf1412595649a941552ed3e9ba6ca59889acb519a28b309d455569f2f56566d1c53d9b83)) (k 6 13 0x4dd0f055927a322c9f5189f2ac9335ee6c196747041dcc4449d57acd8367ddc24cd760cb3a3a4f5f14a8e936669aec18d749ae717))))))))
(br 141
(br 93
(k 6 13 0x53a82c12c4c921a0a99d956bf33cc7808cf47d4790992a519e11f67c04c95285f9cc9320d0f27182909a31d0a3a7f4320d56439434d62ed7)
(br 89
(br 103 (k 6 11 0xa1274912a5414e4b13442852d47d495660290a94286a14848547c54cb49690b27808a7a4e9aa84a98cb351d) (br 73 (k 5 12 0xa9aac9f0d52ad82908d52c57e63a6c7d2f41533b62d4f49da25fa729097aa527b1d) (br 79 (k 5 8 0x26ab14f49d0cda3c04a713b4d55366ccc6b97aa5) (k 6 13 0x2024eab2a91ae68ac4c750499355392f5190a7509825496268a42162bf22ac113654b345654766a445499a5a9a263a948c9474db5c2952d3fb2e53c9e02ab))))
(br 73
(br 142 (k 3 4 0x24ec9484d1) (k 6 16 0x1352a4050cccdd29d564f94ac14e4a92c48cb2429d826e85adb5195fc06769b0c133cc72b2bcafe02548a9589012c53d9c8bf2f63264896c049156da327))
(br 69 (k 6 10 0x23ea4a7290d4c730dd6797f4320c49d174eccf2994314cd73192d4ece629d6f24ebba2e6bd6ccfb9849ea70145d06ab) (br 65 (k 5 10 0x22a4e9495dc63a852d808cd67d4f99aad5f45d1f) (br 61 (k 5 10 0x4ee022853b9c9935318c67893a85494ecbda9aac11f4657e6498f3b33d362a496a6d9b33) (br 57 (k 6 12 0x1929f18264b3c54e9222a4e9629ea03439d8a1d4c9f45d424ec2763d679687f0c6a75bd5b33ee62c4b532480a728cb349da9666ab) (br 153 (k 6 15 0x60aad0f119559aabf31cc926e8797e33ea2a9f490bf80932549922730129d82589a33b5952d2f556cd15626e76a5) (br 169 (k 5 10 0x35c9da3e9b16c5493b93864a8290a85494ec64a4267c7d36530a71fe765ea3e63) (k 6 13 0xc94f8ad6786ba3a59d8f9d90ccf45d3f5594947d3b2763f93a2f54e9e89db060267aad173183352747486214bd31a7eab2f655b3d1735d0c29e7645d9f73))))))))))
(br 93
(br 157 (br 85 (k 6 11 0x29d3310c9308ab44dd29cfb1d10124ea1aa57e6398264a3aa510e3453e8b91949c47234e6344c6116d118c45ce6bfa18dd49abc60e6a939172028b28e86d7) (br 67 (k 6 8 0x28c40a4d3315c5f99273099afd925e9ae9d0ae56d8b5cd2653853c9d31474933984fc9c1626324d7e56a6e66d5) (br 73 (k 6 14 0xc595eb1324572942957e689927301a47f609925a962bf2b5361cc5d27d5e594896bb54374993254a354994db1c648c92857e9d) (br 139 (k 5 10 0x2bca535c2fcc75297a6493ea314a27d36579cc9ba8a9cd0ca298e2fd4b1dcc727d362fd5f33) (k 6 11 0x812a5314dd7e648b163a9499966af0951aa52c056651b5c539660b159b54c74d8b357889375012cd4a9f))))) (br 147 (k 5 11 0x63c39d9cc715ab398e5096668b3c7b19ec78c63ba1c67a4c2990e1d91e4d9669f) (br 87 (k 6 11 0x17b470dd5597b6b232b6a82346ca3057b1723252c35114b44d4a54462f1f0809631747d5227d4b47e322c4cf27d3731) (k 5 12 0x11f23e45517a191f2cd52324b1080afd476a94a58a1c8ba4c9f0b65099241b3d3731))))
(br 103 (k 6 13 0x50e62a7a6a93898b54a549d514d622a117753caac9caf1115266eaaa6d431921a559421569aa7551a487d2449ba6ca4aae32a91214551f98a9ea2a4e9aa224894ab124e578f6d1) (br 79 (k 6 9 0x2bc57d4c6aa4e7b1ac5894a2c59a9b0c5a9f47668cd4da4eab08094e58b349b5593a22258b34af43dab3b) (br 85 (br 82 (k 5 9 0x4549d24480aa52134493a76c71a25494e4eb34bd) (br 102 (k 6 11 0x17363d836ac8c9538b2023a93a58a6c2c622b297b2753c809624eddc49c7326d4f8890a2c54f29d77a497b5309d214beaa67f1be021aa3d8ff1949d4f3b) (k 5 9 0x465432a42c458aa57e435014dd824ed8e9b1376093b5f98e63c575dc60cec9db44bd2fd2327))) (k 6 12 0x6097e5eabc57a9e6b04b5fd476bd9b6aa1e4c5275f98e52a6c49d9a305362754531cd15297a2a45a97e931622fd26a5a6c80a628895258b35ab3b))))))))))

theorem main : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H3_R1.H2 := by
  intro c p hlo hhi hc hp hq hsym hr hb
  have hpv : p = 115 := by omega
  subst hpv
  obtain ⟨F, hF, hmem⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl
  · exact use [(114, true), (123, false), (115, false), (116, false), (117, false), (118, false), (113, false), (124, false), (125, false), (112, false), (126, false), (127, false), (129, false), (130, true), (131, true), (109, false), (105, true), (122, false), (121, false), (120, false), (119, false)] hsym (closedAll).1 (by decide) (by decide) hr hb (by
      intro q hq'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
      rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · simp [hp]
      · simp [hq]
      · have hcell : c 116 = 1 := hmem (116, 1) (by decide)
        simp [hcell]
      · have hcell : c 117 = 1 := hmem (117, 1) (by decide)
        simp [hcell]
      · have hcell : c 118 = 1 := hmem (118, 1) (by decide)
        simp [hcell]
      · have hcell : c 119 = 1 := hmem (119, 1) (by decide)
        simp [hcell]
      · have hcell : c 114 = 1 := hmem (114, 1) (by decide)
        simp [hcell]
      · have hcell : c 125 = 1 := hmem (125, 1) (by decide)
        simp [hcell]
      · have hcell : c 126 = 1 := hmem (126, 1) (by decide)
        simp [hcell]
      · have hcell : c 113 = 1 := hmem (113, 1) (by decide)
        simp [hcell]
      · have hcell : c 127 = 1 := hmem (127, 1) (by decide)
        simp [hcell]
      · have hcell : c 128 = 1 := hmem (128, 1) (by decide)
        simp [hcell]
      · have hcell : c 130 = 1 := hmem (130, 1) (by decide)
        simp [hcell]
      · have hcell : c 131 = 0 := hmem (131, 0) (by decide)
        simp [hcell]
      · have hcell : c 132 = 0 := hmem (132, 0) (by decide)
        simp [hcell]
      · have hcell : c 110 = 1 := hmem (110, 1) (by decide)
        simp [hcell]
      · have hcell : c 106 = 0 := hmem (106, 0) (by decide)
        simp [hcell]
      · have hcell : c 116 = 1 := hmem (116, 1) (by decide)
        have hmir : c 123 = c 116 := hsym 116 (by decide) (by decide)
        simp [hmir, hcell]
      · have hcell : c 117 = 1 := hmem (117, 1) (by decide)
        have hmir : c 122 = c 117 := hsym 117 (by decide) (by decide)
        simp [hmir, hcell]
      · have hcell : c 118 = 1 := hmem (118, 1) (by decide)
        have hmir : c 121 = c 118 := hsym 118 (by decide) (by decide)
        simp [hmir, hcell]
      · have hcell : c 119 = 1 := hmem (119, 1) (by decide)
        have hmir : c 120 = c 119 := hsym 119 (by decide) (by decide)
        simp [hmir, hcell]
    )
  · exact use [(114, true), (123, false), (115, false), (116, false), (117, false), (118, false), (113, false), (124, false), (125, false), (112, false), (126, false), (127, false), (129, false), (130, true), (131, true), (109, false), (105, false), (111, true), (122, false), (121, false), (120, false), (119, false)] hsym (closedAll).2 (by decide) (by decide) hr hb (by
      intro q hq'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
      rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · simp [hp]
      · simp [hq]
      · have hcell : c 116 = 1 := hmem (116, 1) (by decide)
        simp [hcell]
      · have hcell : c 117 = 1 := hmem (117, 1) (by decide)
        simp [hcell]
      · have hcell : c 118 = 1 := hmem (118, 1) (by decide)
        simp [hcell]
      · have hcell : c 119 = 1 := hmem (119, 1) (by decide)
        simp [hcell]
      · have hcell : c 114 = 1 := hmem (114, 1) (by decide)
        simp [hcell]
      · have hcell : c 125 = 1 := hmem (125, 1) (by decide)
        simp [hcell]
      · have hcell : c 126 = 1 := hmem (126, 1) (by decide)
        simp [hcell]
      · have hcell : c 113 = 1 := hmem (113, 1) (by decide)
        simp [hcell]
      · have hcell : c 127 = 1 := hmem (127, 1) (by decide)
        simp [hcell]
      · have hcell : c 128 = 1 := hmem (128, 1) (by decide)
        simp [hcell]
      · have hcell : c 130 = 1 := hmem (130, 1) (by decide)
        simp [hcell]
      · have hcell : c 131 = 0 := hmem (131, 0) (by decide)
        simp [hcell]
      · have hcell : c 132 = 0 := hmem (132, 0) (by decide)
        simp [hcell]
      · have hcell : c 110 = 1 := hmem (110, 1) (by decide)
        simp [hcell]
      · have hcell : c 106 = 1 := hmem (106, 1) (by decide)
        simp [hcell]
      · have hcell : c 112 = 0 := hmem (112, 0) (by decide)
        simp [hcell]
      · have hcell : c 116 = 1 := hmem (116, 1) (by decide)
        have hmir : c 123 = c 116 := hsym 116 (by decide) (by decide)
        simp [hmir, hcell]
      · have hcell : c 117 = 1 := hmem (117, 1) (by decide)
        have hmir : c 122 = c 117 := hsym 117 (by decide) (by decide)
        simp [hmir, hcell]
      · have hcell : c 118 = 1 := hmem (118, 1) (by decide)
        have hmir : c 121 = c 118 := hsym 118 (by decide) (by decide)
        simp [hmir, hcell]
      · have hcell : c 119 = 1 := hmem (119, 1) (by decide)
        have hmir : c 120 = c 119 := hsym 119 (by decide) (by decide)
        simp [hmir, hcell]
    )

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2

theorem omaChildProof1 : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H3_R1.H2 := OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2.main

end

section

/-! Compacted lane-parallel no-fold `rejectFast` certificate for `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H4.R1.H4.R1.H2.R1.H4.R1.H4.R1.H4.R1.H3.R1.H3.R1.H3` (p = 115).
Adapted from merged/open W(3, 15) and W(3, 16) lane-parallel propagation and compaction
certificates by Michael Siebert, @para1lel, @bigdegenenergy, @jmillertasirio, and @wholien. -/

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3

variable {e : Nat}

/-- Colourings (true = red) on the cells below 238 whose cells in `[e, 237 - e]` agree with their mirrors. -/
def Sym (e N : Nat) (c : Nat → Bool) : Prop :=
  N = 238 ∧ ∀ x, e ≤ x → x < 238 - e → c x = c (237 - x)
def Goal (e N : Nat) (c : Nat → Bool) : Prop :=
  (∃ (b : Bool) (a d : Nat), 0 < d ∧ a + (if b then 2 else 15) * d < N ∧
    ∀ t : Fin 16, t.val ≤ (if b then 2 else 15) → c (a + t.val * d) = b) ∨ ¬ Sym e N c
def Bit (m i : Nat) : Prop := m.testBit i = true
@[simp] lemma bit_or {a b i} : Bit (Nat.lor a b) i ↔ Bit a i ∨ Bit b i := by
  change (a ||| b).testBit i = true ↔ _; simp [Bit]
@[simp] lemma bit_and {a b i} : Bit (Nat.land a b) i ↔ Bit a i ∧ Bit b i := by
  change (a &&& b).testBit i = true ↔ _; simp [Bit]
@[simp] lemma bit_down {a k i} : Bit (Nat.shiftRight a k) i ↔ Bit a (i + k) := by
  change (a >>> k).testBit i = true ↔ _; simp [Bit, Nat.add_comm]
lemma bit_up {a k i} : Bit (Nat.shiftLeft a k) i ↔ k ≤ i ∧ Bit a (i - k) := by
  change (a <<< k).testBit i = true ↔ _
  simp [Bit, Nat.testBit_shiftLeft, decide_eq_true_eq]
lemma shl_eq (a b : Nat) : Nat.shiftLeft a b = a * 2 ^ b := Nat.shiftLeft_eq a b
lemma pow_dbl (n : Nat) : 2 ^ (360 * 2 ^ (n + 1)) = 2 ^ (360 * 2 ^ n) * 2 ^ (360 * 2 ^ n) := by
  rw [Nat.pow_succ, Nat.mul_two, Nat.mul_add, Nat.pow_add]
lemma testBit_lor' (a b i : Nat) : (Nat.lor a b).testBit i = (a.testBit i || b.testBit i) := by
  change (a ||| b).testBit i = _; rw [Nat.testBit_lor]
lemma testBit_land' (a b i : Nat) : (Nat.land a b).testBit i = (a.testBit i && b.testBit i) := by
  change (a &&& b).testBit i = _; rw [Nat.testBit_land]
lemma testBit_xor' (a b i : Nat) : (Nat.xor a b).testBit i = (a.testBit i != b.testBit i) := by
  change (a ^^^ b).testBit i = _; simp [Nat.testBit_xor]
lemma testBit_shl' (a k i : Nat) : (Nat.shiftLeft a k).testBit i = (decide (k ≤ i) && a.testBit (i - k)) := by
  change (a <<< k).testBit i = _; rw [Nat.testBit_shiftLeft]
def low (n : Nat) : Nat := Nat.sub (Nat.shiftLeft 1 n) 1
@[simp] lemma bit_low {n i} : Bit (low n) i ↔ i < n := by
  change ((1 <<< n) - 1).testBit i = true ↔ _
  rw [Nat.shiftLeft_eq, one_mul]
  simp [Nat.testBit_two_pow_sub_one, decide_eq_true_eq]
def joinBits (k a b : Nat) : Nat :=
  Nat.lor (Nat.land a (low k)) (Nat.shiftLeft b k)
lemma join_lo {k a b i} (hi : i < k) : Bit (joinBits k a b) i ↔ Bit a i := by
  change Bit (Nat.lor (Nat.land a (low k)) (Nat.shiftLeft b k)) i ↔ Bit a i
  rw [bit_or, bit_and, bit_low, bit_up]
  have hnot : ¬ k ≤ i := Nat.not_le_of_gt hi
  simp [hi, hnot]
lemma join_hi {k a b i} (hi : k ≤ i) : Bit (joinBits k a b) i ↔ Bit b (i - k) := by
  change Bit (Nat.lor (Nat.land a (low k)) (Nat.shiftLeft b k)) i ↔ Bit b (i - k)
  rw [bit_or, bit_and, bit_low, bit_up]
  have hnot : ¬ i < k := Nat.not_lt_of_ge hi
  simp [hi, hnot]
private lemma one_lt_two_pow_n (n : Nat) (hn : 0 < n) : 1 < 2 ^ n :=
  Nat.one_lt_two_pow (Nat.ne_of_gt hn)
private lemma one_lt_two_pow_360 : 1 < 2 ^ 360 := one_lt_two_pow_n 360 (by decide)
private lemma two_pow_lt_n (a b : Nat) (hab : a < b) : 2 ^ a < 2 ^ b :=
  Nat.pow_lt_pow_right Nat.one_lt_two hab
private lemma two_pow_238_lt_360 : 2 ^ 238 < 2 ^ 360 := two_pow_lt_n 238 360 (by decide)
def tiles : Nat → Nat → Nat
  | 0, m => m
  | n + 1, m =>
    let v := tiles n m
    Nat.lor v (Nat.shiftLeft v (Nat.shiftLeft 360 n))
lemma tiles_shift_eq (n : Nat) : Nat.shiftLeft 360 n = 360 * 2 ^ n := by
  change 360 <<< n = 360 * 2 ^ n
  rw [Nat.shiftLeft_eq]
lemma tiles_bound (n : Nat) {m : Nat} (hm : m < 2 ^ 360) : tiles n m < 2 ^ (360 * 2 ^ n) := by
  induction n with
  | zero => rw [tiles, Nat.pow_zero, Nat.mul_one]; exact hm
  | succ n ih =>
    rw [tiles, tiles_shift_eq]
    change (tiles n m ||| (tiles n m <<< (360 * 2 ^ n))) < _
    apply Nat.or_lt_two_pow
    · exact lt_of_lt_of_le ih (Nat.pow_le_pow_right (by decide) (by rw [Nat.pow_succ]; omega))
    · rw [Nat.shiftLeft_eq, Nat.pow_succ, show 360 * (2 ^ n * 2) = 360 * 2 ^ n + 360 * 2 ^ n by omega, Nat.pow_add]
      exact Nat.mul_lt_mul_of_pos_right ih (Nat.two_pow_pos _)
lemma tile_bit (n : Nat) {m j x : Nat} (hm : m < 2 ^ 360) (hj : j < 2 ^ n) (hx : x < 360) :
    Bit (tiles n m) (360 * j + x) ↔ Bit m x := by
  induction n generalizing j with
  | zero =>
    have : j = 0 := by simpa using hj
    simp [tiles, this]
  | succ n ih =>
    rw [tiles, tiles_shift_eq]
    rw [bit_or, bit_up]
    by_cases h : j < 2 ^ n
    · have hlt : 360 * j + x < 360 * 2 ^ n := by omega
      simp [Nat.not_le_of_gt hlt, ih h]
    · have hh : j - 2 ^ n < 2 ^ n := by rw [Nat.pow_succ] at hj; omega
      have hle : 360 * 2 ^ n ≤ 360 * j + x := by omega
      have hzero : ¬ Bit (tiles n m) (360 * j + x) := by
        have hbound := lt_of_lt_of_le (tiles_bound n hm) (Nat.pow_le_pow_right (by decide : 0 < 2) hle)
        simp [Bit, Nat.testBit_lt_two_pow hbound]
      simp only [hzero, false_or, hle, true_and]
      rw [show 360 * j + x - 360 * 2 ^ n = 360 * (j - 2 ^ n) + x by omega]
      exact ih hh
def AtBit (j m x : Nat) : Prop := Bit m (360 * j + x)
def Fact (N : Nat) (c : Nat → Bool) (b : Bool) (j m : Nat) : Prop :=
  ∀ x, x < N → AtBit j m x → c x = b
lemma fact_or {N c b j a d} (fa : Fact N c b j a) (fd : Fact N c b j d) :
    Fact N c b j (Nat.lor a d) :=
  fun x hx h => (bit_or.mp h).elim (fa x hx) (fd x hx)
lemma fact_and_left {N c b j a d} (fa : Fact N c b j a) : Fact N c b j (Nat.land a d) :=
  fun x hx h => fa x hx (bit_and.mp h).1
def Masked (N g m : Nat) : Prop :=
  ∀ j x, j < 2 ^ g → N ≤ x → x < 360 → ¬ AtBit j m x
lemma low_lt_360 {N : Nat} (hN : N ≤ 238) : low N < 2 ^ 360 := by
  change (1 <<< N) - 1 < 2 ^ 360
  rw [Nat.shiftLeft_eq, one_mul]
  have h0 : 2 ^ N - 1 < 2 ^ N := Nat.sub_lt (Nat.two_pow_pos N) (by decide)
  have h1 : 2 ^ N ≤ 2 ^ 238 := Nat.pow_le_pow_right (by decide) hN
  exact lt_trans (lt_of_lt_of_le h0 h1) two_pow_238_lt_360
lemma masked_M (N g : Nat) (hN : N ≤ 238) : Masked N g (tiles g (low N)) := by
  intro j x hj hlo hhi h
  have := bit_low.mp ((tile_bit g (low_lt_360 hN) hj hhi).mp h)
  omega
lemma masked_and_M {N g m : Nat} (hN : N ≤ 238) :
    Masked N g (Nat.land m (tiles g (low N))) :=
  fun j x hj hlo hhi h => masked_M N g hN j x hj hlo hhi (bit_and.mp h).2
lemma masked_and_left {N g a b : Nat} (ha : Masked N g a) : Masked N g (Nat.land a b) :=
  fun j x hj hlo hhi h => ha j x hj hlo hhi (bit_and.mp h).1
lemma masked_or {N g a b : Nat} (ha : Masked N g a) (hb : Masked N g b) :
    Masked N g (Nat.lor a b) :=
  fun j x hj hlo hhi h => (bit_or.mp h).elim (ha j x hj hlo hhi) (hb j x hj hlo hhi)
def shR1 (M k m : Nat) : Nat := Nat.land (Nat.shiftRight m k) M
def shL1 (M k m : Nat) : Nat := Nat.land (Nat.shiftLeft m k) M
lemma masked_shR1 {N g k m : Nat} (hN : N ≤ 238) :
    Masked N g (shR1 (tiles g (low N)) k m) := masked_and_M hN
lemma masked_shL1 {N g k m : Nat} (hN : N ≤ 238) :
    Masked N g (shL1 (tiles g (low N)) k m) := masked_and_M hN
lemma shR1_at {N g k m j x : Nat} (hN : N ≤ 238) (hj : j < 2 ^ g) (hx : x < N) (hk : k ≤ 122)
    (hm : Masked N g m) (h : AtBit j (shR1 (tiles g (low N)) k m) x) :
    x + k < N ∧ AtBit j m (x + k) := by
  have h1 : Bit m (360 * j + (x + k)) := by
    simpa [Nat.add_assoc] using bit_down.mp (bit_and.mp h).1
  by_cases hlt : x + k < N
  · exact ⟨hlt, h1⟩
  · exact False.elim (hm j (x + k) hj (by omega) (by omega) h1)
lemma shL1_at {N g k m j x : Nat} (hN : N ≤ 238) (hj : j < 2 ^ g) (hx : x < N) (hk : k ≤ 122)
    (hm : Masked N g m) (h : AtBit j (shL1 (tiles g (low N)) k m) x) :
    k ≤ x ∧ AtBit j m (x - k) := by
  obtain ⟨hle, hb⟩ := bit_up.mp (bit_and.mp h).1
  by_cases hkx : k ≤ x
  · refine ⟨hkx, ?_⟩
    simpa [AtBit, show 360 * j + x - k = 360 * j + (x - k) by omega] using hb
  · cases j with
    | zero => omega
    | succ j' =>
      have hpos : 360 * (j' + 1) + x - k = 360 * j' + (360 + x - k) := by omega
      rw [hpos] at hb
      exact False.elim (hm j' (360 + x - k) (by omega) (by omega) (by omega) hb)
lemma rawR_at {N g k m j x : Nat} (hN : N ≤ 238) (hj : j < 2 ^ g) (hx : x < N) (hk : k ≤ 122)
    (hm : Masked N g m) (h : AtBit j (Nat.shiftRight m k) x) :
    x + k < N ∧ AtBit j m (x + k) := by
  have h1 : Bit m (360 * j + (x + k)) := by
    simpa [Nat.add_assoc] using bit_down.mp h
  by_cases hlt : x + k < N
  · exact ⟨hlt, h1⟩
  · exact False.elim (hm j (x + k) hj (by omega) (by omega) h1)
lemma rawL_at {N g k m j x : Nat} (hN : N ≤ 238) (hj : j < 2 ^ g) (hx : x < N) (hk : k ≤ 122)
    (hm : Masked N g m) (h : AtBit j (Nat.shiftLeft m k) x) :
    k ≤ x ∧ AtBit j m (x - k) := by
  obtain ⟨hle, hb⟩ := bit_up.mp h
  by_cases hkx : k ≤ x
  · refine ⟨hkx, ?_⟩
    simpa [AtBit, show 360 * j + x - k = 360 * j + (x - k) by omega] using hb
  · cases j with
    | zero => omega
    | succ j' =>
      have hpos : 360 * (j' + 1) + x - k = 360 * j' + (360 + x - k) := by omega
      rw [hpos] at hb
      exact False.elim (hm j' (360 + x - k) (by omega) (by omega) (by omega) hb)
-- Shift by only one common difference at a time. With 122 bits of
-- padding, the adjacent pair and the projected cell stay in one lane.
def force3 (_M d r : Nat) : Nat :=
  let right := Nat.shiftRight r d
  let left := Nat.shiftLeft r d
  -- Compute the paired cells once, then project to both endpoints.
  let pairs := Nat.land r right
  Nat.lor (Nat.lor (Nat.shiftRight pairs d) (Nat.land left right))
    (Nat.shiftLeft pairs (Nat.add d d))
lemma project_pair {i d r : Nat}
    (h : Bit (Nat.shiftLeft (Nat.land r (Nat.shiftRight r d)) (Nat.add d d)) i) :
    Bit (Nat.shiftLeft (Nat.land r (Nat.shiftLeft r d)) d) i := by
  obtain ⟨hi, hp⟩ := bit_up.mp h
  change d + d ≤ i at hi
  obtain ⟨hl, hr⟩ := bit_and.mp hp
  have hright := bit_down.mp hr
  change Bit r (i - (d + d) + d) at hright
  change Bit r (i - (d + d)) at hl
  rw [show i - (d + d) + d = i - d by omega] at hright
  rw [show i - (d + d) = i - d - d by omega] at hl
  exact bit_up.mpr ⟨by omega, bit_and.mpr ⟨hright, bit_up.mpr ⟨by omega, hl⟩⟩⟩
lemma force3_sound {N : Nat} (hN : N ≤ 238) {c : Nat → Bool} {j g d r : Nat}
    (hj : j < 2 ^ g) (hn : ¬ Goal e N c) (hd : 0 < d) (hd' : d ≤ 122)
    (hmr : Masked N g r) (fr : Fact N c true j r) :
    Fact N c false j (force3 (tiles g (low N)) d r) := by
  intro x hx h
  unfold force3 at h
  dsimp only at h
  rcases bit_or.mp h with h12 | h3
  · rcases bit_or.mp h12 with h1 | h2
    · obtain ⟨hx1, hpair⟩ := rawR_at hN hj hx hd' (masked_and_left hmr) h1
      obtain ⟨hr1, hb⟩ := bit_and.mp hpair
      obtain ⟨hx2, hr2⟩ := rawR_at hN hj hx1 hd' hmr hb
      rw [show x + d + d = x + 2 * d by omega] at hx2 hr2
      cases hcx : c x with
      | false => rfl
      | true =>
        exfalso; apply hn; left
        refine ⟨true, x, d, hd, by change x + 2 * d < N; exact hx2, ?_⟩
        intro t ht; change t.val ≤ 2 at ht
        rcases (show t.val = 0 ∨ t.val = 1 ∨ t.val = 2 by omega) with ht0 | ht1 | ht2
        · simpa [ht0] using hcx
        · simpa [ht1] using fr _ hx1 hr1
        · simpa [ht2, Nat.mul_comm] using fr _ hx2 hr2
    · obtain ⟨ha, hb⟩ := bit_and.mp h2
      obtain ⟨hdx, hr0⟩ := rawL_at hN hj hx hd' hmr ha
      obtain ⟨hx2, hr2⟩ := rawR_at hN hj hx hd' hmr hb
      rw [show x + d = x - d + 2 * d by omega] at hx2 hr2
      cases hcx : c x with
      | false => rfl
      | true =>
        exfalso; apply hn; left
        refine ⟨true, x - d, d, hd, by change x - d + 2 * d < N; omega, ?_⟩
        intro t ht; change t.val ≤ 2 at ht
        rcases (show t.val = 0 ∨ t.val = 1 ∨ t.val = 2 by omega) with ht0 | ht1 | ht2
        · simpa [ht0] using fr _ (by omega) hr0
        · simpa [ht1, show x - d + d = x by omega] using hcx
        · simpa [ht2] using fr _ hx2 hr2
  · obtain ⟨hdx, hpair⟩ := rawL_at hN hj hx hd' (masked_and_left hmr) (project_pair h3)
    obtain ⟨hr1, hb⟩ := bit_and.mp hpair
    obtain ⟨hdx', hr0⟩ := rawL_at hN hj (by omega) hd' hmr hb
    rw [show x - d - d = x - 2 * d by omega] at hr0
    have hx1 : x - d < N := by omega
    rw [show x - d = x - 2 * d + d by omega] at hx1 hr1
    cases hcx : c x with
    | false => rfl
    | true =>
      exfalso; apply hn; left
      refine ⟨true, x - 2 * d, d, hd, by change x - 2 * d + 2 * d < N; omega, ?_⟩
      intro t ht; change t.val ≤ 2 at ht
      rcases (show t.val = 0 ∨ t.val = 1 ∨ t.val = 2 by omega) with ht0 | ht1 | ht2
      · simpa [ht0] using fr _ (by omega) hr0
      · simpa [ht1, show x - 2 * d + d = x - 2 * d + d by rfl] using fr _ hx1 hr1
      · simpa [ht2, show x - 2 * d + 2 * d = x by omega] using hcx
def Run (N : Nat) (c : Nat → Bool) (j d p r : Nat) : Prop :=
  ∀ x, x < N → AtBit j r x → x + (p - 1) * d < N ∧ ∀ t < p, c (x + t * d) = false
lemma run1_ok {N c j d b} (fb : Fact N c false j b) : Run N c j d 1 b := by
  intro x hx hb; refine ⟨by simpa using hx, fun t ht => ?_⟩
  have : t = 0 := by omega
  simpa [this] using fb x hx hb
lemma run_join {N c j g d p q a b} (hN : N ≤ 238) (hj : j < 2 ^ g)
    (_hp : 0 < p) (hq : 0 < q) (hpd : p * d ≤ 122) (hmb : Masked N g b)
    (ha : Run N c j d p a) (hb : Run N c j d q b) :
    Run N c j d (p + q) (Nat.land a (Nat.shiftRight b (p * d))) := by
  intro x hx h
  obtain ⟨ha0, hb0⟩ := bit_and.mp h
  obtain ⟨hpa, hca⟩ := ha x hx ha0
  obtain ⟨hxp, hbb⟩ := rawR_at hN hj hx hpd hmb hb0
  obtain ⟨hqb, hcb⟩ := hb (x + p * d) hxp hbb
  refine ⟨?_, fun t ht => ?_⟩
  · have : (p + q - 1) * d = p * d + (q - 1) * d := by rw [Nat.add_sub_assoc hq, Nat.add_mul]
    omega
  by_cases hlt : t < p
  · exact hca t hlt
  · have := hcb (t - p) (by omega)
    rwa [show x + p * d + (t - p) * d = x + t * d by rw [Nat.add_assoc, ← Nat.add_mul, Nat.add_sub_of_le (by omega)]] at this
def Need (N : Nat) (c : Nat → Bool) (j d p s : Nat) : Prop :=
  ∀ x, x < N → AtBit j s x → x + (p - 1) * d < N ∧ ∃ t < p, c (x + t * d) = true
lemma st15_need {N : Nat} (hN : N ≤ 238) {c : Nat → Bool} {j g d : Nat}
    (hj : j < 2 ^ g) (hn : ¬ Goal e N c) (hd : 0 < d) (hd' : d ≤ 15) :
    Need N c j d 16 (shR1 (tiles g (low N)) (7 * d) (shR1 (tiles g (low N)) (8 * d) (tiles g (low N)))) := by
  intro x hx h
  obtain ⟨hx7, h8⟩ := shR1_at hN hj hx (by omega) (masked_shR1 hN) h
  obtain ⟨hx1, _⟩ := shR1_at hN hj hx7 (by omega) (masked_M N g hN) h8
  rw [show x + 7 * d + 8 * d = x + 15 * d by omega] at hx1
  refine ⟨hx1, ?_⟩
  by_contra hno
  push Not at hno
  apply hn; left
  refine ⟨false, x, d, hd, by simpa using hx1, ?_⟩
  intro t ht
  exact Bool.eq_false_iff.mpr (hno t.val (by omega))
lemma need_left {N : Nat} (hN : N ≤ 238) {c j g d p q st r}
    (hj : j < 2 ^ g) (hp : 0 < p) (hq : 0 < q) (hpd : p * d ≤ 122) (hmr : Masked N g r)
    (hs : Need N c j d (p + q) st) (hr : Run N c j d q r) :
    Need N c j d p (Nat.land st (Nat.shiftRight r (p * d))) := by
  intro x hx h
  obtain ⟨hst, hsr⟩ := bit_and.mp h
  obtain ⟨hx1, t, ht, hct⟩ := hs x hx hst
  obtain ⟨hxp, hrx⟩ := rawR_at hN hj hx hpd hmr hsr
  obtain ⟨_, hcr⟩ := hr (x + p * d) hxp hrx
  refine ⟨?_, ?_⟩
  · have hmul : (p - 1) * d ≤ (p + q - 1) * d := Nat.mul_le_mul_right d (by omega)
    omega
  by_cases hlt : t < p
  · exact ⟨t, hlt, hct⟩
  · have hf := hcr (t - p) (by omega)
    rw [show x + p * d + (t - p) * d = x + t * d by rw [Nat.add_assoc, ← Nat.add_mul, Nat.add_sub_of_le (by omega)]] at hf
    rw [hf] at hct
    exact False.elim (Bool.noConfusion hct)
lemma need_right {N : Nat} (hN : N ≤ 238) {c j g d p q st r}
    (hj : j < 2 ^ g) (_hp : 0 < p) (hq : 0 < q) (hpd : p * d ≤ 122) (hmst : Masked N g st)
    (hs : Need N c j d (p + q) st) (hr : Run N c j d p r) :
    Need N c j d q (shL1 (tiles g (low N)) (p * d) (Nat.land st r)) := by
  intro x hx h
  obtain ⟨hpx, hsr⟩ := shL1_at hN hj hx hpd (masked_and_left hmst) h
  obtain ⟨hst, hrr⟩ := bit_and.mp hsr
  obtain ⟨hx1, t, ht, hct⟩ := hs (x - p * d) (by omega) hst
  obtain ⟨_, hcr⟩ := hr (x - p * d) (by omega) hrr
  refine ⟨?_, ?_⟩
  · have : (p + q - 1) * d = p * d + (q - 1) * d := by rw [Nat.add_sub_assoc hq, Nat.add_mul]
    omega
  by_cases hlt : t < p
  · have hf := hcr t hlt; rw [hf] at hct; exact False.elim (Bool.noConfusion hct)
  · refine ⟨t - p, by omega, ?_⟩
    have ht_eq : x + (t - p) * d = x - p * d + t * d := by
      have hp1 : p + (t - p) = t := by omega
      calc x + (t - p) * d
        _ = (x - p * d + p * d) + (t - p) * d := by rw [Nat.sub_add_cancel hpx]
        _ = x - p * d + (p + (t - p)) * d := by rw [Nat.add_assoc, ← Nat.add_mul]
        _ = x - p * d + t * d := by rw [hp1]
    rwa [ht_eq]
lemma need_or {N c j d p a b} (ha : Need N c j d p a) (hb : Need N c j d p b) :
    Need N c j d p (Nat.lor a b) :=
  fun x hx h => (bit_or.mp h).elim (ha x hx) (hb x hx)
lemma force2_ok {N : Nat} (hN : N ≤ 238) {c j g d st b}
    (hj : j < 2 ^ g) (hd : d ≤ 122) (hmst : Masked N g st) (hmb : Masked N g b)
    (hs : Need N c j d 2 st) (fb : Fact N c false j b) :
    Fact N c true j
      (Nat.lor (Nat.land st (Nat.shiftRight b d)) (shL1 (tiles g (low N)) d (Nat.land st b))) := by
  intro x hx h
  rcases bit_or.mp h with h1 | h2
  · obtain ⟨bst, br⟩ := bit_and.mp h1
    obtain ⟨_, t, ht, hct⟩ := hs x hx bst
    obtain ⟨hx1, bb⟩ := rawR_at hN hj hx hd hmb br
    have hf1 := fb _ hx1 bb
    rcases (show t = 0 ∨ t = 1 by omega) with rfl | rfl
    · simpa using hct
    · simp only [Nat.one_mul] at hct; rw [hf1] at hct; exact Bool.noConfusion hct
  · obtain ⟨hdx, hsb⟩ := shL1_at hN hj hx hd (masked_and_left hmst) h2
    obtain ⟨bst, bb⟩ := bit_and.mp hsb
    obtain ⟨_, t, ht, hct⟩ := hs (x - d) (by omega) bst
    have hf0 := fb _ (by omega) bb
    rcases (show t = 0 ∨ t = 1 by omega) with rfl | rfl
    · simp only [Nat.zero_mul, Nat.add_zero] at hct; rw [hf0] at hct; exact Bool.noConfusion hct
    · rw [Nat.one_mul, show x - d + d = x by omega] at hct; exact hct
lemma need_one {N c j d s} (hs : Need N c j d 1 s) : Fact N c true j s := by
  intro x hx h
  obtain ⟨_, t, ht, hct⟩ := hs x hx h
  have ht0 : t = 0 := by omega
  simpa [ht0] using hct
def force15 (M d b : Nat) : Nat :=
  let d2 := 2 * d
  let d4 := 4 * d
  let d8 := 8 * d
  let b2 := Nat.land b (Nat.shiftRight b d)
  let b4 := Nat.land b2 (Nat.shiftRight b2 d2)
  let b8 := Nat.land b4 (Nat.shiftRight b4 d4)
  let st16 := shR1 M (7 * d) (shR1 M (8 * d) M)
  let st8 := Nat.lor (Nat.land st16 (Nat.shiftRight b8 d8)) (shL1 M d8 (Nat.land st16 b8))
  let st4 := Nat.lor (Nat.land st8 (Nat.shiftRight b4 d4)) (shL1 M d4 (Nat.land st8 b4))
  let st2 := Nat.lor (Nat.land st4 (Nat.shiftRight b2 d2)) (shL1 M d2 (Nat.land st4 b2))
  Nat.lor (Nat.land st2 (Nat.shiftRight b d)) (shL1 M d (Nat.land st2 b))
lemma force15_sound {N : Nat} (hN : N ≤ 238) {c : Nat → Bool} {j g d b : Nat}
    (hj : j < 2 ^ g) (hn : ¬ Goal e N c) (hd : 0 < d) (hd' : d ≤ 15)
    (hmb : Masked N g b) (fb : Fact N c false j b) :
    Fact N c true j (force15 (tiles g (low N)) d b) := by
  let M := tiles g (low N)
  let b2 := Nat.land b (Nat.shiftRight b d)
  let b4 := Nat.land b2 (Nat.shiftRight b2 (2 * d))
  let b8 := Nat.land b4 (Nat.shiftRight b4 (4 * d))
  let st16 := shR1 M (7 * d) (shR1 M (8 * d) M)
  let st8 := Nat.lor (Nat.land st16 (Nat.shiftRight b8 (8 * d))) (shL1 M (8 * d) (Nat.land st16 b8))
  let st4 := Nat.lor (Nat.land st8 (Nat.shiftRight b4 (4 * d))) (shL1 M (4 * d) (Nat.land st8 b4))
  let st2 := Nat.lor (Nat.land st4 (Nat.shiftRight b2 (2 * d))) (shL1 M (2 * d) (Nat.land st4 b2))
  have hr1 : Run N c j d 1 b := run1_ok fb
  have hr2 : Run N c j d 2 b2 := by
    simpa [b2, Nat.one_mul] using run_join hN (p := 1) (q := 1) hj (by decide) (by decide) (by omega) hmb hr1 hr1
  have hmb2 : Masked N g b2 := masked_and_left hmb
  have hr4 : Run N c j d 4 b4 :=
    run_join hN (p := 2) (q := 2) hj (by decide) (by decide) (by omega) hmb2 hr2 hr2
  have hmb4 : Masked N g b4 := masked_and_left hmb2
  have hr8 : Run N c j d 8 b8 :=
    run_join hN (p := 4) (q := 4) hj (by decide) (by decide) (by omega) hmb4 hr4 hr4
  have hmb8 : Masked N g b8 := masked_and_left hmb4
  have h16 : Need N c j d 16 st16 := st15_need hN hj hn hd hd'
  have hm16 : Masked N g st16 := masked_shR1 hN
  have h8 : Need N c j d 8 st8 := need_or
    (need_left hN (p := 8) (q := 8) hj (by decide) (by decide) (by omega) hmb8 h16 hr8)
    (need_right hN (p := 8) (q := 8) hj (by decide) (by decide) (by omega) hm16 h16 hr8)
  have hm8 : Masked N g st8 := masked_or (masked_and_left hm16) (masked_shL1 hN)
  have h4 : Need N c j d 4 st4 := need_or
    (need_left hN (p := 4) (q := 4) hj (by decide) (by decide) (by omega) hmb4 h8 hr4)
    (need_right hN (p := 4) (q := 4) hj (by decide) (by decide) (by omega) hm8 h8 hr4)
  have hm4 : Masked N g st4 := masked_or (masked_and_left hm8) (masked_shL1 hN)
  have h2 : Need N c j d 2 st2 := need_or
    (need_left hN (p := 2) (q := 2) hj (by decide) (by decide) (by omega) hmb2 h4 hr2)
    (need_right hN (p := 2) (q := 2) hj (by decide) (by decide) (by omega) hm4 h4 hr2)
  have hm2 : Masked N g st2 := masked_or (masked_and_left hm4) (masked_shL1 hN)
  exact force2_ok hN hj (by omega) hm2 hmb h2 fb
def gatherAcc (f : Nat → Nat) : Nat → Nat → Nat
  | 0, acc => acc
  | n + 1, acc => gatherAcc f n (Nat.lor acc (f (Nat.add n 1)))
lemma gatherAcc_fact {N c b j} {f : Nat → Nat} :
    ∀ n acc, (∀ d, 0 < d → d ≤ n → Fact N c b j (f d)) → Fact N c b j acc →
      Fact N c b j (gatherAcc f n acc)
  | 0, _, _, ha => ha
  | n + 1, acc, hf, ha =>
    gatherAcc_fact n (Nat.lor acc (f (n + 1)))
      (fun d hd1 hdn => hf d hd1 (Nat.le_succ_of_le hdn))
      (fact_or ha (hf (n + 1) (Nat.succ_pos n) (Nat.le_refl _)))
def step (_e _g M : Nat) (s : Nat × Nat) : Nat × Nat :=
  let b := Nat.land (gatherAcc (fun d => force3 M d s.1) 118 s.2) M
  let r := Nat.land (gatherAcc (fun d => force15 M d b) 15 s.1) M
  (r, b)
def advance (e g M : Nat) : Nat → (Nat × Nat) → (Nat × Nat)
  | 0, s => s
  | n + 1, s => advance e g M n (step e g M s)
def StateOk (N g j : Nat) (c : Nat → Bool) (s : Nat × Nat) : Prop :=
  Fact N c true j s.1 ∧ Fact N c false j s.2 ∧ Masked N g s.1 ∧ Masked N g s.2 ∧
    s.1 < 2 ^ (360 * 2 ^ g) ∧ s.2 < 2 ^ (360 * 2 ^ g)
lemma land_lt_of_lt {a b k : Nat} (hb : b < k) : Nat.land a b < k :=
  lt_of_le_of_lt Nat.and_le_right hb
lemma step_sound {N g j : Nat} (hN : N ≤ 238) (hj : j < 2 ^ g) {c : Nat → Bool}
    (hn : ¬ Goal e N c) {s : Nat × Nat} (hs : StateOk N g j c s) :
    StateOk N g j c (step e g (tiles g (low N)) s) := by
  rcases hs with ⟨fr, fb, hmr, _, _, _⟩
  let M := tiles g (low N)
  have hMlt : M < 2 ^ (360 * 2 ^ g) := tiles_bound g (low_lt_360 hN)
  let b := Nat.land (gatherAcc (fun d => force3 M d s.1) 118 s.2) M
  have fb' : Fact N c false j b := fact_and_left <| gatherAcc_fact 118 s.2
    (fun d hd1 hd108 => force3_sound hN hj hn hd1 (by omega) hmr fr) fb
  have hmb' : Masked N g b := masked_and_M hN
  let r := Nat.land (gatherAcc (fun d => force15 M d b) 15 s.1) M
  have fr' : Fact N c true j r := fact_and_left <| gatherAcc_fact 15 s.1
    (fun d hd1 hd15 => force15_sound hN hj hn hd1 hd15 hmb' fb') fr
  exact ⟨fr', fb', masked_and_M hN, hmb', land_lt_of_lt hMlt, land_lt_of_lt hMlt⟩
lemma advance_sound {N g j : Nat} (hN : N ≤ 238) (hj : j < 2 ^ g) {c : Nat → Bool}
    (hn : ¬ Goal e N c) : ∀ k s, StateOk N g j c s → StateOk N g j c (advance e g (tiles g (low N)) k s)
  | 0, _, hs => hs
  | k + 1, s, hs => advance_sound hN hj hn k (step e g (tiles g (low N)) s) (step_sound hN hj hn hs)
def diffuse : Nat → Nat → Nat
  | 0, m => m
  | n + 1, m =>
    let v := diffuse n m
    Nat.lor v (Nat.shiftRight v (Nat.shiftLeft 1 n))
lemma diffuse_bit : ∀ n m i, Bit (diffuse n m) i ↔ ∃ y < 2 ^ n, Bit m (i + y)
  | 0, m, i => by
    constructor
    · intro h; exact ⟨0, by decide, by simpa [diffuse] using h⟩
    · rintro ⟨y, hy, h⟩; have hy0 : y = 0 := by omega
      subst hy0; exact h
  | n + 1, m, i => by
    rw [diffuse]
    rw [bit_or, bit_down, shl_eq, one_mul, diffuse_bit n m i, diffuse_bit n m (i + 2 ^ n)]
    constructor
    · rintro (⟨y, hy, h⟩ | ⟨y, hy, h⟩)
      · exact ⟨y, lt_of_lt_of_le hy (Nat.le_mul_of_pos_right _ (by decide)), h⟩
      · refine ⟨2 ^ n + y, ?_, ?_⟩
        · rw [Nat.pow_succ, Nat.mul_two]; omega
        · rwa [← Nat.add_assoc]
    · rintro ⟨y, hy, h⟩
      rw [Nat.pow_succ, Nat.mul_two] at hy
      by_cases hlt : y < 2 ^ n
      · exact Or.inl ⟨y, hlt, h⟩
      · refine Or.inr ⟨y - 2 ^ n, by omega, ?_⟩
        rwa [Nat.add_assoc, Nat.add_sub_of_le (by omega)]
lemma succ_testBit_uniq : ∀ (y n z : Nat), y < z →
    (n + 1).testBit y = true → (n + 1).testBit z = n.testBit z
  | 0, n, z, hz, hy => by
    rcases z with _ | z'
    · omega
    · rcases Nat.mod_two_eq_zero_or_one n with hm | hm
      · have hne : n = 2 * (n / 2) := by omega
        have hdiv : (2 * (n / 2) + 1) / 2 = n / 2 := by omega
        rw [hne]
        simp [Nat.testBit_succ, hdiv]
      · have hodd : n + 1 = 2 * (n / 2 + 1) := by omega
        rw [hodd] at hy
        simp [Nat.testBit_zero] at hy
  | y + 1, n, z, hz, hy => by
    rcases z with _ | z'
    · omega
    · by_cases heven : n % 2 = 0
      · have hne : n = 2 * (n / 2) := by omega
        have hdiv : (2 * (n / 2) + 1) / 2 = n / 2 := by omega
        rw [hne]
        simp [Nat.testBit_succ, hdiv]
      · have hno : n = 2 * (n / 2) + 1 := by omega
        have hsucc : n + 1 = 2 * (n / 2 + 1) := by omega
        have hdiv1 : (2 * (n / 2) + 1) / 2 = n / 2 := by omega
        have hdiv2 : (2 * (n / 2 + 1)) / 2 = n / 2 + 1 := by omega
        rw [hsucc, hno] at hy ⊢
        simp only [Nat.testBit_succ, hdiv1, hdiv2] at hy ⊢
        exact succ_testBit_uniq y (n / 2) z' (by omega) hy
lemma xor_sub_one_uniq {x xg y z : Nat} (hxg : 1 ≤ xg)
    (hxy : ∀ i, Bit x i → Bit xg i) (hyz : y < z)
    (hy : Bit (Nat.land x (Nat.xor xg (Nat.sub xg 1))) y)
    (hz : Bit (Nat.land x (Nat.xor xg (Nat.sub xg 1))) z) : False := by
  have hxgy : xg.testBit y = true := hxy y (bit_and.mp hy).1
  have hxorz : (xg ^^^ (xg - 1)).testBit z = true := (bit_and.mp hz).2
  rw [Nat.testBit_xor] at hxorz
  obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_le' hxg
  rw [hn, show n + 1 - 1 = n by omega] at hxorz
  rw [hn] at hxgy
  have heq := succ_testBit_uniq y n z hyz hxgy
  rw [heq] at hxorz
  simp at hxorz
lemma testBit_eq_zero_div (x i : Nat) : x.testBit i = (x / 2 ^ i).testBit 0 := by
  simp [Nat.testBit, Nat.shiftRight_eq_div_pow]
lemma testBit_zero_add_two_mul (x y : Nat) : (x + 2 * y).testBit 0 = x.testBit 0 := by
  simp [Nat.testBit_zero]
lemma eq_testBit_add_pow {S a b : Nat} (ha : a < 2 ^ S) :
    a + b * 2 ^ S = Nat.lor a (Nat.shiftLeft b S) := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [testBit_lor', testBit_shl']
  by_cases hi : i < S
  · simp only [Nat.not_le_of_gt hi, decide_false, Bool.false_and, Bool.or_false]
    have hpowS : 2 ^ S = 2 ^ (S - i) * 2 ^ i := by rw [← Nat.pow_add, Nat.sub_add_cancel (by omega)]
    have hdiv : (a + b * 2 ^ S) / 2 ^ i = a / 2 ^ i + b * 2 ^ (S - i) := by
      rw [hpowS, ← Nat.mul_assoc, Nat.add_mul_div_right _ _ (Nat.two_pow_pos _)]
    have hpow : 2 ^ (S - i) = 2 * 2 ^ (S - i - 1) := by
      calc 2 ^ (S - i) = 2 ^ (1 + (S - i - 1)) := by congr 1; omega
        _ = 2 * 2 ^ (S - i - 1) := by rw [Nat.pow_add, Nat.pow_one]
    rw [testBit_eq_zero_div (a + b * 2 ^ S), testBit_eq_zero_div a, hdiv, hpow,
        Nat.mul_left_comm b 2 _, testBit_zero_add_two_mul]
  · have hle : S ≤ i := by omega
    have hzero : a.testBit i = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le ha (Nat.pow_le_pow_right (by decide) hle))
    simp only [hle, decide_true, Bool.true_and, hzero, Bool.false_or]
    have hdivS : (a + b * 2 ^ S) / 2 ^ S = b := by
      rw [Nat.add_mul_div_right _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt ha, Nat.zero_add]
    rw [testBit_eq_zero_div (a + b * 2 ^ S), testBit_eq_zero_div b]
    conv_lhs => rw [show i = S + (i - S) by omega, Nat.pow_add, ← Nat.div_div_eq_div_mul, hdivS]
lemma lor_split {S a1 a2 b1 b2 : Nat} (ha1 : a1 < 2 ^ S) (hb1 : b1 < 2 ^ S) :
    Nat.lor (a1 + a2 * 2 ^ S) (b1 + b2 * 2 ^ S) = Nat.lor a1 b1 + Nat.lor a2 b2 * 2 ^ S := by
  have hor_lt : Nat.lor a1 b1 < 2 ^ S := Nat.or_lt_two_pow ha1 hb1
  rw [eq_testBit_add_pow ha1, eq_testBit_add_pow hb1, eq_testBit_add_pow hor_lt]
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [testBit_lor', testBit_shl']
  by_cases hi : S ≤ i <;> simp [hi, Bool.or_assoc, Bool.or_left_comm]
lemma land_split {S a1 a2 b1 b2 : Nat} (ha1 : a1 < 2 ^ S) (hb1 : b1 < 2 ^ S) :
    Nat.land (a1 + a2 * 2 ^ S) (b1 + b2 * 2 ^ S) = Nat.land a1 b1 + Nat.land a2 b2 * 2 ^ S := by
  have hand_lt : Nat.land a1 b1 < 2 ^ S := lt_of_le_of_lt Nat.and_le_left ha1
  rw [eq_testBit_add_pow ha1, eq_testBit_add_pow hb1, eq_testBit_add_pow hand_lt]
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [testBit_land', testBit_lor', testBit_shl']
  by_cases hi : S ≤ i
  · have h1 : a1.testBit i = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le ha1 (Nat.pow_le_pow_right (by decide) hi))
    have h2 : b1.testBit i = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le hb1 (Nat.pow_le_pow_right (by decide) hi))
    simp [hi, h1, h2]
  · simp [hi]
lemma xor_split {S a1 a2 b1 b2 : Nat} (ha1 : a1 < 2 ^ S) (hb1 : b1 < 2 ^ S) :
    Nat.xor (a1 + a2 * 2 ^ S) (b1 + b2 * 2 ^ S) = Nat.xor a1 b1 + Nat.xor a2 b2 * 2 ^ S := by
  have hxor_lt : Nat.xor a1 b1 < 2 ^ S := Nat.xor_lt_two_pow ha1 hb1
  rw [eq_testBit_add_pow ha1, eq_testBit_add_pow hb1, eq_testBit_add_pow hxor_lt]
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [testBit_xor', testBit_lor', testBit_shl']
  by_cases hi : S ≤ i
  · have h1 : a1.testBit i = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le ha1 (Nat.pow_le_pow_right (by decide) hi))
    have h2 : b1.testBit i = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le hb1 (Nat.pow_le_pow_right (by decide) hi))
    simp [hi, h1, h2]
  · simp [hi]
lemma sub_split {K a1 a2 b1 b2 : Nat} (hle1 : b1 ≤ a1) (hle2 : b2 ≤ a2) :
    Nat.sub (a1 + a2 * K) (b1 + b2 * K) = Nat.sub a1 b1 + Nat.sub a2 b2 * K := by
  change (a1 + a2 * K) - (b1 + b2 * K) = (a1 - b1) + (a2 - b2) * K
  zify [hle1, hle2, show b1 + b2 * K ≤ a1 + a2 * K by exact Nat.add_le_add hle1 (Nat.mul_le_mul_right K hle2)]
  ring
lemma le_lor_right (x b : Nat) : b ≤ Nat.lor x b := by
  induction b using Nat.strongRecOn generalizing x with
  | ind b ih =>
    by_cases hb0 : b = 0
    · subst hb0; exact Nat.zero_le _
    · have hdiv : (Nat.lor x b) / 2 = Nat.lor (x / 2) (b / 2) := by
        apply Nat.eq_of_testBit_eq; intro i
        rw [← Nat.testBit_succ, testBit_lor', testBit_lor', Nat.testBit_succ, Nat.testBit_succ]
      have hmod_le : b % 2 ≤ (Nat.lor x b) % 2 := by
        rcases Nat.mod_two_eq_zero_or_one b with hbm | hbm
        · omega
        · have h0 : b.testBit 0 = true := by simp [Nat.testBit_zero, hbm]
          have h0' : (Nat.lor x b).testBit 0 = true := by rw [testBit_lor', h0, Bool.or_true]
          have hm1 : (Nat.lor x b) % 2 = 1 := by
            rw [Nat.testBit_zero] at h0'
            exact of_decide_eq_true h0'
          omega
      have hrec := ih (b / 2) (Nat.div_lt_self (Nat.pos_of_ne_zero hb0) (by decide)) (x / 2)
      omega
lemma tiles_one_le_guard (n : Nat) : tiles n 1 ≤ tiles n (Nat.shiftLeft 1 238) := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [tiles, tiles, tiles_shift_eq]
    have h1 : tiles n 1 < 2 ^ (360 * 2 ^ n) := tiles_bound n one_lt_two_pow_360
    have h2 : tiles n (Nat.shiftLeft 1 238) < 2 ^ (360 * 2 ^ n) :=
      tiles_bound n (by rw [shl_eq, one_mul]; exact two_pow_238_lt_360)
    rw [show Nat.lor (tiles n 1) (Nat.shiftLeft (tiles n 1) (360 * 2 ^ n)) =
      tiles n 1 + tiles n 1 * 2 ^ (360 * 2 ^ n) from (eq_testBit_add_pow h1).symm]
    rw [show Nat.lor (tiles n (Nat.shiftLeft 1 238)) (Nat.shiftLeft (tiles n (Nat.shiftLeft 1 238)) (360 * 2 ^ n)) =
      tiles n (Nat.shiftLeft 1 238) + tiles n (Nat.shiftLeft 1 238) * 2 ^ (360 * 2 ^ n) from
        (eq_testBit_add_pow h2).symm]
    exact Nat.add_le_add ih (Nat.mul_le_mul_right _ ih)
def firstPerLane (g _M x : Nat) : Nat :=
  let guard := tiles g (Nat.shiftLeft 1 238)
  let xg := Nat.lor x guard
  Nat.land x (Nat.xor xg (Nat.sub xg (tiles g 1)))
lemma firstPerLane_sub {g M x i} (h : Bit (firstPerLane g M x) i) : Bit x i :=
  (bit_and.mp h).1
lemma firstPerLane_split {n M1 M2 x : Nat} (hx : x < 2 ^ (360 * 2 ^ (n + 1))) :
    firstPerLane (n + 1) M1 x =
      firstPerLane n M2 (x % 2 ^ (360 * 2 ^ n)) +
      firstPerLane n M2 (x / 2 ^ (360 * 2 ^ n)) * 2 ^ (360 * 2 ^ n) := by
  set S := 360 * 2 ^ n
  let x1 := x % 2 ^ S
  let x2 := x / 2 ^ S
  have hx1 : x1 < 2 ^ S := Nat.mod_lt x (Nat.two_pow_pos S)
  have hxeq : x = x1 + x2 * 2 ^ S := by rw [Nat.add_comm, Nat.mul_comm, Nat.div_add_mod]
  have hgd : tiles n (Nat.shiftLeft 1 238) < 2 ^ S :=
    tiles_bound n (by rw [shl_eq, one_mul]; exact two_pow_238_lt_360)
  have ht1 : tiles n 1 < 2 ^ S := tiles_bound n one_lt_two_pow_360
  have hle : tiles n 1 ≤ tiles n (Nat.shiftLeft 1 238) := tiles_one_le_guard n
  have hle1 : tiles n 1 ≤ Nat.lor x1 (tiles n (Nat.shiftLeft 1 238)) := le_trans hle (le_lor_right x1 _)
  have hle2 : tiles n 1 ≤ Nat.lor x2 (tiles n (Nat.shiftLeft 1 238)) := le_trans hle (le_lor_right x2 _)
  have hxg1 : Nat.lor x1 (tiles n (Nat.shiftLeft 1 238)) < 2 ^ S := Nat.or_lt_two_pow hx1 hgd
  have hxg2 : Nat.lor x2 (tiles n (Nat.shiftLeft 1 238)) < 2 ^ S := by
    apply Nat.or_lt_two_pow _ hgd
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos S), ← pow_dbl]
    exact hx
  have hsub_lt : Nat.sub (Nat.lor x1 (tiles n (Nat.shiftLeft 1 238))) (tiles n 1) < 2 ^ S :=
    lt_of_le_of_lt (Nat.sub_le _ _) hxg1
  have hxor_lt : Nat.xor (Nat.lor x1 (tiles n (Nat.shiftLeft 1 238)))
      (Nat.sub (Nat.lor x1 (tiles n (Nat.shiftLeft 1 238))) (tiles n 1)) < 2 ^ S :=
    Nat.xor_lt_two_pow hxg1 hsub_lt
  unfold firstPerLane
  dsimp only
  rw [tiles, tiles, tiles_shift_eq]
  conv_lhs =>
    rw [← eq_testBit_add_pow hgd, ← eq_testBit_add_pow ht1, hxeq]
    rw [lor_split hx1 hgd, sub_split hle1 hle2, xor_split hxg1 hsub_lt, land_split hx1 hxor_lt]
lemma bit_lt_bound {a k i : Nat} (ha : a < 2 ^ k) (hb : Bit a i) : i < k := by
  by_contra h
  have := Nat.testBit_lt_two_pow (lt_of_lt_of_le ha (Nat.pow_le_pow_right (by decide) (by omega : k ≤ i)))
  rw [Bit, this] at hb
  exact Bool.noConfusion hb
lemma firstPerLane_uniq {N g M x j y z : Nat} (hN : N ≤ 360) (hx : x < 2 ^ (360 * 2 ^ g))
    (hj : j < 2 ^ g) (hy : y < N) (hz : z < N)
    (hby : AtBit j (firstPerLane g M x) y) (hbz : AtBit j (firstPerLane g M x) z) : y = z := by
  induction g generalizing x j M with
  | zero =>
    have hj0 : j = 0 := by simpa using hj
    subst hj0
    simp only [AtBit, Nat.mul_zero, Nat.zero_add] at hby hbz
    unfold firstPerLane tiles at hby hbz
    by_contra hne
    have hge : 1 ≤ Nat.lor x (Nat.shiftLeft 1 238) := by
      have : 1 ≤ Nat.shiftLeft 1 238 := by rw [shl_eq, one_mul]; exact Nat.one_le_two_pow
      exact le_trans this (le_lor_right x _)
    have hsub : ∀ i, Bit x i → Bit (Nat.lor x (Nat.shiftLeft 1 238)) i := fun i h => bit_or.mpr (Or.inl h)
    rcases lt_trichotomy y z with hyz | rfl | hzy
    · exact xor_sub_one_uniq hge hsub hyz hby hbz
    · exact hne rfl
    · exact xor_sub_one_uniq hge hsub hzy hbz hby
  | succ n ih =>
    have hx' := hx
    rw [firstPerLane_split hx'] at hby hbz
    set S := 360 * 2 ^ n
    have hlt1 : firstPerLane n 0 (x % 2 ^ S) < 2 ^ S := by
      have hm : firstPerLane n 0 (x % 2 ^ S) ≤ x % 2 ^ S := Nat.and_le_left
      exact lt_of_le_of_lt hm (Nat.mod_lt _ (Nat.two_pow_pos S))
    have hdiv : x / 2 ^ S < 2 ^ S := by
      rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos S), ← pow_dbl]
      exact hx
    rw [eq_testBit_add_pow hlt1] at hby hbz
    by_cases hjn : j < 2 ^ n
    · have hby' : Bit (firstPerLane n 0 (x % 2 ^ S)) (360 * j + y) := by
        rcases bit_or.mp hby with h1 | h2
        · exact h1
        · obtain ⟨hge, _⟩ := bit_up.mp h2
          exfalso; have := Nat.mul_le_mul_left 360 hjn; omega
      have hbz' : Bit (firstPerLane n 0 (x % 2 ^ S)) (360 * j + z) := by
        rcases bit_or.mp hbz with h1 | h2
        · exact h1
        · obtain ⟨hge, _⟩ := bit_up.mp h2
          exfalso; have := Nat.mul_le_mul_left 360 hjn; omega
      exact ih (Nat.mod_lt _ (Nat.two_pow_pos S)) hjn hby' hbz'
    · have hj2 : j - 2 ^ n < 2 ^ n := by rw [Nat.pow_succ] at hj; omega
      have hSne : S ≤ 360 * j := Nat.mul_le_mul_left 360 (by omega)
      have hle : S ≤ 360 * j + y := by omega
      have hle2 : S ≤ 360 * j + z := by omega
      have hby' : AtBit (j - 2 ^ n) (firstPerLane n 0 (x / 2 ^ S)) y := by
        rcases bit_or.mp hby with h1 | h2
        · exact False.elim (Nat.not_lt_of_le hle (bit_lt_bound hlt1 h1))
        · obtain ⟨_, hb⟩ := bit_up.mp h2
          simpa [AtBit, show 360 * j + y - S = 360 * (j - 2 ^ n) + y by rw [Nat.mul_sub_left_distrib]; omega] using hb
      have hbz' : AtBit (j - 2 ^ n) (firstPerLane n 0 (x / 2 ^ S)) z := by
        rcases bit_or.mp hbz with h1 | h2
        · exact False.elim (Nat.not_lt_of_le hle2 (bit_lt_bound hlt1 h1))
        · obtain ⟨_, hb⟩ := bit_up.mp h2
          simpa [AtBit, show 360 * j + z - S = 360 * (j - 2 ^ n) + z by rw [Nat.mul_sub_left_distrib]; omega] using hb
      exact ih hdiv hj2 hby' hbz'
-- For one difference, find cells in windows with two or three free
-- positions and the remainder blue. Count by doubling the window.
private def fields (u b d : Nat) : Nat × Nat :=
  let d2 := 2 * d
  let d4 := 4 * d
  let d8 := 8 * d
  let b2 := Nat.land b (Nat.shiftRight b d)
  let b4 := Nat.land b2 (Nat.shiftRight b2 d2)
  let b8 := Nat.land b4 (Nat.shiftRight b4 d4)
  let u2 := Nat.lor (Nat.land u (Nat.shiftRight b d)) (Nat.land b (Nat.shiftRight u d))
  let u4 := Nat.lor (Nat.land u2 (Nat.shiftRight b2 d2)) (Nat.land b2 (Nat.shiftRight u2 d2))
  let u8 := Nat.lor (Nat.land u4 (Nat.shiftRight b4 d4)) (Nat.land b4 (Nat.shiftRight u4 d4))
  let t2 := Nat.land u (Nat.shiftRight u d)
  let t4 := Nat.lor (Nat.lor (Nat.land t2 (Nat.shiftRight b2 d2)) (Nat.land b2 (Nat.shiftRight t2 d2))) (Nat.land u2 (Nat.shiftRight u2 d2))
  let t8 := Nat.lor (Nat.lor (Nat.land t4 (Nat.shiftRight b4 d4)) (Nat.land b4 (Nat.shiftRight t4 d4))) (Nat.land u4 (Nat.shiftRight u4 d4))
  let t16 := Nat.lor (Nat.lor (Nat.land t8 (Nat.shiftRight b8 d8)) (Nat.land b8 (Nat.shiftRight t8 d8))) (Nat.land u8 (Nat.shiftRight u8 d8))
  let v4 := Nat.lor (Nat.land t2 (Nat.shiftRight u2 d2)) (Nat.land u2 (Nat.shiftRight t2 d2))
  let v8 := Nat.lor
    (Nat.lor (Nat.land t4 (Nat.shiftRight u4 d4)) (Nat.land u4 (Nat.shiftRight t4 d4)))
    (Nat.lor (Nat.land v4 (Nat.shiftRight b4 d4)) (Nat.land b4 (Nat.shiftRight v4 d4)))
  let v16 := Nat.lor
    (Nat.lor (Nat.land t8 (Nat.shiftRight u8 d8)) (Nat.land u8 (Nat.shiftRight t8 d8)))
    (Nat.lor (Nat.land v8 (Nat.shiftRight b8 d8)) (Nat.land b8 (Nat.shiftRight v8 d8)))
  let spread := fun x =>
    let p := Nat.lor x (Nat.shiftLeft x d)
    let q := Nat.lor p (Nat.shiftLeft p d2)
    let r := Nat.lor q (Nat.shiftLeft q d4)
    Nat.land u (Nat.lor r (Nat.shiftLeft r d8))
  (spread t16, spread v16)

private def gatherFields (u b : Nat) : Nat → Nat → Nat → Nat → Nat → (Nat × Nat) × Nat × Nat
  | 0, a, c, aa, cc => ((a, c), aa, cc)
  | n + 1, a, c, aa, cc =>
    let w := fields u b (Nat.add n 1)
    gatherFields u b n (Nat.lor a w.1) (Nat.lor c w.2)
      (Nat.lor aa (Nat.land a w.1)) (Nat.lor cc (Nat.land c w.2))

private def prefer (ones M preferred backup : Nat) : Nat :=
  let flags := Nat.land ones (diffuse 8 preferred)
  let nonempty := Nat.sub (Nat.shiftLeft flags 238) flags
  Nat.lor preferred (Nat.land backup (Nat.xor M nonempty))

private def pool (g M : Nat) (s : Nat × Nat) : Nat :=
  let u := Nat.land M (Nat.land (Nat.xor M s.1) (Nat.xor M s.2))
  let both := gatherFields u s.2 15 0 0 0 0
  let ones := tiles g 1
  let m2 := prefer ones M both.2.1 both.1.1
  let m3 := prefer ones M both.2.2 both.1.2
  let best := prefer ones M m2 (prefer ones M m3 u)
  let middle := Nat.land best (tiles g (Nat.shiftLeft (low 122) 58))
  let centre := Nat.land best (tiles g (Nat.shiftLeft (low 74) 82))
  prefer ones M centre (prefer ones M middle best)

def pickMask (g M : Nat) (s : Nat × Nat) : Nat :=
  firstPerLane g M (Nat.land M (pool g M s))

lemma pickMask_props {N g : Nat} (hN : N ≤ 238) (s : Nat × Nat) :
    let M := tiles g (low N)
    let mask := pickMask g M s
    Masked N g mask ∧ mask < 2 ^ (360 * 2 ^ g) ∧
    ∀ j y z, j < 2 ^ g → y < N → z < N → AtBit j mask y → AtBit j mask z → y = z := by
  dsimp only
  let M := tiles g (low N)
  let x := Nat.land M (pool g M s)
  have hMlt : M < 2 ^ (360 * 2 ^ g) := tiles_bound g (low_lt_360 hN)
  have hx : x < 2 ^ (360 * 2 ^ g) := lt_of_le_of_lt Nat.and_le_left hMlt
  refine ⟨?_, lt_of_le_of_lt Nat.and_le_left hx, ?_⟩
  · intro j w hj hlo hhi h
    exact masked_M N g hN j w hj hlo hhi (bit_and.mp (firstPerLane_sub h)).1
  · intro j y z hj hy hz hby hbz
    exact firstPerLane_uniq (by omega) hx hj hy hz hby hbz

def splitLanes (g M : Nat) (s : Nat × Nat) : Nat × Nat :=
  let mask := pickMask g M s
  let off := Nat.shiftLeft 360 g
  (Nat.lor (Nat.lor s.1 mask) (Nat.shiftLeft s.1 off),
   Nat.lor s.2 (Nat.shiftLeft (Nat.lor s.2 mask) off))
lemma splitLanes_sound {N g : Nat} (hN : N ≤ 238) {c : Nat → Bool} {s : Nat × Nat} {j : Nat}
    (hj : j < 2 ^ g) (hs : StateOk N g j c s) (hms1 : Masked N g s.1) (hms2 : Masked N g s.2)
    (h1lt : s.1 < 2 ^ (360 * 2 ^ g)) (h2lt : s.2 < 2 ^ (360 * 2 ^ g)) :
    let sp := splitLanes g (tiles g (low N)) s
    ∃ j', (j' = j ∨ j' = j + 2 ^ g) ∧ j' < 2 ^ (g + 1) ∧ StateOk N (g + 1) j' c sp := by
  dsimp only [splitLanes]
  set M := tiles g (low N)
  set mask := pickMask g M s
  set off := 360 * 2 ^ g
  have hoff : Nat.shiftLeft 360 g = off := tiles_shift_eq g
  obtain ⟨hmask_m, hmask_lt, hmask_uniq⟩ := pickMask_props hN s
  have hs1m_lt : Nat.lor s.1 mask < 2 ^ off := Nat.or_lt_two_pow h1lt hmask_lt
  have hs2m_lt : Nat.lor s.2 mask < 2 ^ off := Nat.or_lt_two_pow h2lt hmask_lt
  have hs1'_lt : Nat.lor (Nat.lor s.1 mask) (Nat.shiftLeft s.1 (Nat.shiftLeft 360 g)) < 2 ^ (360 * 2 ^ (g + 1)) := by
    rw [hoff]
    have hexp : 360 * 2 ^ (g + 1) = off + off := by rw [Nat.pow_succ, Nat.mul_two, Nat.mul_add]
    rw [hexp]
    apply Nat.or_lt_two_pow
    · rw [Nat.pow_add]; exact lt_of_lt_of_le hs1m_lt (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _))
    · rw [Nat.pow_add, shl_eq]; exact Nat.mul_lt_mul_of_pos_right h1lt (Nat.two_pow_pos _)
  have hs2'_lt : Nat.lor s.2 (Nat.shiftLeft (Nat.lor s.2 mask) (Nat.shiftLeft 360 g)) < 2 ^ (360 * 2 ^ (g + 1)) := by
    rw [hoff]
    have hexp : 360 * 2 ^ (g + 1) = off + off := by rw [Nat.pow_succ, Nat.mul_two, Nat.mul_add]
    rw [hexp]
    apply Nat.or_lt_two_pow
    · rw [Nat.pow_add]; exact lt_of_lt_of_le h2lt (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _))
    · rw [Nat.pow_add, shl_eq]; exact Nat.mul_lt_mul_of_pos_right hs2m_lt (Nat.two_pow_pos _)
  have hm_lor : ∀ a b, Masked N g a → Masked N g b → a < 2 ^ off → b < 2 ^ off →
      Masked N (g + 1) (Nat.lor a (Nat.shiftLeft b (Nat.shiftLeft 360 g))) := by
    intro a b ha hb halt _ k x hk hxlo hxhi hkx
    rw [hoff] at hkx
    rcases bit_or.mp hkx with hL | hR
    · have hklt : k < 2 ^ g := by
        by_contra hge
        have hkle : off ≤ 360 * k := Nat.mul_le_mul_left 360 (by omega)
        exact Nat.not_lt_of_le (by omega) (bit_lt_bound halt hL)
      exact ha k x hklt hxlo hxhi hL
    · obtain ⟨hle, hbb⟩ := bit_up.mp hR
      have hkge : 2 ^ g ≤ k := by
        by_contra hlt
        have : 360 * k + x < off := by omega
        omega
      have hk' : k - 2 ^ g < 2 ^ g := by rw [Nat.pow_succ] at hk; omega
      have hsub_eq : 360 * k + x - off = 360 * (k - 2 ^ g) + x := by rw [Nat.mul_sub_left_distrib]; omega
      rw [hsub_eq] at hbb
      exact hb (k - 2 ^ g) x hk' hxlo hxhi hbb
  have hms1' : Masked N (g + 1) (Nat.lor (Nat.lor s.1 mask) (Nat.shiftLeft s.1 (Nat.shiftLeft 360 g))) :=
    hm_lor (Nat.lor s.1 mask) s.1 (masked_or hms1 hmask_m) hms1 hs1m_lt h1lt
  have hms2' : Masked N (g + 1) (Nat.lor s.2 (Nat.shiftLeft (Nat.lor s.2 mask) (Nat.shiftLeft 360 g))) :=
    hm_lor s.2 (Nat.lor s.2 mask) hms2 (masked_or hms2 hmask_m) h2lt hs2m_lt
  have h_lo_1 : ∀ x < N, AtBit j (Nat.lor (Nat.lor s.1 mask) (Nat.shiftLeft s.1 (Nat.shiftLeft 360 g))) x ↔
      AtBit j s.1 x ∨ AtBit j mask x := by
    intro x hx
    rw [hoff, AtBit, bit_or, bit_up]
    have hlt : 360 * j + x < off := by omega
    simp only [Nat.not_le_of_gt hlt, false_and, or_false, AtBit]
    exact bit_or
  have h_lo_2 : ∀ x < N, AtBit j (Nat.lor s.2 (Nat.shiftLeft (Nat.lor s.2 mask) (Nat.shiftLeft 360 g))) x ↔
      AtBit j s.2 x := by
    intro x hx
    rw [hoff, AtBit, bit_or, bit_up]
    have hlt : 360 * j + x < off := by omega
    simp [Nat.not_le_of_gt hlt, AtBit]
  have h_hi_1 : ∀ x < N, AtBit (j + 2 ^ g) (Nat.lor (Nat.lor s.1 mask) (Nat.shiftLeft s.1 (Nat.shiftLeft 360 g))) x ↔
      AtBit j s.1 x := by
    intro x hx
    rw [hoff, AtBit, bit_or, bit_up]
    have hle : off ≤ 360 * (j + 2 ^ g) + x := by rw [Nat.mul_add]; omega
    have hnone : ¬ Bit (Nat.lor s.1 mask) (360 * (j + 2 ^ g) + x) :=
      fun hb => Nat.not_lt_of_le hle (bit_lt_bound hs1m_lt hb)
    simp only [hnone, false_or, hle, true_and]
    rw [show 360 * (j + 2 ^ g) + x - off = 360 * j + x by rw [Nat.mul_add]; omega]
    rfl
  have h_hi_2 : ∀ x < N, AtBit (j + 2 ^ g) (Nat.lor s.2 (Nat.shiftLeft (Nat.lor s.2 mask) (Nat.shiftLeft 360 g))) x ↔
      AtBit j s.2 x ∨ AtBit j mask x := by
    intro x hx
    rw [hoff, AtBit, bit_or, bit_up]
    have hle : off ≤ 360 * (j + 2 ^ g) + x := by rw [Nat.mul_add]; omega
    have hnone : ¬ Bit s.2 (360 * (j + 2 ^ g) + x) :=
      fun hb => Nat.not_lt_of_le hle (bit_lt_bound h2lt hb)
    simp only [hnone, false_or, hle, true_and]
    rw [show 360 * (j + 2 ^ g) + x - off = 360 * j + x by rw [Nat.mul_add]; omega]
    exact bit_or
  rcases hs with ⟨fr, fb, _, _, _, _⟩
  by_cases hex : ∃ p < N, AtBit j mask p
  · obtain ⟨p, hp, hmp⟩ := hex
    cases hcp : c p with
    | true =>
      refine ⟨j, Or.inl rfl, lt_of_lt_of_le hj (by rw [Nat.pow_succ]; omega), ?_, ?_, hms1', hms2', hs1'_lt, hs2'_lt⟩
      · intro x hx hx1
        rcases (h_lo_1 x hx).mp hx1 with hs1x | hmx
        · exact fr x hx hs1x
        · rw [hmask_uniq j x p hj hx hp hmx hmp]; exact hcp
      · intro x hx hx2
        exact fb x hx ((h_lo_2 x hx).mp hx2)
    | false =>
      refine ⟨j + 2 ^ g, Or.inr rfl, by rw [Nat.pow_succ, Nat.mul_two]; omega, ?_, ?_, hms1', hms2', hs1'_lt, hs2'_lt⟩
      · intro x hx hx1
        exact fr x hx ((h_hi_1 x hx).mp hx1)
      · intro x hx hx2
        rcases (h_hi_2 x hx).mp hx2 with hs2x | hmx
        · exact fb x hx hs2x
        · rw [hmask_uniq j x p hj hx hp hmx hmp]; exact hcp
  · refine ⟨j, Or.inl rfl, lt_of_lt_of_le hj (by rw [Nat.pow_succ]; omega), ?_, ?_, hms1', hms2', hs1'_lt, hs2'_lt⟩
    · intro x hx hx1
      rcases (h_lo_1 x hx).mp hx1 with hs1x | hmx
      · exact fr x hx hs1x
      · exact False.elim (hex ⟨x, hx, hmx⟩)
    · intro x hx hx2
      exact fb x hx ((h_lo_2 x hx).mp hx2)

def splitCell (a : Nat) : Nat := Nat.land (Nat.shiftRight a 1) 255
def nextCode (a : Nat) : Nat := Nat.shiftRight a 9

structure Block where
  size : Nat
  red : Nat
  blue : Nat
  tailCode : Nat
def leaf (s : Nat × Nat) (next : Nat) : Block := ⟨1, s.1, s.2, next⟩
def collect : Nat → Nat → (Nat × Nat) → Block
  | 0, code, s => leaf s code
  | h + 1, code, s =>
    match Nat.beq (Nat.land code 1) 0 with
    | true => leaf s (Nat.shiftRight code 1)
    | false =>
      let p := splitCell code
      let bit := Nat.shiftLeft 1 p
      let l := collect h (nextCode code) (Nat.lor s.1 bit, s.2)
      let r := collect h l.tailCode (s.1, Nat.lor s.2 bit)
      let off := Nat.mul 360 l.size
      ⟨Nat.add l.size r.size, joinBits off l.red r.red,
        joinBits off l.blue r.blue, r.tailCode⟩
lemma collect_cover {N : Nat} (hN : N ≤ 238) {c : Nat → Bool} :
    ∀ h code (s : Nat × Nat), Fact N c true 0 s.1 → Fact N c false 0 s.2 →
      0 < (collect h code s).size ∧
      ∃ j < (collect h code s).size, Fact N c true j (collect h code s).red ∧ Fact N c false j (collect h code s).blue
  | 0, code, s, fr, fb => by
    simp only [collect, leaf]
    exact ⟨by decide, 0, by decide, fr, fb⟩
  | h + 1, code, s, fr, fb => by
    rw [collect]
    cases hb0 : Nat.beq (Nat.land code 1) 0
    · dsimp only
      let p := splitCell code
      let bit := Nat.shiftLeft 1 p
      have hbit_uniq : ∀ x, Bit bit x → x = p := by
        intro x hx
        obtain ⟨hle, hb1⟩ := bit_up.mp hx
        have : x - p = 0 := by
          cases hd : x - p with
          | zero => rfl
          | succ m =>
            have hb1' : Nat.testBit 1 (m + 1) = true := by simpa [Bit, hd] using hb1
            simp [Nat.testBit_succ] at hb1'
        omega
      let l := collect h (nextCode code) (Nat.lor s.1 bit, s.2)
      let r := collect h l.tailCode (s.1, Nat.lor s.2 bit)
      cases hcp : c p with
      | true =>
        have fr' : Fact N c true 0 (Nat.lor s.1 bit) := fun x hx h' =>
          (bit_or.mp h').elim (fr x hx) (fun hb => by rw [hbit_uniq x (by simpa using hb)]; exact hcp)
        rcases collect_cover hN h (nextCode code) (Nat.lor s.1 bit, s.2) fr' fb with
          ⟨hlpos, j, hj, hfrj, hfbj⟩
        refine ⟨Nat.add_pos_left hlpos _, j, lt_of_lt_of_le hj (Nat.le_add_right _ _), ?_, ?_⟩
        · intro x hx hrx
          have hlt : 360 * j + x < 360 * l.size := by dsimp only [l] at *; omega
          exact hfrj x hx ((join_lo hlt).mp hrx)
        · intro x hx hbx
          have hlt : 360 * j + x < 360 * l.size := by dsimp only [l] at *; omega
          exact hfbj x hx ((join_lo hlt).mp hbx)
      | false =>
        have fb' : Fact N c false 0 (Nat.lor s.2 bit) := fun x hx h' =>
          (bit_or.mp h').elim (fb x hx) (fun hb => by rw [hbit_uniq x (by simpa using hb)]; exact hcp)
        rcases collect_cover hN h l.tailCode (s.1, Nat.lor s.2 bit) fr fb' with
          ⟨hrpos, j, hj, hfrj, hfbj⟩
        refine ⟨Nat.add_pos_right _ hrpos, l.size + j, Nat.add_lt_add_left hj l.size, ?_, ?_⟩
        · intro x hx hrx
          have hle : 360 * l.size ≤ 360 * (l.size + j) + x := by rw [Nat.mul_add]; omega
          have hsub : 360 * (l.size + j) + x - 360 * l.size = 360 * j + x := by rw [Nat.mul_add]; omega
          have := (join_hi hle).mp hrx
          rw [hsub] at this
          exact hfrj x hx this
        · intro x hx hbx
          have hle : 360 * l.size ≤ 360 * (l.size + j) + x := by rw [Nat.mul_add]; omega
          have hsub : 360 * (l.size + j) + x - 360 * l.size = 360 * j + x := by rw [Nat.mul_add]; omega
          have := (join_hi hle).mp hbx
          rw [hsub] at this
          exact hfbj x hx this
    · dsimp only [leaf]
      exact ⟨by decide, 0, by decide, fr, fb⟩
def ClosedState (e N : Nat) (s : Nat × Nat) : Prop :=
  ∀ c : Nat → Bool, ¬ Goal e N c → Fact N c true 0 s.1 → Fact N c false 0 s.2 → False
private structure Lanes where
  count : Nat
  red : Nat
  blue : Nat

private def compact : Nat → Nat → (Nat × Nat) → Lanes
  | 0, a, s =>
    match Nat.beq a 0 with
    | true => ⟨0, 0, 0⟩
    | false => ⟨1, s.1, s.2⟩
  | g + 1, a, s =>
    match Nat.beq a 0 with
    | true => ⟨0, 0, 0⟩
    | false =>
      -- A full block already has its lanes in consecutive order.
      match Nat.beq a (tiles (g + 1) 1) with
      | true => ⟨Nat.shiftLeft 1 (g + 1), s.1, s.2⟩
      | false =>
        let off := Nat.shiftLeft 360 g
        let keep := low off
        let l := compact g (Nat.land a keep) (Nat.land s.1 keep, Nat.land s.2 keep)
        let r := compact g (Nat.shiftRight a off) (Nat.shiftRight s.1 off, Nat.shiftRight s.2 off)
        ⟨Nat.add l.count r.count, joinBits (Nat.mul 360 l.count) l.red r.red,
          joinBits (Nat.mul 360 l.count) l.blue r.blue⟩

private lemma nonzero_mask {a i : Nat} (h : Bit a i) : Nat.beq a 0 = false := by
  cases e : Nat.beq a 0 with
  | false => rfl
  | true =>
    have hz := Nat.beq_eq.mp e
    simp [hz, Bit] at h

private lemma compact_cover {c : Nat → Bool} :
    ∀ (g a : Nat) (s : Nat × Nat) (j : Nat),
      j < 2 ^ g → Bit a (360 * j) →
      Fact 238 c true j s.1 → Fact 238 c false j s.2 →
      ∃ k < (compact g a s).count, Fact 238 c true k (compact g a s).red ∧
        Fact 238 c false k (compact g a s).blue := by
  intro g
  induction g with
  | zero =>
    intro a s j hj ha hr hb
    rw [compact, nonzero_mask ha]
    exact ⟨j, by simpa using hj, hr, hb⟩
  | succ g ih =>
    intro a s j hj ha hr hb
    let off := Nat.shiftLeft 360 g
    let keep := low off
    let l := compact g (Nat.land a keep) (Nat.land s.1 keep, Nat.land s.2 keep)
    let r := compact g (Nat.shiftRight a off) (Nat.shiftRight s.1 off, Nat.shiftRight s.2 off)
    have hoff : off = 360 * 2 ^ g := tiles_shift_eq g
    rw [compact, nonzero_mask ha]
    cases hfull : Nat.beq a (tiles (g + 1) 1)
    case true =>
      refine ⟨j, ?_, hr, hb⟩
      change j < (1 : Nat) <<< (g + 1)
      simpa only [Nat.shiftLeft_eq, one_mul] using hj
    change ∃ k < l.count + r.count, Fact 238 c true k (joinBits (360*l.count) l.red r.red) ∧
      Fact 238 c false k (joinBits (360*l.count) l.blue r.blue)
    by_cases hleft : j < 2 ^ g
    · have ha' : Bit (Nat.land a keep) (360*j) := bit_and.mpr ⟨ha, bit_low.mpr (by omega)⟩
      obtain ⟨k,hk,hfr,hfb⟩ :=
        ih _ (Nat.land s.1 keep, Nat.land s.2 keep) j hleft ha' (fact_and_left hr) (fact_and_left hb)
      change k < l.count at hk
      refine ⟨k, by omega, ?_, ?_⟩
      · intro x hx h
        exact hfr x hx ((join_lo (by omega : 360*k+x < 360*l.count)).mp h)
      · intro x hx h
        exact hfb x hx ((join_lo (by omega : 360*k+x < 360*l.count)).mp h)
    · let j' := j - 2 ^ g
      have hj' : j' < 2 ^ g := by
        rw [Nat.pow_succ] at hj
        dsimp [j']
        omega
      have hshift (x : Nat) : 360*j' + x + off = 360*j + x := by
        dsimp [j']
        omega
      have ha' : Bit (Nat.shiftRight a off) (360*j') :=
        bit_down.mpr (by simpa only [Nat.add_zero] using (hshift 0).symm ▸ ha)
      have shiftFact {v : Bool} {m : Nat} (hf : Fact 238 c v j m) :
          Fact 238 c v j' (Nat.shiftRight m off) := by
        intro x hx h
        have hx' := bit_down.mp h
        change Bit m (360*j'+x+off) at hx'
        rw [hshift] at hx'
        exact hf x hx hx'
      obtain ⟨k,hk,hfr,hfb⟩ := ih _ (Nat.shiftRight s.1 off, Nat.shiftRight s.2 off) j' hj' ha'
        (shiftFact hr) (shiftFact hb)
      change k < r.count at hk
      refine ⟨l.count+k, by omega, ?_, ?_⟩
      · intro x hx h
        have hc := (join_hi (by omega : 360*l.count ≤ 360*(l.count+k)+x)).mp h
        exact hfr x hx (by
          change Bit r.red (360*(l.count+k)+x-360*l.count) at hc
          rwa [show 360*(l.count+k)+x-360*l.count = 360*k+x by omega] at hc)
      · intro x hx h
        have hc := (join_hi (by omega : 360*l.count ≤ 360*(l.count+k)+x)).mp h
        exact hfb x hx (by
          change Bit r.blue (360*(l.count+k)+x-360*l.count) at hc
          rwa [show 360*(l.count+k)+x-360*l.count = 360*k+x by omega] at hc)

private def width (n : Nat) : Nat :=
  match Nat.ble n 1 with
  | true => 0
  | false => Nat.succ (Nat.log2 (Nat.sub n 1))

private lemma width_ge (n : Nat) : n ≤ 2 ^ width n := by
  by_cases hn : n ≤ 1
  · simpa [width, Nat.ble_eq.mpr hn] using hn
  · have hn' : Nat.ble n 1 = false := by
      cases h : Nat.ble n 1
      · rfl
      · exact False.elim (hn (Nat.ble_eq.mp h))
    have hlt := (Nat.log2_lt (n := n-1) (by omega)).mp (Nat.lt_succ_self (n-1).log2)
    simpa [width, hn'] using (show n ≤ 2 ^ ((n-1).log2+1) by omega)

private def active (g n : Nat) : Nat := Nat.land (tiles g 1) (low (Nat.mul 360 n))

private lemma active_bit {g n j : Nat} (hj : j < 2 ^ g) (hn : j < n) :
    Bit (active g n) (360*j) := by
  refine bit_and.mpr ⟨?_, bit_low.mpr (Nat.mul_lt_mul_of_pos_left hn (by decide : 0 < 360))⟩
  exact (tile_bit g one_lt_two_pow_360 hj (by decide : 0 < 360)).mpr
    (by simp [Bit] : Bit 1 0)

private def unresolved (a : Nat) (s : Nat × Nat) : Nat :=
  Nat.land a (Nat.xor a (diffuse 8 (Nat.land s.1 s.2)))

private lemma unresolved_bit {g j c a s} (hj : j < 2 ^ g) (hs : StateOk 238 g j c s)
    (ha : Bit a (360 * j)) : Bit (unresolved a s) (360 * j) := by
  apply bit_and.mpr
  refine ⟨ha, ?_⟩
  unfold Bit
  rw [testBit_xor', show a.testBit (360 * j) = true from ha]
  cases eq : (diffuse 8 (Nat.land s.1 s.2)).testBit (360 * j) with
  | false => rfl
  | true =>
    exfalso
    obtain ⟨x, hx, hb⟩ := (diffuse_bit 8 (Nat.land s.1 s.2) (360 * j)).mp eq
    obtain ⟨hr, hb⟩ := bit_and.mp hb
    have hlt : x < 238 := by
      by_contra! h
      exact hs.2.2.1 j x hj h (by omega) hr
    exact Bool.noConfusion ((hs.1 x hlt hr).symm.trans (hs.2.1 x hlt hb))

private def clipped (g : Nat) (r b : Nat) : Nat × Nat :=
  let M := tiles g (low 238)
  (Nat.land r M, Nat.land b M)

private lemma clip_sound {c : Nat → Bool} {g j r b : Nat}
    (hr : Fact 238 c true j r) (hb : Fact 238 c false j b) :
    StateOk 238 g j c (clipped g r b) := by
  have hM := tiles_bound g (low_lt_360 (by decide : 238 ≤ 238))
  exact ⟨fact_and_left hr, fact_and_left hb, masked_and_M (by decide),
    masked_and_M (by decide), land_lt_of_lt hM, land_lt_of_lt hM⟩

-- After a split put the two live prefixes next to each other. This
-- keeps the large natural numbers in the next propagation round short.
private def packSplit (g n x : Nat) : Nat :=
  let lim := Nat.mul 360 n
  joinBits lim x (Nat.land (Nat.shiftRight x (Nat.shiftLeft 360 g)) (low lim))

private lemma packSplit_sound {c : Nat → Bool} {v : Bool} {g n k j x : Nat}
    (hk : k < n) (hj : j = k ∨ j = k + 2 ^ g) (hf : Fact 238 c v j x) :
    Fact 238 c v (if j = k then k else k+n) (packSplit g n x) := by
  intro i hi h
  unfold packSplit at h
  rcases hj with rfl | rfl
  · simp only [if_true] at h
    exact hf i hi ((join_lo (by omega : 360*j+i < 360*n)).mp h)
  · have hn : k + 2 ^ g ≠ k := by have := Nat.two_pow_pos g; omega
    simp only [if_neg hn] at h
    have hb := bit_down.mp (bit_and.mp ((join_hi (by omega : 360*n ≤ 360*(k+n)+i)).mp h)).1
    change Bit x (360*(k+n)+i-360*n + Nat.shiftLeft 360 g) at hb
    rw [tiles_shift_eq, show 360*(k+n)+i-360*n + 360*2^g = 360*(k+2^g)+i by omega] at hb
    exact hf i hi hb

private def trail (e : Nat) : List Nat → Nat → Nat → (Nat × Nat) → Bool
  | [], g, a, s => Nat.beq (unresolved a (advance e g (tiles g (low 238)) 3 s)) 0
  | fuel :: tail, g, a, s =>
    let t := advance e g (tiles g (low 238)) fuel s
    let a' := unresolved a t
    match Nat.beq a' 0 with
    | true => true
    | false =>
      let z := compact g a' t
      let g' := width z.count
      let s' := clipped g' z.red z.blue
      match tail with
      | [] => trail e tail g' (active g' z.count) s'
      | _ :: _ =>
        let sp := splitLanes g' (tiles g' (low 238)) s'
        trail e tail (Nat.add g' 1) (active (Nat.add g' 1) (Nat.add z.count z.count))
          (clipped (Nat.add g' 1) (packSplit g' z.count sp.1) (packSplit g' z.count sp.2))

private lemma trail_sound {e : Nat} {c : Nat → Bool} (hn : ¬ Goal e 238 c) :
    ∀ (rounds : List Nat) (g a : Nat) (s : Nat × Nat) (j : Nat),
      j < 2 ^ g → StateOk 238 g j c s → Bit a (360 * j) →
      trail e rounds g a s = true → False := by
  intro rounds
  induction rounds with
  | nil =>
    intro g a s j hj hs ha h
    have ht := advance_sound (by decide) hj hn 3 s hs
    rw [trail, nonzero_mask (unresolved_bit hj ht ha)] at h
    contradiction
  | cons fuel rounds ih =>
    intro g a s j hj hs ha h
    let t := advance e g (tiles g (low 238)) fuel s
    let a' := unresolved a t
    let z := compact g a' t
    let g' := width z.count
    have ht : StateOk 238 g j c t := advance_sound (by decide) hj hn fuel s hs
    have ha' : Bit a' (360 * j) := unresolved_bit hj ht ha
    obtain ⟨k, hk, hfr, hfb⟩ := compact_cover g a' t j hj ha' ht.1 ht.2.1
    change k < z.count at hk
    have hw : z.count ≤ 2 ^ g' := width_ge z.count
    have hk' : k < 2 ^ g' := lt_of_lt_of_le hk hw
    have hclip : StateOk 238 g' k c (clipped g' z.red z.blue) := clip_sound hfr hfb
    change (match Nat.beq a' 0 with | true => true | false => _) = true at h
    rw [nonzero_mask ha'] at h
    cases rounds with
    | nil => exact ih _ _ _ k hk' hclip (active_bit hk' hk) h
    | cons f fs =>
      obtain ⟨j', hj', _, hsp⟩ :=
        splitLanes_sound (by decide) hk' hclip hclip.2.2.1 hclip.2.2.2.1
          hclip.2.2.2.2.1 hclip.2.2.2.2.2
      let l := if j' = k then k else k+z.count
      have hl : l < z.count + z.count := by unfold l; split <;> omega
      have hg : l < 2 ^ (g'+1) := by rw [Nat.pow_succ]; omega
      exact ih _ _ _ l hg (clip_sound (packSplit_sound hk hj' hsp.1)
        (packSplit_sound hk hj' hsp.2.1)) (active_bit hg hl) h

private def rejectFast (e : Nat) (rounds : List Nat) (g h code : Nat) (s : Nat × Nat) : Bool :=
  let z := collect (Nat.add h 1) code s
  (Nat.ble z.size (Nat.shiftLeft 1 g)) &&
    trail e rounds g (active g z.size) (clipped g z.red z.blue)

private lemma rejectFast_sound {e : Nat} {rounds : List Nat} {g h code : Nat} {s : Nat × Nat}
    (hchk : rejectFast e rounds g h code s = true) : ClosedState e 238 s := by
  intro c hn fr fb
  obtain ⟨hz, htrail⟩ := Bool.and_eq_true_iff.mp hchk
  let z := collect (h + 1) code s
  have hsize : z.size ≤ 2 ^ g := by
    have hshift : z.size ≤ Nat.shiftLeft 1 g := Nat.ble_eq.mp hz
    simpa [Nat.shiftLeft_eq] using hshift
  obtain ⟨_, j, hj, hfr, hfb⟩ :=
    collect_cover (by decide : 238 ≤ 238) (h+1) code s fr fb
  change j < z.size at hj
  have hj' : j < 2 ^ g := lt_of_lt_of_le hj hsize
  exact trail_sound hn rounds _ _ _ j hj' (clip_sound hfr hfb) (active_bit hj' hj) htrail

lemma branch {N : Nat} {s : Nat × Nat} (p : Nat)
    (h1 : ClosedState e N (Nat.lor s.1 (Nat.shiftLeft 1 p), s.2))
    (h2 : ClosedState e N (s.1, Nat.lor s.2 (Nat.shiftLeft 1 p))) :
    ClosedState e N s := by
  intro c hn fr fb
  have hbit_uniq : ∀ x, Bit (Nat.shiftLeft 1 p) x → x = p := by
    intro x hx
    obtain ⟨hle, hb1⟩ := bit_up.mp hx
    have : x - p = 0 := by
      cases hd : x - p with
      | zero => rfl
      | succ m =>
        have hb1' : Nat.testBit 1 (m + 1) = true := by simpa [Bit, hd] using hb1
        simp [Nat.testBit_succ] at hb1'
    omega
  cases hcp : c p with
  | true =>
    exact h1 c hn (fun x hx h => (bit_or.mp h).elim (fr x hx) (fun hp => by rw [hbit_uniq x (by simpa using hp)]; exact hcp)) fb
  | false =>
    exact h2 c hn fr (fun x hx h => (bit_or.mp h).elim (fb x hx) (fun hp => by rw [hbit_uniq x (by simpa using hp)]; exact hcp))


lemma k (g h c : Nat) {s : Nat × Nat}
    (hk : rejectFast e [3, 2, 2, 2, 2, 2, 2, 2, 5] g h c s = true := by decide +kernel) : ClosedState e 238 s :=
  rejectFast_sound hk
lemma br {a b : Nat} (p : Nat)
    (h1 : ClosedState e 238 (Nat.lor a (Nat.shiftLeft 1 p), b))
    (h2 : ClosedState e 238 (a, Nat.lor b (Nat.shiftLeft 1 p))) :
    ClosedState e 238 (a, b) :=
  branch (s := (a, b)) p h1 h2

/-- Bit mask of the cells of `F` with colour `v`. -/
def maskOf (v : Bool) : List (Nat × Bool) → Nat
  | [] => 0
  | q :: F => if q.2 = v then Nat.lor (Nat.shiftLeft 1 q.1) (maskOf v F) else maskOf v F

private lemma mask_fact {f : Nat → Bool} (v : Bool) : ∀ F : List (Nat × Bool),
    (∀ q ∈ F, f q.1 = q.2) → Fact 238 f v 0 (maskOf v F)
  | [], _ => by
    intro x _ h
    simp [maskOf, AtBit, Bit] at h
  | q :: F, hF => by
    have ih := mask_fact v F (fun r hr => hF r (List.mem_cons_of_mem _ hr))
    unfold maskOf
    split
    · rename_i hv
      refine fact_or ?_ ih
      intro x _ h
      have h' : Bit (Nat.shiftLeft 1 q.1) x := by simpa [AtBit] using h
      obtain ⟨hle, hb1⟩ := bit_up.mp h'
      have hx : x - q.1 = 0 := by
        cases hd : x - q.1 with
        | zero => rfl
        | succ m =>
          have hb1' : Nat.testBit 1 (m + 1) = true := by simpa [Bit, hd] using hb1
          simp [Nat.testBit_succ] at hb1'
      rw [show x = q.1 by omega]
      exact (hF q List.mem_cons_self).trans hv
    · exact ih

private theorem use {c : ℕ → Fin 2} {R B : Nat} (F : List (Nat × Bool))
    (hsym : ∀ z : ℕ, 115 < z → z ≤ 119 → c (239 - z) = c z)
    (hcl : ClosedState 115 238 (R, B)) (hR : maskOf true F = R) (hB : maskOf false F = B)
    (hr : ∀ a d : ℕ, 1 ≤ a → 0 < d → a + 2 * d ≤ 238 → ∃ i < 3, c (a + i * d) = 1)
    (hb : ∀ a d : ℕ, 1 ≤ a → 0 < d → a + 15 * d ≤ 238 → ∃ i < 16, c (a + i * d) = 0)
    (hF : ∀ q ∈ F, decide (c (q.1 + 1) = 0) = q.2) : False := by
  let f : Nat → Bool := fun x => decide (c (x + 1) = 0)
  have hs : Sym 115 238 f := by
    refine ⟨rfl, fun x hx1 hx2 => ?_⟩
    dsimp only [f]
    by_cases hle : x ≤ 118
    · have h := hsym (x + 1) (by omega) (by omega)
      have heq : 237 - x + 1 = 239 - (x + 1) := by omega
      rw [heq, h]
    · have h := hsym (238 - x) (by omega) (by omega)
      have h1 : 239 - (238 - x) = x + 1 := by omega
      have h2 : 237 - x + 1 = 238 - x := by omega
      rw [h1] at h
      rw [h2, h]
  have hn : ¬ Goal 115 238 f := by
    rintro (⟨b, a, d, hd, hbd, hap⟩ | hns)
    · cases b with
      | true =>
        simp only [if_true] at hbd hap
        obtain ⟨i, hi, hc1⟩ := hr (a + 1) d (by omega) hd (by omega)
        have h0 := hap ⟨i, by omega⟩ (by change i ≤ 2; omega)
        have h0' : c (a + i * d + 1) = 0 := of_decide_eq_true h0
        have heq : a + 1 + i * d = a + i * d + 1 := by omega
        rw [heq, h0'] at hc1
        exact absurd hc1 (by decide)
      | false =>
        simp only [Bool.false_eq_true, if_false] at hbd hap
        obtain ⟨i, hi, hc0⟩ := hb (a + 1) d (by omega) hd (by omega)
        have h1 := hap ⟨i, hi⟩ (by change i ≤ 15; omega)
        have h1' : c (a + i * d + 1) ≠ 0 := of_decide_eq_false h1
        have heq : a + 1 + i * d = a + i * d + 1 := by omega
        rw [heq] at hc0
        exact h1' hc0
    · exact hns hs
  subst hR hB
  exact hcl f hn (mask_fact true F hF) (mask_fact false F hF)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem closedAll :
    ClosedState 115 238 (0xc00042000000000000000000000000000, 0x2fffb0000000000000000000000000000) ∧
    ClosedState 115 238 (0xc00040800000000000000000000000000, 0x2fffba200000000000000000000000000) := by
  refine ⟨?_, ?_⟩
  · exact (br 108
(br 92
(br 90
(br 83 (k 5 8 0x1265197d132437d0a2208e289a2c274a3a0cec3d88122ce246546a1) (br 95 (k 6 12 0x90943a0c9d9514348e4f8b14193e0434e4eab91627c5d3557687ddc90a936d0ba6099648d3f50cd324d5b2ee4f63282b4a928ca72485399f9771d2d643c9a9f9773b29313) (br 63 (k 6 12 0x1be4e91acc8b13baf8de91a8c37a469b08dace82a4c3c59b4cbb139526ae0a2b324c3e95240b54aea7239b04a3a092743cbb2789514c9b1371d3da7d2b) (br 59 (k 5 9 0x49caba269393c5f2ec93c7d0f07393a16389369f) (br 55 (k 5 11 0x5b563859268f89ecfe3a9da8c8f92669a6c4db2c4589b3c88b268a343e7e9f) (br 51 (k 4 6 0x11f4fd0f24e388535488b4da7d13) (br 47 (k 5 8 0x1c49332c9b49d231464da1ad324e28d524d8e29f) (k 6 11 0x14645996939664dc7c2eeae28cbb9f9361ccbb93a7d0f1a6aba4e2cca19f97628cbb49e3e26e1e09aa32ec519373f43d274f93c47d63518a34fa7e4597669a1e57))))))))
(br 139
(br 137 (k 4 5 0x31cd323a9bcfc8594e699532d) (br 157 (k 3 4 0x1aab746543) (br 142 (k 5 11 0x25aa1a6eb694b9ed04c1434a189d869829ece4575419fa7a435672cb439cc64a1ab29badb21) (br 167 (k 6 12 0x284a506f268f252a8d3f0a3274a55bb4c1e4a11bd4639a3c5cc8369a4c56d43a08ae6aa9ccb13948e326996ec7) (br 177 (k 5 9 0x6f31c7f2873f11950d465b97631f1e9fa3c5493abf) (k 6 15 0xa2d050b3541225494ab722c93143a2a9cbf2f8bf47d3fc0e7c28b4b4dc9bd6d1b51ae6435a691a1c698d3a2a46a1e2c3798e3fa3e60d73465434797f770425b94ea690a6a8e36d))))))
(br 83
(br 160 (k 6 10 0xbd2744753d4289da688b6ad3c21445b569f9129e9393f2974549d6e53c2fc9f2653e765d0ba3c92224cfa4ea7c5e93ab0a022f63339) (br 144 (k 6 10 0x54d7931643937595b469b16439371d126a59a651559bcc9cacada5b5498ee54439362dca193dac9fa6e93a5b4f) (br 128 (k 4 8 0x9ea9a9cc6d2d4549cadb1925a4ea2b1f) (br 156 (k 5 8 0x5e8ca52dc41a8b259d84204b78ea5a21a81428855293aa1) (k 6 11 0x1490d521a8aa16b3912564ae93810853554238de489a4e3565a4dd1f23aa2a272da4dc45c6936922a49ca6cb515acd844dee2237710ba42a44a19e915a48a1a2ac319)))))
(br 69
(br 181
(k 5 11 0x46d0f44d15142a19829ead29d96d644cb50e831d464a19425b9261fd4a4ec851f)
(br 174 (k 5 9 0xa2a971d25b0f25b1345487a9280a73232028aa5b1f0bd43672a5a2b19) (br 188 (k 5 12 0x19490db463af49eb4c1a7395150f8ea9614a4d1f49d8da2a4ee3e23a5e93b75355399098341) (br 195 (k 5 7 0x2de87c751f26f4521e8fcec24d8e42d6e1e53f4f) (br 202 (k 4 6 0x86ce51f2032d4ec96a7341) (br 209 (k 6 10 0x484399969ca331d21e8fcecb0d1421d424f896d2c855bcf248d2147cc1c08832854a43d2d46d1f47a274f) (br 216 (k 5 11 0x11f22a87a3f3b236b7946639a6b1aae4de424750d9ca5b4f) (br 223 (k 5 11 0x8cc75815b4a9d1487cec5e95348cd326a8654d431b94a1ccbd214f226c7347a274f) (k 6 11 0xbd0e4511aa609a496a3a8697a6127a87a42969f44851f31c9fc08f289914a793746d3bc5921465424ed6f53e86466ce5153b8fd0447e3a9d85b95285dcc85d8c932429ca16d32429694b2344e9fcd)))))))))
(br 160
(br 62 (br 106 (k 3 5 0x1769f27aa134cbd) (k 6 13 0x54db55d2f429f3d464a22944550a02ba8bd4b5b561430cf501d8924ae97a28401404bd24d849eb2aaea8a49f0a4f6322a6f24f4a280861404812f53db095dba974488c29089ea954285)) (br 41 (k 5 6 0x26c952949f09aa11672c88727d661351d2754215d1e6f) (br 34 (k 4 7 0x5e934465498e93a5e99434ab73d) (br 27 (k 5 12 0x26cb716e3ca94a109d26d6e2172758d6f55d3f52cc7b387f2dcc726ccb8791d275426f) (br 20 (k 4 6 0x4f9343d17448af45493a3052a489426f) (br 13 (k 5 8 0x2f4a91e4950872dda6a504d1a52a52a7c1449aa10794d8814a93e4e91d275426f) (k 6 15 0x3297a9b2541e52a41a7c168ba5e8b7175a6a505126a842749fb384dadcbf1069f8f8a92749b28d1e08508797482a90e4c11a50e95274b727d663555d4b4510cb1d275426f)))))))
(br 181
(k 6 15 0x685495850121e1dc936993624e9fa1e3b8a6b734c9332c9b3f8d326d1e2dc9b638b732cc726cc34f)
(br 167
(br 48
(k 3 5 0x27e478e69f13e7d)
(br 41 (k 6 10 0x2163fa8cb332c35696b0adc8f31c529429f21a2e93a5bd0b2695352d0b4ee7e1fcc73ca2642d1e6f) (br 34 (k 5 9 0x811f4509364d276791a634d664993687cfc49936c7122aba7d13) (br 27 (k 6 12 0x248663a8ee3f8be50a8ccb09315d0b519366589b3f9bc8e90b37aca48d432b9aab711e23c335b936c7) (br 20 (k 4 7 0x90a7371084392c290a0359202108822898269) (br 13 (k 6 10 0xa326ca52a44d94ac191e4f16e438e4439945194a4e9265993663af4378be599363f96e63b4c1bc9e9f) (br 6 (k 6 11 0x419c4812443311c48a025116c2da84651466989d2549b27c9a638a326cd3276b731e7e8995344d1b43c5b31d1e6f) (br 62 (k 5 10 0xa31c450acc57354cb1218eaca4fcae6aadc9ba5a8f31c9f98e87a4eab8d5b6851285229f) (k 6 13 0x4349d10b476729d9352d1669da5a791664d9a65b93e63cfd132168fa5a8f09d509668691e48d3b8fd741375a20559c0a2642d1f7910b27cc79fb024b51e31e2795)))))))))
(k 5 9 0x18128b01584939234de3a8aa02a2ac31914556702b0a5b49))))))))
(br 142
(br 134 (br 72 (k 3 4 0x2fcc9304b3) (k 6 16 0xb59763cad46145d4f087224bb5aacc21d6a4293a50a9ca8b025d8f28c8c240a42232acb0ad0b54a319e71508a7c9d1b4850a2d5124691e24285242714e9927d)) (br 140 (k 6 12 0x12e5dcfcc734d3907d26d6b2733ad8b12baaa223ce249c5f44c9b6a8a8a824db568a14244a949b9ca9c509453e87d5268223cd553827f51524e25098289b556ab318e29e4ecb) (br 80 (br 188 (k 4 6 0x1515c5454e46ad0450d515f96621d4f49) (br 194 (k 3 4 0x505391415994f49) (br 200 (k 4 5 0x29cb516ab5a2e49e833d) (k 6 14 0x51712acb4ac6d4565604acdc5392e2c4d04268717148518e45a36d53e8ada835d514ca2d4b8d3d419ed24214d53e8d54e76a14f512a3494e67ba92e22174f0d53ead6939d)))) (k 5 9 0x5248114f45cb39fa1ea2d446ad0426cb3a88e230922608d55145ac85712469289))))
(br 137
(br 101 (k 5 11 0x5085f983595467a8cc9c8b10e538b51a57f1b2928ac3c5f9823494ac7) (br 89 (k 6 16 0x80a8a50ac288a4e8ca46969454452da7901446f22232746ed67d14260a22b5095404a14390b2ec9b47a648d90e3f92e5d9a652922a7) (br 95 (k 6 12 0x524fa509aa6097b5d274bb088aa3274ad2d3e95d2852249d2b4b5390d536a725b17151444faa1a9235542b5) (k 6 14 0x33cd531ca92744799e649425a82b91ac7354d333c93aa288a5ac90febb2364ead4fa16a8d1ed4a31cb54d8aab165091ec722522a7))))
(br 147
(br 82 (k 4 8 0x8d1f54f19224950c753a84284918d93ab3) (br 72 (k 6 11 0x2c288ab2a0941b59f434c8324ca15f99e2a6d52158e5ba9caca228c90b1eed6a089f214872dcd353acc649526097a99) (br 62 (k 6 11 0xbb1fc8ca1ab307159a549ba4246521388b52f4b753a6c6498e5da845456144559aeb0e56486c4521b58aec650d4f56a2a4bd2752d4f4a1a0afc50912b69454861a5067acb) (br 83 (k 5 9 0x14334eaa43a5449a86698d343c641689b2ac3441966a11a6a19425f) (k 6 12 0x4399eb5264c727cb72a45b869b550b438c1348e611254a1c9528b610e260ac33d2856aa08194cb86a1c71284434a143a5532b314226c4dc35612833d2856abf)))))
(br 82 (br 167 (k 4 7 0xb6aae2de76cb2f4499a6a72324a942b3) (br 172 (k 4 5 0x9da9c67a1e44b2c4c94eb3) (br 177 (k 3 4 0x13e87b2c5a932b3) (br 182 (k 3 4 0x22495404b3) (br 187 (k 4 6 0x5b98e87b2c69a9c4c94eb3) (k 6 11 0x4fb2c4cacca714e699669b09f65893538a759cec50a928c9432ce022847d22501525199de7ca49428ca02285199de5427d0f6588f2d5662ccd353e2c3e92a8086d1f54381)))))) (k 5 9 0x16a5b952cb2f454c9348e1e9f8bd63afc4dc9d87a8a9f946b311f519374aea649a86a7))))))
(br 136
(br 128
(br 107 (k 5 9 0x16e55966bd514458c78bb3451aca4c56527d2da2aa663b048ca46d5) (br 137 (k 6 11 0xc4cd53b22f314acbd8cd63ce495863a56cd155599cd7450cd321e735726e9da6a91d442ecc79ba766989f54e6aab9695253998d144c95a5e9372ad532d) (br 102 (k 6 12 0x12d464558cf5698e659ba32cc72994b464c730d3c9c93bb59195151faea2c31d42388ee3e923479366e997170a9a85824e92d4ed1f54d6663b7c3ca3227d19488a793e8f27552a7) (br 152 (br 67 (k 4 5 0x1534dd453544a95a5396691) (k 6 15 0x1bf3b53c54cc75e8df608a9568896aa6c2b4b332d5237d826a891aa479488dc5e90448912569826f9aa4b1826a95453b2abca2e6f97c4e9aa569a435682bca9e8b9be731965e9767d)) (k 4 9 0x1463f94ebd2ccb71bebf28a37d569bb04d5)))))
(br 138
(k 6 10 0x254ad3742fcb337d22608b364cc4569ba98ac23e8ad224992a4c948c9c539966095a2b692b0848a9d176eb34d7)
(br 103
(br 107 (k 4 5 0x8f156246bb47a845da1ec1) (br 137 (k 4 7 0x1ec9cabb652735b2729ad444f8cdb2d152d) (k 6 11 0x56a1e5fdbd1f166918571ec9f505222cc913495b1bb23398c9204a917a4e95a6ea44fb2718334cb358c3fd0c53cac4fc8e4e9b0a13daca2ccad3493e2b50229cb3648b354982cd)))
(br 143 (br 107 (k 6 13 0x143939469fc65692f3490fe99132c4a7e49d3f8ca92611326b182750b52664eb7aae1cd0f9f9468921a639aabb) (br 102 (k 5 8 0xc12dcdd14254ab44ead66facc869ba75292989a6434c7938792a486a668a90a9c539826e966bb) (br 147 (br 67 (k 4 7 0x32cbf29c608a74988643d0639d4ca2a1ab3) (k 6 16 0xdd649328c952912325489144d145e6a6c1af631ed695cc44493a64af2410894892c44a624a8a726d4224d966e954224dd6997c6f8ad639a4265263c93a54912731325496d2b4bd434dd489f4bb)) (k 5 8 0xb32b4b0c3c2f58d9fcc44febaa0a2e6f8a0d4d2398d1521)))) (k 6 10 0x1bb232cca89815667296c4c3135159627451394b57989cec8b84fa847921a99538993055a59b3456a1a4a8dd11e55d6d421a4d5448d560b5d31)))))
(br 128
(br 92
(br 83
(br 157 (k 4 10 0x30e278ce48c6d574fc7f2325489f3faeca3) (br 137 (k 5 8 0x8c936c722c27c8f265423baec27d528cc6c8ca629aa5ad3) (br 152 (k 4 9 0x34d4b4853950d2d272a0caca0c542ee8717) (k 6 13 0x2eecf8be43c7cb617c873b94227243b4cbf31d264b4934dd1419b654288cb353d275422dd435e8bd11687499375914390a6e4de3619aa18c88cabaa2cfd358fa5b4f))))
(br 139
(br 95 (k 4 7 0xc755d1548463cfcd31a71b) (br 91 (k 5 9 0xc74fcd310b5e8ee50a3e9d9fc50a76659d432e82c488a32e169d) (br 107 (k 4 5 0x55d0cbba83352c690c650b) (k 6 13 0x11f23c23d4665d5d3f46c8f889aca9347ca12ad1ebb34c8d9a66f262378be8f855aed1b479dc69976299362ad1e7f26e1fef224cbb26f1626c7f508a12f51e988cd4c63ec7))))
(br 160
(br 140 (k 4 6 0x31aad1f44ee7e9adb49aa729baf53d) (br 138 (k 4 5 0x2873b58d5915aba9ab31) (br 143 (k 6 12 0x14b859525b87326da6af92b54d5d9ad144d68b7709929a96e25699f9796a66b4f29a34e96a9cc457636a29769fa973b) (k 5 8 0x5eab29dcac3f95231c9ca767f2769d5b9654e5574b54569c6c9ba7a9aa5b0b))))
(br 167
(br 55
(k 6 13 0x1a49f3544c521a9921b289b4f9aa932a64f9aa1ae6927cd53fefc90a46570d22b8cb6aaa76f0b72a61e2dda7831235ad3b87aaea593b8d89b2dc7f69c7c8ca26919238f9970b)
(br 76
(k 6 15 0x63c4fa9687a5a830ea5693a1f296b2afe2911e568fa330fe5b8a3859aa3d1125193a3fa16498d527cca4728a9ca5a5113e5b04eb1e934794654d776396ed313eab17aa1)
(br 48 (k 5 10 0x46d5752c54c3cd313ec71223f913bdadeb1aae4e58e6989f34d533561e8b) (br 41 (k 5 9 0x1212432324287cc52d26248531ba8b724b624b6c24852d429aa7d) (br 34 (k 4 5 0xd315ac71564991227d3a8b) (br 27 (k 4 10 0x3f9ae6598e6942cd52969f98e5711e63a4c9d) (br 20 (k 5 9 0x4c521124908a9c49749da6a96d84ad2165ba14d511e13b4b43d3e3549d5b849a7d8e8b) (br 13 (k 6 13 0x87ade51ac6a598e9f99434a166a8e451adebfa62a598e1e6da4f0c73f9264eaf48798f830fe4396e6aa16d3) (br 6 (k 5 12 0x13e3e9fc6ac7d0b146698bc3910c69934459565710b3ea4c5e94a9d) (k 6 10 0x1314852d3133911b44d9a5e95a4ede4beada668a527d3a96e54a9aca4f4cd2753e6ad7491a3e48d3f55d4b9a9374f68a2cb3f51d454d537909454f6621a4852b65a7d))))))))))
(br 76
(br 181 (k 5 13 0x23d1f43c26ccb2cd0e6f1dc7f25b6344d3b12d43d1539ac64d91b89a3ec72368cb5cb7) (br 195 (k 5 8 0x6b9a46bade3fd4cb727cd507f0ff213e97a5693b79) (br 202 (k 5 7 0x2f56d0fe7d176ad16e9d0489f49da289d9ca5b5d) (br 209 (k 5 8 0x2dc8f0fa4ea7d1f3030f33ac28ca1d4529fcfa1fd7a2ed5a2dd3b79) (br 216 (k 4 10 0xa2e044930591665894e5190fa5e85dd155b79) (br 223 (k 6 10 0x28a9dcb58d5b4518febd176ad16e9d28e46515197354b626b683faf41d2ec7d276b247ca1a2a775d) (k 6 14 0x13b2728c83d3f912bd0752d27d4d0d24f9743f8920c9227d16e9d33ac28ca28b81124b6c84fa28c7f5e8bb568b74ede432afa27eba4d5215f45ba335d3e93b184895e93a2755bcd)))))))
(br 55
(br 188 (k 4 7 0x51496ab29aa72a28cd2f4ad276d68b) (br 69 (k 6 12 0x4dd434ed1f153b790f49a3e6ad749ba768f88f47ebbcd1a6a196f21e931fd1faeefc9d9a6a191947ebbb10d5b7891dbcfe49a3e85e8c8fa76a1849ce4d5aee5427d26b794326cfe8fa1787) (k 4 9 0x9b8bab0cf51f2269da969fcd52d514d5)))
(br 188
(k 5 10 0xc4b6242ac32d5649ad1427d656265aac91348d4b4b66a46e72a28a1c851b47ed68b)
(br 195
(k 6 10 0x242bf43d1f2ca47eee35c7da98cd2747d4f9aa5dd533546e48d1f232a29f5392295313a3ea7cd52984ea7cd513e4e9f4c35d)
(br 174 (br 48 (k 4 7 0x1454d5154b51f464b0a2a9aa8aaca327d) (br 41 (k 5 7 0x11b4648da9687c8c27d659dadb2d2368a96196a32a29aa7d) (br 34 (k 5 10 0x48d374fd2b26e95d1515464465453ecd491d3539) (br 27 (k 4 8 0x21e7b287535951f25a8aa329aab2a29f4d5) (br 20 (k 5 9 0x21ea5cd51510ab0cb519514d5156498f634aca232cd1f49d4f9aa8b) (br 13 (k 5 8 0xae3ed4d890af770ba5950aba965459a4a699a4e9753ea7cd5) (k 6 10 0x312d890ab0cf49da964ed1f9fcd4c4892d890ab0cb5452468fa2ad5159515133d91b48d1fa995f2fd1fb291f4b48cb347d0d29d4f9aa8b))))))) (k 3 5 0x8f63c96afca9c3d1f))))))))))
(br 107
(br 139 (k 5 9 0x2ac8fadebb1fc558ce39cfc48d7a5297e5d956c714231d82a313b485235b9734ee864e6171b) (br 160 (k 5 9 0x295391e49523e2dcb35ea6498a748da6a8fa3298a848ca2add22a8ca62d5) (br 167 (k 6 16 0x1316a90247af49d26ccd236cb33c15c935e93ac709155e369fa7c8d93a6097727d8ea5132a308b5e98e67aac4b53b4e636264d5878812667eb7) (br 174 (k 6 13 0x4ed3547c5097aa4a732d07a5e93a559426e9aa9926a8fa5a2469ea5a2e87ac12f4d54c94c9ca5a2f4ab35532611565b8c727cbf2acb7459bc91a6a2665a7d) (k 5 6 0x48487cd489a3690ce455cb48da5a47d3243d1b31cde4b4fb6b)))))
(br 102
(br 83
(br 84 (k 4 8 0x237894dc3da16a9a6ec48fe3926371) (k 6 12 0xa1ce5491896e673192764388d214a1295766585dc848c9165d96c7f5e93123cd356a2431e322f4ad449c42ccb63f942790d553e92c48a2166b2625598c91291))
(br 89
(k 5 10 0x4b5191199ba1e8a91b9c94552d3f43e622848532e424c63e2a65adf)
(br 111
(k 6 15 0x11a85a3256a7c97274d308756a6ca51124ea8c27d5a4daa45495a28536ab11956b1c528e69892d569535598ecb)
(br 139
(k 6 12 0x304a91163f9564b8ab6390ea112e890a32ac97232bb232c750a3c28cc750a6c18f39485428fa76dd29eafa3ecb)
(br 174
(k 6 13 0x7f33d825e98e5d8bd2ecc7464c2a12244f9563098e5da3c31cab50a6c4667295b7450936479126ea327d)
(br 62
(k 4 8 0x48d3b4c52d5692d659bb4f)
(br 167 (br 48 (k 4 9 0xad0692a51956a3c8926c96b2cdd) (br 41 (k 4 7 0x28ccf2accb31cb716edd) (br 34 (k 4 6 0xab31c1a53a67ab4dd262cb) (br 27 (k 4 5 0xc70ae67ab491a769cb74cb) (br 20 (k 4 7 0xc131cb715731d9e45912ad16ecb) (br 13 (k 5 9 0x2acc70d331cd667ab48915a9b25a98b2c9fa7646e72dd) (k 6 12 0x2acc70d322cc73595342d9ead17a891525598e56a6c9ca3e91a5a98a96cb26e9da72dd0c12f4c7508ab31d1e2853622c9d569bb7919e4e98e2048b2a49d569ba4b5960d))))))) (k 3 4 0x4b53147d3b))))))))
(br 137
(br 83 (br 72 (k 2 3 0xd333cb3) (br 77 (k 3 6 0xd54fcbd33c4cb1cd3) (k 6 10 0x2a4ad2f4508cb548c75e9f4548ee205aa1b4c75e9045087d4e57a112638e27d2655a4b142265395e92a549544c9425488731d395e97c638fea48e228632284f21fd1242c7b2ad32a5))) (br 139 (k 5 9 0x9cb1c53d8ea2d8cb1abeada86df34c26ca59cd5c31e73510d5989815cd3b9a9732f66f3f) (br 111 (k 6 14 0x12d2b53e4992e285364ed2d59b04d534c528851cc872955a304a929566bb04da7c995694a5db1c24e628c88c9533b4de3696afc60e76a7aaecb) (br 167 (k 5 9 0x5293e2856756b1cd50c756b4ccf2368798ecb2369a8ad96a46c1) (br 76 (k 6 10 0x304bd2a4b32ec549a631cd35e9665dde45997a6998e5de8c5991b6e8c72ecb3aee545d95a274a52ecad6388f4fda71bd2f8718e659676b) (k 5 12 0x2fcd332cc71361aaa111c8f5f9962cc9f2ec9531ca1274a2b74d53e8cb31c67996639f4df5d))))))
(br 152
(br 72
(k 5 11 0xc111737d5a4a942599a45f97a59a2456982790695693a509aa5ed2437d7e5b97aa9)
(br 67 (k 5 10 0x892a46aa6e58e4296a568789fd4cd52ce3e8ba469b) (br 62 (k 3 3 0x2a42e952a5) (br 57 (k 4 5 0x69d3c8ad0517115486a6df) (br 52 (k 5 8 0xbf4ec6798e6595b4f0d331d37172764556d4853da9a86df1375494a3c94341) (br 47 (k 4 7 0x2b4bd224c12a49ca923c98244952a5) (br 42 (k 3 5 0x18ea518ebd304d5) (br 37 (k 4 6 0x9b32c6a94b1714a6a982df11250a9d41) (k 6 13 0x15a53d3d3b0bd2b4719ca922485b9a6ad284b33c8791bf3960887af51223e8bd153754a6c294ad9c8e2248f21e48ba9f39608a2a6e9b548dc29512294f217a9b5491753d8241)))))))))
(br 82 (br 167 (k 4 6 0x5496ecb13ea9b1cc117a5b9833b) (br 172 (k 5 9 0x4f5394d50f504b5a832b464ab9971713e8b939a0aa73b) (br 177 (k 4 8 0x9da648c8bf9dd051715f2a5438da168aa2edf) (br 182 (k 5 8 0x13ebba831b282ab54ca491254ac22dc59aed32a698345) (br 187 (k 4 7 0x47cdf2fd0f1323092146d396f8c753a2f45) (br 192 (k 4 7 0x16b37ca72575327d1708db7ea64fa2f3b) (k 6 12 0x22e47d2da093e4aea6730df264e63194649966306a68712ba9a8659a6c4f961233454de822d6b3a9aabc6d61c4853afcbcaf4c1a9cec8caae659198f8992a65a2344996651a87411be9f54e778b))))))) (k 5 9 0x2ac518fe53af4b32dc6f9babf117a29175590f9bb0495a46d5)))))))
(br 100
(br 152
(br 111 (k 6 13 0x28ebb17b152471f0912949ba187747da650d1f34ef633d1547ee61374364cd3b5893a4d492f4a126ea64651f9d8a9a773d17b150b6cf89a9c54d2344d9e5389d8a9534ed235be3ecb) (br 139 (k 4 6 0xbb47c355731533c44d2b8e9136aa9ccb) (br 90 (k 6 10 0x26e86956cf47c8ea261c54a1c522a723e53a542f49315251c7d4e9b07343c7f28d9e1672743e3ecb13b5393d5d8a98d595c9e3eb9) (br 83 (k 6 14 0x4345d488fa4f57252c9c49a8669a6c8718e69c4c9fcec436ae67aa28fa962a49d294b98a8ab4646d1fcc793de4a89429d85c8ca86ce44e942d5bce548eaa69d92752d3b8faa267a8f4f) (k 3 5 0x6598f1f51c3e98ecf)))))
(br 144
(br 142 (k 4 9 0xa494286c2c86d1c50b3c85b1add1bb511bb15) (br 147 (k 5 11 0x29c99675912731923f0d08ccfca6d0d358f93f52cb553d2b4e50d85a2ab915353ccb53a46dd) (k 6 11 0xac90eb932c8a9655348ad659a21ed6a719a6ac5cdf22f632d45597a8598259896a8ea1a329ac7c509395393f0b4dd734f)))
(br 140 (br 138 (k 4 7 0x2a240922a709153dad5d0bd53996df) (br 147 (k 5 5 0x32d3b1be5aaec5e996cf286a8a7646cc734e7b1f) (br 141 (k 5 8 0x47e9eb193d9dae4cf2168fb342d67a5e99a6797713) (br 165 (k 4 7 0x53d63565374d49acec37d4f8e94966a7739) (k 6 12 0x10b2aaa4a3b1f26ea495350e3f3d050a9d1737e3a898bb304895247566a773916a85d8c634758fa6e9e91d2e53d9cacb5d23ea7ab289a769b8cd4ee7351))))) (br 168 (k 6 13 0x2aaa124ea7a3aac95744cf4dd0b32d4a71644f67e969f46111e6a9c4a78c253a84dd8e91d4dd231432d898a73759b49) (br 156 (k 6 11 0x1274546e88f5c84ac2c53cf4cf38d8421b0b4f4868aabb455728123a898df29e7a14aa71531737d7609d4359aa709d538a7335138b84ea9c9fa7ae4b385851a9c53946df67a84aaa1a8a9665f9bac1) (k 6 12 0x10b33c9dcf49d0d342e36a5a7e4f65b611134ee7a4b53d596c27122650d0f8ea7f9123a50d5f2773542e36a580c702cc8c254de53d96854a3b1f33e1ea129e8999b7114e6fae315))))))
(br 96
(br 103
(br 95 (k 4 9 0x98a4e4c517415745764e6f44c49e3287ad517) (br 107 (k 6 12 0x52d2755d0f296418b64668250495c3886d06f24e6bab5a2cb1ade32e965fccb486371715a6f1198d8b793a1eb5) (br 86 (k 6 13 0x12731c93a2a8999a8687126ca9988aca7327334a1cc64226d1333632df044d3731334a56fa726110b5291966a271721e439194e54a1be63a6c73294911146193d04b5) (k 5 9 0x9f08b93a6c4f98165d371d10d254a19c8a1ac9528ca9513))))
(br 133
(br 140 (k 6 11 0x11d4d46b9722ecc737ee635cb32e73a4e51d48c6fdcf1ea12724da3a49d9445cb56b95a59af431d4b4853f5c99a46ca1aecc76b8509666fcfd238ec7c35c5aae4cd8d95b48d3763a2e44dbecb) (br 144 (k 6 11 0xb328aac99a8eae45ca242d65a4c89966db4135652ec895c942599795955165c343c9122ed725461aad13fa7a825062edd) (br 168 (k 4 6 0xdd4342cd424f52a569274b61b39) (br 172 (k 6 11 0x27aa135cb32b44f4ad4b4c24cb2ab923a9eada14a32ada9ecb44f65ab68f48a90a9ec75722e56d5685dc9dbb41) (br 156 (k 6 12 0x12d334af93f5a91652d5f8b957a78a5ae9bf3d0cd0cadaaca44a7ad75092a5988ec5d4f505736125a4b465de4c232d2d9e9130d) (k 6 14 0xd749d612842550da28aa4890d52a651d0fe2974558d4f25a56c9ef253d27b29274b67a49d1d8a91b1165bc9d3f12749b1cc258d9f4553f55d27106b19674528d76b924ea2aa4376f2a7a3a4767b69))))))
(br 93
(br 111 (k 4 6 0xb32b45483498c8d56a9444d5a87) (br 76 (k 5 8 0x8691e50876898d54ab5c66a1a3343d49d0d90a32b9) (br 139 (k 6 8 0x464b76b8a9465215ca3c254a56b919485ba7f1159c939a893550e82909658cafc98a762e546a1a471f) (k 6 14 0xbf23d1f48422c7f1dc8f5c87f11e3fa2dae24c83438d70fe8f91eb921c6e519660c2b92283f91eb935ca32cca7410feb493d5467221c452cc5326e43d5c58cc2b2d1569a09475d))))
(br 138
(br 160
(br 53 (k 3 4 0x464dd2366bab499) (br 48 (k 4 8 0x6ea3b1b49cdf1729cd5cc72a70f) (br 43 (k 4 10 0x1fd728e9226b9bc6e972450fe4594ca8c5cdf) (br 38 (k 4 10 0x14a7f17298a4e8e9ae6f1144594c3fc5cdf) (br 33 (k 3 5 0x56ae419455375727f) (br 28 (k 4 6 0xa92649da5a7315a6ea3acb59539) (br 23 (k 4 5 0x14a8e9bab911d3757293) (k 6 16 0x1192e4dd0cb2355d8c92a47572116b946d5a6ea4c50e4e6ba3b6f23b5b23b472328e8d2548dd47517115724cc7c5c9321109b378a62291b459be4c91d35ca523a6e932b93f86c5c95a25))))))))
(k 6 11 0x9937c52921b59274deba21d13335bf190cd4753b8b91d6fce456848accbd20495294bf112ad6f89bcec63cae2f31))
(br 160
(br 53 (k 5 12 0xc722f262da568da4c732f223379268c743ea29ed4c98a3b732cd43) (br 48 (br 161 (k 3 4 0x6ac9c49c6cdf) (br 73 (k 6 13 0x3fa6ab91ba9910ea91be93c649da4e43c6c46e32349193c93254f4c4fd27a9b1654ed6a591dada37c308addb1e2a5193890e6f9278decc5f98fa327e2fe4e879be8de0c5f90f73) (k 4 8 0x52a7e639be939cc330e24d9be83))) (br 38 (k 5 8 0x6ba628e93652c646917e22d3e5296e2283497e93354a55aa2eb9) (br 43 (k 5 9 0x2b50d3745ca333d0b38cb46a18d250d72b4d9454d438c95351) (k 6 10 0x14b126a1c9cdf1318c9810853f5cad2434b92845cab4ddbc8e49da9635e36968a5b46932ccabd0e4e21e375ad5521cf449cadd14438cb12bc8d2b495351)))))
(br 144 (k 6 14 0x11910d1a4ddbcad2295723913151d436858d4fe3245d724d233510fea8a645a9beb49326b07f5c9426e9d45a95a599464c8cd4693e89) (br 168 (k 5 10 0x47a24a9286262a2d4d439398e51a965ad4351cb5d4e7f19) (br 140 (k 6 14 0x11b28cc70b35cd53a2a8691a634b26231e7a264b524513270df449539ecfc4c96a2db454998431c8993a7e6b0cd24e36939be75059d154356d3b2664e6f9464ed3d4d6362d5172667e7f) (k 5 9 0x2a69d889a588930d3c1fef2d4b3244ad2b5054c9c7fa9a7691b7d17)))))))))
(br 144
(br 92
(br 138
(k 6 10 0x4dd43065b36dab19354fd5950d4d93a644d6b224f59c3b4213f274c899ca845a1c8fc9c9bb5a9c50e729ba63171434dc5964f1fbcb0a476923747d2f63341)
(br 133
(br 78
(k 6 14 0x53d2349d3950c9cf345ea3abed240e61ba9674b7926a1e4449aca5099653e93854d45069a4295a38b7445d350ea39296b24d7a21947d6153361)
(br 68 (k 4 7 0x2d45d99a5ea9c8f196d714e9f) (br 58 (k 6 12 0x5652723ea4acb4f2d496a731725a93dac2c36f27d5f28b1f9692d9a8b7d154750e5651535938cd9cde45654e4354d33532a7a2f8d) (br 48 (k 6 13 0xcb2dc91a6cad27cb52ec22d26a711626ac7283273f9a620c96932d350d4e161a2ada669a693c7c8f27d777909f3f9a65d89304e4cb4d4f6527e24c8b45d8e698c734d4e294a127d778d) (br 38 (br 198 (k 3 4 0x11710a66a9cbb) (br 208 (k 4 7 0x5397c4924e9aa2c2f54e8b9165ad94cd) (k 6 10 0x13917aa129a1d0d353976331245f22e5ae4ccd139a7a8231cd38b96a2d5760ca3c97c69a2c6aa84cd53de4354adc28a12ec6a4e54145cb52ec9c90a66a9ef3b5))) (br 198 (k 4 5 0x264a72ec6690a5697765) (k 6 10 0x35c3985642a4e669fc34cfe5714f435165196aa70dd336be49e3ebb11634cfe5a87717c8b35c5a86eb5a7e7f1c87f34c5b8e4ae2f4852da9fb34a094193a72668954e2649f284508e57765)))))))
(br 143 (br 152 (k 4 8 0x171b58d2a796b534ad17) (br 147 (k 6 11 0x171a2a9ea5a7f535aca2aa6a7ad69fd94b59165aa9f4d0bd3758d516f2b293b41179375611bab0d3cb6d06a735) (br 167 (k 6 15 0x119326aba3634d835ccc2b594eb7aa65ad57a593b4151d432f2539793094d3aacb2d07d24d6fa9a8735) (k 6 12 0xa745c4d70e32ed35ed6d54d432c335bc9651a65ba6b792da52e32a99849aa768250e2f4526a2daa29fcbb276822867f4d5195a9435de2ed7)))) (k 6 12 0x5bc6c7f4fca7a8c498eed31a12758d60ed64b62e6349da0823747afada7f4d45fb4d27bc96b4fc50686cb9fd7b5b5352831949ede2c65ad3fadb4cada469ca631949ecabb))))
(br 80 (br 143 (k 6 10 0x4654926a96a56cd1baa49494669e3554fcab1652519c089952519bbb5cbc8ad435322a74550d418cc9c44a32a4a5731) (br 133 (k 6 12 0xc729cdd2cc5a91267b2c2246133c9d569765e966cd17631cbb459438b91b55c8ba79495ab5c9ca5629d4f50692868896ec749c939aab22c295a586f25653952e1a505bb27) (br 93 (k 5 13 0xbf1be14e569be4cd6c8cd1ca4d468a50c8d2de3a5464ea511e466825a8dd8bb5c4c92753a2ecd) (k 6 12 0x4745e94f59b346f88b37c8ca464e8e8a098f272b4dd47536116a38dd1c8eb79116890753c8d244e348cd454a43c23d7a55a2ca313a40ad5176b8ab2b4595be53acd9acf)))) (k 5 7 0x32cbd14e5dc9c49e3e4d97a65b34309123a9265596d52576d7)))
(br 152
(br 92 (br 138 (k 6 12 0xbd1d7126aab22f5027f04240e74ab1766998e0ff6f28ea5ae669c3cbb57d1f45dac4598e4092250cfe54d43309612b53a5d85da7d4f4128e9d9574ee8717) (br 143 (br 157 (k 3 4 0xa4aa73f14153e7f4b) (br 145 (k 4 8 0xb7d3cc755cbb52d2d0bb356af17) (br 169 (k 6 11 0x2f666b4c6bcd34669eb5856e35b527683275a426b274f682caad757069de541a2d2c5a69e46569b5a833f) (k 6 13 0x14b21e93a7e28a96b522ca3b46af95f184bb29d47a58d3c593f2929f94f4bc194bb9d04a493d4b6be8ed3c5ceaf1724e9f9768798353696b994b2ed676b)))) (br 93 (k 6 12 0x4b48ca4f6b27b4127e9da5b170a3a835f27d8f968d39ca962b64f790a5de58d2833d9687b23d42a4dbc3fa7e9c89369a325064f65) (k 6 12 0x34c50517c18a0af4cbb79175068e44c63af4770ef5718ea14ed4e32d3b29cea21ecb4ec31d7aab8ee96a76a73f96532d3b4494f14b50e4e86a3b4145c45a7e22da6639469da9d273d)))) (k 6 11 0x28a515859cd1d6509ca854e142a79fcf45e8df28d5331d4b16a3f98f2750b3c506a654d4252e8a5056b5964f1f283150a149e3e18ea889bd1696a167a2a91))
(br 140
(br 92
(br 138 (k 5 8 0x16b24453e44c0ac35d09dc7c8f35d8e27b3b5654627d2341) (br 133 (k 6 12 0x13526f4550c9bd05230c72eca1a2a833d28ab0a6b6958c9ba3ea0a6a91d2c14e30d3d6545cb5b893d1d565508bd336c2a0ce42a7454763e14f3d2257a5ad95a4a833f) (br 143 (br 147 (k 5 10 0xafcf53b584c0b4250ac345126698fe5d966b5a76a1aa741) (k 6 11 0x51d65a7a773d15359d1d50e7a2b6a3ac38da0cfc9fac29ada4a7a7e66a3b5d2765763a2ec30cfe834b27e63c87489a15093b50cd3b08a15988763d652ce8345)) (k 6 12 0x9dc6d3f34c2fd42c7871284b35057aa1a773d1423b926c7a4e2833d684895eae76f181645419ed955b04fa8541d0949b793bc691248c6ece527b2842932a124ea5d067abb))))
(br 84
(br 138 (k 3 5 0x24f515c55d14b41) (k 6 13 0x2e31326ccd2455b54417b3f48e3a6694b9d87f34ccd6a834d02a0d147319ad593891294cd8dc7c699be66a262f51f938a1244a5335418db3ca5856af67e336370b12743951286262cd4abb))
(br 72
(k 5 10 0xb30c793838cf636cf1d423ca32b59e8924c6b9670b19a5aa9c498ea3fa2a2cd4e99)
(br 68
(br 80 (br 168 (k 3 5 0x66aeccf47ca7) (br 184 (k 4 9 0x66ce59924fb10fe491b58d2d4a3) (br 216 (k 4 10 0x237354dd3b4f5635745d99e9ece48fcfd27) (br 224 (k 5 9 0x1755bd4b5752717a3695a66ce43115a3696a610cdd0ab279) (k 6 16 0x9fa6b4724e9ca6acf24e9fa6b1f0b39ca6a9f9470b272334971cc550c46114e79a291f19e8f94f45cf94524b1a4fd1b16653d158d3f8bd1f51d434992b56a51e84a2856d15596955d3c8d549f33d1))))) (k 5 8 0xcd32c5d9962b4a55a984bd0b0a3652a1b1f5a9c481))
(br 64 (k 6 10 0x1f49b1765e90a9d996a509321576d711f3f8ea1465696b1f498bfa26d75d8a526d1311651b5d9e0792d62644e8631906a51aa4c9f54ea1) (br 60 (k 6 15 0x1845122a7119e5d95a5396f25ca3574df11d85d8c6ba3e9dd2c89c6c50e3f2717abe8da56896f229ccb2b4c224c6baeccf17aa7b28eaa1) (br 56 (k 6 13 0x45422652a9d8e5b9665ad44939af4123613d3eaa31347463a9463b354e2d4a33a8639168ec7ca34991335d1b858d744d1d19a63c9d9ea1) (br 80 (br 83 (k 5 8 0x17a99214fb130853ec745598e4787f31d0a4ca940733935499bc867b1c93aecb3a88c2cd) (k 6 11 0x49cdf28d3f46c2b4b35297f23d4915a5ac4dae23ed72cd9abb176329d46f8d74598e518a511e39b5d769311e638c7476c6519bea5a7e1963ab5ccd8dc2c2cb614e57a31d4a668a32d55acf)) (k 6 9 0xbb354b508f538fe5d92629c95374c229cd72ccdd354b520d44545794545d96a61528a53e93617aa4aec9342daf41)))))))))
(br 138 (k 5 7 0x20559b0966a711db0c5c50d3559ef29b84d96e69c76c341) (br 133 (br 160 (k 5 10 0x5a8bd4b4c253977791790963a96d848eed432d5786a7565) (br 176 (k 5 10 0x27cb32be4cde59505ddbd1e3fb3ebfabe9fc5c49d355eafa524cb8e99b4f) (k 6 11 0x22e5aa9f3d29eb2d2434b424cde457cbdbc9ad4fd134d527a796a5e53d8bdc44e89945d4f9ea921a499bce0423d4e5a9ae29e47de4d7c0845a9e4d09ab2af4cd509574b4cb2861a81))) (br 158 (k 6 9 0x605711a76110d2cee2146bd24ebb31d4224e4c96ea1204939c6c2a70a24cab257ca7b62c0e24aea9f5916a8b9a5429d) (k 6 12 0x5251d4dd354b51744d0d1172e23496a8b933792754214f5b604a11a68b934895850250d5f4d55b49e8250c81504d316aaec9ecabb))))))))))))
  · exact (br 137
(br 139
(br 159 (k 6 10 0x14b1cd5b1fc4e98e2634531c9d5e9355b55150c439fd62465aabb0f6b69222ed622c53ea30d14051ab6a869e9012febb8c8c6ab) (br 150 (k 4 6 0x31c9eb64b917256a7b3919e6cc4531) (br 165 (k 6 10 0x13d217392729ea6b9f23c13cbd28e7228b199ea6acf05299e595615ec6672464b93763a4d67b6f4ad5f) (br 168 (k 4 6 0x19f45274979776f25eadadec724642e7363) (k 6 12 0x57d0c57ced2f57d5b19f69111528e64e9726ad745351d5653585939a3a5662d2f4ad8757d5b5ddbc67adea325e9186cc642ad7b9ca570ba9a76adb1c8ca86af8c74ae1763)))))
(br 104
(br 85 (k 6 11 0x1112c4cf0c746e02a399ea898c46e0248ca8a5b2f5d8bb46d9e8d2a26792d80a2b27127809265d45d354ad8a91b67c644b4bbb78af27d19ab84f99f2da59514bd2b4564f0b) (br 106 (k 5 8 0x93a331524f0122c4999e468aa8ca4ebb18eb1aaea5a028ca4f0b) (br 103 (k 5 8 0x3644ad464648d5d8ae11abb40d1493a1f5326a95a4f1b) (k 6 13 0x12351c43c5463a02a8a8e8aa4c24d8ea99730b1721cd4b2bd2749923638b931d2318e5f43caf0b99d9267f5192f48c5ca1d760af2ed8f2d49e168dac4519264ed5b52d272cd1b588c749e169f))))
(br 90
(br 133 (k 6 10 0x25a9d85ccb66aa29794e64e58d514e52797c049cad2a8b04968b1a4972d909f33cab9ca7615f6f31d4b9aa5f19) (br 85 (k 4 11 0x2442b8c83eada4aa24792649146c0480ac4b9) (br 79 (k 3 4 0x404cf2c48b) (br 55 (k 4 8 0x48d5151d3d274d51668890e5f91e41b3cb1) (k 6 10 0xd91470113a43aec2f5b22960251899235772f1465dc8c5db5412a80a1c43de5875dac43d887d4c9e95827a56a1222b13657629457a7487256a365922236d944566cf)))))
(br 76
(br 181
(k 5 11 0x32c5e95e599274ed2346daa5892750c8d55c0432cb380aa2c120293a37191b311)
(br 86
(k 0 0 0x0)
(br 195
(k 5 8 0x80976589aa932025d8b3589ab232decfb1e1bd5eafc2c80a22ab)
(br 202 (k 6 12 0x10b246a4a5e8da5a48d1b4b55d9caa3011015e9aa58b04a88c758d5152e17191631107d509ba5e962d9) (br 209 (k 6 14 0xa38b32ecc791a5e4f9566ac042ae02b2a75511b96160260a22a8ac45760217339588dd6082be6a97dbcc752d638cc2c809ba5e962d9) (br 216 (br 108 (k 4 7 0x85b1c9d23c5d966bd46cb1) (k 6 16 0x2ae488a52ad730b23240aec5dd442e491a5ea3e7d1b18ebbe15b92057a6e9aa57d4b012162e602a8ac485ab2a8962c116311)) (br 223 (k 6 14 0x9ca769ea3a95abf5727255d4428f199ca6a95dbc57afeafadf2d0d985abf2746d0f1825ca22404d92ec4bd3d8ca926ca0296a4f0b5e93e2e511559ab5d) (br 174 (k 5 10 0x2cccd2ecc12e5110b3809b248c875d897a971985af485a7c8ca0288aac91a9ad5) (br 136 (k 3 4 0x2bf273652d) (k 6 16 0x42c9d24649e6a87a9aa2a3696c056956480b23492162f4b980ac551272404892e65a9eab2a8b0423d6f27cab9c93d645518e94b9aa3693c64609015e962d9))))))))))
(br 88
(k 0 0 0x0)
(br 174
(br 55 (k 5 11 0xab614815e99e49dab012029122a2acd580a92404a59cae5111725e99ed9) (br 48 (k 5 11 0x2350b558cd4f99e455236ac048099f191aac14442e48f5297ad9) (br 41 (k 6 11 0x2fccb33cbd3344e9aa1a4591c4815ec042f4cd80a442acd580a922ee72b914a6ab0467c44859760fe8b528bf2f59ed9) (br 34 (k 5 7 0x913649d18e8d8d95c93abd17a48901525395caac49d4948e02d5) (br 27 (k 5 8 0x2bf3b4bd232025993b0b1225ca22ab2224a9b25e93acf12748e02d5) (br 20 (k 5 13 0x525395e97266826af53e6792748dab0109f5c99e52c646ab048099f1107d5299ed9) (br 13 (k 6 11 0x1716045e9ab010d5809a5511c48cad2296728122a354ab808e2b919f1114a6ab04444c152893294b32757ad9) (k 6 11 0x2f4284815e93a49dab0114a5e840af603390d580a9227672b94444e85da0511528a15c8a52cd7ad910b142bb8c885c64bb3558242cab13b51d1b5ea7c93b560288849abc9d12685a95b28b))))))))
(k 5 7 0x871b28aa8e932028cc2c4ea1688b544bd0f5c92726a97c648d8093aab)))))))
(br 133
(br 104
(br 141
(k 6 16 0x31a7ccf354568ad39adc1fccd31cb52248d5292253d3253d421fd3e53cc791acc5c89f5b9aa1326f0fc15d4a6a96e7f27d668311e9192367aec2866a484a1a0a4e27c91a3ca1966cf96a76ab)
(br 147
(k 6 11 0x19b354ac5e4b1595994c890adcab156b12ed7215667d94ae9d44dacd044bcaaadb414d5a94c93b506f25054f4d6b3510fa468da669414d55b55d514ee5a90c04172a52dd263993b418b733d76d9)
(br 138
(br 99 (k 3 5 0x1568ea4d83156b3) (br 93 (k 3 3 0xab156b911ed5) (br 63 (k 2 2 0x354b3) (k 6 16 0x16f126418d924e96c1966af67c57e4c6796e5993c5b29667256731354ee97875ec958e76313b4ad5f57))))
(br 165 (br 99 (k 5 13 0x27d5f499672d45d1d4651f1265d9572309390a46bbcbc96cd53b) (br 93 (k 5 7 0x17b505572d4d9246a3a5ea0a6a2876f584d54356f21) (k 6 13 0x20d5348c932cc50edac0aeea78ab50e8254e6a19eab3548f1670d47e5a8b0af194cf2c4d55993c1ab43459265b12648c932cd5e6729a24d6396a861172d8ea2e8ca3e9192d5266a73))) (br 99 (k 5 9 0x16655c8d171561574996cacb7ac72f14a55aaf410b396cd53b) (br 171 (k 5 9 0x21a408b3cb52b4edaa67aec66895abccf5daac2ee862992641aa68b) (br 177 (k 6 12 0x5bc7357408e86a4c815896e6794791aba48ea2bb21aada9ea992197a762be568fa32ae92f4eea28b) (k 6 11 0x1474d52b4eca98a55986f4992d26a969cc3d3355626a8cd0d2f4184711da1a5eab12197a2e835daba28686a2eafab72d47d35242afcbea36f))))))))
(br 96
(br 90
(k 6 13 0x9b23ca12e4356028ca1a4ac8c458ce3f92e57a47431014d9124a91f9ea32509727315e2dce66a96f2e61eac75713f1b1732725d16832b426d1b5298e578e667b2c6a93eb3)
(br 139
(k 6 13 0x2d936cdd8c4b6c6bda0c58d069332c2e4d5a1aa629926338e64dd2c3993b47d064ed2bc1895d148f354b9a1aec678c6a98e627c3fa6d06659771b047a94b1498e64d8bd26c931cd96c7)
(br 76
(k 6 13 0x12a90c351928432cc7a090d4767290ae49ea5b010af24d1627a5646d66b727c89065226325096f46cc7809babd020a561a448b6de545809bab1232969194349540642d5)
(br 69
(br 181
(k 5 9 0x3654a5e99f4113d93a5aa3a8697a3f0115746e6a8ea5f19)
(br 174 (k 5 10 0x2f42050d67abc5ea7c932cc5792a49966b721a8ca94d5) (br 188 (k 5 12 0x1b234d050108695b41585393657280a944f9365292659adca0b3cd5) (br 195 (k 5 11 0xafa798c0eab94054a9f33cb70a795ab9529025ba4c732ccd5) (br 202 (k 4 7 0x1674b23f6355d1b49c5e99f41) (br 209 (k 5 8 0x28659d2d7b22a8fd8d1b273270b9464ad4354a3657a4359f41) (br 216 (k 4 7 0x12724e2b4954354a5e99f41) (br 223 (k 5 12 0x2775749c8d84bc83b9a36a19676f5d98e10d5c92aada94cfaba4f41) (k 6 12 0x49d1b0af49e5ea3d8c451cc93135a5aaeb7a374324f532cc3fa4e579264a936598b92b5194f49ec354a464695a4d95e9194359f41)))))))))
(br 55 (k 5 10 0x1cd431b3230a54b98e11ea531d3eae9aa9311b4da0c9ea026a93eae84f9fd4b5bacc31d4acb) (k 6 12 0xaf12e2c7455da367f236371245b2c6a8a2a8da978d106294bd49977571ba5cb6423e9795e47a9526588e6c7))))))
(br 108
(br 88
(k 5 8 0x26ccf292aa9ba2152b4118e5d94153d2a5e9ba9918e4a9426e8dd435771721a50aa6b5)
(br 103 (k 6 11 0x1cd151076f12d41aa69189d598e74b15f57166a1a3e96a471b04ea1aaf6590d5997a5ac9c40a3647a465a97a20d2346d4abb) (br 94 (k 6 12 0xb393a2e9791b45d2f48e72a48a7ce56d4bc9ca97279091b31e5b0114b25cafa7ad64e6822056a2ee2f1909b24d4a5b93edd05b90a8ba088ba784f9268b31caf8b966b9) (br 79 (k 5 9 0xf665ae4b32d4850b5106b324ce6282b324cfe1cc8324d1624d5eb708b5ca46c7) (br 76 (k 5 10 0x63acc890a12549763a36bb2d4dd0fe4595e5d84f22cbb2bd2380901a487f2ecaf509bab7) (br 73 (k 4 7 0x2bd272eca119610a7f17d765791ea5) (br 70 (k 4 7 0x13a45adc972d445c7d5088348d1b52aecc7) (br 67 (k 4 7 0xb726d231374b55c48d4a47aec97) (k 6 14 0xaf2965aa369b1423facc0df4b2cd3a57a2c2048546c8f5093645aec0fe57adccb26cbb4188b2ee860f62e90a8daec8f31c9b32caf3194f918c8d054f5745cad566a5)))))))))
(br 128
(br 150 (k 6 12 0xb71626596e31d7a5c83290a3691ab10e22e4fac2a945c98ebdbca644c8ba3891b4ed279cad45fec6c5b0a9da8a2e6318e659ae5634e4b1cf64e31d458fd042457a5598e31cab5099b5d) (br 147 (br 90 (k 3 5 0x1215044cde49ece4b9) (br 160 (k 5 8 0x1995e999528bdbca6452d6455d639e8fa1f6da5eae539) (k 6 11 0x276bd37413ab95666a3357d55e729ea8b4f246b1ab213234ae2bd5e5599aa8a31ca7b36735d19354e8a56545a7a96a88b9978a7ae4a2d667b6b))) (br 144 (k 6 10 0xb0d2d4750e73172aea5aa652d572f6734f17ab6ad44d56d5aa9f232da52c24d5f632c6c9926a1aec514ab49b1e2e5ee9f2f) (br 141 (k 6 10 0x14f6054254d6351d4f658a1ae74f2cd7aa4ce45a9662d54d575418fafe1725ad4c6598c66a7343a7cec5ac65d3e7aa6a7323) (k 6 11 0x9331d435145d98e50d5719b4b2ecc79c8a59765b957399dc64a18aaa7b175054f9ccbca4a6a01f5dd8d4b9dc7c18ebd5f53d5a8b5aeab323)))))
(br 140
(br 92 (k 6 12 0x9a976b4a5f6f58c5eb1ca7ad757040cd51f4ef02a0ac24d5232d42755b4190d2c44a7a45d415e9572ed561fd6f390a52f682659565d96ab5c6c292af46e9e4d6d715) (br 72 (k 4 5 0x18e5ad257f19a5b8b32ae3699) (br 68 (k 5 7 0x40aed4b46c2d57a4f957211aa2d55da4afe5fd4945cbe45d96a1) (br 64 (k 5 7 0x2f42955acb1c44b9168316edd1a335499418e215a3aa64b545d96a1) (br 60 (k 5 8 0x71196a4ada3ac8425cc722a7117e9231efe5056b53cb545d96a1) (k 6 12 0x273410512ee7a9da829ca97510ab104656586541a93211aa16f4f22a97dad5d504c7a48be2ec9331c5fbf8498ea9918eb545d96a116e4f9aa3357a23b4918e8bb2c49dfd4271))))))
(br 88
(br 90 (k 3 3 0x2ec95176a1) (br 139 (k 5 10 0x286bb2ac2f5354e52d5d95e2ed8f2118e554dd90d0551) (br 181 (k 0 0 0x0) (br 167 (k 5 10 0x49ce649cfe24d5e8dc845ca72615454911b2dc9b2cccf2f64341) (br 55 (k 4 8 0x8911eb92c28685c99e5bc3463a7caace64341) (k 6 13 0x435352845b99aad28e11e939c9694e6469a96e2f50d2b456ce692b912d30a1a085bc89fdcae58923b49292aaa1a4fa8e9aa6486aab390735c9ba86a72371729ca92a191486a92aa9426e94e4341))))))
(br 144
(br 76 (br 92 (k 6 14 0x16e3194a47a4c570632948f499845996e09350edea5abd2746c8f5594a750c65591e5a94a890975296e5aa745a9424bcb545c8f5597945daabb) (k 5 10 0x25aa56354d1b4a7af4cd0612257aa6d54ad11d2f6f2a7a8349)) (br 72 (k 4 9 0x52423c895593e23d6e6a8c78b96ab9) (br 68 (k 5 9 0x15e52ae4cd12745ace66942bd33c57855a2c7f2bcbb5cc5c2ad72b5) (br 64 (k 5 7 0x1411e56113aa0ce4b51162acd53a88b12e7d31c578fe63c5d2635576b9) (br 60 (k 5 9 0x9cc9d1b08a93aa524eb713abd5cd040ea4ea834950ad44e52db092ab695aaa9bb17) (br 92 (k 6 12 0xcb1429315c752743186e2691e2accb52984498a53a93a6f17663996598bb558ab2843fa4e714984b98e45a953e23ca55b8a150d912757b411562bd264e8fe8d97663c5c6854a4f9aab5) (k 4 7 0x56439a0d54dd2d4a0a9f49)))))))
(k 6 12 0x28493a6a97a2a8dd3d170c22693b410932ed4253ec218e9332cbb50c5d9349d45682a51425d96a44aac49af6505172bcfeb7))))))))
(br 101
(br 108
(br 103 (k 6 10 0x9395a04730b5a58b745a2eada750d08c91ab52cd27a5d4c49d6a37a9e8bc8c2747348d6e5d9275aa2f1b) (br 79 (k 4 10 0x6392e93a84952049393aaf24eb92cc4595eb7) (k 6 12 0x2d51b2749ca4690a2a8dc64a293b5126c4ed233d92727060ce773a592643c731fd27598b359c4ea8b3bb194bad8a2973631763fa4c3fa4eb39583fc9c95d2d0f2ee462cd8351d1748e36b7)))
(br 96
(k 6 10 0x45e370124c4c97246cb980a94439162bd1b8baec2e52b528e68dc5445e02449264054a2e62a9f21a3293d24f53117a9ad649d1696918a98e68b53c6f48cb545e36cf)
(br 128
(br 141 (k 5 12 0x16328c9ea5aa08f2408e23f9736d0e6a3a4659adc596724e64653e76a0c6453e4727) (br 145 (k 6 12 0x10f4b4448e23c9022dd72272b9bc9f496dac15d4a40972a993e5596e24f3d5352151d496aa64a99562ad8e5cad517) (br 169 (k 5 8 0x5a95697c9d5713b8ca5e98a3e9089f2accf4be4f4b) (br 173 (k 3 4 0x13549cab92fb19473b) (br 177 (k 4 7 0x29ea0a432f33c1036152972a293149dab3b) (k 6 10 0x45c5593e67a8c5d9790f25cd055da5acc22b1917a712349ba5e0c55a7633d46398b72d493d75677b24e51a1e4bd2d45d2143d27a5dcc17693a58679574b59b076b))))))
(br 136 (k 5 10 0x2267687a4291c7c48c8935577512df47156cf18f15) (br 92 (k 6 10 0x2845868a938b545e62a4919a09272dd351fd1b90c7c46e82c3af252d2b5047db5aba8bc5423290c7d6f13d2f49d4abb) (br 76 (k 5 9 0x17c4f2bc7f1432346d77190fe8d953146a9ac74528293c852313e5bc6e331f) (k 6 10 0x14145ca0916225495aa2ecf236a4c7d151aa2dcab4e8ea2dcfe498578b324d174b28c5ac6d9e16acf2dd1748d1b5d88b46e2b19)))))))
(br 141
(br 85
(br 128 (k 6 11 0x4b5230bd526729094753d459694f2ee77432b62ccd6a38bd3368667a6c9f9662852d398cf5192d2f53b4588f33d76b727229f3d4e6462fd4f9dc642835327323508ee54d235e89cc8e5a2ee7727) (k 6 9 0x14117e9241a845d912b92c449e2a448bf5d8b74d52767947ac8cf8cb442fd764d519232d12c59f21))
(br 93
(br 103 (k 6 11 0xa31ccb30b31ed17a1ad6ad92b49d5b5aee647117465465ad4759d2c39935465462c50159afc28cb3688b72cd6a4d62f23) (k 6 12 0x17751c878fb5ec788760ca39f97f3b1064ed46a18c5cfcb9dad7751e3e27e8361cfe47adc2873fa58d55fc5c4ca2e5fb1e4796f23))
(br 81
(br 103 (k 6 14 0x9c93e86d054f0aea968acad2d48e8612b2d48d6e8c9199ab446e94a16e91b653a668d95f95a7d142968ada02b75b4b16cc5ca28f234a3a52a923645b4d55d47c7a26ad123ce6b5) (br 88 (k 5 9 0xd927691b4468a734f16e52a6aa9a8f4114cb508f27e9641a4717) (br 79 (k 5 8 0x13a25c853fd0c5a9a291c653508580827a7f4b4e5b21fe2a1fe3eb7) (br 76 (k 4 6 0xa15bc042f8fed913b3354b51d6f1f) (k 6 15 0x15d2d48b1195c99a8748c6cc5c096b44b56cd1c9d4052328f3b5f890a0317574d12d67e13b51d2327b65014549da7b3fa7845c061e5dd830febbb44b527ea5d1e3eb7)))))
(br 69 (k 6 13 0x13b0a193e50d6ecf47f0e4ba1e6319e7322e830c62fd3e6aa2e47c7343cbf52d9f5308d2663e5f90e6a89d3650121e49e3f3b2974713b775b9191475094b013459eb3) (br 65 (k 6 10 0xc72cc9711f4da1c3faee16c5a9627f4da7c2d4b62ee7f344431cc9959adc404d9adb2e3f90165d6668c8c56c7f80a4317) (br 89 (br 103 (k 5 8 0x365194045b4716ca027d2035d12750ad45894a4f942d1) (br 145 (k 4 6 0x809ac809b2a79627f09e4b8ff47) (k 6 11 0x5ca024c962971cc5a9a24690e4c9626aceca992e295591bd353faee1fc58a5e8e9f1b28fa021bcbf52e8e5067620214a4db654537d06d612301306ba294ad2848aa0291235a21cd32b7))) (br 145 (k 5 12 0x45d7a6698e13ebd5a9aa5f8bf43d6f01202a4a72b110f5aad6a7b641fc7da7a2ecf) (k 6 14 0xbf52c5f9826a9633b27d1717e87b3c07d6793e9da2e8f96c67c38cf8792e6316e5055d14c7d67a2e7313e51d6e29687d054f67a2f43))))))))
(br 145
(br 93
(br 139
(k 6 15 0x2d24cab25c9a26c8b937632466ba809915b55b406a37b1312e4d956519a295b406a36328a559721635f23d3b63ce451d4356e8a558ab5c9aa51d43c998f2116e4d9453559e47abe4063f4b)
(br 104
(br 147 (k 5 8 0x2fcaf202d523c499064795c47aacb728a47a1acf) (k 6 13 0x2accf96a7697d455f156ab8d523e0eeaf4531d0cab951a299f3519e9ac6406ec395f45434d5bdadc5150d469455ba334b156679aaa2a329a97b58d6f21))
(br 90 (k 5 9 0x18f011aa9ea024aa1ab1119a298ea10cf86a02d9156b9) (br 181 (k 5 9 0x445450c72e65a88a926ca322a2adc44b94668a99) (br 48 (k 6 11 0x404d92e457a5e8f963274319565bde46e4845cce54517327d891f14a5596e37ca9395149d11f2131c57c9f7e57d8f13c8f2bd1fd1831a56af28b5f23d1f2770e99) (br 76 (br 195 (k 4 11 0x63a4e5c9aaa2d7d8f13c8f1565babd1f) (br 202 (k 4 8 0x1012949d2e50d3544eadcab) (br 209 (k 4 9 0xaba4eaf63c2427f6393a6aa8b5f18e93a3d1f) (k 6 11 0x1aaa291f5f2bd2f47c5b9566a8d52dc7f13c8f172af47ef2371434d6422e672a29012e64fb1232808c76ae7223e422f3454873e18d2b31d21c98639726aa8b5f63caf4be4fbf)))) (k 3 5 0x22280a1ad91aab9)))))))
(br 85 (k 6 13 0x1352349b133274e6a2b129e68a425a8b625e6b24d2e60c2f24d5e5189923459adc9b8783ca732717e9b296d59271963c045fca380a5e58aaf47272344b5938b1346ae2dd57518d12d61ecf) (br 77 (k 5 10 0x53ca7d2c9743c52ad49931c19a4ea1b172ccb5588bf43d0d5b8d9445012a686c5d9ea3) (br 73 (k 6 9 0x21e639f46393b93b448781c50f379ed2b6395e9909f5b89a91ab133c57adda2304c72dd322034b4ed5b31e2ea3) (br 81 (br 103 (k 4 9 0x43c2cd2b5754f1f517a286b45ea74b) (br 91 (k 5 9 0x272b9545212ba9c99b450add150d2e5b253d17588d1465514c63f4b2030f) (k 6 12 0x45c5c982b51b2d106e2992b5ef7e1ec6bc38ae4386b52e2e1ae9e21ad15aac42c47f438b931cc6958b931ccd2d4f635a646893518d431fd629f))) (k 6 12 0xb121c6a94b4ad9eaf1fc9e96e4e9b20e7796fda361d4f589012d54f2c4fe2d59f0f07354c578094f58b2e1b2b553cfe52d9f271b247d4f588fec7))))))
(br 93
(br 161
(br 157 (k 6 12 0x5bc7c5c8931eda715d2ba2d8c47d2fa2d448ecb45f8feafce42c30154519504d99797e3fa3f270bf558f63fabf57) (k 6 12 0xd91a2ac932a08d1506429c847b3c99514a56ca5449e825aaba5f2228f868a8321a3a2a6cd24a09564eb74979aa55a2e938feb9))
(br 165
(br 157 (k 6 10 0x31cb726c31e7ebf8872de3e97dcc5367ebfa5f8325ebfa3eaf8579f98f6318246a6a4d84f45d6e55a8c4d49e579199790eb3) (k 6 14 0x3043d9564bd1749ac630e93198a6b716d524dd5b88e7312f5dd1760d477b16e51d7cb322e9b4d46795727))
(br 173
(br 157 (k 6 12 0x3f9b263b4a4ecfd5717ec789d9fa5f83093aacc7282639fb26c3dcc22b1f4bea24da4e5bd8c16e8b956870bc5b6949d9f8b7b1aaea3) (k 6 11 0xa2cfd875ed6e9aa4f730ab61d6ebd937931934fe82c3aba2beb74d5a22ad6a60e2ea325e5ba4f63))
(br 177
(br 157 (br 91 (k 4 7 0x13903e23b4e2bd14d50b69d) (k 6 10 0x28c4af4e63a4c498fc9f8a3af9195f95c2b95f5dd8e355471a2b12f5266324ea8a332f282ae8b3232a35a9a247d575445ccb515b5916872a28c932545196a88361d7b17)) (k 4 5 0x15f2beb9adcafc5c5b9732f))
(br 181 (br 157 (k 6 14 0x6c98f3f55c9797d62e7ec3aae8ae0c202b2cfd15559693647f49b4e63b861fc55b173f31f6e2ad8b31f260fcb7c3dcc3548b499325897a49d196dd935ee5e11f9fa5ad52e50d4550eb3) (k 4 7 0x2be5ba6a93dcc93a2b8319eb3)) (br 185 (br 157 (k 6 12 0x11f0b9364c73e8b757d514d5194cb0e126c5a1cb3689352dd2f13a5ca8c7b2acc72cd6b3f1063f8835b90e344c62f4b14bd677b06cb1a63a4cabc78b72aef22c4b92dd3a4bd6727) (k 5 12 0x46a1c5e68e9333cab27ea492a6eb6e254ddd597751f26c38a32aef6b74d527)) (br 189 (k 5 11 0x4fc8bb0655b262c45fc5cb72ad839da8c7308b344992f4b160c5ca1e769799eb3) (br 89 (k 5 13 0x8f88ad7d7f51c639fb06c995f59d8393cec9dcbc0b56a9735f59e76b7a1ccf) (k 6 11 0x51c67915a3a2f8355c3175f9fa8e21eae28f3f18d2d6ce31c9c8ca6a8aa4f57c1cec60ede2dd2f2ae7eabb260b12dcabbfb0eafcfd7710e55d5e76a3)))))))))
(br 89 (k 6 11 0xc12c4d90b1b69124c921285b29c9c468932888d1265620b150871265129d344c76cd2414ad9a08fa4caba5aa549da8e24c8751cb13fa6a2733b9386ca73410e66f22d6b344995b956b9) (k 5 12 0x1352af43057a1e632dd2768a2eaec549d2225a8a345527688a358b3d3d))))))))

theorem main : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H3_R1.H3 := by
  intro c p hlo hhi hc hp hq hsym hr hb
  have hpv : p = 115 := by omega
  subst hpv
  obtain ⟨F, hF, hmem⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl
  · exact use [(114, true), (123, false), (115, false), (116, false), (117, false), (118, false), (113, false), (124, false), (125, false), (112, false), (126, false), (127, false), (129, false), (130, true), (131, true), (109, true), (122, false), (121, false), (120, false), (119, false)] hsym (closedAll).1 (by decide) (by decide) hr hb (by
      intro q hq'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
      rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · simp [hp]
      · simp [hq]
      · have hcell : c 116 = 1 := hmem (116, 1) (by decide)
        simp [hcell]
      · have hcell : c 117 = 1 := hmem (117, 1) (by decide)
        simp [hcell]
      · have hcell : c 118 = 1 := hmem (118, 1) (by decide)
        simp [hcell]
      · have hcell : c 119 = 1 := hmem (119, 1) (by decide)
        simp [hcell]
      · have hcell : c 114 = 1 := hmem (114, 1) (by decide)
        simp [hcell]
      · have hcell : c 125 = 1 := hmem (125, 1) (by decide)
        simp [hcell]
      · have hcell : c 126 = 1 := hmem (126, 1) (by decide)
        simp [hcell]
      · have hcell : c 113 = 1 := hmem (113, 1) (by decide)
        simp [hcell]
      · have hcell : c 127 = 1 := hmem (127, 1) (by decide)
        simp [hcell]
      · have hcell : c 128 = 1 := hmem (128, 1) (by decide)
        simp [hcell]
      · have hcell : c 130 = 1 := hmem (130, 1) (by decide)
        simp [hcell]
      · have hcell : c 131 = 0 := hmem (131, 0) (by decide)
        simp [hcell]
      · have hcell : c 132 = 0 := hmem (132, 0) (by decide)
        simp [hcell]
      · have hcell : c 110 = 0 := hmem (110, 0) (by decide)
        simp [hcell]
      · have hcell : c 116 = 1 := hmem (116, 1) (by decide)
        have hmir : c 123 = c 116 := hsym 116 (by decide) (by decide)
        simp [hmir, hcell]
      · have hcell : c 117 = 1 := hmem (117, 1) (by decide)
        have hmir : c 122 = c 117 := hsym 117 (by decide) (by decide)
        simp [hmir, hcell]
      · have hcell : c 118 = 1 := hmem (118, 1) (by decide)
        have hmir : c 121 = c 118 := hsym 118 (by decide) (by decide)
        simp [hmir, hcell]
      · have hcell : c 119 = 1 := hmem (119, 1) (by decide)
        have hmir : c 120 = c 119 := hsym 119 (by decide) (by decide)
        simp [hmir, hcell]
    )
  · exact use [(114, true), (123, false), (115, false), (116, false), (117, false), (118, false), (113, false), (124, false), (125, false), (112, false), (126, false), (127, false), (129, false), (130, true), (131, true), (109, false), (105, false), (111, false), (107, true), (122, false), (121, false), (120, false), (119, false)] hsym (closedAll).2 (by decide) (by decide) hr hb (by
      intro q hq'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
      rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · simp [hp]
      · simp [hq]
      · have hcell : c 116 = 1 := hmem (116, 1) (by decide)
        simp [hcell]
      · have hcell : c 117 = 1 := hmem (117, 1) (by decide)
        simp [hcell]
      · have hcell : c 118 = 1 := hmem (118, 1) (by decide)
        simp [hcell]
      · have hcell : c 119 = 1 := hmem (119, 1) (by decide)
        simp [hcell]
      · have hcell : c 114 = 1 := hmem (114, 1) (by decide)
        simp [hcell]
      · have hcell : c 125 = 1 := hmem (125, 1) (by decide)
        simp [hcell]
      · have hcell : c 126 = 1 := hmem (126, 1) (by decide)
        simp [hcell]
      · have hcell : c 113 = 1 := hmem (113, 1) (by decide)
        simp [hcell]
      · have hcell : c 127 = 1 := hmem (127, 1) (by decide)
        simp [hcell]
      · have hcell : c 128 = 1 := hmem (128, 1) (by decide)
        simp [hcell]
      · have hcell : c 130 = 1 := hmem (130, 1) (by decide)
        simp [hcell]
      · have hcell : c 131 = 0 := hmem (131, 0) (by decide)
        simp [hcell]
      · have hcell : c 132 = 0 := hmem (132, 0) (by decide)
        simp [hcell]
      · have hcell : c 110 = 1 := hmem (110, 1) (by decide)
        simp [hcell]
      · have hcell : c 106 = 1 := hmem (106, 1) (by decide)
        simp [hcell]
      · have hcell : c 112 = 1 := hmem (112, 1) (by decide)
        simp [hcell]
      · have hcell : c 108 = 0 := hmem (108, 0) (by decide)
        simp [hcell]
      · have hcell : c 116 = 1 := hmem (116, 1) (by decide)
        have hmir : c 123 = c 116 := hsym 116 (by decide) (by decide)
        simp [hmir, hcell]
      · have hcell : c 117 = 1 := hmem (117, 1) (by decide)
        have hmir : c 122 = c 117 := hsym 117 (by decide) (by decide)
        simp [hmir, hcell]
      · have hcell : c 118 = 1 := hmem (118, 1) (by decide)
        have hmir : c 121 = c 118 := hsym 118 (by decide) (by decide)
        simp [hmir, hcell]
      · have hcell : c 119 = 1 := hmem (119, 1) (by decide)
        have hmir : c 120 = c 119 := hsym 119 (by decide) (by decide)
        simp [hmir, hcell]
    )

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3

theorem omaChildProof2 : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H3_R1.H3 := OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3.main

end

theorem OMA.solution : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1.H3 :=
  OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H3_R1.main _root_.omaChildProof0 _root_.omaChildProof1 _root_.omaChildProof2
