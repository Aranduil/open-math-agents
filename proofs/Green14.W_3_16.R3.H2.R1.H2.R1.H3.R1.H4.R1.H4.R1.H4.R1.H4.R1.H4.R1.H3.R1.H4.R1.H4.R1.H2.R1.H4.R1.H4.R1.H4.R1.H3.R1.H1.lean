import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1
import Mathlib

/-! Split of `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H4.R1.H4.R1.H2.R1.H4.R1.H4.R1.H4.R1.H3.R1.H1` into 4 balanced sub-branches (p = 115). -/

namespace OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1

/-- Sub-branch 1 for p = 115. -/
def H1 : Prop :=
  ∀ c : ℕ → Fin 2, ∀ p : ℕ, 115 ≤ p → p ≤ 115 →
    (∃ F ∈ ([
      [(116, 1), (117, 1), (118, 1), (119, 1), (114, 1), (125, 1), (126, 1), (113, 1), (127, 1), (128, 1), (130, 0), (98, 1), (110, 1), (104, 0), (103, 0)],
      [(116, 1), (117, 1), (118, 1), (119, 1), (114, 1), (125, 1), (126, 1), (113, 1), (127, 1), (128, 1), (130, 0), (98, 1), (110, 1), (104, 0), (103, 1), (108, 1), (133, 1), (88, 1), (83, 1), (138, 0)]] : List (List (ℕ × Fin 2))), ∀ q ∈ F, c q.1 = q.2) →
    c p = 0 → c (239 - p) = 1 →
    (∀ z : ℕ, p < z → z ≤ 119 → c (239 - z) = c z) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 2 * d ≤ 238 → ∃ i < 3, c (a + i * d) = 1) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 15 * d ≤ 238 → ∃ i < 16, c (a + i * d) = 0) →
    False

/-- Sub-branch 2 for p = 115. -/
def H2 : Prop :=
  ∀ c : ℕ → Fin 2, ∀ p : ℕ, 115 ≤ p → p ≤ 115 →
    (∃ F ∈ ([
      [(116, 1), (117, 1), (118, 1), (119, 1), (114, 1), (125, 1), (126, 1), (113, 1), (127, 1), (128, 1), (130, 0), (98, 1), (110, 1), (104, 0), (103, 1), (108, 0)],
      [(116, 1), (117, 1), (118, 1), (119, 1), (114, 1), (125, 1), (126, 1), (113, 1), (127, 1), (128, 1), (130, 0), (98, 1), (110, 1), (104, 0), (103, 1), (108, 1), (133, 1), (88, 0)]] : List (List (ℕ × Fin 2))), ∀ q ∈ F, c q.1 = q.2) →
    c p = 0 → c (239 - p) = 1 →
    (∀ z : ℕ, p < z → z ≤ 119 → c (239 - z) = c z) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 2 * d ≤ 238 → ∃ i < 3, c (a + i * d) = 1) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 15 * d ≤ 238 → ∃ i < 16, c (a + i * d) = 0) →
    False

/-- Sub-branch 3 for p = 115. -/
def H3 : Prop :=
  ∀ c : ℕ → Fin 2, ∀ p : ℕ, 115 ≤ p → p ≤ 115 →
    (∃ F ∈ ([
      [(116, 1), (117, 1), (118, 1), (119, 1), (114, 1), (125, 1), (126, 1), (113, 1), (127, 1), (128, 1), (130, 0), (98, 1), (110, 1), (104, 0), (103, 1), (108, 1), (133, 0)],
      [(116, 1), (117, 1), (118, 1), (119, 1), (114, 1), (125, 1), (126, 1), (113, 1), (127, 1), (128, 1), (130, 0), (98, 1), (110, 1), (104, 0), (103, 1), (108, 1), (133, 1), (88, 1), (83, 1), (138, 1), (143, 1)]] : List (List (ℕ × Fin 2))), ∀ q ∈ F, c q.1 = q.2) →
    c p = 0 → c (239 - p) = 1 →
    (∀ z : ℕ, p < z → z ≤ 119 → c (239 - z) = c z) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 2 * d ≤ 238 → ∃ i < 3, c (a + i * d) = 1) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 15 * d ≤ 238 → ∃ i < 16, c (a + i * d) = 0) →
    False

/-- Sub-branch 4 for p = 115. -/
def H4 : Prop :=
  ∀ c : ℕ → Fin 2, ∀ p : ℕ, 115 ≤ p → p ≤ 115 →
    (∃ F ∈ ([
      [(116, 1), (117, 1), (118, 1), (119, 1), (114, 1), (125, 1), (126, 1), (113, 1), (127, 1), (128, 1), (130, 0), (98, 1), (110, 1), (104, 0), (103, 1), (108, 1), (133, 1), (88, 1), (83, 0)],
      [(116, 1), (117, 1), (118, 1), (119, 1), (114, 1), (125, 1), (126, 1), (113, 1), (127, 1), (128, 1), (130, 0), (98, 1), (110, 1), (104, 0), (103, 1), (108, 1), (133, 1), (88, 1), (83, 1), (138, 1), (143, 0)]] : List (List (ℕ × Fin 2))), ∀ q ∈ F, c q.1 = q.2) →
    c p = 0 → c (239 - p) = 1 →
    (∀ z : ℕ, p < z → z ≤ 119 → c (239 - z) = c z) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 2 * d ≤ 238 → ∃ i < 3, c (a + i * d) = 1) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 15 * d ≤ 238 → ∃ i < 16, c (a + i * d) = 0) →
    False

theorem main : H1 → H2 → H3 → H4 → OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1.H1 := by
  intro h1 h2 h3 h4 c p hlo hhi hc hp hq hsym hr hb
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
  have hb10 : c 130 = 0 := hmem (130, 0) (by decide)
  have hb11 : c 98 = 1 := hmem (98, 1) (by decide)
  have hb12 : c 110 = 1 := hmem (110, 1) (by decide)
  have hb13 : c 104 = 0 := hmem (104, 0) (by decide)
  rcases two (c 103) with hw103_0 | hw103_0
  ·
    exact h1 c p hlo hhi ⟨[(116, 1), (117, 1), (118, 1), (119, 1), (114, 1), (125, 1), (126, 1), (113, 1), (127, 1), (128, 1), (130, 0), (98, 1), (110, 1), (104, 0), (103, 0)], by decide, by simp [hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7, hb8, hb9, hb10, hb11, hb12, hb13, hw103_0]⟩ hp hq hsym hr hb
  ·
    rcases two (c 108) with hw108_1 | hw108_1
    ·
      exact h2 c p hlo hhi ⟨[(116, 1), (117, 1), (118, 1), (119, 1), (114, 1), (125, 1), (126, 1), (113, 1), (127, 1), (128, 1), (130, 0), (98, 1), (110, 1), (104, 0), (103, 1), (108, 0)], by decide, by simp [hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7, hb8, hb9, hb10, hb11, hb12, hb13, hw103_0, hw108_1]⟩ hp hq hsym hr hb
    ·
      rcases two (c 133) with hw133_2 | hw133_2
      ·
        exact h3 c p hlo hhi ⟨[(116, 1), (117, 1), (118, 1), (119, 1), (114, 1), (125, 1), (126, 1), (113, 1), (127, 1), (128, 1), (130, 0), (98, 1), (110, 1), (104, 0), (103, 1), (108, 1), (133, 0)], by decide, by simp [hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7, hb8, hb9, hb10, hb11, hb12, hb13, hw103_0, hw108_1, hw133_2]⟩ hp hq hsym hr hb
      ·
        rcases two (c 88) with hw88_3 | hw88_3
        ·
          exact h2 c p hlo hhi ⟨[(116, 1), (117, 1), (118, 1), (119, 1), (114, 1), (125, 1), (126, 1), (113, 1), (127, 1), (128, 1), (130, 0), (98, 1), (110, 1), (104, 0), (103, 1), (108, 1), (133, 1), (88, 0)], by decide, by simp [hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7, hb8, hb9, hb10, hb11, hb12, hb13, hw103_0, hw108_1, hw133_2, hw88_3]⟩ hp hq hsym hr hb
        ·
          rcases two (c 83) with hw83_4 | hw83_4
          ·
            exact h4 c p hlo hhi ⟨[(116, 1), (117, 1), (118, 1), (119, 1), (114, 1), (125, 1), (126, 1), (113, 1), (127, 1), (128, 1), (130, 0), (98, 1), (110, 1), (104, 0), (103, 1), (108, 1), (133, 1), (88, 1), (83, 0)], by decide, by simp [hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7, hb8, hb9, hb10, hb11, hb12, hb13, hw103_0, hw108_1, hw133_2, hw88_3, hw83_4]⟩ hp hq hsym hr hb
          ·
            rcases two (c 138) with hw138_5 | hw138_5
            ·
              exact h1 c p hlo hhi ⟨[(116, 1), (117, 1), (118, 1), (119, 1), (114, 1), (125, 1), (126, 1), (113, 1), (127, 1), (128, 1), (130, 0), (98, 1), (110, 1), (104, 0), (103, 1), (108, 1), (133, 1), (88, 1), (83, 1), (138, 0)], by decide, by simp [hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7, hb8, hb9, hb10, hb11, hb12, hb13, hw103_0, hw108_1, hw133_2, hw88_3, hw83_4, hw138_5]⟩ hp hq hsym hr hb
            ·
              rcases two (c 143) with hw143_6 | hw143_6
              ·
                exact h4 c p hlo hhi ⟨[(116, 1), (117, 1), (118, 1), (119, 1), (114, 1), (125, 1), (126, 1), (113, 1), (127, 1), (128, 1), (130, 0), (98, 1), (110, 1), (104, 0), (103, 1), (108, 1), (133, 1), (88, 1), (83, 1), (138, 1), (143, 0)], by decide, by simp [hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7, hb8, hb9, hb10, hb11, hb12, hb13, hw103_0, hw108_1, hw133_2, hw88_3, hw83_4, hw138_5, hw143_6]⟩ hp hq hsym hr hb
              ·
                exact h3 c p hlo hhi ⟨[(116, 1), (117, 1), (118, 1), (119, 1), (114, 1), (125, 1), (126, 1), (113, 1), (127, 1), (128, 1), (130, 0), (98, 1), (110, 1), (104, 0), (103, 1), (108, 1), (133, 1), (88, 1), (83, 1), (138, 1), (143, 1)], by decide, by simp [hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7, hb8, hb9, hb10, hb11, hb12, hb13, hw103_0, hw108_1, hw133_2, hw88_3, hw83_4, hw138_5, hw143_6]⟩ hp hq hsym hr hb

end OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1

section

/-! Compacted lane-parallel no-fold `rejectFast` certificate for `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H4.R1.H4.R1.H2.R1.H4.R1.H4.R1.H4.R1.H3.R1.H1.R1.H1` (p = 115).
Adapted from merged/open W(3, 15) and W(3, 16) lane-parallel propagation and compaction
certificates by Michael Siebert, @para1lel, @bigdegenenergy, @jmillertasirio, and @wholien. -/

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1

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
    ClosedState 115 238 (0x2000400c0000000000000000000000000, 0xfffb2002000000000000000000000000) ∧
    ClosedState 115 238 (0x20200040080000000000000000000000000, 0x10fffb2842008400000000000000000000) := by
  refine ⟨?_, ?_⟩
  · exact (br 128
(br 148
(br 95
(br 96 (k 4 8 0x1272969fa3293a7b1718a54abe889aa8cc94a7) (br 84 (k 6 11 0x11735c458e65995692adc459672f1665151655c6d110a762ca0dd549c48a7bd91b8c98aa31465390e424a344566ad) (br 68 (k 4 6 0x2149523296ab4a529ca3) (br 60 (k 3 5 0xad234c522c4594e91) (br 52 (k 5 10 0x24e62ab4a528c53525234c251925378b72351915cc528cd38b91691) (k 6 11 0x16e51c5d2522c2949f56947090a52acde464b7314a334e2e28d16234a553a442dca58b88d444a353a12591aa5e94a8c8594684515c9f12a52a350261))))))
(br 107
(k 5 8 0x30444a4a9ec8c624c135525468a51e48941c6429d176093b5b8f6494d5225664951714d470f)
(br 89 (br 84 (k 5 10 0x3490e4892ad31264a87222aac890f247956b12945557d596c2a28539f4df2ea9a4c64a8d) (br 68 (k 5 7 0x1aa92c65091be45a4a53b4c92c8c5392324e4b0f) (br 60 (k 4 8 0x4445d1ec8f2b427da6a0a5a9186f8791ab1) (k 6 11 0x1a687a5a8529462a122ca4a8d17a52869282b12f5a696a4637c7d29c5b14e3b8789595a514652d28e939a4a52c55624b191dc6fa82411be928eeb09f51a91)))) (br 83 (br 105 (k 5 9 0x548f2b723cab2bc890852255a5664a6f92b21c8522c8d5bac45895e5b8c2568ad434f24795311) (k 6 10 0x2448914a5e9894951b191272be1644cdf446762c4a9234d6398f62c4bd1128d51c3c488c15291a3148d49d0f50562ab)) (br 74 (k 4 6 0x2831f23eadc5d2b233130d246902c5) (k 6 15 0x8e81355264fb4c7956c7c7d09121d5a8f88cc7e86770d38b9be84c4c28d1f55c8712240926b749d5a47d5749e8689a0c41a46354a58ca5a3ca2469a320be93a5689b4cb1a4e89aad5a8f))))))
(br 136
(br 140
(k 6 14 0x49d2250aad7d584a4c6c7310b55a3723156b0a372d5d40b4c12a45d558abb0c945dc9f93a5a122ad1c4959294f156a591e9f295434505169e9193ea15864ad5)
(br 84
(br 135 (k 3 6 0x45ce62b9034517eab) (br 85 (k 5 6 0x4951720e3bacc504b6a6966bf069168fa45efa42e9aa1) (br 80 (k 5 7 0xa4d146e599a2a04624d31b06929c5a50549bec34bd) (k 6 12 0x117416457d28a86da43d2835f2821ea4ab32d219722be8bf29cada087ad31465984392645d145b2457b69cb45157b5a5a63fa5a499e48d92723))))
(br 164
(br 96 (k 3 6 0x22c7d29d4b37d0f) (k 6 15 0xa121a1d4952ec8529516298e2505134551b378d53e9be690d20fa7555a8a1c88a5354237daa2e9241754e3e9be5345595ad52954279166479aea79272dc95b4d0f5396914e6e9e5162ddbeb1))
(br 60 (br 188 (k 5 8 0x12b44d1545c434fe5ba172d25abaac2aea1aacc9c2dd568da1b31) (br 204 (k 4 6 0x86a373145445d3bb4d14a1a172d) (k 6 11 0x142ab46d0d143aea1a8ad044c5562fe36b0d345064e97d14918b750d0b96ab24ad61a692f4ed1345cd3a294521ad350e63692828a91ba6969a28555165bc911737d6e515a685a4fb9))) (br 52 (br 188 (k 3 7 0x9da57695f50d3551b) (br 196 (k 4 7 0x14146d2f595151aa8690da0c945ed0b3061b2d) (br 212 (k 5 9 0x14153545494dd24a53d132aedebe92f494c1869436a92f4b68b69) (k 6 10 0x246a5a1ea128b9125ea2df4654a55092258d0453556c0a1add1ba698df42d1320e5ba2f8b5596d73585be92d44d234bccac94c186850eb2a8c95aa53cbf4ed1345c8797ea5cbe8b69)))) (k 4 5 0x43c8dcc4b0a365fd34304a155a1b51))))))
(br 133
(k 6 13 0x225594242dd23548832dc95374d7408eb4125a2a68284a32a521a204abb4b322cb1229cc535d526250d44891c950d506b24f4ab84ac440af42b519426568f93d4648fc9509599aed5)
(br 139
(br 106 (k 5 7 0x24a3ca5f691a687a8a8911f50983191ae44a3309) (br 94 (k 4 7 0x464a743c458d639926bf34c5fa96919a71b) (br 88 (k 5 9 0x2ac46d4b83a268fb4c8aa82dd18a83a3e6bc8d0f) (br 82 (k 5 8 0x10f47d232d2accf4b49ba87cc545143b4ab2848bf54d0519) (k 6 12 0x15ea91a479263595a498c24a9a37255145194e5796e56956204f2146bf284d7234572bd528c893a5e9291abf50ca288d1cd1f1f236d7348eb41)))))
(br 106
(br 145 (br 132 (k 4 8 0x51ab4bd1465d97a56a245e912d72acb1) (k 6 13 0x115631854d1275fa0ec39668b1895667aa8a9b5d27653d3b35e9ad08a135cb3acb324ff1256599624d32488d5455955d1256633250b122e92a8824a35ab1e63341)) (k 4 6 0xacd0509224a0a4a2054b84afc92a830f))
(br 157 (k 6 10 0x29c8b4246ea5aa5a1f4d052a9dba29e1eb10bf87a2a92a1aa2a37412f483a4a24aaec1d4120ea3d3cd78d8c14961b23) (br 160 (br 151 (k 6 14 0x585254695aa91c42fd1a7911aac8f291144469423c95a1be45a95226908d549d43cab22b4d2849526eac4b1a8a548f221a8f59d2b47e12376b281236b0a1ebd) (k 5 11 0x5b9574d2b655d47a78a32edaf1b1532ad1b4355235d5724b322df12aca3325)) (br 94 (k 5 10 0x2fd0f084a4aa12ccd747c8c9794a4bd42a39ae810a32fcb335e471b17f61) (br 82 (k 5 6 0xab08d55a9c2aebea5c248b2aea68a6accdd45859a2b655361323) (br 166 (k 6 9 0x16eacb2aa7a9c4990fac9525bc943751b0911b2ac61a7aba16eab14b4b6d35346e4a54d7d46d492ad4723655cfe1323) (k 5 9 0x29250cb4aca4b0f17d53a8e40ab2dd27a98ab2ae8a49af655755945612257594f64b23)))))))))))
(br 132
(br 100
(br 110 (k 6 13 0x5d9465294e28d7e549331fede9d2cc92a622cd522149941e4e4acb385a32ab113559775324a93a328ec3449c8d4650b2d8922cabcaa5194450b518db1b) (k 6 8 0x41c8d90271464126a91f4a559c342151b5993a86902a111f1364a38907236a31c54246e322de1abf))
(br 88
(br 130 (k 4 7 0xd756a53132851f1568faa731) (k 6 11 0x62c1c6291a54c4c2b456aac59a84c583a3e16e62a0cbe8f2ad2861a2cc892528691262a0cad285af23055aa6a1236a7839254a55346d8a224ad284a786b4c6995653942235af41))
(br 84
(br 81 (k 6 13 0x4450b222aaa8291a326ec6c5697a4696f531430d155235415fca444e3694c14d522285888c1d7e8b96eab) (br 153 (k 6 13 0x4a4ad20ad523c8885fc8c8d4156e4c9aa8b2222fcd75b9aa6315b2da164154b17e46a0a6e8dcaf459cc829ec828ad495ba932221ba8f2e9aa4c96eab) (br 63 (k 6 11 0x8ca1abf315053745b95a86a5244d056a91eb308d9d8d6859cc414dd599ec469ba82a4c43513375665098a444b75fa16ab) (br 171 (br 18 (k 6 11 0xc5374bf25e889325b9aa8b156df081355291d5a66109f2858a11635a3d7e5696e3d8b7498dd2fd11285662ccb72fd565b) (br 9 (k 5 8 0x2dc6e942b337c83a0a7b2a66a9072ccbd2dc47afcb6d320e6e97eab) (br 0 (k 6 12 0x991aeb735494a1a6ab4c4c96e6a8f449956df18a434d54a5a6610bf48ca1234dd415163d8dd2350549883c6d532050d355292526ae35a62ccb72fd565b) (k 6 15 0x4c90d5b9aa8b1ec6aa4c6eaac2ccbd8390d629ba5fb4c5b96649956df1ba46942538aaa32bf504a12352337505458dd414f6234dd415262cca129cbf1664397e5ec1cdd21ac56986eaccb72fd565b)))) (k 6 13 0xdd1ba5e96f052fc235667318a839ec8fa0e46e2a47d0751eea42ea2435072dd1135483a2f1b3391f51d7519f9ecf9113546e2dcb36fb4c6297eab)))))
(br 76 (k 6 9 0x12907146491a2ea14455b0720e8990747e4629cab698a14d632c51065051a88942d721a8893a44d564bd1742c5591e8d93a8ac455a08aa129292a27111c58add) (br 64 (k 6 12 0x48c8350c1c17f0750c9445c27e2282a2ea15fc4d0d04fab57e5e8ca46942a08a14c60ad7056d050522a2693a8dc44a527aab50b74b7) (br 80 (br 134 (k 4 6 0x51c947111e6fa94ad14b41) (br 141 (k 5 8 0x2f4a5444478f63752655dec45e0e6e8b32fcad6b91162d5c24c893151a11ad73760a8897aa3) (br 85 (k 5 11 0x519bf2b0a56e95a53c1c3754b3d0b329e232524a53afd190a588c4c919263495a44c899a622c5) (k 6 11 0x444839be8d2f42fcad3f8ad998bf294a737483aec82a6a52ab4c547dbc98a824448f8290735d7a24d1b611765698b53)))) (br 152 (k 4 6 0x11b235544354a5eb4d19226569be6ba3305) (k 6 11 0x105354c52b4bd11a69a32829ba4a50d1aed528d445c63a9aa0a294ad6a856b551d414d246d0d354a24d49aa6692dc72211a5295b1b43456b5702356c271))))))))
(br 100
(br 110
(br 136 (br 141 (k 3 5 0xab2ec85a32b32fd13) (br 134 (k 5 8 0xa19fc55107a19c44b5493d8e24cc9c4e8fa4a9331924a96a4f0b) (br 176 (k 6 10 0x49d191fd0b2662ccbf3f87d274958c88ec1d2729cc6254b11d4aa49e16ab1225891942d3a389940c707558e273) (br 183 (k 6 12 0x2ed0b0c6264a38c8852664e20c772fcfe85aac5da160d63e92b072267729cbf5592445a1612b83c9caf24f135595c37d565194e579626508b8ab1918c7f55a1673) (k 6 13 0x49c7f42d1944c4a9515950b4295d44c6b4c9be5196749c93c1c9aa171944efa4655d127466a28ea6a98e2f6a24e85a149937ca3d3831a3293d451524f0bccaad47))))) (br 140 (k 5 8 0xfaab0b259855d5d47a1a8d1b13a54a3612a8ea0aa745d56df0ab434bb8ea2f07) (br 152 (k 5 7 0xa18a797a8c9790a93a468bc6c548fe588a745d56df) (k 6 13 0x30249d622ad431d4d48ecb5151630d1be42c142c5a15e5174bd2342c4ea371f9285997f258a8df4956d50c53c2d2386d042a691c968289849557491cd138ea0b51))))
(br 95 (br 131 (k 5 12 0x92cc52d4541428c9f46f5594e92a1b1121a99c8c4ea3ea89122ad4e37c74989768da2317) (br 134 (k 5 8 0x4ec4488883412042051659aa48c9574cd0f9396e0b68b54b041fc633388e5382ccbd0f47d6ea3) (k 6 11 0x28d3a2de8a58e532546c98a53052371514e2864a1ccab609278d829d2a50a8e22123a08ae3491a7d08e91a556e2231b38c64205823063645d0a16d1b2531719d4713))) (br 131 (br 64 (k 0 0 0x0) (br 80 (k 4 7 0x4443ea6642aad1b063154d35591186a36a7) (k 6 11 0x4947d4894aab4349da2e888ab46e324bc4ec451b3e8e24451d86a9c86a3269a2e2330d59a243e8de8d886cc4208a31d1c4c15451945c2dd5686c454e95))) (br 134 (k 6 12 0x119126528612c5424a837a541bcc2a12c4f62e695c9d4f2984a9c4ce2a4a527cbb1147c378ae4390b464a95388ba3a8c4594643961105194ad2a2568c8de8fa54fa28d251fca922d62b7) (k 4 5 0x11b38c4485129538a74ce8ea3)))))
(br 136
(br 110
(br 140 (k 6 12 0xa308fbe8491449db087b42e36b3156b0a364eab4c509d568ab28d1b62a64116b34e8d25295a4c9c42cca74e94a56932869e4bb) (br 76 (k 6 13 0xa703d9230747a568b24c4350650a3653a8c23c6d284fe15872698539076b6053f23c2760e95c4d8a50e16ab2941fd1342d5644c594e92734d13479135e636ad1278687725556af) (br 72 (k 5 10 0x1622b47b47dbc858bfac87f18cd30e469a4913beaac17451204f3610c5a48d289a171b) (br 164 (k 6 10 0xa5314938639a89d3f9a623d8a11e752848b14872b11a69283da8465958b12fe1a8d9a4539665697e79) (k 6 14 0x5449d2948f10d3a93a36942b113a5598a5fa045293a1ec8f4354207b2b542ab5f50db49a51b08f46d0d5090a498bb4e92a5294e2750d46d695991b5697e79)))))
(br 107
(br 130 (k 4 6 0x14928a94cc4545294898d5e55150c64588fb0d) (br 135 (k 4 6 0x1ed0b4ec812572924a838a145e32d5) (br 95 (k 6 12 0x52a5b294645696e5194a4a51b3552269232711e494891348f2a0a0427695b548f205268d9765191945a848b8a63e91b20443c351622ce622b1b4a566a9) (k 6 11 0x19492c1d314a415a268ea913c82ca163898a834c8b31d553191251523cd05aa40898a0ebb4ac9f479138d8c508313579a793ed521662c6c8f8c90b23295a16d546e46a1))))
(br 131
(br 95 (br 96 (k 4 5 0xa1c34d50d5596f244cb6ab) (k 6 12 0xd543450d2427d23192925be3211c3f8fa43c8c9f435426911d8c9aa32923509c44a95a8c89d45542869e4284d23ca045dd2545cd22a32545486ccca745e5e28cab4f9254563aa9)) (br 98 (br 105 (k 4 7 0x2444794516d1648aa4489431915699) (k 6 16 0x10d20416d4d275526096234af2113968534d2753263d4b5344cde6d22a499afaac2c9322a49955c8c4c84594ea1264c155c645494eb3099559670f)) (br 89 (br 72 (k 5 7 0x5095a8c875174b1b0aacc5a743a8794e962c6919a8acb45) (k 6 13 0x939a414ad5a8b064eaf244e8f19045a548f1f556455a621d9744d42a91a68aa665845ea748c9a70d509c4508a94e8eabc8ad8a9e5650791a5422a4d3869334955ab1)) (br 80 (k 5 9 0x264a9247494c4bbc644e9630d156d511555a7c5593a2c61aa7) (k 6 12 0xf28c89f4bd3258982ab232bb1521ed2b132ab48b4c698992c5562a53a86a9c4ea1a21a99464c156a0c48d2d2a55a2b63214e40932ad2ecbd69a3c4c9825494e95)))))
(br 134
(br 95 (k 6 9 0x85295192544588f3055622da651aa45b91e609e444d528131a4e98a24b5759c8729ca2c9ea22758f21edea1) (br 89 (k 6 12 0xc68d3a49a569052d46eedc853d44deb08690be538e71a4ec64791414b5563554131a4d2752d5098d10f771568d9be0a2fe6f9188f294a122c95a1da6a908391a5a4a4a98288b29da624e69d2542b1) (k 6 12 0x26454919629a68f254938b12748c9a6c521d1ea11192ad052c4a934d5a4a8a95a454a3269a46c550cac3b9a6a3a0b13142559a609d3cc64a34b5052c4a934d5aa7)))
(br 137 (br 95 (k 5 8 0x4bd290fa99a4a549832725e9494254a9c5dcd58c976508ab34d5317) (k 6 10 0x3c907194b42b522d3053a463256c145e49d5469ec8af65453ea11695095ab10a95256957d5613260aac47932a18c897a9d2711953d1c8cc5da6c5)) (br 140 (br 89 (k 5 12 0xa8d051d0bbab47127c593094127cfa45a448ea1629cbf1948348b14bb13a55a36a1) (br 95 (br 84 (k 3 5 0x1170e68da2c38a8cab) (br 96 (k 3 5 0x12ad50b6ab46d29) (k 6 10 0x1fd264592ad513a2c92a43a3c348faa315629d175187311d4e90f235b893a1ea7a2e6901752651a74d37756a441a51d4e850d051d479418d88b6a9c4348d52ad1bbc8724e89d0e522948ea79))) (k 5 10 0xb713e275328d84eb4d4f5498213a9955942a7073a18a11a589a7a3c2ae3b2b))) (k 5 10 0x4ad4f55d772dc4a5224098214eab34d2b48d32510f45f93e13555d2e9e91a8458545a688b2d)))))))
(br 140
(br 96
(br 86 (k 4 6 0x4a5171c50b41445d0b35d4b41) (br 98 (k 6 12 0x6fcd455c2c558caa9c5d0d0992351e264a12350b5582d9be85a661b1d08311437d264596e790ba3ea16ab4c844d1f1bd464f9565b1150b37d1b29) (br 107 (br 141 (k 4 6 0xbf10bab96c9114282a8cbb) (br 134 (k 3 6 0x20ea51f48926505) (br 148 (k 5 11 0x5494e1de9c5723c859cd232fe8987920d052654ea4a244494a4d15e5395265) (k 6 15 0x1074963abea0a91a3c570a8a4a8f8ea7685d84415234799499a9e92899b5899626be1aeb227b35a99332654f4768e1c51d19682099c49433551e7624caf27c7320ca391a2e5060a2dca922616d5)))) (k 6 13 0x37d571d10745d1f43c868b24529e22e6648a1e19c78d545d2929e8bc14b622c832ed0e3552911305bc84694a8f12782c6c5296ed538afd0b))))
(br 76
(br 110 (k 5 8 0x45c934754e910ab8ed448ea2eaf22e29c8727d7135e16ad) (br 98 (k 6 10 0xab2dcc2489431d15955c5cacae250c2c4ea8a47a36b885b91651a3655c2ec20f28da16ab2b543351be20c93116b728c47ab49f2a52329) (k 6 10 0x4a45e8354bb50cd42acbb50c5c41d449156c1c2ec8b468bb2448b3c8a329c2ca1a38add062b4d521d0b46d42d7)))
(br 72
(k 6 14 0xb737d0720e6fa367108d37e525ed842462888a4aafcb78ea6a374bf468bf5ec943ab14a0a6aad1666b91b17a8f295055f8696290541d5aa1)
(br 68
(k 6 11 0x42d666e97e8d2b46bb5483a4a6a95b510dfbaac256cc42fe3a5297a82834d0b59dc469ab5aa712c28d88f929be0df8992342e4ab311649946bf6a8166469da168bb54495176acd4a55698aa1)
(br 60
(k 6 12 0x15ad511b41c512eac256cc415ad52f4a5b88a27111e355618694e5f95b4120e47845b5d0d13559a470745c41e6a91a2e45cd68dafdaa20ab36f891b554109f1ec72a0cd4a55698aa1)
(br 56
(br 80 (br 134 (k 3 4 0x35505474a7) (br 145 (k 4 6 0x354a32b4569672508d6ac1cdf) (k 6 13 0x51d3b4741ec9322daa5d94647b5c354a56bab482a768ba3abf166929168e85ea74d522c8f8bc1c8ea0a2fdaa31082a8e56b5c45afdaa5183f94a54b551e8d9be45e0f4f))) (k 5 11 0x8e94a85a6a1ab0d46e0ab30a559a54ad35c3494add16e56a0e928a0c1636bf))
(br 52 (k 6 13 0x2e65ec945d166d520aad1ba2fcd34155b4114647a0e6f84ce1a6fa0e89acc35a36bf6a849c750b0d528c8f21d7e6b9bf2327e4a08391b546fa862cc155a4958aa1) (br 80 (br 82 (k 3 4 0x1665fb54ad) (br 86 (k 5 12 0x14944c8346cdf0c224ca32bc72548395c461134510c418cfa12d3d234e923328b2d5) (k 6 9 0x13542d612f4124518f72546c741a91e6fc144594654883495492924a9070d24641a3b0709f9aa0b13598a320a9d10e591664e90e8d2557ed5))) (k 6 11 0x17e8d1d45995ad50b3315be83ac2928956a95b511615196e6f88d928d7135aa56d048385f9aeb737d070df94c6cba3146a2f435b095b31)))))))))
(br 148
(br 88 (k 6 11 0xad4954749c459469286f265134955a49499448ab47c3415ad32ae1aa7097c3d2334e1a2de830a2ab2341bc4b565352888946b4d2392b1421a629128328e1e48d2d2251a29e0ad7) (br 76 (k 4 9 0x47c92b5c0ab28e1ec15452362c34ad) (br 72 (k 5 14 0x2be8eaa51392a0a8aafc04592a3ec94a551966bf5486a9822cc951a96a0ad711ac5) (br 68 (k 5 7 0x14f0d20429d4656afcd73145f94e568812358ac1) (br 64 (k 5 10 0x1275fc3417f2586aa51325492887a472560b1449c18b2543516a95f83e98ac1468c187a0ad7) (br 60 (k 4 7 0x10d4c4d72fcad0a58692a434d756b04c5) (br 52 (k 5 6 0x15a629446bd0444e4a1f4858690b568a924a20a358ac1) (k 6 12 0x4792a51c9513226829f423d3a3e92a53c3482ab44949291e91cc5491647d46b5c8990a2a61a4950d3e892a268d4a94e13131a569aa3e6ba16a52a55ac1092924510e51a548b2c5))))))))
(br 152 (br 84 (k 6 15 0x1054552f47a36091d3d1f5751c8751b7437c8d1e5056e8e2a72245ba4a4494f0d24a8a8e286c1c374d32ae4a8aa1ac535c4686baf50d50a1e828c51647d28556c1) (br 80 (k 6 12 0x21aa5234bd21a4351524acec749ac148ae6487e0551a4949b49415251d435053c8b34750d41512b1) (br 68 (k 4 5 0x1232fc87c7460c14415630d) (k 6 11 0x37dbb0548d0d0d7434c5375631d0c18ea0a91153434796e98a60d64928b286845c8ca69831d4d491c95152568fa266bc1420c774adba599ae569656247458c946bc152349)))) (k 5 9 0x86a0abf29c8ea932b17e53c95592642fd0f9288dc963a86a0ad7))))))))
  · exact (br 72
(br 136
(br 106
(k 6 9 0x16a5e90e49946ad41493a0e8b87f21d27498ad254b141882a5a2ac9d5651afc5491741c7721d6a41d4310e4f9572745d4b5f9335e5654a65acb)
(br 148
(br 163 (k 5 8 0xb1ae97a5469ab30b559ab4a8acecb15aa696ac5) (k 6 12 0x96a9cb528aa8c95331a75d1192a2a6a9ed609298a6aa6dad6a5553153549bc9494c53553551ae8a4a8b19416672715a107192d4c934d8a1274b34cab5f94b13262d0c98ccd2f65c5c59d6653a2edf))
(br 141
(br 111 (k 3 4 0xc537453b2cb3) (br 167 (k 5 9 0x14b5254550d3f1673b23aa2d1c2b93e58c9cb2a8f2f) (br 151 (k 5 10 0x16f5ae929da8aa3a02a7202a293f516caa3ad4b7a8f5d) (k 6 10 0x12710e4ba8a93ad453480cfda3bba76a72eec7a775d2aa69e8b6b097515275a8b293327aead75f11d5396b574629bb3b4c84fa3aa10b329c9738ced6b47))))
(br 162
(br 101 (k 6 11 0x5ab36ab25c8f21c5999236ae2c5d94275926297a9f1be27e6627e4a10e4e690c9af8bf586aa324bf96cbc99a8f1d) (br 95 (k 5 8 0x45ca121cb122f4b1338394eb7a7e8bcec2c60e8b94eab) (k 6 13 0x14eb5284bd28ecd869abf2759d47ad9479d96551cd641d4729c5685db968d352c55651e96b31be4bd6a58c04588b1ad91737d470e65ba594741e7615c811ccf6c5)))
(br 85
(br 197
(k 6 11 0x1325098256a02659335fc9ca195197a7646666a5c1c939a6a71074053e41525589595554bb2a5f17)
(br 190 (k 5 11 0x34c404ad4ca4a27cfa3796b27105938c68c9a6a7101978ae2d53e3dacb1712a5694e1b60297) (br 204 (k 5 10 0x575854b56d535050de4c96ba529a82efc6e95b7125ea793ea1) (br 211 (k 5 9 0x649425496a9f17ed5b3695cbc2b47236ac51d09923cb56e94e5692f6597f6f) (br 218 (k 5 12 0x4be5aae9750512f1ba5ae24ba3aa0ab2e9464efd1d2df7113e8e8d2a1) (br 225 (k 6 12 0x2c5ad6245720ad2cbc9f5951d0aa699b456dc4a3a842a69a49c5972e49c645faa4d36484fc647f34d3b6f) (br 232 (k 6 13 0x2b32d576c25d0548124f4d099a18992c8a72b4d654501596aa47967a51a654efd1d0c9364c18c95a1f4c6699b44fa3a828d2a1) (br 176 (k 6 14 0x65d632b45ae2ea3e6c5690757dbb890dd5895ccba8e99ac645c9757d0751f36c4a7c264b5d2cbc4cd951d0b329d926c962569b4649b25495a8edc44fa3aa1) (k 5 13 0x47883264891f592dd2d4c1284ad19b3daca9793ecb1620e46d286c6a6c0437a9e3e94ebf)))))))))
(br 78
(br 183 (k 5 10 0x5f94e478c6519a72b0a35f92c569627b12f5a9465694e4f88729c9f28d7ecb) (br 197 (k 4 8 0x22e83d2d6b4bc99cec6fa0e97cac99a96cb) (br 204 (k 5 9 0x46458d2d5f4151d17b711ba8caf26c917a8ae37d2628713b34a5ea1) (br 211 (k 4 5 0x2c34b34669a0f2b25e4f97ecb) (br 218 (k 6 13 0x125414475a15b535526666caa2395c48715aa112f15a7b27cb1474722fc934394b576e21ed2f4754361) (br 225 (k 5 8 0x1e49920ad932495a77190d341eb61eca395a7649c711fd963368eacb1950e9761) (br 232 (k 5 11 0x64d44a8de4d90da43d9452d2b166a1aaa2ce94571c8b1324bd3690e15d4361) (k 6 10 0x13e7745c6593f2721ca70879394e8ba3c589426497a5397e6295c9d8d3a58f61ed9624e83acc7615a5e9ed2f27d1d2c51e2c4c9284bd146bf29caf61))))))))
(br 71 (br 190 (k 5 9 0x9aa32b39a68725c5f9662cd9727196a713e3d94717) (br 197 (k 4 8 0x359972729cdf4bd0719717) (br 204 (k 4 6 0x56d8465966519a6870f69793ea1) (br 211 (k 4 9 0x10e4b51d2c5b4acd32cc9793e8e8d2cb) (br 218 (k 5 8 0x1052323195269a1c43a2fbf2df7109f4bd7a1eca33a8d2a1) (br 225 (k 5 7 0x6b34c831a625f61659ec65e6c659a78314251a8e598a337d0e4b) (k 6 11 0x6328c31b06519ac5f92c2b5a67b1426e96a5fb2c27ca36e94e568871b5664ad7e25eb2a3b871666cdb59658d845f96a96a0a28cd316c6b1eccb438a745f7e15b6136865af4a320d051a543d1))))))) (k 3 5 0xbf254ad29ccb))))))))
(br 130
(k 6 14 0x1be731c47b2052f46cab354948d9468e22ae4e8cb0455b243448523e3629d46236d1285192c55a59ca72c5beb31aa2b44f62ec1354a755a5646453ca636bf1928d91b8c9b2dd)
(br 142
(br 140 (br 111 (k 4 8 0x59996538cb8bca47316d4d55260a3c5994e9d) (br 131 (k 5 10 0x4ec7b32c564b351d35398af45132b0ade9d296a3a3ca3992324ae3257eab) (k 6 10 0x14f57d0f51c27529388ab4a712b091e2ccab0e2c7b2d33431565094e6898ac10cb23d4e4b93b2ef3fb3855a5d67af8c515647afcdd31ecb8b85b1ac7b2acc132e1f25))) (br 148 (k 6 12 0x32462a9c29c8724d525ab44b32ac97862d2e2ebf0776594e1dc8729d47599515f94762c3c1fd17545436892a62cb451cc96297ed3) (br 108 (k 6 13 0x32cb3328b238c94879928918264a7aa124a2cd965468683a36dd1568797e60b4421eb3929125098243d9629c7d1bd7e2fd0f68d2452ea6305255593a3452f8dcc4d5) (br 152 (k 6 10 0x56ccb64da45760e8fa8f4b4b4689466598245c46a9d7eab12d58a3c649a658a7449592609a227b4b34e0e6fa5f1b) (k 6 12 0x51462c6c57274ab08792a9ebf0ab468c63f91b354ab24d5246d8aa38cb2fcb31925faac9da8b44b10c9a49566ab048f)))))
(br 140
(br 154 (k 6 10 0x929be65c3c29cad8d996a9d1c509712846584f2daac9d469292777e1564f156355b49d20fbf4f8b7a66ab2969d4a6ee264a1ab4df41c96d86cb17) (br 157 (k 4 5 0x96b256513abd0c1a3a1f29) (br 163 (k 5 9 0x4f53113165a8683b24153b0d75454f596a188d5dc68df63729) (br 148 (k 6 11 0xcb2cc14b56d153da1ac214ba1b14d132dbe2a34392c5c2a37792ad6b098265aa70f14357d53658a9b2ec26093d5156b5255f54e3727) (k 5 7 0x9d37c479024eaf441d7a6fd957126241e5a32ca5ac2a337e8ac9)))))
(br 138 (k 6 12 0x264792a56955468cb4bf80864d65b243d5598cbc5553134592968a91fc8d2a697a9a65b1535878c52febe344c9a39bf29) (br 148 (br 128 (k 6 11 0x1172a4570c58ba3ea38b3254a7316aab505fafa969dafc0e4bd4f5963457f6a8ad5753d6f9459794729e9b0f11f8d8a747d176f9aad312eb3935514b5d0e4e32e1e5ae5f2d) (k 6 11 0xbe8fa4e97ac912e53aee65afcd30cb2ad7e235432a4c5648b3314c969cbc3459269b7c498932aece2b86cb2c95996bf4b8b32fd0e2c49f4bd5353c3c32c68b1465afcc9a58c9aa9a717)) (br 106 (k 5 11 0x4d64ebf41d3b45c5a9565892a15643ad54b6585acd54d4ed7e52d698bc04c13452d) (br 154 (k 6 10 0x131065a5751525b22a76b3658b1b2cb47e632f0ab5a90f2d54ea79456f8ab5f4aad85458bc045a8f655ad72d) (k 6 13 0xab2742ad92312c92f54d5651f97cc4c11524bd92a486e9932f4cb444bcc12c4c9ac97a2c4bdbeb648ba666ca933b02cdba87ac65e98897a3d1b5e8bd5365b01)))))))))
(br 62
(br 148
(br 104
(br 147 (k 3 6 0x82905bb91a6a9944f) (br 139 (k 4 8 0x1764f1945592e46952a88df446324665a7b) (br 163 (k 5 6 0xd51829cd448899287b145f55182d0ca18bbdf53b8da2319) (k 6 11 0x972b4a928cb3105324bf4b84ca2aa918c8d3b85faa48d5450f2f15632cab2cc47b3b0e2b846a32ab2fcb33b8b343c3c6bd1a54897a198b1f))))
(br 95 (k 6 11 0x9729d0f49d1710e4b94e93a2ea90ab28d0230a248babe87c6454a5eb7abe5f64f110ca95a2a53b0425ebbc3d274cd176591742982c9) (br 89 (k 6 9 0xb52f45aa1e55896c4471828439850146aa443cab808a938a229920aa58d520d258c8d587b643890a4ca22c9) (br 98 (k 6 10 0x43e3a96a2a4951b37e32c12325592f5ac4487a5a5a896ad503012328796a4f51d55aa4be97a96a3ac9) (br 101 (k 6 13 0x50d5f1736152b52e92b4955afa3ab517a889825596b2d0a3c7c9d5493209e9729cab609b30f038ccd792d4df4f5530511d44662256afaa48bcd543928a950d274ae1ac9) (k 5 12 0x87a5ac136499102609325488d204711e4a90d2c1569192d50f5e97701254c9))))))
(br 136
(br 106
(br 96 (k 3 5 0xa128c8f254d1) (br 104 (k 5 11 0x4154b145145566669cd953a569424ac64254a18ca0b27) (k 6 12 0xad2f4cb25459a2e5f8388feb332c65afd6a2cc499a655afccb4e9be415192ccbf518ab4050aa1143aaa9627495938ad2741c946b3256322d4cb4360a21c8f2b5a6d9)))
(br 142
(br 163 (k 5 8 0xb3344c55ccdd52c6eabad31a262a8a3991eb095719) (br 131 (k 5 8 0x7eaea626c8bbb7a74a7a5e9dd1464aa2bcadeab) (k 6 12 0x2fcd132c8691934f069d8bfb7a9ca2a36544a79da5cb79a68dac286ddc9daeec7d9c544d959455e9d2e27f0d62d6f5851bbb93bb3d7c659ba598cb53b7c5450eb39514b8d34b54f2f)))
(br 187
(br 141 (k 5 7 0x4ec98a6b3f2734f2b2a7cbc9ca869fc9caa8998c98b47) (br 134 (k 6 13 0xaaa0a96c9c712867f17ea48bfa1e5d7b13a5397e60db493d7d51166609925a8fe4392e4f97e2649f5daa4979bed3) (br 183 (k 5 9 0x2d4a909f5a98a5395232d3b5f8a95da745f87b32d3a73) (br 57 (k 4 7 0x3d95a5ab64c93445697e1ec82b2d3b61) (br 197 (k 5 9 0x1532f27c5713f4bf7a13ecb20c9334cbb4ae4e9d) (k 6 12 0xd91ba5395a689961d9ec451529f15cbdac69995ab6933aeaa23248117699344978b5324f6658aed9be95d1a26cdf76a19240932689b37dd391957d051924c9a26cdf7329d))))))
(br 151
(br 163 (k 4 6 0x2d2c92e6dd2bac3ae6d32628695a6e9a305) (br 153 (k 4 6 0xa8ae6dd1562ad9286cb4a8a8b051595464f5f) (br 128 (k 3 4 0x26add0c5b4a732d) (br 168 (k 5 6 0x8f56464a0a9d0b3b48fe51aac9d92d57ec2c6a6b45) (k 6 11 0x62da599564b498b49159b0a6b45096cd485585522d592214dd68d942a4dfa49822fd926e86fb26cb8d29245e8a9d93920b492d35553ecb832628da76a79691a76fa2a72d9)))))
(br 178
(br 79 (k 4 5 0x992d45f94e5ab245697e6994ea9) (br 43 (k 5 7 0x2acc52fc649a23f98ab318aa714e414d393a7e6fa2ea9) (br 34 (k 5 11 0x2fc9734d5ad9374d106eb4d66991a64b97ea9152c9236c5) (br 25 (k 5 11 0x5f56f51454a3d0d28f1b086e4d51a394e27347b38a94cd5d29e4e6fa0e2ec732ae2e7b) (br 16 (k 4 6 0xc51e44089d434d2a90bea8b2427561434f6d1) (br 61 (k 6 14 0xaea664cf0637736a8c9c9759c5f68aa1aaaa8dac4ce4f5f21a3750dc995a10f932f95da892b4e6cf4714edf18a4c9b2375a22ac8724cbb2cd930717d14c6d6296a3757717) (k 5 9 0x8ca3696a629cdb4b798b558a7c9d478da1b2b0c94ea368693c5491e4b97ed3)))))))
(br 205 (br 52 (k 5 9 0x51cdf1971710b2741c4e96f558a3a4e6f1761d90c8ba8f4ba292737e1a51d2737e367b) (br 43 (k 4 7 0xda99aaca72cc32e2e4babe83a4e9f) (br 34 (k 5 9 0xbb32d1b0b34e8bb2f4b33268a464632a6c28694729d2737e367b) (br 25 (k 5 10 0x83aad7b56d3b06cbb32d1b12b4c533a38beb2cdd939be5153b51e2e176ab23e0e7b) (br 16 (k 4 8 0xbd0c9304d12e8d1304ea3460a46d7a7b) (br 61 (k 6 11 0x13b59c50e6650d3f8da57472369995151533a3d7c6292a539422d60210c59659bb2714edf03b34e8a1d57d4e8a35591f070df58e8a4e9564cec2465795a539366fb17) (k 4 7 0x41d4749c59aac59aec93b2d1b))))))) (k 6 11 0xa8c9c50a5cdf5fcbfc1c92a6aacafa50c5c5ae4e83e3c2ae0f3b1568da1a4e6a24cf2652e77472769f98f9394e17f45276ab8b9452ae0fbf)))))))
(br 130
(br 100 (k 5 12 0x9d2ec98ad4d13664e3189d2a3391755221cbd2849f38b2c8d9a2851a2df) (k 6 12 0x46cd50d528cdf50accdd12a568aa3891a5255954a4e2352f1c56121454ab4dfa8893976d546cdf8cb448fac295a5e2ccdd346360dea12cca7234d1102a9152bb2d5962ecbd16138acdaad9))
(br 139
(br 128 (k 5 11 0x28d562b6c211a4fafab534cdd4be8b350d3b081c672acc66a6bd0c12ec8f254d18c9a6d5) (br 146 (k 5 9 0x354354c15f98a6ec64c914564cc4648c1284dd32e3a176bf32daad9) (br 150 (k 4 7 0x98982ab5148f16f23d458393d9c9bf19) (k 6 14 0x364c106ace696a8b4428c8f5842ee729ec1cc137e3a93951284c15e8df3059214260afc5d9825fb45ab19050982bf314dd8c8389be60c6592a8cd4698479826fc75353263331))))
(br 142 (br 104 (k 6 12 0x264a9324648c92fc7149a8f492da62a862645d306a359236a4b640eaa91fc8db090fba983312a2546fa2ae9696ce44b60e514ab28e72609bf191078ca72d5) (br 96 (k 5 11 0x46c8f2aca911b35546549562ad4ebf1566aa850d25a64a726cb2c466a616d6355a36c5) (br 108 (k 6 10 0x1192361c4c95c53a34daa274d59c8d532632a10b332ca74e9526490d50d44478a72cccb4e90f86a3731) (k 6 11 0xdd2664ca8450a1a629c4a29be9cd445e9762ccbd29cb52fce23090737d92274ab28ed52fd4319065a745be4a5aa66ab43497c6d9331)))) (br 151 (k 6 13 0x4b4d30acc94d343d396ca2a68a02d510f80a8a43e6260a5a2b2beb657192af43757d57d4917a599be5a875a488f2ae732d11254a930f80a4b351695c54547e62565b2524d14c539272a934e1ac9) (br 96 (k 0 0 0x0) (k 6 16 0x28c9d59a84bf0b5215424093e1b4854c94616ab3558a35e9764782ee8a9fc648cd2d0f56997010ab23cad2eccb809029cc5525))))))))
(br 52
(br 67
(br 130 (k 6 10 0xcbb5aba49aa66f1966e98449d192359628566b51196a9825f4c997949a69272a51988b4468996df) (br 142 (k 5 14 0x24cbb1464b50f34daa2b86b3989394a1a2351e8dacc8cb743460e41eee4bafc46aa22ce32cb) (br 148 (k 5 10 0x1624ac345dc648f4048c87b87acc2374737e32cb24e8fa1e5ea56bf24a809bed3) (br 157 (k 5 8 0x202a965d7b57d5134c2fd523f9ba3549d5163237da711) (br 163 (k 4 8 0x10134c2b48dd749d8c9926e9a711) (br 166 (k 5 8 0x4c52d4550129e28b5f4b4b2d564e5bd4583c44d5) (k 6 13 0x1514e5314b4a8c55011ba28aaaafcc928b2d27edd93aa21bab532465a564f906bf2cc379babb8c85fc349d5485493eb51bc9937da71126296a728aa0353)))))))
(br 139
(br 101 (k 6 11 0x2d46f152569024ea529707e378ae324c6258ad275294bafc7711949c42902a923501b689d2649e21499ccaac568e2449ec8f) (k 6 12 0x464588c923e22dd1830116d518f620c771ac7b558c149b44223432f5192a45b5189396d06698d554d4562d434c6761aa56db45491a939944f76c1ab6d1948e37a4e27ebd56bf))
(br 130
(k 6 12 0x2ccab938c22b8ada38ee29ccc55926419925f95a589662a287d1d46d117d43e4e13ace2249520cad2fd2e5b44f34ceeb50ad4b8b12cecedf)
(br 142 (br 163 (k 4 8 0x59ad55d53c88a6286ccc8ca1ed127a29b14d3) (k 6 16 0x8f24cab166449264a91e6882e98264a22ab23d965f8bf20c8fc39dc4648d598e23b912418b14a91e608c12cd96445ba1bd5d5f91b2a288ced25236a9cc5a3071a24192a478ab2d4c12f5963457e97)) (br 148 (k 6 11 0x2cc5323ccb059b2cdf4ee1e97a3e7710f46596809a243cd15fa5c8790f569964456a2630d464bd9995143da32715d8c9a24b90d5f56a1976b5352f878c52d5a747) (br 157 (k 5 11 0x10d4040eeab24ca3b38d1374bf4b9454368e18aa3aa2a1a3254aad4583c4488a8ed5) (br 163 (k 3 5 0x4cd2fb3aa311) (br 136 (br 75 (k 4 6 0x65c34ab086588dea5d151b) (k 6 12 0x2326489f6e868aad1b32d7e09d6a2acbf2d5a72737c41ace5de7e6f9a6772961a36d60c7b34c5c58b99aa399558afaca3db1297aaede478b12cab7d2c92d7d2fa29334bdab07)) (k 4 6 0xd9545310c9306626cc946f97f01)))))))))
(br 47
(br 67
(br 136
(br 105 (k 3 5 0xb341c6f29cdf) (br 63 (k 4 8 0xf665893599775f1663316c59996bf) (br 111 (k 2 2 0x4bca9) (br 147 (k 5 12 0xb697a95aec531ac257b3afb5e5f8deb320c5d94e599067b0f78318c83a5e93) (k 6 12 0x8e8ae2a5aa3dacea303e419772f152a794f59e325b2bed7847b988e93f4753e96354de419352a51957c6e9a3471065fc1d762ec5318c6b20c876f232388bf5499c8d8813560e4d65e4f)))))
(br 142 (k 6 10 0x7154438aa22ccbf509931911b64cc45997f290b32fd4241ea246e62d917ec108d328ae32cdf868a92ed3a2a5aad1) (br 130 (k 5 11 0x1b260992b51835d04f65886499666997ea71479ca5ea6cccdf24e465aaa692b979bed1) (br 148 (k 5 11 0x344aaaca8b2d52cb0a3668a4a6fc64689255352f59c3c4f94e4a92559b24d325e65a1ebf) (k 6 12 0x17e599b319525394b5152a441d6a43d326fc04c11a2276d91934992a629684c992d930464983491933186854a6a49e9eb529cd137e032f)))))
(br 139
(br 101 (k 6 12 0xb2988de8fa9c408f69d0a955a643588e8d2144e8ee4291abf19b2f463469324050aa3202339be429b24e946539828f) (k 6 9 0x2b5011264191e2b55664b745188f9ed275a99220c64aaefe6fb4435507356cda8d56bdab650e9652c76bf))
(br 147
(br 130 (k 5 12 0x6597e59ad429cab23d96599bb7953d5d15a3d88f2ad96adccc6f196d1) (br 151 (k 6 11 0x14788a52b52655d53c88ccc262acd8da51c4b35a9454ca9f01152609921b2cb988762d8d616647b2cf725) (k 6 12 0x1012a4c14b44987b599063589f1ed9b57d5623d96a3c44306f2ae88098298ebcd32f447996a709d6a2fd0f999a329)))
(br 131 (br 151 (k 4 6 0x1a7114c45396a4ee4ac9196d929f01) (k 6 11 0x17e1c59214e52d3b929bec9988bf17eab20ccb609b2515791836727296b148d9154ee96a3cc5a31d0afa4d6a6e9924ed4b50c2b5f8a3c747b3549f558bf28d96419a711)) (br 163 (br 59 (k 3 6 0x68aac7f27c4cacc93) (br 51 (k 4 6 0x2a5192350f1a259c14598ab2cda2c9) (k 6 11 0x4451b4bc8f13264956b313d59c041953d5a8c237aba99b2c649825599646ccb2ad66d105b8cae623a80a22b5a58de314b332d2f6481bb2cd12ce0a3148dc655632d434be1ea7))) (br 83 (k 6 13 0x5dd4d4d451ced8354cc1acf052e6828c913cb610242b2c675f8633155616cabb38c9cb9a72f25e69b7c4ef0e8289932501978cb5376e415831572fb3c3ca58de879a71f) (k 6 11 0xdd2cccb16649a64d11970f37d1f046cbd56498b329e97aaccf670d132d56599be47099305565993e57)))))))
(br 42
(br 57
(br 85
(br 136 (k 5 10 0xd11a2569ba5fac46ea7c5393b83a8f1d1322dcbc19d4e239ecd5) (br 148 (k 5 8 0x25ca754d3b1964b8ee32d1b53d1d2f21a8cc9c1947b659065395b17) (k 6 12 0x11d455050956594642b2551192a92645f8ca57d556295ac114e4a96628dba56b641bca5d1c5493236b263a6a85d584c146cd582b44375924688d264c18e899304ad9a9aa28d1b3560b19)))
(br 89
(br 130 (k 4 7 0x6c97a58a9cb537c5194ed1) (k 6 13 0x10111a69992b3aa214e7b12ccb51d3b879be8f84959d5143e4f291618caa2989922f4996c9314a56228e3c9b29911241a9da31d2a22a4c9544b1948c92c4df988838eea3ad4df29e032f))
(br 101
(br 86 (k 4 8 0x1292f48ba649781e65a97464dd3dc44d5) (br 81 (k 6 13 0x4a443cbc5ea3494ddcd50c91be3aa391d9a9aa4662e544758296749653530df21e5e87abea58d5a39054bd5f37d3f23b17a9e6c2b89921e5e21cbd8e9aa4b10e63) (br 84 (k 5 9 0x992245aa32829ba8f2fc3ab3ec6b9e8d9251d68a0cc755a9054be1e97) (k 6 11 0xc54670646501b68953d8ca9723c408d9344c9448c13651e102c14a8c14b50f4298aa711e46af411a97c18f63fa0e4389e53842a9d7a99))))
(br 65 (k 6 13 0x264ad0c55191a4793e4c9535395a374c5222adb58d1374ad316765b1323153e5692c629a218a992f4855389f2355a6b) (br 105 (k 6 11 0x15a41c6762a3c315624f9525e89936a5c16d8a1626c95a5adac3335a9c24b0619a763aa4a2587623cb6bf12ec9) (br 61 (k 5 12 0x21c21d6a1a2339be978c888c1d0d345924761e82a9c3b15a46a0a6ea3c53) (br 81 (br 141 (k 5 11 0x40519344990bf4654edf924a3aee2b8ce4392f5397e83cec4b90e538de4c9d4949ab25) (br 53 (k 5 8 0x1014348ca229490f97b1487ab42b8ba3245d46b44688cedd) (br 157 (k 5 8 0x60b44c5254ad0d14b8cebf1194d6a662a5286a9c4a9ba5697e4b) (k 6 15 0xbf17e53b46998d13748394ebf28ec5a9887b46b9a9cbf0d95365f7623cc6258478ac4765d6d18d5f4648d28ec5cd89face6fa1ea74bd07c587523e97a5cdfbd8a3a5e9761d0f37ed65b)))) (k 5 7 0x4f5a982ad0b53591ec517a4b9924fafc5fa0a4b84517f1d27d2f2d8b53250f41456a5cd6a7))))))))
(br 148 (k 6 12 0x11934c4ce5e2d46f0cca3cee362c5aa47e4ab325c588bb47c8f2cd3180a1aad12b6bca746833accbb25d523fa3293b44468fe51e6a2d4c941497938a8d1d2537e32cb) (br 130 (k 5 11 0x24c832ec2d4d58c8c198a2246d0d648bb6cb2c58a625aacc6fb744455186919409aad1) (br 142 (k 6 10 0x326a2d12c26fc65110b537dba30596598cb41d7e8f21e69c34605716c9828886ecfcdf4be631b162284d94e4b159911659a2d5) (br 136 (k 6 14 0x4727cb14c458a84590bf374d397aca58a3c699764f866228ae588f6b28cb2fd1f450b56595a6e8b529d7f1b09f5a97e649ba69c34569966885156a60a857e284df2a5a6d5) (k 6 10 0xb3508a15697f191478cce4b11074e56a3090f515326fc04c11a2554dd43e02404d19889ac0559324d5968c9354d1305014c61a10dacb6486cc64b2f))))))
(br 37
(br 67
(br 142 (k 6 14 0xd132cbd304bb2fc5f9666ecd411d96508734a48f599ba5f8a135450a3d290e8992849d1589d4a47231c6449976588bb5f9fc5086f43d665faa441d665f9bed3) (br 152 (k 6 15 0x162b51bcd14ce4e699be34e0f1113388d1c88a1e83ceca3a0e93a4a948de6fcd46eaaa879926f9a32f196465a23793932e6632dbf05) (br 162 (br 131 (k 4 8 0x57e3296a965f9a7112032f) (k 6 15 0x14286cbd2947c808bd4b4c92ca37c655534e22a6a1e162b51bcd1829114cd059a86f3453394c9c8790f5aaf21ba99ae8d3a78d5378b332e6643d1968d1c808bb688a934d66405196e87f3559767)) (br 172 (br 12 (k 6 10 0x51d2f4a4415aaa3a7694c648ccd4689965193e97962631666e97ea90b5435664b90d4d5056e97ed3) (br 2 (k 6 13 0x139455010dd93aa28c9522cda7111a66ad3434e23472a23fa333b11e32daa8dcd45f9666e9a3051665f9a329) (k 6 13 0x4044648e318fe69c44889ab4d51c699528ccec65a026e9673517f2917e599ba68c1497850b4d192a56614d1918c7f6584799660ad46f5f90d51c8f274a94ed194d5056e863465a22d))) (k 6 14 0x101236869aa69c445fa1e649a72f0ad5a9be68c146fca48c8b32b48296a2aa495258982808d14948c99333196df888d14ccb54965e3446fc446aac3195460b6d)))))
(br 142
(br 89 (k 5 9 0x464710df2ad064493e479dc589b2649a7071a62ad0599a9e5a9a347) (k 6 13 0xab2a4c92f43074f16a60cbd0f47d2e20eeea38ab83b142c46f18c7b5187720d561525a89e6b1dd26d11825e8f610a654544f5591ecb058956d183858ad4533452e29655a8ccb3548f3062ebf))
(br 152
(k 6 15 0xdf47c5564e4b8ee6f94b83c4469a1f474ec929bf35127598b128da28794743d6a6fc14b289334ca33d8dd4fc5c8286edadcb2d4531ec55ead8b192cb4ee4aae9018b9bf2f)
(br 162
(br 139 (k 5 8 0xc623aac8f2021eda26ead42b4a9a1a3e47afc6eaf4c9) (br 131 (k 4 7 0x72278ca3d9a7111b29ca032f) (br 163 (k 4 7 0x58a5eb312f59c0482a1ecb21a8cb1482a1ed1) (k 6 11 0x4bc97a7f112768290558897979aa2ac972b9294ed2f3bd9c1ecb127e2217e69ae311565aa13f114e4d5a68431a2b12366f47e522c56110cdd4065e405334166b27))))
(br 172 (br 32 (k 6 11 0x12f2f48f3547b22ebf0bfa1ace2c8d62646f5590586b7454a0ab30b13062264a6a51e52c5111588f6d1) (br 2 (k 5 9 0xbd1ec8f16a37a0e8bafc255a68c9471dd52b315647905b0a1add0bd88a6a94b1419529588f6d1) (br 22 (k 6 10 0x4350122ebf1929aa3254acc808b5404df4ed62dd0a93062280a3264a6a51e52c51aa2a529588f6d1) (k 6 11 0x194bd1ed191124a91e345665f97a6eaa4689966309d255664193e4b97ed312741e22a39479da6a51e52c5)))) (br 182 (br 12 (k 5 10 0x20e3b92e939bea3c445aa4b2f233050dd415b22f6026899317) (br 2 (k 5 10 0x24e3b92e23d613560e6fa8f1116a92cbc9392ea3919b3aa287c14415b235602649a317) (k 6 13 0x2b4494d1838ee4b8d193a8e6fc446f96a92cbc5a9be68c14808d9889a264c5c1272725c7712647c1cdf51e224965e1bcdf2d4d14660a404d13262e2d))) (k 6 10 0x2b44c96a3664a6fc445a9be92cbc6595a929bf2908f5a9bf0506a93e47c657e809bb1712588a0ad1)))))))
(br 32
(br 67
(br 130 (k 6 12 0x12f2b52c6b0852354e2d52e4e93e56b2c539a27b16a9994e29da2cd8f6b31bed316a37aa63d9a2bb) (br 142 (k 6 11 0x146d1224952848f08f2d8f68d8d6689a6a711a5d8e61bca769afc9a8d14a51a2848f4c6323fb2c95a66c1a763d8d698a36b3) (br 148 (k 5 11 0x97324539a2929bf191a259c3c93a1ebf1114be8a879b24054e8697e929bed3) (br 136 (k 6 13 0x59dac7b0c16592e358e63d946a898c9392e5f9baa89c465976598cb2ed7e7f14e5098246c5aa76ee2d6ca2849d6ac644c8de929be2754ed3) (k 6 10 0x5997f192c4c11326fc046889ab64c13264a2772598a5a364c134469cc61a24ea8d6547166518f665cd6032f)))))
(br 85
(br 105 (k 5 9 0x99214d6c52547710f61d4f4c96ab3132404d942a9c539326c966ad) (br 83 (k 5 9 0x1b26096b19056ad49d4489d2c4b54a93e4b98c5693a3c96a6086d43d0ac5) (br 61 (k 4 7 0x344994ab2c41d96892b436532379a2b3) (br 182 (k 5 6 0x4b9bc6295b251826a95ab5162809ba3655b171064a9028291d2051ad1) (br 193 (k 5 8 0xac992466ce770ef472223454f8ec1c62ace988d63ba5cb3a368386f3457f27) (k 6 12 0x11b1743c379932751c344fe628c61a286a0a80aa45f9667f18c98983193147399132628fe2650a419052333563c59d1c6f20b3128e98a6b1d3275e65))))))
(br 65
(br 53 (k 5 9 0xa7374ad14e2b52e4787e25c8d1fd3f6b05734d4e1b0cc87aa22ce321588e468ff3b) (k 6 13 0x5793abe6fa0e8790d67e9e8f82b11c8da5dac479a25694f5313e07e9719d0728c271bc33acc760b646c1c271dc36538573b))
(br 101
(br 89 (k 5 7 0x4c8c9539a26f9ec539bf9b0c9828d58891f49e5257e5f6b) (br 81 (k 6 9 0x11704f2f234d51473263a464c94b62e57e5e59e53531aa88abea3a5e1931751ea79b08f53a8e2360e63) (br 71 (k 4 7 0x13246b04bd16aa9274bf) (k 6 15 0x75b686bc18cab53144356ac10cabd17a9d0de888baad10f2b827cd8c61992d2d535416a621e9918e5e8e90aa7080af44bb04c5538378ba3898a88a5d5a7b1dc4090a234752052ebf07b5697e7f))))
(br 89 (br 53 (k 4 7 0x276992a433a8ca727c5393f83) (br 141 (k 5 8 0x51581b5df4539be7b0f61db367503d91c67a382db4d2d464b553a0f3b) (k 6 13 0xdf23c3f60c41e66266d6689be3250f53947cd8d137ca7ad9ec5ac371845741cd129cf6132998ae539ef361ec271dd2c08eb3a6461344df15cf6514d5838649ed4e3b84ec1c773b))) (br 61 (k 4 6 0x8bab48941c6fa3c3250f53876a3) (br 81 (br 53 (k 5 11 0xa796a6fb148f45cd121ead10aa714e1b07f2158a6e9125694f3b) (k 6 16 0x4f0dc6709c5390751cd54bd17a98a3d4c8f58511434d54a776355294452fc584959ef651c37a9c1b5ef3615d4729ed62fca79d96c13a0e319472d85fa32a751c371b)) (k 5 13 0x16297a3a2da9c264811e54e4a9ba5f8ee9f17ea5a3c9713b2fc634b91e3b14e3f91e6b))))))))
(br 27
(br 57
(br 142
(br 89 (k 5 7 0xa721e8714e43e5c8db1e9d95f55b070714b1571934e762aea232e1f47) (br 101 (k 6 10 0x5aa5cc512ec12f4870bd4bafc54a869a88f4a6326288731a9c5493242888aa4972152a46aac8ba8e17b515f5251d6a60ea97e595345d47cd8c144556a3) (br 105 (k 3 6 0x13e5391ec5374bf) (k 6 12 0x1175fa8c2fc46676a723d46bd96c4c4c50fc8f2dd2c629ba52d730d8d1375266b17e5e9624f92d4154f1b20e232a7628766e91e299ec1dda2868d1359074a90725d8a41d175f842982c54654eab))))
(br 152
(br 130 (k 5 10 0x197170c9538c237a2e305a26fd44444df6896232d5b5f9ba75196979bf0f) (k 6 13 0x10f4ecdf47d47133969baa69273a93f52e4a9d9be595835dd3b83886cee8f111926996aae8569baab0ec5f96c7b21e6eb2d3b928d36fcbcaa927969a6948ad4ed518ca0317))
(br 162
(br 22 (k 6 13 0x44497a1e82a528f911dba9c88992ac9112aebea9a9a3455143e523254d978d9374c94166b27252978d182a1a1ab3b5462347196568d68f91f170699ec572c4d588a5e4466b07) (br 2 (k 6 14 0x13b9fa9e97a3ea701db4cab1accb248a732cd119aa232e1e92c9c8c95543676878cb4eea3470b534e2297c1c5f9ba54525658b6d0da317) (k 6 10 0x12f1a31125eb0a968fa9c94aa282a1a2ab3b5462297d1c43e0232e0a928b11be223765e43cdd4cd059ac9c16b65354b188a5f070ab5f9ba2fd1f688ab23d9717)))
(br 172 (br 2 (k 6 13 0x14940496a32be92f92aa31151c97cec658d35468e879be29cd393ca494cd4bec14659a3172869ca6692aa25450f37e5221f29a394741cd51bf299d8cb404dd192c597a6a3060a3462e2d) (br 12 (k 6 14 0xa8cb54950c69aa293a0f394cd252faa8a1e6fca45465287d1c455194ce8ea79be879aa83cec445964458a6ea032f1ab3521a599a26ec145548f659435e5a317) (br 139 (k 3 3 0x32c2c8d6d1) (br 130 (k 3 5 0x344309024fb24c1) (k 6 16 0x1565f96669ac5ad66d770f7651568d95cd50659255193a1f2910f94d1ca3a0e6a8629a26ad1cdf94cec86911629ba80cbc949ab35))))) (k 5 10 0x1aa93abe839be34e8f1122a809be364c95aa4b2f162649a31712f4b535888d1a4a3305)))))
(br 142 (k 6 11 0x1465497a649265db745db44498c669afc29cf61bd462226cb560e51d4f8d91eb310da88c63f91b23cd59a88f4a632cb) (br 152 (k 6 11 0x1655ad774ecdf51d0721f292aa5a57315dba698931ee1f2f057525a2bcad6378a11d5495a947205454a53f47e666fa1f05) (br 162 (k 6 10 0x1114a45f9a62fe7e8fa1e43f6ea72524a63286897a853b544d388d1c649a246d6b88a6a1243343d513465246cbb1ecd39787f2fca7a8eb58ae9765c9c1a6d52c5658893934469c465f07) (br 172 (br 2 (k 6 13 0x34e5f0d25e92c6c549a646a3c2a4d388b5480a2aa8d4c69a226ad3421aa188a1f4725f3b0cb6acd42f48d508d1beaa287c1443d6643d7e659a329) (k 6 14 0x8ca8551204c13441767b8691eb2902589256ac453b1aa6e9033522a32e1a809a32f17e6591968ca48aa021ba8caa24718cbd9b2d32a6224be76196d59a865b5495c351b82887acc93b44bf32e5219)) (k 5 9 0x1012a4c10df809a2648d9405653561a92cbc549a634e1a408d328daa8dc444b62287aa24ce3305))))))
(br 22
(br 67
(br 142
(k 6 11 0x13d0f0b59292a356323551b50acc87c34298655aa661a660c6d4ebf0a146a6a2d4d9304a18c8fecb26288a32dd0bb5492960d53262c921eafd1c839be6f4689d54cd54a632d1)
(br 182
(br 130 (k 5 8 0x2159656a9c869ab3315ab515adf24e6a95246a32d1) (k 6 13 0x16a6fc04a930430672a4aa29ea629aa5a17a588ad3f91a54ad41fd6b4f37cd1808d14c55192cbc50896c9c711fca95f8d5596326e8df6999311))
(br 152
(k 6 12 0xdf47c6491acb90fbdaa269cbc34e5f4725f3b2528aa333511915268cb4dd34cf659c75b2927588dd97c44658ad5a8de1928fb2d39999be32c67304ad2a48d465a305)
(br 192 (k 6 11 0x52d392228aa032f15188d1c54a333b1aa8a8d5809bb3516a6f9666e9a305125599965fca44653982a4aa6a8e9da6a46555434df34525888b55e4df4965345) (br 202 (br 162 (k 6 10 0x11b4e4688d3589192a4d36a8d12b6cb114ec868992a55134e229c85dc9c8d2a55180cbc25b0197a23351622b6022a5a329) (k 5 12 0x1154044b4dd939a654aa28cc4469aa28ccec96a669cc14465665fa0249d1968ca497a5335)) (br 212 (br 172 (k 6 13 0x6e9a26fa0e7b59454ac4546226353d86a2a80cbc34ca936622d5125468fe8ccec37d96599ba465a3051013464e2fe1e6fca44652f50a0335) (k 5 11 0x11123e87b6ea703dd7d6b5954d888d194a6b272528c8b332e23670d388a6b07)) (br 222 (k 6 11 0x20292ca468c143564e2855269a32b2c446ecd4689828aa023747f34c6ac64a9889199d911364c9344813060a4048cb46522ce6b59) (br 162 (k 6 12 0x6cc948c91968c153b1a25891934e03291aa64a0a94cd45095268893d858d2a55134d35978a9544d3589b52b50d34eca4b5ab11) (k 6 14 0x36539455011554b4dd93aa2405a654a331122a8cd1c69a02a891a3fa333b0b140566305016590f5f92768ca4305aa94cd44650d6596623519689bb05)))))))))
(br 85
(br 142 (k 5 9 0x2a4790a94f6a288a645fb64b10935487b6291ad1106c1) (br 152 (k 5 8 0x97c44589830522e304a382a238b1a2308de3925e8b8c182efd3d) (br 162 (k 4 8 0x1ecad26a888ad829478b192589b53d1a2d5) (br 192 (k 5 9 0x51ac4839ecd524b2f4d492a028cc5c60c148ba0a28e236d) (br 202 (k 5 11 0x3d9ab114bc96c1488cd48098214e69ac52f119539ee229a9194062e3060a415ab59) (br 212 (k 5 10 0x25e6ac45350dd588f66a925324c1404a797919405558ba6a3060b59) (br 222 (k 5 11 0x10537ebea4b1120229cd34bd651ecd5889254f62e9aa0b59) (k 6 13 0xc9355354146c8d5688c237c4460a023752d1b28c9b4588ae52501978e483efd8b13ad514758d36229a892d0d792028cd9d558b8d13060b59))))))))
(br 101
(br 89 (k 4 6 0x1bc6a91a97dad9b10a46a024c9a27b) (br 81 (k 5 10 0x4bc3f95c8ba34d508d23c99609a2809ab53102478ad468993898a3fe6c13e2e2d68e5e94e63) (k 6 11 0x952648510f1b58a1ad6a608a71ad7a2f48d3155a97102428814bafc54932809fc2d4774c93a544d559d528f)))
(br 141
(br 146 (k 3 6 0x1a2989b31d4a527) (br 157 (k 4 6 0x17e9723a9499797a9c8e99269d1c3763b07) (k 6 12 0x1928ca9c2715c671dd071592349f18264c75263d901325a61ec3468ac0dad677d0a59254e2b92e83efcbeb7e3d8cc809a26e97e29c991bd4651d0766d6675)))
(br 61 (k 6 12 0x1a213e0e938ae254ceb327c9325c5aa1e8ca0a43d052d566a7166499ba1b2b32b4c52c60e8b94e4ba3c53) (br 53 (k 6 14 0xbd2353511a4291ec521e7f077a588e2b52e87a4c4f51962a0e2d5ba25da2205115685e9c447234c5a58a727c7f0d86629c9f1a2979da0c2345bc3b8651e1ea5836c1acc1aa991fc8d25c8fb5866d3) (br 165 (k 5 10 0x28c10aa341d4e25d1e3b8c523d065b0ce2d85601accd3) (br 181 (k 6 10 0x28ea2ca46ac1415cd593a0ea7a8f110fe4692651c5c8b853c1d17a292f4653535517b69614a50d988bf1bd5f43cd30d8573b) (br 157 (br 21 (k 3 4 0x1dc8329cd3) (br 13 (k 4 6 0x41c1c419a6a715c7704e338ee3b) (k 6 13 0x60a5c4ba8e838ce13a8c9334c3784e33acc1f97e4fa5e53a0e0834ba0ec52fcad0ae37a9d4622264c1d4729d6629d2637da65b1661667741cbf29c9700c9334cdf14cb60b))) (k 5 10 0x2154683a9c29d268f2a65394c7711ed30a749d07a9a0cb3))))))))))
(br 142
(br 17
(br 57 (br 101 (k 6 9 0x4c464a24610852a5927110754c44648e24cd4788a64266a25a8c24666251e22d91465388d559075f966d112e549075188523556c1) (br 85 (k 5 9 0xeed1192699ac83254838c14b906c520eb31a237a2ebf18a224c527c9d2545d319a6a7) (br 65 (k 5 8 0x29683d4c83a5e2fcc52cc76158df3b1a265d8a6b) (k 6 13 0x5f94e4acec158fe6b20ec7aeeafa7e97a8f1b0d7cb08f2fcb68de6c31507539ba7b03260ea394e5b28e3b9d8a708764a1f47237073db06b3076158b6318d6d3)))) (k 6 12 0x29c8f0b54b93e2f5465391b4358225c7f5fb2c25da26e97e8319686a0e479ba5faec5d83365a36152338ed2b1aa5faee76214610ae7f19ca73db0647acc6e8bb5f966d3))
(br 12
(br 67 (br 105 (k 4 5 0x2763dacc88a32dd0a63794ebf) (br 84 (k 5 8 0x3450d3747b2ec07e96198de33a1eb30b55d92e2d8a6398c6bf) (k 6 14 0x1111a2a49b260992183591bd4713ac9a88c132494a1b51d29472cf2ec48dd2cc6f176f617f29366be8d0bb6e9335f967350f24489d648bf2cd424a58319))) (br 104 (k 6 11 0x95274b68ab278b3328b325cf68d12ea891a6328e88926711062ad1a59c642770725d3f51e962c4b22194787a3ec5) (br 96 (k 5 7 0x1124a8e2cb4348d99655afc41d6a4cd7e8ca5ac5) (k 6 15 0x46944939490d134dd6c842a9153110bd54926889be712227922238a24610d34b62294a6437c5198ac22fcc537622314dd30b248689ecc5114a58a4c5116e97eb1))))
(br 7
(br 57 (br 136 (k 6 12 0xee28c8e2b8cf771963390f671a25aa5cb392f2f37c979bea725e9dc1c2ccc532e324b992a89a747) (br 100 (k 6 12 0x4a4629ba29cb338d442fccb2cd0d46ce33124a4c9be311ba611665fac4659062546d558b52ad66d117ec1) (br 154 (k 5 8 0x7192d446e98a45d53314e45a97e309b29898b1918ac1) (br 73 (k 4 6 0x3448f374609a238b14bd1a2bf) (br 163 (k 3 5 0x23287b2c5aaccd3) (k 6 16 0x344a891a69b651930418962308f24c8a957d5150c7f18cc52ada24c4a98c8b113461345b228c832ad822c479464d93042a1835318cab13d646986284ed12c4c1366b3a1)))))) (k 6 12 0x46c20cd343d32254a15a84f53acc971426c9824bb2c1956a998a653afc465322288f2ecc2445195a9bedd0922356d464ca544a9868a92ed3a18c712a5aad1))
(br 57
(br 104
(br 85 (k 5 9 0x2544492e50d2a6308925cca8a8f6a913a4b932499fc1fe0ea3a1ec51268d) (br 65 (k 4 5 0x41d11192888df3b2766b) (br 89 (k 4 9 0x3389943887539ec46932138ae3b94e43ced83) (k 6 11 0x17e3b94f3b0b6538ef4b0b5296c5499ac1fe0e4b94f50d2d4154ea3c6c192389458ca0a9353876299ec1d47b2649d304bf4b90e2a5195388d66d46cb))))
(br 96 (k 5 9 0x4b9522546366d4655b2d0d1968d956bf1075a8b54cd7e4a65a31e2dd4cab0bd2937e32c5) (br 88 (k 6 10 0xd392acd0d14e8394b34d2d43e622acb534e2251e52c52228b8ab2cdb214d3d45e62dd23659956bf) (br 108 (k 5 11 0x2ad7e59919659bb310cb92a7a98a32868b3324bd2c9ba2cce3511ba434dda79313760e4368f11) (br 100 (k 6 10 0xb32fcdd1122158a6e8bf2cce35122e45cdfa8e045995631166629ba6112eb391baf92d3765e6fa0e2cccb5468e69c443c9126e8b54a50d1be97c6ce21c44220f2545cdf18a2331) (k 6 11 0x17b5117a53926710b56289f28cb36e97b11147a88e2988a5abeb525cab156bf4b4d388aa422f3151c211847124d5329))))))
(br 104 (k 5 10 0xc91243f8611fc9746ada8c9945a8fe8c97e87a746e97e37e0a87c3428d52d5) (br 110 (k 4 7 0x9cae2a8b65310df53e3634d1f1111f19) (k 6 13 0x2748f1114a4ca494b50ee36143194e5292c5116a8931ed1eb321f0d25c3056a46ca62ed7747d0737a6646d4ebf2a24a6be888c94b66a4fc59d3cb0d1d078c8fecb)))))))
(br 152
(br 17
(br 67 (k 6 12 0x43cdf47c53549939a66f91934e7f11223472533b27e93a8e51e53350c9aa9ba2cd3b879a72f17e599274d5196597705) (br 130 (k 5 8 0x5f9ba68b7e750cb8b9be99d4437e8a2496a3fa6767196979bf0f) (br 151 (k 5 7 0x8ab246e9031111b699ba4ee1eb116a6ea2e6fc04c1) (k 6 11 0x29665a4f0f37d1f0754964e15665c9ece6f94b5dd8383c448791934e2299d1ca39be83a1f3b28e9396541d2751e23351a6aa88332d074ce5a948d12f4dd2fccb8ca0317))))
(br 12
(br 67 (k 6 13 0x10f37d1f51c6994d515494ce4e6f94b5160e464dd34e8f112233b1652c525889296fcd42ccdf698d15cdba25280ad4dfaa83ddad8b4ac69cee1f2f19632d6a308de234a9465a244539999bf05) (br 130 (k 5 9 0x4bd4d22e9796ac92ce3ac44df17eb117ec108db38b32c4ad304dfa88ad37e1ed1) (br 139 (k 4 7 0xd319288d552d4a4689ba65c6501) (k 6 12 0x52e4a65a4f0f37d1f2ca1ec572c64e4f9be58d4352e0f1121e1d433124b127e234714737d0788cec51e226fcd46496a306ba2cc56982ab0ec5b1ec879bacb4ee4a305bf2f))))
(br 57 (br 130 (k 6 13 0x12f197171965987f464a95b50d235a26e9d4938a92347f3aefc99a3e9f899b2e2e45e5e6fd44649a260897aa54349c8d1fd97671922b55215246b2cad37da30f) (br 139 (k 5 7 0xdd34d5520e49cd388cb52917e689ba54597192ab01) (br 151 (k 6 11 0x10f444d3324aa8c987ad55d146608b3375ab358761acb61bb6b3d85396ac9444d9305969dc9480982df) (br 154 (k 4 5 0x43d4749c92a0e93a8f11) (k 6 13 0x11934c1ecab3154b928a765a4f0f37c92a1ec79a71f096c9cea25aaac9d4b928536d6a199727b39be58d432ef4b83c44878b529d332327515633124b127e234719734d1951cdf41e233b))))) (br 130 (k 5 9 0x43c5259659ad4611bc15c838693d94902d1196df11fb5b36a3aef33) (k 6 12 0x51a4b0f37d1f1a65154d52533939be52d4583c44464dd34e23472533b2de5167e93a8e43d2751e53350b337da62d441dcdba32492a5280ad4dfaa96b62d2b4ee1f2f)))))
(br 182
(br 162 (br 67 (k 5 9 0x1250d55963249c9729d7e4659269c44405aa9699229cdf88cd4a49925851b37e3229cd137e2305) (k 6 11 0x68993194b50119635a363551b3792d5891753d5f51e971108dac56188cbc5f602968ea8ca1f350ad8891b4fd3d4d63259e930514737e222026e9ad5550e2e2c4c93765f3b)) (k 6 11 0x404284d130632549a7114ec8ca026ecd4444d96aa1a8dc14316024b4dd464d388a6a445018b92d1ab334d60a73))
(br 162
(br 17
(br 67
(br 131 (k 5 10 0x296197274d52d53ebe9da8f1121e969a64464b2f) (k 6 12 0x4351f0d182a9a60c7b2c4431be22344cb94887c05053766b2725e32e4ea71962ecb332e52325971775f34e5e9d94b32e23670dd4caf2ae9114bda234d4e4accb2ee6747))
(br 2 (br 157 (k 3 4 0x59c6ad1d0717f17) (br 172 (k 4 10 0x22e82a5e9aa9c4f19455b4c9aa2f831babd) (br 202 (k 5 9 0x9cc150114745f5e539a7294d4266032f0921991792a8e2a47f464d3b3aa311) (k 6 16 0x14d4152f22e8ca0b7d22ec925f4711b58a971108f2483aa8a1f350a3c452f45d05584dd4d55626aabe58dd358839aa51aac3bd585991e7b13c64932a760cbd6591751d0528f114d69649637d1)))) (br 157 (k 3 4 0x97c1c9ad1ca18d717) (br 172 (k 4 8 0x2971151cdd17e65c5ca4c15352032f) (k 6 13 0x35562b09ba9aaac41d57cb10f58a6a6e9ac28cd555877ab0de8f9ba3266acb22ea394d41d4788a0a51e6b4b14ea3a4a83c6c94a9a80a8e868b14e60a9a90197901194ad20ea3b148cb462395)))))
(br 12 (br 67 (k 6 11 0x525394b5010bd54aa238850a7c6f594d58c8b32fda7111a249cde5894743e968fca44bcd580992948d525d298ccd436596588a75997e6e88d2a488c65a305) (br 136 (k 6 11 0x7b1ac4797ecb4ccb4a0ed91244096641e34b3a4a9d95550cd38babea79671d68f4b20262a93350d33d8ae6a9bc6898a5697ab1) (k 6 11 0x25f2525e8bcd52d11fcb8ee53a2e344a9152b1356032917a24c68a02b49bc80e3480d2e524066b19434545b26494d46cdf2b4d56896305))) (br 67 (br 148 (k 5 9 0x15d80a3292acc59ab48ca02cb2fc87a5ea3a4ebca3ed1) (k 6 13 0xc94e52d152a8c046497e5e94e698d3218bf34c43c68d3588de57d4734e971111152e02969928ccd4435555262228632176cb2ccdd6c8a74ada305)) (br 130 (k 5 7 0x6715c771ba68a33671a37d0d13d8d62b4bd65d450f) (k 6 13 0x22e68c948bcd52d15534e2e29c539be8bb4e032928ea585e91d551ae2e5866b1911e16a649ec5727d2f2c54e324bf2cc2b9aa6f585352c706404ad1526491258b14bf698c55ec441be22a3a770d)))))
(br 67 (k 6 11 0x142bf2cccb1356ca7226ad95462a80cbc40566465a2465965fca436596599ba585a3050b13756abd9b2998a1344c18c8bf305512c4c62cd521bab51b57b365a711) (k 6 12 0x446aaa191e86afc4654f0127a448c18ca1a4662280b2c868c28896280acc80a322f62282b744155220f43434c61ec57356324a51ad106e8db695eca328eb513aa3cce229a92f2674749e52c5)))))))))))))))

theorem main : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1.H1 := by
  intro c p hlo hhi hc hp hq hsym hr hb
  have hpv : p = 115 := by omega
  subst hpv
  obtain ⟨F, hF, hmem⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl
  · exact use [(114, true), (123, false), (115, false), (116, false), (117, false), (118, false), (113, false), (124, false), (125, false), (112, false), (126, false), (127, false), (129, true), (97, false), (109, false), (103, true), (102, true), (122, false), (121, false), (120, false), (119, false)] hsym (closedAll).1 (by decide) (by decide) hr hb (by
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
      · have hcell : c 130 = 0 := hmem (130, 0) (by decide)
        simp [hcell]
      · have hcell : c 98 = 1 := hmem (98, 1) (by decide)
        simp [hcell]
      · have hcell : c 110 = 1 := hmem (110, 1) (by decide)
        simp [hcell]
      · have hcell : c 104 = 0 := hmem (104, 0) (by decide)
        simp [hcell]
      · have hcell : c 103 = 0 := hmem (103, 0) (by decide)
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
  · exact use [(114, true), (123, false), (115, false), (116, false), (117, false), (118, false), (113, false), (124, false), (125, false), (112, false), (126, false), (127, false), (129, true), (97, false), (109, false), (103, true), (102, false), (107, false), (132, false), (87, false), (82, false), (137, true), (122, false), (121, false), (120, false), (119, false)] hsym (closedAll).2 (by decide) (by decide) hr hb (by
      intro q hq'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
      rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
      · have hcell : c 130 = 0 := hmem (130, 0) (by decide)
        simp [hcell]
      · have hcell : c 98 = 1 := hmem (98, 1) (by decide)
        simp [hcell]
      · have hcell : c 110 = 1 := hmem (110, 1) (by decide)
        simp [hcell]
      · have hcell : c 104 = 0 := hmem (104, 0) (by decide)
        simp [hcell]
      · have hcell : c 103 = 1 := hmem (103, 1) (by decide)
        simp [hcell]
      · have hcell : c 108 = 1 := hmem (108, 1) (by decide)
        simp [hcell]
      · have hcell : c 133 = 1 := hmem (133, 1) (by decide)
        simp [hcell]
      · have hcell : c 88 = 1 := hmem (88, 1) (by decide)
        simp [hcell]
      · have hcell : c 83 = 1 := hmem (83, 1) (by decide)
        simp [hcell]
      · have hcell : c 138 = 0 := hmem (138, 0) (by decide)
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

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1

theorem omaChildProof0 : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1.H1 := OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1.main

end

section

/-! Compacted lane-parallel no-fold `rejectFast` certificate for `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H4.R1.H4.R1.H2.R1.H4.R1.H4.R1.H4.R1.H3.R1.H1.R1.H2` (p = 115).
Adapted from merged/open W(3, 15) and W(3, 16) lane-parallel propagation and compaction
certificates by Michael Siebert, @para1lel, @bigdegenenergy, @jmillertasirio, and @wholien. -/

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2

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
    ClosedState 115 238 (0x200040880000000000000000000000000, 0xfffb2042000000000000000000000000) ∧
    ClosedState 115 238 (0x200040080008000000000000000000000, 0x10fffb2842000000000000000000000000) := by
  refine ⟨?_, ?_⟩
  · exact (br 130
(br 96
(br 134 (k 6 12 0x5b46893953a9e45d44445295a89236af6879b3272222a3314752794a726cadc5b5314091d27d4a1bd1a4495b19272a0a9f0b) (br 152 (br 148 (k 5 9 0x2869aad4d15045aaf4b0a8657cf45a882ad2871d) (k 6 12 0xa6a353d2f4ad161ba91748d060a353686a7b0689a2f618e91751d2349f328f08b32c8f4188232aae234bd2b5024e5195a465244bb579435363b53)) (br 137 (k 5 9 0x119254ad2849320c49e3288906b52528c9aaa6a228db449c9a24b6a6889ab17) (br 143 (k 5 10 0x50c48d85031928eb0aba9a8a597e57a0c6ca0b544b5a256ac28ca7ac08d1b18954f63b29) (br 158 (k 4 7 0x85a1f413548eca53926a94a728ea4f19) (br 161 (k 4 6 0x237411ab114e52914a48a4eac8d54a63b19) (k 6 13 0x2726aa852922294b44ad23652959294915e93f505392692948d35c6939be95929491368aca4ecb29eacdfc95a6b8d46895d1d414fd2327f27b6847a949156895d84a8a72d54a63b19)))))))
(br 108
(br 101 (k 6 13 0xb0a8250a7495295112925b51d8c9615067a8888cd851186ad40fe8c91a8111a8f46d4244546598a14452a46d2952aec2748d8c89d2c2a15a888c65555288da3b2b3e8a1464659ea1ab7) (br 136 (k 4 6 0x344bd37427d7a688bd5ac645a90a4492b0d) (br 91 (k 6 12 0x1352d423d55234e49c91f490472d5234e54232cf453656aaa924ae861171b23d454a51f9eb4450db13888d2d4a5275452e8a1276ea286c25b445a9e365151b5867319162204b14e9270d) (k 6 11 0x53d170755088b4ad6a5897e4a48f5dd0c2d4b12ee8691d5d4d14f45d1e5390a5f83d91e91a84bd2d4a55d92342c8ca868f9474764e859ed660bf2ee3258a6aa1d24a5a46a7a2e57475471b))))
(br 104
(br 136 (k 5 10 0x4a43551b4a68656549425295ba4f2b12d2b51ea2a53311299392924d6f0d1294c55a5294319) (br 141 (k 6 10 0x2248f2548ca5c4fd4747d0d5b92952513a18569c5798ca8c1ed22235465d8fe5250948d0a44acc295475ba9e9390942d278f8a7294a18ca1a8b) (br 106 (k 6 15 0x95091948b23ca12b71c50b49c23a84ade9247682526522cce293a172b0f65da1622a85d252995d0ca0a86939498f9073d11aa1a4f1315b0d0815192e24c9723d5a2b51a4ad0b22d4319) (br 91 (k 6 12 0xa5624c4dacba52543464e25690946531baca4249411ec732cd5a50c3caaf1f38d1452926569630d10232885ca5451e549a18abca5494263e86d84a2a1b4d) (k 5 9 0x10952459824aa245ca45450f3d9cd464288ca8d1f43)))))
(br 88
(k 6 9 0x11714ead4e456a1aa4ad29cadc4368216ea320d4e4356a4c5393751b8bc4441946538d546ca35aca495844cae92418a14a63e28c8314e41ade7a54d394466309)
(br 134
(k 0 0 0x0)
(br 80 (br 136 (k 6 9 0x554d551444b32aca13610d595a474912b8d91edd0bd6a93f2f327b786ac9d39a8c641968ad046927d1e328ad4b68b31) (br 150 (k 0 0 0x0) (br 74 (k 0 0 0x0) (br 152 (k 5 7 0x2469ab2ca34e44e8ae47adeb709d659459c94623d5b19) (br 140 (br 106 (k 5 8 0x9729e7d18495a4623ecb93a729ead453cb55065632c839c8cb93a2c3f94b32d235191717) (k 6 12 0x13ead58502585752b53a26b6124ea72ed752951ecb28c2747f2bd9623c9d23f615aa46b70a3a993da28a0ab4b54ece49e86594f614e4715e88f1c54a4254f5055b1b)) (k 6 12 0x11b056a74815d440d8545658815167228e8ea73274d6372b1965196e4f53f49e371f24e95a7249e3713)))))) (k 6 14 0xb7252bd2b48c95ab535498a2214665a04599967323d1b4455a2dd112b5220c2ad15a914e971444916e8204610c731659228da22895e84ad269152493c4c408c2a8c65ab09)))))))
(br 145
(br 93
(br 158
(br 148 (k 4 6 0x24a6524faf2f48fd052b) (br 134 (k 4 6 0x93b554716b4d27e93c6d07) (k 6 16 0xaca3b255353924e24f013fa625ba169a94f9694f4fe4a8a98d375358cc6d2b15258a629d09928cbf2d60296a2a8e9a2548b52fc798cb54204d12863296a6345)))
(br 95
(br 147
(k 5 11 0x12d15a8dc34dd2221fcb325e37313463596641acf1907f274962f886318a5359664990707)
(br 140
(k 6 13 0x9d4948f2b51130412e9d6895a52a22808a360b54889ab0d2ce8ba3f292ae5aefe22ba32ce9e83c6c55efeafa2eb3a9e6ea3e2750753)
(br 84 (k 6 14 0xad44447875295466095a4fd0788c34b3abe8b8a38fca456e4a56a73531014569e92957ad957cbb1ebf89dc05259fa2e83a6b1b20e999669d) (br 154 (k 3 4 0x26309404d9) (br 168 (br 63 (k 3 6 0x12a4bac4d9404a1) (br 49 (k 2 2 0x43529) (br 42 (k 1 1 0x145) (br 35 (k 2 2 0x126a3) (k 6 14 0x36b5553365454a44a72a19c371bc4fd78673ba5a28d07af957bda3420c9724c5f51895cfd1747a0e0f21a28501366ea4fd4fe490d54d29dd90d54d29b387494ace4a5453551a2b13a6aa5238b0639))))) (k 5 8 0x495074ac405aa94a8aa98a12cad116250c04c1b6915436f68d))))))
(br 88
(br 179
(k 6 12 0x57d0b92ca41ad5b92d4c1dc6f1e483294af5b9822a285adb5712caf4fe4b0d0689b28d21257896651e4dd2d61a80c1c11eb742d0642d2ed5)
(br 193
(k 6 14 0x135aba769395d5ad3b8ba7ea3c6c56c6b2ce4a6e94795d141287f2caba85a4e23c6311256a8cb31fca38ee85af687294af469274954f4acde2dd0b49c4b3c90728dbb0d12ed5)
(br 200
(br 110 (k 2 2 0x44501) (br 80 (k 4 8 0x8ea23454044fd6e93a6aa3a171b24b53) (br 75 (k 4 8 0x47d312635134695a7ebfabe8fa5b25) (br 60 (k 2 3 0xa52dc83) (br 55 (k 4 6 0x10b2b5cc6b2cc4793a83) (br 50 (k 5 10 0x28c99274689b294a2a8495a4a4c19290980a628d) (k 6 14 0x17b414b4a2880a64d94261a49652435014c5252de364c4d14ea341a30d2049d4060e6090d405318d96e4353134489418f45fd3f51d278693a6a91c3f892a896e4050d36531419449289a809065b)))))))
(br 207 (k 6 9 0x22294c3454a2f31374be96e50c04c2a6a3755280a2e2a4872529ead8b7869299894f57d17928a39590d24a80a34c11e4a1839bb59) (br 214 (k 5 9 0x253252530d24a8e93a94a1b313749fa630108d4a61a4a66295917928468dcc1839bb59) (br 221 (k 5 8 0x13b25253013744961280a530d23694cc46ea1a4351b4a66226b4f1bb0745e4a9592b4a67f59) (br 228 (k 6 12 0x20f4913a94c9492a2294a3b311254556d46b72be96a3cc34dd29e9fa0f011474fd4f869ba404a13760e46d534a66226b4f57c94c5e4a53e5759) (br 235 (k 4 6 0x5ac3486c9486c04dd2629595f45517929bb59) (br 172 (br 110 (k 0 0 0x0) (k 6 16 0x23c8768a0244a3468889418f4869aa4e91c8091b869445b21a92a56809979899480a4a959bc7914f42d2786a5628e6257d1792ad44a9a298a024d57f57e4a972a6a1)) (k 6 11 0x83d244cd2b8498288a530d2228da524ea3a2d61b312824a70a41f368b88d54c94dd0cabd8ee44a0f01))))))))))
(br 172
(br 74 (k 4 7 0x42c94a1a8ae348898259214dd) (br 67 (k 5 11 0x2a75721aa9a8b974ad5b12954eaf6721aa2a370721a4650b8da6aa9d3cb3a573f2535f) (br 53 (k 4 6 0x23c9925c234b61788d1fd664d69aa3) (br 46 (k 3 4 0x131404dd26aaf96ea3) (br 39 (k 4 8 0x4650b2dc41d5751cdd8c92d9a96ea3) (br 32 (k 5 10 0x25c5928232a568a97b092aa28a766f12e8537451d2d2c9795349d848a9429baa3) (br 25 (k 5 9 0x1642252baa88917f129d9bc86a030937486a022dc8d2c9478492d9a9baa3) (k 6 13 0x8f25c5a9a2469641d96698a5665a022ccbedc9bc354998ca1a80c244ba14dd28e28ed54a5452d8a5178479124194a8d474d5a688d5993aa3))))))))
(br 179
(k 6 13 0x12514668aa69d16a40509a08a22e8ea1f532344c120e609e63a183194c54d4054b0d0a35b8f22ae8bcc563a8abe8ca1693ca41fca91e48d53cb24ad254061242b5498885ca55321929354b2429ba95)
(br 81
(br 150 (k 0 0 0x0) (br 200 (k 5 9 0x1aa94a8a8e9f5171430925644a32991094d4854692e509bb83) (br 207 (k 6 12 0x1ba9ad1480b54b6a32bd96f0d27ea3a2f1b1019a96eaf8446daa921280cd4b2abaa9c6484d7cb7ca883a3ea945cb722f1957f5ebd8dd5b55f2de8f75) (br 214 (k 5 9 0x21a8dc2492a6280cd4851478d93add11f4d4dd214fa2531f4d48522a1224b41444a14056b75) (br 221 (k 5 11 0x11a6ec348eb548baaea3c6c26b1b3549d4372abd90da3a5246e6375) (br 228 (k 5 9 0x929146a95b091176ca2222e7f61d5250a02b528295a644d68a51e36374b5869ab83) (br 186 (k 6 15 0x1ba429f4b5425171015a945a79575b51fa0a662cd4d23f414cc6e4348a0de4a4662e435014c95f45e13951016aaaeafa0e56e2f7b0c14066abd96eaf97483a1a6ea6347) (k 5 10 0x9dafe9fa2ed7a8f1b125849ba9ad14469bb0d14745e12234b242a6ad5))))))))
(k 4 5 0x2a4a122ad912e50b04a7a6301)))))))
(br 101
(br 74
(k 5 10 0x1414547121a5652794b049122492a3b3128498a4a52a2ad913e418972c90743567379bb11)
(br 81
(br 96 (k 5 9 0x5721e9645e6b1b16a8b8fa8f4ac92ab32923f0d) (k 6 13 0x2844cb5488911404a18cada11541474d59a90146ad45a95f54532489b288a943f8ce2648111a7f0d69710246a3d6aa92523e8d5849b25290937622ad1428888cb550d80abc88a3a5793e5691ac5))
(br 158 (br 67 (k 4 7 0xa1365394c48d91e86c052913ec1) (br 46 (k 4 9 0x26703194348ca2a91365311524f96e59c04c1) (br 39 (k 3 6 0x13e3cc04a1364c1) (k 6 12 0x9122551205394c457967011064793ec136450a026c9825166252d0194a5a86a2a7923244aa29ca622a60227d826c853e3280d2d1f374f2332322ccb5809b22bc9f608c14c52d4a50d454f241)))) (br 165 (k 6 13 0x4655248982809428f0995ba0c9f1324193e37acc970dd4f90620cb53755e4654527ea3c6c80b552e232a9304991294756a98982a527d1e6b14a5a95a16c995b87625c673596687) (br 172 (k 6 15 0x7f10c8518c37932b320c98a32809824893a4c9068f27c970fe284995a982598ce3052e870993f9064f92e1dd3f2176741d0e5793c4793e4b8b32f50e6095e5d1664b93e27cb34395e6b) (k 4 6 0x4349d11a50906b723cb3))))))
(br 73
(br 157
(br 29 (k 6 9 0x464d14751523aa091a6ec34a0a7210da288d143053946b36b2927a0a7b291462d92ed18b71dd07a58bf9a886d5) (br 225 (k 5 7 0x33aaf5b087ad96da3202316a32fe4a6e94c948bf2bdaa6b) (k 6 11 0x2ce83a7b8b0a633b262bd4610e0b95f6b2d66715f0727ea3c592c564851bcdd3c98ba58b7294ad305463050e5b01f869024458b9485482e496969a87daa6b)))
(br 149 (k 6 11 0x47519262a694a375194c63a535094951a255592fe829ec3498a5a86a32b292541e3b451a284a4a2aecda1f2546a832915e2ccbd296b73c9252dcad2bd464642fa8c975fa7a2352ad5) (br 53 (br 165 (k 5 8 0x5f97a609cc57a04a2a3c62b2e4c66a4c6a28cca42cd7b468bd2ccaf8c9529aa1ed5) (br 189 (k 4 7 0x44488c3486a8e87a3e9ea32d5) (br 197 (k 5 8 0x17f59d1f45d270973767a4a90e5f8bf59d1f2bd476b) (br 213 (k 3 5 0x9521ca360c5192ebf) (br 221 (k 5 8 0x16b67d9718a8cc34518c657a048f25a9e9529aa32d518a9aa3329) (k 6 12 0x11126a93b548f2128fca443a7b0d2da5e487e1a4f5323296a02848ca30484a8c994465247907255594f68a294ad2fcb3868bf28dab6b18a4a90e9e8468f2c12bd462b4c78e2a307151a5d7fcb)))))) (k 6 13 0x13e92a3b450a34facaa0ca428e329a8a354b546ea7a07156c835b98a4a58279a580ecf34b1986aa1ac10c546ab635542b714d462b4c14396d53))))
(br 89
(br 141
(br 147 (k 6 12 0x1f4b503b5b88e730fe5315c3997c5b19c4697e2f88d254fe6b0b63593da7907aba76a39bc5897e9f) (br 133 (k 3 3 0x52cb9d648ca7b4f) (br 167 (k 4 7 0x6ca22cbaa4a3a7a38b226ea4b19) (k 6 16 0xa5e2c9aa33732da9a83fa8c5b1ac7717e87254a49ba809a24cac48ca034bcbab25b4b74d519b9d5c4955754af64953d9adfc55ca9464b7808b7b2a7b070a183a7a5ba3347))))
(br 106 (br 149 (k 3 5 0x1112bc345112c4d6a3) (br 133 (k 2 3 0x13d2c495) (br 157 (k 6 12 0x41c519ac3595c3586c030a921ea33587c2bca351d578ca6a939524b04188e9ac64b7518a3284794692a20d3a548fe3b) (k 6 10 0x202a32c53d0a951a6a9390d496aebf88ca6b4f47c4c9625492b5749ed66b202509522e96215f194d4b110a4aaa4d61e4a32c44c9a2589526b158732c4a91bc5492a6b1d84e8a15195f192a4974b)))) (br 134 (k 6 10 0x1255653d13f53d5b889514f60e56d8b5b64a6b08d429ba2dd620ec4b5f9114c529466ea9ecec375522a8e241d1a8c96f2b0dd5895749cb7aca7b0b) (br 148 (k 6 15 0x27e878ceab86892a4e96a8d2654127cb151c9411a95a82abaa5514d50b929258aa329cab4ad90617e506af254e67656c9516e5647d2785adc9692b58aca4fa1711) (br 57 (k 5 8 0x51446451c95074468a5b27223aa95451992a226b1112de8b0b) (k 6 10 0x466828e97aacc948cc1c84d3492a628cc442a42b96c3ba585896c2da8c4b958689625b0ad4c4fe37925265063b9d8b785925455094648cc1f169d))))))
(br 57
(br 81 (br 141 (k 6 10 0x35e1c2d4ddc3d6cc3e3c2d4b7c3d2c3a866dfafa71d97928a5e2d735bcfc4f475496da4c511628d5446334f16d54af69a96f1714f3aa7a83a3256d6f47) (br 165 (k 6 13 0x84a33451191f56e6085893ea0c96d69cca48c952569625bb54c3a2eb598245e9a9c8c54d51d4668a0fd1e1674fed6c3a2e8fc94c14e6522a4a3c65aa6b119a29414565215a4c93b192a5aa4b) (br 189 (k 4 7 0xa3a2e41d4745c3725cb75b) (br 53 (k 6 10 0x33edbd3d1f43ca2cfc11edacb8fe65c711fea24e5454a58a45e6b5b20ea7a7ea394f51d15baab2c1eac096471fe7eb3a3e8789ad3c9cdfd6747c9ec3eb78b) (k 5 11 0x4d42c48925c91478faa92b4c111e9493ac5106b7))))) (k 6 10 0x23d0712e2449714d625b96c2d4c14c92a19d2e264d530452d6a588ff071628f4f897579ac304ce1fc9cc9cbd2751e3051124e3f23d3e0fd5e61c8f59d272bd6f0b))
(br 53
(br 59
(k 0 0 0x0)
(br 81
(br 98
(k 6 12 0x84a622cab1266028c91988c6c98a228cd144048d5a88a6890146532566130d2123c91286a3280a6a6092559d4743d175887d45d474f93329)
(br 140
(k 6 14 0xc1182d53445aa2e25d1f68a949c9aa9288a52d1f60a34912641f56abc894ad4e2a916aad14a3a856a051d354691d46ea9403246f21789aa231b4a4e2bf0e2179baaf)
(br 154
(k 5 10 0x53d314b4a795a57c251d2ae9fa3e8ba2a84ca44c95e5895256a12d524a83a2e9fc6d45)
(br 168
(k 5 9 0x21a94aa4d51aa94a223ea94448711fd066eac45f9baad11f52cb1468c638b04af)
(br 87 (k 0 0 0x0) (br 63 (k 3 5 0x17e3895a1a562a9) (br 189 (k 5 11 0x304345174492a3e95a45d1f5f982a905f5492e6321a71) (br 84 (br 203 (k 4 6 0x304449148aa1a88db46096c71) (br 210 (k 4 9 0x2ae5ac6d534a4d52b447a7644ac43e932c1) (br 217 (k 4 6 0xdf925a7c6d8b162869026aa533b) (k 6 12 0x86a528d23afcad2c44a9325f93e47ad422b6da6b564a48a4a4e253f16356562c4ad3063663189354ad2c4c1a68b64a4e3cf2521d4b52b4c12c69a5342bc7929388472b47d304b7c1)))) (k 4 7 0xd110168a45092b42a94a48ac492a1a8f962c1)))))))))
(br 87 (k 4 5 0x1aa40dac4a94a4099c4892b07) (k 6 10 0xfe99254304b6214b1114ce3fa94216435a86a886b549499608fe9f10e34421b047d5287f23c435a82d5256093d3ebf21aa9a8a6a97a4f94a1a2b12f499132a5478ce97))))
(br 49
(br 81 (br 141 (k 6 13 0x83ab28ed1d3f53c5890937444ac552569822cab1475114a58a9a9075bd6c0e33fbfb5e8ba8ea794c26b575a93f849a24fefe3156d4669e83a2f732fe4669ead89ee1d9763d4f5ce0f8b) (br 45 (k 5 10 0x15a438fa44c345707d86a0458892aa35b86a3c58848a84b55bb545d5594f6b729) (k 6 10 0x528951dc34570b186a042d61a8f0faa0a1292ca42dd19bcb1ea6b54c78a6344b5a6945a782c92a9a5653d869574fd1e4965217d49494950fd5d2b5aa2b))) (k 6 13 0x489124694219d2e4fac44f21c791626094a5a892a0268a7a93ac49521d1e4f86aaa6a2a1a4099c3f57c2cbf))
(br 45
(br 81 (br 91 (k 6 9 0xfa40a847911b50a1c4397c489c4c51024f57347d196a93142468d6c8ca7b3b9493d41cabd6e1a83) (br 98 (k 4 11 0xd22295236a3c4713c5f0ca971069f23675) (br 88 (k 5 7 0x45c3a8e33528a80a524961a2636d8da344692e405126e8e2a9) (k 6 12 0x2968fc64a591994a3686a3e8d1176aa373506ea971b4ac41942390ae3227ce2404c10834ae962ca3f191a2b89b260d7c6ccd51ab511a5088f15c5f21c9f5aaa486838a356aad)))) (k 6 9 0x435827918252a3c609aa2b88d24e4fc2d4b47ac42345547a1c14c9399c8f5890e972021a2b11e43061a875288cb548121d42b7))
(br 65
(br 157 (br 21 (k 5 9 0x15f0d5146520e9d03f8cb544e8bf09c3f3147f11d46434d51463fca56e3b) (br 29 (k 6 9 0x19c6aa74468fe1fd623457e3558262a8c27b0d8e823c647f1c54d6a93a971aa86858c349faae43ca455ef2a6b5546218feb7) (k 6 10 0xb3abe9f90d3569ea314f0f94c5661a4ea8a6ad5c80a9e9ee4c2be1aa28bf6ac1c4b95e57cc543d478b))) (br 133 (br 87 (k 4 7 0x6a9828899c87dfc938fcc3a4eb7) (k 6 14 0x4f1015890e9e94c3f14a6099c274a5314bd2c6ae2c4ce4b94f5cd194f4bd3fa4e8f222444c1ab91e9f0911e4488ac5155485ab83ec39414cece355458793d9393d464feb7)) (k 4 8 0xd50e3295145a97a6095ec5a5319182c5)))
(br 141
(br 37 (k 6 10 0x10745d3f6ad4f262464c5a7a0e8b9192867f7329e3b2dabda8e8b897629074f5179ad6c9f9193169f8b) (br 185 (k 3 4 0x2849721cb7) (br 197 (k 5 9 0x1974ed8f05f8ecce4790e3fcfc1fd979f94c2d4c18c98b4f) (br 173 (k 5 9 0x13c8719eae3b03babdfc19c771716f470ce2398b4f) (br 25 (k 3 6 0x589fc471ddfd4f) (k 6 11 0x19751daf6ad8326254d4bbf93bd793d5fe8fbb26317051bfb56a986e32f536ac850d90d4f41c4fe3391f7fddcfc1fc8f21c77070fe6eca652d6b8c98b4f05316e6729aa79fc760b))))))
(br 149
(br 21 (k 5 7 0x2c45317c4261a47919a290f51e527f13a4494247a9e87) (br 5 (k 4 7 0x952fd6e2599c23c765f10f14c3353d3a7f) (br 41 (k 5 9 0x25e1a4ea527115e5f2526ad24cc88e57c9440a1add) (br 25 (k 5 12 0x5f99c272dc2f0fc1da3e1793c5b84a8ecfe572ae8f97c2c67e8f2226ad3c37) (br 9 (k 5 9 0x1329d3f8ec2dc763f95c9708d338fe8f0965f0766ea9e87) (k 6 13 0x4751908d43c97ad8be2d509b692a6e8d94264b0d10763c6ea7ad65664a56531a6a734511e634b1425352ca58d5d5f47ed65ad9763d7355d5f47d471bca42dc8d338be19d2ed5))))))
(br 185 (k 0 0 0x0) (br 157 (br 41 (k 4 8 0xc69626ec34d54a41da9e83a1f8b0764393e2b) (br 21 (k 4 7 0x9d45c991db167f28a87) (br 197 (k 5 8 0xfe6894b43cfc43c1c1fdab4f0fea7a1e4360e3317e29e3b3f84c8fe3b43d2e53d0e1b) (k 6 11 0xbf634b1374770d02f5349d17c971db5443935adca46ea6b451aa9486ec3535274d54a6b6330b1374bf13246a6a589fc264fe571d8664b81dc35295150e1b)))) (k 4 6 0x51454a6a62a3329232d5))))))))))))))
(br 136
(br 95
(br 141
(br 139 (k 3 5 0xa32ed2d37543) (br 167 (k 4 9 0x1192da9689722c732ce4e27cb162dacd98cd3b) (k 6 12 0x306cddcd5b5acb34ec4d4c5b5b3611731c1a77572ae399677f3069d8a3359435d868a8c739fdbd2d2aead8ada2ed655d5b2d88b35a763989f5d53b5251d0cd6727)))
(br 93
(br 134 (k 4 8 0x25aa944d3b41c4b5533f46527) (br 148 (k 4 9 0x57ca950d1749cafab47d4652d) (br 106 (k 3 7 0x4aa4ab13451930501) (k 6 16 0xdd2b42a56260c4b66c938e810f915d559a0aaf6b0cdb324d9b29a43e0d8fb7a3c3a90e498572c50345))))
(br 149
(br 89 (k 4 6 0x152449a258c3422d4284962d5) (k 6 13 0x1a5528f15222c342a4d3293546aa5c43902a102ba04b7476c259541868bb8b2849a4579491911648addaaa302da0e48a84972dc458d62da8c4bab5aa0e243dbcd5478d9868692dca515ad543e5293))
(br 69 (br 157 (k 4 7 0x9f474692324aa4a80b54475524b93f0d13f29) (br 197 (k 4 9 0x117145478bd408bd6aa531911edd29f012530d) (br 205 (k 4 8 0xb5abf334c52943c286d6c1c9d17) (br 213 (k 4 5 0x2026324cb2aee28cb36a9274cd3f6b) (k 6 14 0x10f53d5f6fda745ca7e3d8305951f61515294f899a3d45a0896ca4d249549465016adac4a64e8b8a2a536ba1f6c4f92745d1e49519405aa94f2c4f893a66aba0f6b60d1747919405aa4ce53bb29f0d))))) (br 157 (k 6 13 0x9525c9f09f86a8a948b71fd8f0bdaa5051d354692dc9f0da8c418ac2154a4f92e0915b8e262a0c4499c975196c4b929355466b101495aaa2a1a27e52931514cd018689f94835a15aab3) (k 6 12 0x304a52449725244d276aa4c25cb7499cc55e8a949aaa31aab3062a6aa89418cdae7e8398b8b81824ba7d076b2d64ba4c429266ac5e4e1276b45d0fbd9ad43))))))
(br 135
(br 148 (k 6 13 0x2ee95a6333256a487d2b54d92a629525698a76a313b379174fd51bbac25f531c689a2d4daa6a5a5ed649da62a491792a56b1) (k 6 11 0x5a9aa8c95262b107b24d2a439350b73d8a92ba83611a54628d628128a588cb42e668b8a32c6861ec6b32d8b5f67e73119405251aeb2495014a91950d25405461532540562d5))
(br 110
(br 141
(k 5 8 0x306a314a4a92e8b94659ac462a32315199fa122ce4f13)
(br 134 (k 5 9 0x216b53145a8fe5788f5d84cb154659ac42c64e98c044a9664993e5194e5d9271fd5f42d62d9) (br 176 (br 57 (k 4 9 0x8995e5696658c9d07163171973f) (br 50 (k 4 6 0x28cad314b11355a95a5898a81) (br 43 (k 5 10 0x16262a0c258f6c1a168f0cc471bc9fe6c28d035f) (br 36 (k 4 6 0xb12f4bb0a35a97a589768f) (br 29 (k 4 7 0xa72ecc52b4a32c43d8ad2298a8596281) (k 6 11 0x4a8b7ad4ad519ec22d6a6595a9f42c6c912b11425194e858a142d765698a112bb2648358a3c6c9328596216a56a7d0b2c5021f0f622a16629622ecc52b4a32c51e2d)))))) (k 5 9 0x232bb42c51a275f216afebc465764599685e6d87176459bca7a321ee0e83))))
(br 140
(br 81
(br 154 (k 5 7 0x44c3357c89a5c8e93f89a0c4be44568ad5aabe51d015952f83) (k 6 11 0x2be4192ed52049695b292e71b17357c5b5a8ad508c54b8a1244c541d84b9abe57c5b286c21424898b6141862d852f8d0814a4b61025bbbabe2b48eb08c541881508c54752e59))
(br 137 (k 6 12 0xad2f43c8de418ad594574749fb0a3c7319632d7b3da764987b15d1d5d90e59d14a1a665dabe95a765749f2ba69a3ca44793e498b324d424fd06d515da3a7f1b) (br 53 (k 4 8 0x1677316c2d85e599bc8325d0b12e42d0687) (br 172 (br 46 (k 4 8 0x106b525c46d7d204d5475825555d5157a79) (br 39 (k 5 8 0x834fd4741c858cb29c97378a125cb232c85a0c97bb901356c279) (br 32 (k 4 8 0x8d9aa95cb58d1aaa0a8a92af46ac750d) (k 6 13 0x1035f16b732ae83abe6f276831069722e16c47cdbae41a164a501af92e2847d21a1aa2529404de4750d2c8aaca4815150d28eb9c6c97bb8b523a3eaa494af6c279)))) (k 5 8 0x61c971425392e8b1cc7b2cca78b7ced3364d7362e7e83)))))
(br 150
(br 80 (k 6 10 0xb0a548728cb109fb7c4c83a0289a737d0a96a6ce2a626acd145894658555aca4a2a53545d2789b5451d4f95a8680a271b) (br 65 (k 5 9 0x1329ca52b126a85a1c1624cadcc54d56aa327e99a2e98a0f5905dc9d353156b13) (k 6 10 0x28c58ab289dcc44c5a58a6b87173898a35891cb08864a8694a62658947acd7c2ed2a11d62d9d464052557cbb5892789a5c0f634ad4b324d2a899626f12a898b75194f43531ac8a35891322d2e79)))
(br 75 (k 6 11 0x8f26280c6cd50694a93550d4650d4759d278991b204d5495314050da08a356485a54b144ed24a53549c86d06beb5) (br 90 (br 175 (k 6 10 0x2c33f53d2b4ed39286acca43556527e264ac9c89cd43550d95a728089528d4392a6a4354355e662c64f41) (br 180 (k 5 11 0x5192ab75ec56b15432b30b09f5754d89cd41d4d9404b1c488ee2483d294745ef6a1a162b66b41) (br 185 (k 5 7 0x4a5312b2c6a132718b1312b51e2685cd4a49a2568ad47662808ace257b42e1b41) (br 195 (k 6 10 0x18a93a165b20c9fa87610c550d0b4a8c58990e6f42441d6589cd45754d474adb09aa8d8ace257b42e1b41) (k 6 9 0x42d2744c5ba8cb10ad4352a89ab223a9517b5921ab1a086596695564b144efa6f093c4d7aa6a1a5351d584d520e85c368221cb121b5944efa83))))) (k 5 9 0x29e5e95a4fa728f24a98a034526a254a32c65692a02d5256a1a031b))))))))
(br 133
(br 88
(br 93 (k 5 10 0x495394d5154248dc044356e23c999283b9bc978dad4c12566a9458fa2f2d15add) (k 6 15 0x12d046c96526ca030f24a0d128b4fa585b91f4b8ba4e52caf49ebf255a92709ed2d534ce52609b268c961e24f0196896ca4d928296c05098fa1a8311e8095add))
(br 165
(br 89
(br 167 (k 4 8 0x46c8523292ac2a8a125092ad5) (k 6 15 0x2526a87922d3aa18d54a63f192028fa4a06f29d17578d95ab54b4dd11f5a9bb7f24a46d438cddc6ea036f16d49632354ad5aa026ed9c92b5ebfa3f5f2326a942495a26ca030f))
(br 61 (k 5 9 0x4f94e5b9e44b94e5e96e8716e9508f5a97a428aba3d8217a976a96e1ad5e83) (br 57 (k 6 14 0x5ad6a8dd3d4314f5a8f2bfcf423d6a5494e57c045bd9d5f16f1f2328da3ebbabeb3a5c2de3ebbadeb3abf2d17a5a95add0875b95b0f) (br 53 (k 6 15 0x92e5d73abafe496deb382d64b579ca9e8f21423cd94ba3e96a1ec11175aa5a4b97ad5047a9d2d6083f2de15a2e2d92e8f5a94a09925d6a96a3cbd6aa0c0fc85418ceaf) (br 45 (k 5 8 0xdd16e87182429aa23e6c96a875ba0c4f16e2dd0679) (br 37 (k 5 10 0x404d137425b495b45ba0e326ea02792526ca2a4b6026ea541183c93a8f5acb713d0687) (br 33 (k 6 10 0x80a0c41a5d2d43cdd272968a9949b28a92d809ba950b52f51e4f90609929632835b9e416a8f21e8fadd0687) (k 6 11 0xd50774595eb50c141a5c80c3d2d3749ca5a496528a9b22d52d809ba9517a609aa23e3356d6e102c12148f354b7419e44b88fadd1687))))))))
(br 74
(k 5 10 0x475151a29489980a3ab512547e5250845c9515689b21023dadcc1354b380c3c94a02accb4dd)
(br 158
(br 110 (k 5 10 0x54c8ed151b2fab2ab246e821763b0905f57aa0c6d4593a329aa5b01) (br 80 (k 6 10 0x1454763f192828cc2496c04456828091b47e329690187a1c46c798ca82968cc8c982849041971f4cd3b8ca5ab3a1e23f19424f24f) (br 135 (k 5 11 0x122b8ac2a090e59c9465a4a6ac645a97a529ab0110158525949aa4a596c115e4a566d1) (br 150 (k 2 3 0x12746517) (br 160 (k 6 12 0x424dca128082ee36998f75747d0e265253049eb508b5a9ac8492550d158ca0c23e93b2c8b358f297) (k 6 13 0xa7a4e9ac0480c242d6ae9da368f86f32cb311d3571a9aa128fa0cba55cc6a6b430f65dc6d1f4b84ed064bd5c20eaf7f2676745c9e2cca9c7c355073b59c9dc5cd64ed6757c489a31f424f319))))))
(br 172 (br 53 (k 3 5 0x1193750d4aca7a1e87) (br 67 (k 5 16 0x1412a2b38c4a8a9ad748157e56a9933a792e55e765cd4f8dc64dd4b44966695a030f) (k 5 13 0x2fa609aab68d58e95d94a7696a371937487a32a69bb011bb0d))) (k 4 8 0xb54052b57c9984bd5e76afc64dd4b50f))))))
(br 139
(br 140
(br 95
(br 93 (k 4 7 0x41d252b4c108da0a6a11a3d2913a56916d5) (br 157 (k 5 8 0x5b95a9d62c458d75314656d14518d66095c3050635916d5) (k 6 15 0x1a2d53048f2dc0b76aa52a2a0c5f23c966656d2448fb5a8d8354c2da4c9295a52e0e345aa6b16e47a861d926a9b0616ebd18329182d5b58a1dac6bd598f5af3623c54adc50b045096e4eb57168b)))
(br 81
(br 188 (k 6 16 0x62d2c68996449326c9225396e1f46d4b58262a0c6295a5d91c8ea52274c54196c6aa3a0b7408e248b04993149d41994659070f23a304b76a932a1) (br 56 (k 6 12 0x2be8e8d1a4750d12a4af3068e4996f1d152990bb5f4ad4e8a1274a95f4bb478a1d2d0fa2cd44e91ea514b6596e15a8ed2cbba182b4db4b2ee4b29) (k 6 15 0xa52a4cb2b4b7a5a3e9da7ea3b546aa3cb096e6aa4b2923a52a6ab09aa9485095ad54a4b7a51423291a2048f224990d23aa856a53840942b5658a1628d5568a15b89323c83295769d)))
(br 137
(br 93 (k 5 7 0x929336593354daa1ab394975e6f28e9da7e5b20e929826a8c1a9b3683) (k 6 11 0x52c7b0a15a94a9f3142da76c129c3d93a35abc4891a27e5b52c339bd1e274a73d8b53b89f96c35d2d3e0cc1f5e471133389bd5ecb07f2755a5785b4ed8293))
(br 158 (br 53 (k 4 6 0x28a949aa4524a9c9aa68de4949aa5b) (br 39 (k 5 12 0x949aa1793a8b14c6596c6316b5395e4f8b67316e579ec6095e53a0cbb) (br 32 (k 4 8 0x60a7292a2c6acec7b21e6e8c14e4d53cb2cbb) (br 25 (k 5 10 0x22c631cc4ea0c5b1ec22c9d16f179b1aa13b4341cd52eb2d3b1babb) (k 6 12 0xb64ea0c2d8d116f4a1793ab528aa9b74ba93256982204a5a3c2f63c9d16caca3b458391d9c880d2d1f6a9e4a2a5214e6e9e53a23b454a4b625))))) (br 165 (br 60 (k 6 12 0x294cb3053e8319656a72a1a9c2d67723c4320d969d8f625adc4e6da6eaba8e9538f8a72de764e65a94a2c5b98293) (k 6 14 0x16a8f16a5e9225394a568ee32eb52f49129ca54793e57b2c7b132629225294e57a0c4595e2be7293)) (k 4 4 0x132cb0b6c112dc3ae707))))))
(br 135
(k 6 13 0x45d4c9d6c8b3b46c5d2d632a35b54e5250e621ac519eda325162dd1453564a9d8b1355459a8c527b3554d2794a6301)
(br 110
(k 6 14 0xbb46cad1318d88997e58aa4631c47f263432832792865a3d1b8ab6413e57c4c796593554e0e2ecbf29ca5b2e370108eb2cc4ab25fa2c83a4d52226cb2fcad2825fc6e4e11ebd2351d41d1b2758b09)
(br 150
(k 5 9 0x2a6564bf4f636a2cc49ca9e8fa628d8b14e4d52664ad12369c9aa68c5529)
(br 95
(br 165
(br 69 (k 5 12 0x24a389124a94246a6ad9454929256cca483c249aaa20dd5301) (k 6 13 0x4d4c52da3c2dc9618a5b96ed6a988d4fcc52de76830a92dc9616e5489725406d65cf061daa649509406367308eaa48d4d4c5519ac398861b87123ac524ab72da76294d693))
(br 180 (k 5 12 0x4edb26889234a73254a5154245b94d46aa3012a29ea629a8a93450194a2a3561355) (br 185 (k 4 5 0x93c06d68b282a1a0f1b) (br 190 (k 5 12 0x28a9ea6b01455291ab0908e95a5eb6539929a28a92594a122dcd50b4a34f60341) (br 195 (k 5 9 0x27a98a6b011a280a67294548dc2422eb6359433552954d76bda76286a32ee3741) (br 200 (k 5 8 0x1aa9ac04d14a51542494b16cd9094feb6bd8b74d63741) (br 205 (k 4 6 0x4a5154242f78f4088b424835b94b41) (br 210 (k 5 8 0x1ab01203294546ac2480a4a9d9aaa9a5254c735ecbda8e3741) (k 6 10 0x9ac04d12025eca494c2515125405764cd3fadaf627a6ac953124e6ac05159d87f1ac6f1dc9aa2c7313f4ef06bda8e37412665ad534cc6e9d91f4cd9f27a4faf)))))))))
(br 160 (br 70 (k 5 8 0x12a1327151c052912992c74aa8fa56c246c909495015182daec7b20d62a1) (br 65 (k 5 11 0x1314a501425274d428d1e16e3fa4f4d58c71a98bd4768a6a93aa1) (br 60 (k 4 8 0x11d4f48ecc498d0d274a4a1c549ea9b01) (k 6 11 0x142a31dcbb27c931018d8d665917731015189545884a0247a8c8b24cb150d2c16ab72036d22a80dec80a4aa5cd5515197b49c7f4ecd65b12a58892a02b15d9266f)))) (br 165 (k 6 10 0x11e41c7672d10b13148d116519a2a91a3434d64b2923a9a9298f94d41e7a31627091254f686bd89f32ca723c35a2e6a6288b5489aa528d4f54701) (k 5 8 0x4e51f5146ac2480a7260cd484cc44f55d2f6032912951a2725))))))))
(br 148
(br 135
(br 101
(br 181 (k 6 9 0x12704765cd74b1596096755d5b47e02a3182808d62a4c1405463428f93a8d1ed4e52d2b4bc4c5498a5ba4e8a9b295) (k 6 10 0x6b254a344d1f159318f73f232a8941af96e14725d9d2c5296f146b218aa8a3325232b7a4f5d23293d071f9b2b21ed9ba5a277736733))
(br 146
(br 149 (k 5 10 0x955b8a63dad45fe450d1591f5455ab2286a8cd988b234b53db36b321a6c98293) (br 173 (k 5 7 0x16b296b7336b5aa6c511a22d6a86d7c66c931ee97972b351) (br 69 (k 6 13 0x40a8cb71ed6ae98b73047bd387b2df234b0c5ade9753043adc7ba59cd0d0a32550659b76d7b462571733) (br 61 (k 6 15 0x47d59191312b7aaab50de53f4c2e96bbb6bd6747d06465513595f47d674b11918335546964d53ddda3f13146299679b) (k 5 9 0x51dac330bf2aea0ad5464b106930b725acd5314e4c85167f6b18c9aa3aacd4d46364c1499666b)))))
(br 106 (k 6 11 0x16e44d5258c35150bf388bd2949d1e48926591418d189c64b5ab62c2bfcf56b44e764f535a5a9b01) (br 166 (k 5 11 0x1ac8aa1a6ca028b4acb3162809ec49a565ba648ea2a80a8c28e1aad) (br 86 (k 2 3 0x498f6c1) (br 96 (br 181 (k 4 6 0x17d59515113b0c34b3962accb4bd) (k 6 13 0xa5a579b07652d594590d224b73b2ae4b10d404235cd16ad8a7532566309a8573b54c63519ac5397945b7ecab0ea09ec4f55944e76d58f65e59550533a595955eb6830bd1a6f299a8293)) (k 5 8 0x162acdad3f2324057f9e9194c6b33b2761633b4fe7b5b0f658a7b2b1915fd498ca2b4b)))))))
(br 95
(br 147
(k 6 9 0x60a2c6a982bb25a8ed6c4b5194588b59c6c8c95a8de6c6aa9a9c982cdab65ad575dd7c20e328ea1b3b)
(br 143
(k 6 11 0x10111d45b048ed0c4f9625d95216c6b2a74b126bb51c940cd53295471b0bb1829392a1a8cab48ca6a4d64ad5157b5a86b1b5657eb624cb1a336ba595b9588b8d847552519264ea2ea6b7)
(br 175
(k 6 13 0x4f58b4044f64a494b5225914f69284cacc5d4c9ea0224c25a8cb395d2ca5a56b9ccc5fd498ca7a4564a5de3b4324a2af258e8bba1a7a24a5dcac92d6c2ee4b3d8493b1672b2ee32809674ae1b3f)
(br 179 (k 6 12 0x8698a5fd01496333b13b526326286649892ced494af66a894ba9ccc9daa74306ac6509b58a5daf3631492c66773f) (br 183 (br 171 (k 6 12 0x4ed334ad4324aa494bbfa031912b8caa39b2a699a8791276b596b27e3286df44ae96a9aa29da66a1a9b695cc9da4a86a3299a86a8d0495a66a2a86436ef55) (k 4 10 0x12b1b25aa1295d2ca5da4bb5cc5ba32a8d052d)) (br 187 (k 5 10 0x1195042cca395b36b5d2d5304ba5aaa0974b4ae33432973b2d632f253594b9d851c654b959773f) (br 191 (k 6 10 0x2328e892a036b84a2b4b2ed2d11b8c8baa4b1927b1b56676b980ae36455354f7173ba593b50cbb1acaec6d4b5cea757) (br 195 (k 5 10 0x63c92a02c5ceda356d734ccada76a9d0c46eb6b9ad65af36a9a773f) (br 199 (k 5 10 0x27a4ab4692c6d5b135a5a332b14198a96aaab74316ea8849a023720da35ae96495018ca5b3f) (k 6 14 0x17368d19b5919cd9665db171b2375b23258cad4311971ed6abb36cbcfc17d50555cbb36a1c950156eaf3b))))))))))
(br 140
(br 137
(k 5 8 0x304a1b2c5a9765ad51659aa4ee874705b32c9712e5dcec3792f7da3c6d25)
(br 147
(k 4 6 0x99404d530480a92659062bea4c7cf33d)
(br 143
(k 5 8 0x25d7354d5f1966aa8628f1b35543a28d15751d516634b0d1a2ad632e633d)
(br 163
(k 6 12 0xd55fcc3c6c1ad01609aa5ac6b6588b2ccbfcee374b2569d8cb40696b595952636872fe8d91b2dd5103bbf96680cec4067695a5e96a350c525455663637ae64b6863ccf430501b0a8767)
(br 175 (k 6 11 0x25d5d165475454eeaf4b59c12babd2eeea294b5fd499dab23554916b25b3a8cb0892ac2b5cfd334ae964ed3320573ac839c96ce872b2406773d) (br 179 (k 6 10 0x2defe809aa16eac946b592cec4ed46a5d0c92cac0b753c94d5a5825ca2a36246b4f54bb58a4a02d5496773f) (br 158 (k 5 8 0x131169808b527e4a2ec8328c79bfcec98ad34329654d4b4b8f33f) (br 81 (br 183 (k 4 10 0x9de351a569538e8f296d2ca1a76aca0d73) (br 165 (k 5 10 0x9592e9314f3f1255752d9fdac50d334fd97bbecc4ad7f4feef9b2d7a71259fa675315a8ea5b3b) (k 6 12 0x2e6471e4c38593c959b996c2ee7e998abe1d779da0c46d3b4aeeea9ae6ebb92972a64ee6bad0b65dd064be7c4192ed3b364d6a791))) (br 67 (k 6 10 0x1970cb6eda362e374b4cc18f0aeaf77a5824e97575cede4fed72b0c5d2eaebbade95cec95a669daa635ecbd2eee23b4b5cd3f20edf75) (k 6 14 0xcbafe56a3b3b24a599968dcfcabcaca588eb04d523b612aa8aa8a5692bae8c13563b4bab96105fab96641ade55d6fd18a9d5d974b4075a16c9d5bc4755d45d2f3e52cbed5f223048eabb4b406ea79))))))))))
(br 90 (br 150 (k 5 8 0x13d59cbbade9daceafc4c8096260996b0c343163f1d) (br 160 (k 6 13 0x2ddadc4c349ea4b1b4cc8ea1259e1b3f21a9ea0284a3747266ba947a5989436ae51e7ba547c86a1280a4a52d3d8fd7c8eabe92a3f431624aa3b27) (br 175 (k 5 10 0x4351f49484d5c2a6cdd164a4f5474cc65cad0184a765253d16e37ab3258e8cb51e274b) (br 180 (k 5 10 0x8ed2c8361c4ad1351d1f40696c52965b91d9fe244ae96a3a268fcd543) (k 6 14 0x13d5650159c1333d84c9c989935f6029dacf1311380c7c93c352508de5d3592a66496862ef1d66e56316024ad338483153592a0298c249dc767e2dd4344ece475352de8e202c52a4b5d0e3f4b))))) (k 5 11 0x52d3d59cb592eb7a76b3abf131aa2a4c1659699cc343463f1d2b289c5444d4b4f63e83)))))
(br 142
(br 140
(br 106
(br 80 (k 5 9 0x97146b3a97471965195443cf42fa92389062a92e7912b2a8d1a3c4c2fa9a95516bf) (br 96 (k 4 8 0x1524496c2feda92a2641e3c44a1c5fa2671) (k 6 13 0x2264b90e5196a5797e9d0b210eb324e9625d1695a94518d1194611c5766597a578651c56a990bf4e8a34cc24328b525da2b8ac244ce2a8aa444cbf38aa289)))
(br 134 (k 5 10 0x4ec7b2ecba97e9eb0493976d58f6bd8bf9dce45d95151d3d9dc1c60cac9eab2cb) (br 57 (k 6 12 0x143585450c15f9073048f3c8c143a2c5b1534e561516966b28aa9ac2609ec4fd2792e6c3d8b635a0e60a877b08730a6238a12449b254d82cb) (br 78 (br 101 (k 3 5 0xe299226a1364a9) (k 6 12 0x8744d3d0c52d53262d459c931366ea16b392fcc52eeaeb0a8c51a3c3d9615f4b6c58d94c4a7d1e7621d16344a52a577072ba4b942548a92d4bd6cc945f85d9c5321c5316c942b7)) (br 71 (br 183 (k 5 9 0x1252dc5ba0ea1a8fa52a6c1eec5de3c5ba4b791465d8f687) (br 176 (k 5 9 0x53d954241d4c55190f4728f790a12a489184e2bc8512a49f43ccc2893351) (k 6 11 0x141544d114643a2637933a58cb41f36bd939304b750d251ad7753151c7b064fd1327f4349d07a9e2c2dd96cd8f6bd8c15da577d))) (k 5 11 0x19692aa65ba845a912849526cb62716449296f511b2548f34124a5b96ad1))))))
(br 132
(k 6 14 0x8fd6c83aec51ac2869ab2b0932dcd56896218a548dea3ab25bb457111f41d06b15a9592a449afd434b20e8f883a3ea19e858ad61b41125b88d92f6a22a4b51c4d9a0857d2cc246d42dd)
(br 108
(br 135 (k 4 5 0x8b92a74cb20e929970d) (br 110 (k 6 10 0x20e659cc83a4a2d5961c4612c73216c871c7160b11790f531c6fa0df2541ede8f24a1bcbfa0ae24d6d252cbfa4892cd4a553e631b162a8a630d) (br 160 (k 6 9 0x17f531f4988d12d64b6f0b12dca92353a276a6a12e6239434d696378f24686f2dd355fc6c958a12fe4b45) (k 6 13 0xcb3b13a86cac47aec237315baa215398ab2b529f494f4899a9515f5691392cda25891b54e62b5548d108fce55968ad45acc51a5152e234b116e54ad5434b))))
(br 104 (br 135 (k 4 9 0x13b08b54932b7174a50a0a6725a5d644ed2531) (br 150 (k 5 9 0xa18b583a728fa26d51aa44d59a8a934514783a869caa698a3c83aa641d49b7a2a93a8f1b) (br 160 (k 6 11 0xa32cca4e443549d8fdec579834f24b390e63d89d51966b521a8313a5aa34578a95aa5c30451adca5549259c8b528d57a489990d611deb2bf) (k 6 10 0x4f4a52dca19ab3956441aa62ce364ecc462a8660d539cab246d5398aa209d516bab992f4927aa5ab6a8d64ada7686ce6bebf)))) (br 152 (k 6 11 0xa751b062eea68f16a4b97e87a7487c34519665f9ba96c6ca08bf50847ad569b78a6d4e5a4f44f543411255054f45976bf4b63687a1ac1) (k 5 11 0x29f1b43447d51928b59ea1a47d2b49441d4f49e7a30a2b1b50d0420ea147e8262cb42de1b0f))))))
(br 132 (k 5 8 0xb115a58afc8925d01504408a31c6825f91244cbd2660319) (br 128 (k 6 10 0x47cbf43c5aa1f1352c24f075853d8797e9cc951508d608b553d1228d132fd424c913be843d2d132fd7a2845aa9e8916d2973218a04992ce7b19) (br 88 (k 0 0 0x0) (br 138 (k 5 12 0x104a55644190e38b0666284cba0c65511a50fa2c8e2a18cd248ca26a495b391418ca7256aa491) (br 150 (k 3 4 0x5fa26a114ac1) (br 140 (br 96 (k 5 8 0x1f43885b1c512b2a357d2f4c093f5a6b21f4812854a2f27d0b6db3d) (k 6 10 0x27a991842b552810a98997e7108b26502b0a2445a66a388927425518a3ba91b4ceb29e88ddbd5f24b3f146992be9fccc3d92651d1e2622c2fa8d7ea1)) (k 2 3 0x51d04bf))))))))))))))
  · exact (br 128
(br 106
(br 89 (k 6 14 0x16a0c853391233e8ea46c641f4756991942c89b4c8d878d3234da5196a990921348d509648c8a51b446a9a36d15326112369923509a4348b244e321a646c3c6d28a52ad532710a35a906d1) (br 101 (k 6 11 0x123a7acea5a32ac9ac8ba8c5a93d8ca1ca4a728c92943e5eac91a43c9c4a54b5a9355a52987917445295e63313) (br 104 (k 5 11 0x1679da868349c49e574f17c772daae95aa6c1c93a1f1f23297a1f13) (br 74 (k 5 9 0x41d1310b69917452270f1fc89a8c910d22094a34c8d4c922ad) (br 80 (k 6 13 0x9711cb727625e9e51d2735cac5f06b2c6567708ba8b3d5754d27693ab52f3592f43963071391a68a4ca323dac669a4f1f045d066b24e41a567b28c8caae6a20f359d8a32ad0d88a5f13) (k 5 9 0x4648728c8d104a511a699a444e5234a44899762529dc4da699))))))
(br 134
(br 145 (k 3 4 0xb32574f4ed27) (br 133 (k 4 6 0x4b96f412aca2a772d23ed3) (br 148 (k 5 10 0x30ebcabaa6a4b0f2ac14ab51247f43e4e44e772d34c2c66341) (k 6 11 0x294b143cb52cb2d15f25c832d46faae5a4bd2d2f65ac9d316e9a7110a7a78a72beb6d165e524a92c6634115b96a9eaaabea38a72ce4e2be87cad1321ea72cd272de5f3b))))
(br 85
(br 101 (k 6 12 0x24a96a53454c4bea5aa6b16534dda2887d8d0b938dd98cbc42c55616548ff4f253312534535cf48d14d0bd8927e2245e6a1a327233179492928f635365f1305e6fa16a3) (br 137 (k 5 8 0xd10c85ea6c4427c8d2c54245d8b351322290fa6cbc305a329) (br 131 (k 6 9 0x4c4bca9a284dd58898d352a34dbf1116262cd44ed31a689f104b1bc8c54f48b231a2628c53769b2f) (k 6 10 0x48e76a2d1d2722e98a8a1388e938d12856e8312e939113042711cdf49d074f0b1508d64aa9e689ba77))))
(br 148
(br 137
(k 6 10 0x31445d5fa198b4b0cb2ee4f2d13b9692d65976970d4acf4b8b8cb3064e50e8f19096dad9661e5ea6c3c2ec6b5692a37d8a37d4ed3)
(br 157 (k 5 10 0x11934c48e7e9ea8e87a5f2b1114952737d2fb3acc59d2537d3d59d6c8ca1743) (br 147 (k 5 9 0x8b2228cd0d5b03dd9d5988a8697acc87a5eac91a4451948d0ecb196a19631f) (br 172 (k 4 6 0x5753d26b0f464d316731) (br 177 (k 5 9 0x52c46a552f2c53d11743e9650d25444b74a92d43e5e9e96345) (br 187 (k 5 12 0x8bc3cb51a651d0fa5939495112dd2a52d0f5194b57d5525d4143cd3536ea4b50f9796345) (br 192 (k 4 7 0x34d230735694a628a52355229d6345) (br 162 (k 6 12 0x11f5fd6f22e87d9d470d3b3a1ca19479ca225ba5445d47a5a5a59e1ea30ad5a92e87840a55a6a6dd429cd38ba8e87cf42b52d4f56a87cbc4f52d539a2b1) (k 5 8 0x16e9ac3d5516ea1d04d30c5574d3b396e8ba8f23)))))))))
(br 145
(k 0 0 0x0)
(br 57
(br 162 (k 6 12 0x47d13494ac966a6a4aa0c3c5699626563254a75a8a52d5ba1ac95549a2374d158c5c4494a469324a9662249956952629630b0cb162838791943d2e4b4ad5a8872c5a711) (k 4 5 0x51a267d1528cdb4629a359))
(br 162
(br 43
(k 5 10 0x2265da5d274954b43c5a9ba4ba1e69c5c146812a5965998b0b0a321d968996711)
(br 36
(br 136 (k 5 9 0xa91a22d65a7d2fa1d0f419487549a258db45ad74969b54d) (k 6 12 0x4a94611a6e9a4995653997d0445976504dd43e2eb10a137552a4ab29c94134cdd1471943e2f351324a94e5994b2ce6a4d46923542aca9a5498a29d630b))
(br 29
(k 6 9 0x14142d591324495335216b10d14c8d334963110d33488744c8a28cf6589392c4229637937d4d8b8c52b4cb85854ab24cc3c4ccb65e81)
(br 22 (k 6 10 0x88ab268a65795a488d2488a6b192a42b5115a9a64d5118c88ca2230ab4d11a2b1348d314236ad4d14c95281) (br 15 (k 6 12 0xb15654d152ccaf24bd32aca728cd048996644e2f3b292aca721471943e2f3525ea5a7a45ca72dd46589670b16a1a4992a65a1524acb58d0e8b1b6abaa692d3689528d2f09f40a5f135696711) (br 8 (k 6 9 0x564aca329cd0489cd4ac9593756f4ca9254a732f1194e55ace854c66da272ad344b1ae8691944d63258a72a4db4da4665b11) (br 1 (k 5 10 0x25cb749ca0aaa8c92e6e9a687c5c1acb3a5ab24a94689963110dd54ab2a4a732f) (br 183 (k 5 7 0xd32d4dd4649696a29da71119659c2caca925a9bb2f) (br 225 (k 6 10 0x49cbaa969e8a731562acc2d3b0b18bcd42c481227320a95092e5aa0489b4ab32f1a61a6ad549322a52d5a73249d2d8cab311) (br 64 (k 6 13 0x10f4b4b157d5925b4d196254a32c62f4124f474ec2654689963351254c52da5b06baab22854641cbb29d2a27c7b899631115a128da18aa2ccab24c9522661e089568529ece5592656a2665b2f) (k 5 8 0x25f415645da5eb10b74c9528ccd49aab258c2c628d1bea5aaea9a464a92655a464db11)))))))))))
(k 6 13 0x9593ac67d24454a1e8cdb468d644bd19a18be358eebf8d3a7ab659d3d4be5683cec88a5e5d92a2d4a9659a313))))))))
(br 110
(br 136
(br 134
(k 6 11 0x1274649d02cce549224ea529395a44ad6d3334a8441513a1933939058c98ac90d31fcf64e4c93890729d46b115f3f893c74a538a3299)
(br 176
(br 57 (k 4 4 0x344b11925895947532ab) (br 50 (k 5 8 0x2ccc50f67d4c4244b164ab21fcd3315128c932ab) (br 43 (k 4 6 0x262cb34cb32ec8b92e44cd63ba56ab) (k 6 12 0x1792743fa665190f28c7f3153ac911353d1d44da493a3b4913b5909d3f9a638a646492a4c98a324611c4892653b1911348b52466daaca62227274ac35997471971724e626a299a8eaec1cae9dd5649))))
(br 183 (br 57 (k 4 8 0x4c8e244b2cd12c47b14f93a864bd274760eab) (br 50 (k 4 7 0x9318a7b20a89b2c27491649a237d6234d32ab) (br 43 (k 4 7 0x51b2d3b1ecd3266bb06b938ee53e2eab) (br 36 (k 5 11 0x2847f31906cb28d3b1a27b34c99aec32c2793b0e44d4f32e8e3b94f8b897c4c97c74a6c9e0eab) (k 6 9 0x12b0763fb4c83a4c3ba868394e7b2324cc954164e20e9e89b2c18666bb06b09e4ec391349d4f23244b2e8e3b91953e2e16297c4c48d2f649bea6c74a6c9e0eab))))) (br 190 (br 57 (k 4 7 0x34a74bd0a34ea64712c4d1) (k 6 11 0x1a489946c91c48ca0a56a448990e51a64d120eb1132589a24888bd75059984cc1d191dc97a88a7a3b074ae2aab14f34519ae919c48b18292e0fecb1dd56571923893268962264b1315514555665)) (k 4 6 0x117133270df534aa358a3506bb07)))))
(br 140
(br 130 (k 5 10 0xa5286cea72b48fe56aa4a8ac25195a89244255966f95ad1) (br 139 (k 5 7 0xa092268d14a2b24688f664932254836faac6492a9d) (br 154 (k 3 4 0x14f51531131399571d) (br 142 (br 134 (k 3 3 0x28c4ca5559) (k 6 16 0xa95040e6a2268c2d1053b4461505534c8b28c2992347d64828d451232d5232c7bd39cc39e642668a5291a6287d2959221d5248df4519be514bb83dbc264e7610a36489ec1ccb20dbeab)) (k 5 9 0x132346b25e9929dc1c4f60e9cd1c8395a9ca636715a59a7327)))))
(br 104 (br 78 (k 3 5 0x91c953145517) (br 134 (k 5 13 0x16221cb14cd4458aa49cd65274bd3114697d0493cec93c8c6594705) (br 85 (k 5 10 0x1070b1226914ce3a8a8cb82aa4359063b895a5f1d83a2641e4a8ba0a7f20a9292b44d3327) (k 6 15 0x93c753b0a9152a4a64b18ea77511798ed052345c2a5332d4c42827128a99aa47f49e3a919cc568b7b2ca337ce6b0c148ba4715)))) (br 100 (br 130 (k 4 7 0x10d2ac8683fa7662cb0ff4907f4ea14a3) (br 134 (k 5 12 0x4e4456724e6c2b891538cbcb1564979bf310afd154f97963411333b28323) (k 6 10 0x49d3b125558e71d2462ae3b411418ecd420eab8ece447e5e91a3b311434ad3144d5355a8b2d26241c774ad3144d562632f45d3b15))) (k 2 2 0x14ea3)))))
(br 104
(br 130
(br 137 (br 140 (k 4 7 0x16515d1d25693b5493ca437992ab24f53) (br 147 (k 4 9 0x2be8792ecb20c930ca11b5eb6b06bb2ad2b) (k 6 10 0x51d172d6a5a52889114a56d35a567104a6f95a6a843d9c559434745c92284ab998ab3561e2ad22a9176958b15591132cadb38abcb8ae3b8a965d0e2ae2e7f))) (br 143 (br 152 (k 3 6 0x15a3ea3a97ca561) (k 6 12 0x16e60ca4349528cb54549130d1aaa6917a18c95bac26255f54543948a91a6822a68bd0e33450cb9494329b51a2885ca4c9516c251693631435368a40ac2465aa86d3c325295852b505196594f27)) (br 149 (k 6 12 0x57d2f43ca19528cd9c3195232e3297232a712225caba18ab3f865d14c14c5434454b8cabf4725e8eabe8791d59c88e5c4a5498ecbd5f43d062fadc2a622aca32b09562b68a465ab27) (br 140 (k 6 10 0x19725d3145c50e8e4762ecb083a1943b98be37c9c8ba4f6724e49d3165d3c569826fa22a71be88a1a2a4a3285aab3) (k 6 14 0x11d56488ab2a8a468eb2c19254c45614a5972724eb329d4f11728a224a125d569488586aa5964190d59821e6f2ae8e43b2cfe252b992921929b090acb19653b04ad93894992cb17d6f31)))))
(br 140
(br 137
(br 148 (k 5 13 0xa8ad24f5256251d35696a9ab6546671751c6a8a9d9d9761e4b0f1ab27) (br 136 (k 6 12 0x31ad098b1d5948eaac2629fa7637a73455f5253d8b7d753125d7d8ea742b53a509791d49d5952b418a3a7556d5) (k 6 10 0x3d947328ae495394ed074e8df30507b78cb2744351432d2ea62770751c2f5e5571d20e20ccb2ecab8ba8e10655c5e76d5)))
(br 158
(k 6 13 0x2ea1a3a9024e54a6aad45119652aa6a291d48e1a4085167eafa4f43494df9482562e2396e8ad0cb36aa0c2762e858a1b549d8ea84205965d9065390d354d643a5c5ba4e4a51d274df1bd963ba16ab)
(br 81
(br 143 (k 4 6 0x2871d5d4baa2e85ddc64d3d31) (br 165 (k 5 12 0x12b32e3a264f69d20491a3aa7a5665aad0b23a476629dca494e2c8399753166d5) (br 44 (k 6 12 0x45d290d71d21b312168ba46222a72dd1741e3a45d079d8529751130663592b251d1741c5f8e91741e9f9f09dc753183907a78839588b539676712b24e3a2a2609231dac835c76eb91) (br 186 (k 6 14 0x4ac20e816253a98929354a556915b6aba575318e898c756d2b403770a2dde3a6aa161bd0732ca78be8c56a1a2566f8eadaacee49895a32d074acdf8d) (br 200 (k 5 7 0x17795ab71d099144c12463b592eea9a8e51e528ba4745) (br 198 (k 5 7 0x4a4d51ab5914e8ba9e2760e2cd0724aa7b3853d9f3e6f) (k 6 10 0x14332ca741d1714e8be7c54e3a9494329e2e45d114a488d1531ac8a741d171078ea6359cfddc92855a571dbb951b6892a0f1dac95998ee4838d6539666a94314c6b29e2e53d4141d474ed0b45eb3a3)))))))
(br 74
(br 172 (k 6 12 0x5e439be8593b2b0de5317c7725a13a6fd0c88de63a98b2c4749da098b4c6da48c1c2853165926a7) (br 179 (k 5 10 0xad355a5274df0df419165586aaad3a5dc1c8ea4694cac49c7ca7) (br 200 (k 5 9 0x2b55d2bb4b5b49493aa5a3e3eaf262c7462a3f27) (br 207 (k 5 12 0x1bf455693a96ada52e3a98b2c6aa528b196a7a0e95aacbb) (br 165 (k 6 12 0x41ab47d5752d0b724d07446868f98b1d23b6d2822ae3a85895d157b5a5336ad3c276528ecc420e0f3b) (k 6 11 0x2dab2c455d16b0b286bca631d286ada5653ca4b69798eee48e8a794e344c59695a0e539bc8ba171f))))))
(br 172
(k 5 10 0x4a58b5155335453cdf4189a929971dc6aaa74f65911264c137d2553911355255993b48e0e87)
(br 186 (k 5 11 0x8f94f1d14f1128a11fa2a1e6b8ea7698882475314ec9e4c4bb4b) (br 200 (k 5 9 0x92c752948c43a5a4eaba294992449d8e945b685aa2ad523a85aac9da784ec74bb4b) (br 46 (k 4 6 0x20c7b0ab2763a98a774b) (br 165 (br 32 (k 3 5 0x13b1f54f4c49d) (br 39 (k 4 7 0x28e8f92b47d0f45117a2db53118b2760f3b) (br 18 (k 5 8 0xa093ad52a66a90f1d5b445daa859075ad2342d0f4f20e59ced31) (k 6 13 0x514a55b50b53d3110fcba922fc7421d2b6aa468b8a9ae2aea72a89ae3ab6923475412050b23a85aac9da790753cb39da63ad0e624bad9494f4edaa32d56274d54a50e33)))) (k 4 7 0x458f65dc1c94acd1f0f6a7))))))))))
(br 134
(br 145 (k 5 10 0x831524c562c1ab22dcc5518a2a9f4197c1c9e9312165e51b2c9ea5eb32f6a8a531f) (br 135 (k 6 10 0x3253d56464d949fa7b1d4eca29074963a9dd0454af2ac9135125eb4b545b9962a4c549cb797a4b29) (br 100 (br 133 (k 2 3 0xb11aca3) (br 142 (k 5 11 0x4a5b9664a9625815e4a392e93a536156458ce42dd6341) (k 6 16 0x11349c96a4aa68bb9635fa2b36c8b0ebe8a7b732f28c97c4ed2aac45591625865ea6cc45496ea18a998ab34112f556222672f60e82aca633b0b193a6329))) (k 6 13 0x445291665d8b7544a94a50bb99594f4a32c6be2c53d4a50b3795925f394a5064b85ba8d3d2c557412821975f162bcaca6f2724e53350a0c6faac2653951569368891296a97888b4a5cab94a172d))))
(br 138
(br 137 (k 4 7 0x13ab0a629cc74d525a57c97b161f29) (k 6 9 0x91cac5396648e574f29e95cf4a093b9692f44592b1a1f0716196a5e9c8c94a6569ec7491ac6879931f11150517475564bea62222e962a9b089750d413265331))
(br 136
(br 137 (k 6 9 0x11d5f52928e9d15f25e8a50d275e533558a96a92f37d1794cb48bafeb7a0eaf873204a392eab23a9d4a58a25cd538850957454cd534b) (br 131 (k 6 10 0xde419425a94b48cb5b793b314a9bea744194127542525395ad145192a1be954948358862a765eab2b249d5548e922ad52d5) (br 149 (k 5 11 0x1066492ea5a1e9189743efa9d1395ba1654a1e93b54a38ae4ba4e5b92741aacaea4a98a9b29) (k 6 12 0x4eb156d53d2742c4ce4e5496e85a522745d12997c9cb798b2c4ea5298acc53a4e20cb729d27b792729f2ec6927ada162b55f4ecc94fe52274a5aaca5a5f454a66343))))
(br 148
(br 142 (k 6 14 0x11316251a8a4890e2dcda2dd0b5ad2cafa269e8c995a62831929726295a26ab0b1649064b957411aa9895f42cc52de4a97c3c8ba1e244b5092c943e3f2d) (k 5 11 0x534ad57465a828f8c5204b78795664a4745263590a93161e64c4d3b))
(br 150 (k 6 12 0x272b135465a972f22f414ec5babe62c8c2ae4f0b2726a8a6982526c2a0a72ab2f2a09522c932d5839453253921e5ab563e264c150d4d1576150443906d5958c154d612a6b0996631d) (br 152 (k 5 7 0x14b43d2329b412b454a8241cb3918a5b24b51526496f41b089d2a54148ea71d) (br 156 (k 5 10 0x52c56d04c948c5155325ca135483aae9641e822a6a2c1d3d47e471d) (br 160 (k 6 11 0xd5304df5342a6469da4f0720f4916f66464d844192e5ab5657432464b96a64c7c152b15469a0a15499345354a8a8685aae3a0fec9524a94e89956c941438eb2d2b29cb39291d49e3f3d) (br 158 (k 4 5 0xd55354b24687d245590f5096a24ab0d26971d) (br 142 (br 145 (k 4 7 0x2f2b8ab30720eb316eb3caca99ab1f) (k 6 13 0x224a92ca85d244955639aa6494958c592d268abc94952d2b12ea5a755315cab1cec24ad1341eb2c923e2b68fadd0ba5ad4145a8acb2f147a4cee0e54d0b2ac5096e64d464a5149d3563f0f)) (k 5 7 0x324ad534d548c49daaaca9a14597a4685a759351)))))))))))))
(br 101
(br 96
(br 134 (br 137 (k 5 8 0x94c3c49c87c7e52c925298cb437e52549929cc149c9931d12f11) (br 147 (k 4 7 0x82a7a8f8b2b52aa8ca47332330f) (k 6 16 0x91a8243a0a774f4a8cac51d1f82c65072326491991a52888a8d1e0a3165f31232465078ee5483e2c29d6741e3b8114782a5e255054be3b7720a88882d45653163b6d25a8296a4bc4117505878db63))) (br 148 (br 147 (k 3 5 0x89a0a9ec651f) (br 142 (k 5 8 0x4c462c652503f2b232259322d14a648ecaf9527318aab) (k 6 12 0xe2911a48ca949298a8ce5464a23a913d8b93d5368e5753db3cc443d1789a3e8ce2c92a1e27b1751d6798e044d64a8fa3282ddc43e27631534be2759))) (br 85 (k 5 8 0x8c90f83a4e6b13192a0f2f24a88a328ea8c8ea2a8c89f4bd1d88c4c1947751c9749e3305) (k 6 10 0x4650b0893251998c146490b8ca2a22eafa4f192331f828ad27a93a9689c644c6330540893c652d4550554513524cb53))))
(br 100
(br 130
(k 6 9 0x9ccad6d227492931f12d5b51d3e91238cc4204da2863a1023fa84894ec64444654e94a5495d2333337d430d)
(br 137
(br 136 (k 5 11 0x1313e8ee4b98a4651d44aac439cc3168e988a92d52e9d29a96ca44b90f0d) (k 6 13 0x151435314b539454284914653a558e69c8ab98a1b1d09146455cc63b3521e47d4e544c550ece25f335ae8e93ca4476629491d27c9d26481073379291ce968d25e3317))
(br 81 (br 167 (k 5 9 0x44437d421fc674494e19c8741a7438a62839cc83848c5d478ca56ab21644a723291748e3281) (br 162 (k 5 10 0x32ae62991262c95314aca388fa9c875269645d5fbac650d) (br 172 (k 5 7 0x525434ad254a50d24a94a568a929585158c896925694e61b31) (k 6 12 0x5598d3f29492ca450c344648cdbd3a4ad19559024665286cc48ea222971d8ca1b8113592a5288a1aa1a338b2322762296953584508daab4a63b7723296a2a88a1a584ab4363b6d)))) (br 151 (br 134 (k 5 12 0x2851106547e822ca4e98a7714c6588a7295d14a28fec385d87a473132e538ca4e60f27) (k 6 13 0x2a28ec952b47ca9a8aa6ade8fa3b3107d35d053914192a3f2d11d92a3e4ae6293ca4a2b16a1a9e8ea564ae6224eab83c4515)) (br 165 (k 6 12 0x1311cc8153c8fd14a284a68a88c7632466622628eaac8183a3e6b25225b2547d1935904b3abe8fa2e47d314ae8a4f1318ea46889194c51f41cd65d) (k 5 7 0x93949afa5b1d21a83c4494c8c4ea8a86945919459a90d4965359))))))
(br 136
(br 84 (k 6 12 0xad4c51909d1f489245561aa7f22d4243c914ba548789d4ad0d4bcbc0fa48a55564352e4b53143507979744a89d55a324bc4c4ae624a4b32763229cdf49e1b05) (br 76 (k 5 9 0xb392913476323891d4a89544e1ab50b586956a125e4aa4e1fe26ad) (br 68 (k 4 6 0x9d2ac0f47d408c54e956a1) (br 64 (k 5 9 0x4e9a44e95b191aa27475314ab4c65686ce4948c52b4a344e3291) (br 80 (k 6 16 0x4153a86b54a53140f5aa56a1a4e9642b4c54e9136a95641c95a0f59868ab356f2436d26928a6aa1b3920a2895a5280eb1d1650eba92a89a0a2d0f49d2b5aa5595928c93a626fc161b19) (k 5 8 0x29a96ca4ad2942b56a4bb5418a491a5195aa744ea628c94aab))))))
(br 80
(br 130 (k 6 11 0x11a21cdf2d55a811172d57d575036147456a74b0a3e6fc34ab0aa6757d2353da29334353db6ab28ea2622c9ead64ed5) (br 133 (k 3 4 0x5654f21ca3) (k 6 14 0x28c52c4d59514349524698a5654b4f51328c41eb251a9689a7a876a9252d4a74ea1a55c746f8d551ab25651d2b696274df8989d3552b17046b551f67d494552a519454c51da58d54767b23)))
(br 152 (k 5 9 0x4bc9587a3555505232d6979bf0512e37d562751b19) (br 72 (k 5 7 0xcab51c489ab44ae1e918a0c95560b28992aab8c91aa9) (br 68 (k 5 10 0x274812c240ad4a504963a8294b29a88e24650540a72a9) (br 64 (k 4 7 0x4a8beb5294ad22697919828ab35919a0a72a9) (br 56 (k 5 9 0x12aa7a4e9ea26b52b4a504593e4e8ff1982a722c31922f0f4e52ea9) (k 6 11 0x952b456d448588e8fb0f1fe5221b0f4b5234148ea969ea262b60b19a8899d4672a912a208a25295a514274a28ff751054b4aa7a82c655341))))))))))
(br 98
(br 140 (br 100 (k 5 7 0xa2434ab509758889d48a8c518ab8390745c814a5bf13) (k 6 12 0x7b15a6b254a325255a1a4a49548c5721b111d6f24a50d6f8a9a1a46a2255d3d2b47e16c121e4b95634c972ae264aaa425513889134689d44e3aa1)) (br 136 (br 137 (k 6 11 0x15a399ac648e67b15c4495b2910769926814ac324f634e56afa74969a649d47afc343796a1bc51c5cb5359172d5336154f2f906ab) (k 6 9 0x2245353cad286a795aa713ab31593285d2c4954087b4e8a32c49555c1c2553a25cb749d0755a532b0a72cc9fa0d29968b3af8b3919a70d)) (br 96 (k 4 7 0x8120eab47498c3444e1eaa95696a4729) (br 148 (k 6 11 0x42c950d12b6fc4c44e2e53a8cb7087a5a4590aa7519136f8955bac4589465b95a9114e24725435336f95aa9) (k 6 13 0x1254750d089aae4a2763e13a9d9568fcbd2313a55ac31d98a5a157318a8a32dcb4a5a91cc51386b2428cb144d1d64a5a3262a11db4a26c94b61a3255339)))))
(br 85 (k 0 0 0x0) (br 89 (br 131 (k 6 13 0xa12765dc7427543232c28689695ad54349d50c44869433923a8687343622891428ea4613aa121e8ab4e229caa4286233109d88a442ed8b4ec8fcae5e46546c9) (br 100 (k 5 8 0x146889945195c29cf6359cc8290e898a3a4e53cbc50a23134c837a3ea70de8fd1d470d) (br 136 (k 6 11 0x15ca75f4f6959769d0d6549cc9392f4c95329142d5176698691150529489976529d49d508a1449192a5330d) (k 5 9 0x44c714144c94749daa1c49986c65412333106fc6532911356a93a9d850e8ed58e8df48e1aa1)))) (br 86 (br 134 (k 6 13 0x20a899a651c449d927466564a52d46541445053d92b1ed3b44d4628e16143331b5055db041ee0aada761ed1a4b976445a6a923299) (k 6 12 0xa113250c5c699065197723089d44615950234c44a0cbb4e8e6464a96ac4428eb2c4525a2aa7391112a53aa9cc4c1)) (k 6 9 0xc93042a4d63d9171912f989828ca22810d388a334511695883889271930f979a70d08d49d925487b8c9a69d)))))))))

theorem main : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1.H2 := by
  intro c p hlo hhi hc hp hq hsym hr hb
  have hpv : p = 115 := by omega
  subst hpv
  obtain ⟨F, hF, hmem⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl
  · exact use [(114, true), (123, false), (115, false), (116, false), (117, false), (118, false), (113, false), (124, false), (125, false), (112, false), (126, false), (127, false), (129, true), (97, false), (109, false), (103, true), (102, false), (107, true), (122, false), (121, false), (120, false), (119, false)] hsym (closedAll).1 (by decide) (by decide) hr hb (by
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
      · have hcell : c 130 = 0 := hmem (130, 0) (by decide)
        simp [hcell]
      · have hcell : c 98 = 1 := hmem (98, 1) (by decide)
        simp [hcell]
      · have hcell : c 110 = 1 := hmem (110, 1) (by decide)
        simp [hcell]
      · have hcell : c 104 = 0 := hmem (104, 0) (by decide)
        simp [hcell]
      · have hcell : c 103 = 1 := hmem (103, 1) (by decide)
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
  · exact use [(114, true), (123, false), (115, false), (116, false), (117, false), (118, false), (113, false), (124, false), (125, false), (112, false), (126, false), (127, false), (129, true), (97, false), (109, false), (103, true), (102, false), (107, false), (132, false), (87, true), (122, false), (121, false), (120, false), (119, false)] hsym (closedAll).2 (by decide) (by decide) hr hb (by
      intro q hq'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
      rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
      · have hcell : c 130 = 0 := hmem (130, 0) (by decide)
        simp [hcell]
      · have hcell : c 98 = 1 := hmem (98, 1) (by decide)
        simp [hcell]
      · have hcell : c 110 = 1 := hmem (110, 1) (by decide)
        simp [hcell]
      · have hcell : c 104 = 0 := hmem (104, 0) (by decide)
        simp [hcell]
      · have hcell : c 103 = 1 := hmem (103, 1) (by decide)
        simp [hcell]
      · have hcell : c 108 = 1 := hmem (108, 1) (by decide)
        simp [hcell]
      · have hcell : c 133 = 1 := hmem (133, 1) (by decide)
        simp [hcell]
      · have hcell : c 88 = 0 := hmem (88, 0) (by decide)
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

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2

theorem omaChildProof1 : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1.H2 := OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2.main

end

section

/-! Compacted lane-parallel no-fold `rejectFast` certificate for `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H4.R1.H4.R1.H2.R1.H4.R1.H4.R1.H4.R1.H3.R1.H1.R1.H3` (p = 115).
Adapted from merged/open W(3, 15) and W(3, 16) lane-parallel propagation and compaction
certificates by Michael Siebert, @para1lel, @bigdegenenergy, @jmillertasirio, and @wholien. -/

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3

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
    ClosedState 115 238 (0x1200040080000000000000000000000000, 0xfffb2842000000000000000000000000) ∧
    ClosedState 115 238 (0x200040080000000000000000000000000, 0x4210fffb2842008400000000000000000000) := by
  refine ⟨?_, ?_⟩
  · exact (br 131
(br 136
(br 106
(k 6 12 0x17e6996a8916a711f5615042764a54d54918a9aaa82cb0d90fe2dd0649a457e548812a43ca24b1698912c5564d5411124eafb495e56aad2462dd7ed1)
(br 162
(br 160 (k 4 9 0xa39b2b296799cc55b284c4ada69abe8ed8555) (br 170 (k 2 2 0x4e531) (br 105 (k 5 11 0x2290eb2cbd1755d232be89aae8be3497a475156c98aceadac347) (k 6 12 0x21edeb2cbd572d26cb2eadaca262c557c65add355a96d57d353c8b7418b73153557d9756d475089d5344c53b6f37d47595574b14951d5b5496d5256e2d4a162949494a1566a323))))
(br 85
(br 176 (k 6 13 0x12f51d3b53c5057f2715313282978dc2659250904a88c65b9a65b4cb6292cae8c95063a6fa9a5518aaaa621463aa748ede58f37cfa5f0dd6496a54a442dd4151a265065eaf) (br 190 (br 87 (k 3 6 0x374b52a4d12c4c5) (k 6 12 0x12f48d3317e3c963272a2b7a67132a299cec93a76898dc9a8b19393534e269d9045698a5a8dd649626892c6e9a23257937cfa550992d5926886f9f45d5349d5497c4ca924e96a568f240962549a273)) (br 204 (k 5 8 0x2c54114da5a466ea83335945057e89962979bf6f) (br 211 (k 4 8 0xa7495132622c58ac791e4c69abc9bf6f) (br 218 (k 5 8 0x15d1a6dd2b51d23a14abf44cb14e95d474dd649bf6f) (br 225 (k 5 7 0x55497a56abc9465c5453696919baa0ccc275628ea825065f6f) (k 6 11 0xa0cbc92adaaad4458a2b7918a68a636514da5a466ea83331620e699afc97c4cb14e941c78a59ac99922bf1e5132c5922c5655051da69bf6f)))))))
(br 176
(br 64 (k 3 6 0xbf344a1504a8b74d3) (br 57 (k 4 5 0x18add192aaa82315ba9d) (br 87 (k 2 2 0x55541) (br 50 (k 3 4 0x141244629529d13a87) (k 6 10 0xdd2fca1192aa8a11c6826e8792fc5b95247a1cbe9d071a09ba18add0babf47955375411ba5fa3c5a912826489d5057e698ec6ea823754116e874e924899465f95f438d95753121d3a57)))))
(br 183
(br 64 (k 5 8 0x14126636a82a1282b53742d55a929555094e689ba8f) (br 57 (k 5 10 0xa08f24196a6eb2c931628b1ba7b106bdab634ed6318bf49896374f68f) (br 50 (k 4 9 0xcb29c7b322918ba5a8963da4c8b07b699168f) (br 43 (k 4 8 0x6986e6b12c7b22cbb0a7658f6459769d) (br 36 (k 4 7 0x284a52c469a9c5064ea8a6a5b98a9d) (br 29 (k 5 9 0x2fcdd226d30f2649ba658f64ac7b418dd459769d) (br 22 (k 5 9 0xbf37495a0c58a2ca08c5978d2cb2826e9ecbb2564d551314d63d86b1eda62fd162fd768f) (k 6 14 0x349ac4b22cbb16a508ada08c56ee64bcb1e388dd29d0e6fed43750e3edf4476562bc2f56b14d333fafc8329d9611c833d8c4aca97a828ecac5052395daca0d6c7b498bf1bca120cdd2c5162d5769d))))))))
(k 5 10 0x15258afcd131491aaaa11b299aca62ad4ae9b2c9504a88bf2ec8b9398add))))))
(br 139
(br 106
(k 6 12 0x59d1f1416155a7d15a8f2257917e89d55610893657e89c649aa6689a5ecb08f546328ea3e91a5ed1)
(br 57
(br 95 (k 6 10 0xd12ac8f12f64a3b6146c97a7658e8a47ac234e363714b62d5b22ccba28c9b0a364f27635841a273b55a367f) (k 6 10 0xb52acb13245b8a957962ad099294b156a2456a3c5aa82505355651d8c992cb232649623263ad11591e51332632b68fe469a6dd))
(br 87
(k 6 9 0xcb196a1404ad34420c2f8c9ba1ed6b2eda691d1451864a0cba37a4658a74659a2628cb344c5358d1314dd2e8c518acb51962ab)
(br 82
(k 6 13 0x3753d17aacc6555504919ba69d4c459a65de2c5b95229da69adf45d96f6f16a9e9734c65e898cb2b4f22b54644c549778b5157eab11222d4e689ba9d226559465697e5896e8f16e4f5319a9a71b)
(br 52
(br 141 (k 4 7 0x29f394755b17f310bea7cf4bd96f3b) (br 85 (k 4 7 0x131264659ba5fd046eaba8aa9ac9474b1) (br 78 (k 4 8 0xa12764597665afcdd2b4b1) (br 71 (k 4 8 0x13117a5d9634f17c2fcb12dd165de2d131636f) (k 6 14 0xbd2c4659a64996e2eccb2df1624cb71a65be2c2253d13d391d2f4b12825e962810f941474bd2c4a097a58a045a5357937c762f4b117a589a28124d142c49916281a295c5b8af6f)))))
(br 47
(k 6 11 0x10262cd45d1d48d9564793b1d18a992f444cbf55a36c917e2dcbd2b4bf4e8ae29cd12fd021934d17464d84a0ab4995588b2aca34791d4d45fcc44ccf63691)
(br 42
(k 6 12 0x32455a3647ce46898a649248e8a9374a1a099361192712149917aad06eb251d234ad264b1558dd345022c51315689e2d63479314753d4d49acee3691)
(br 37
(k 5 10 0x99027d5aa19a93281102bd15640a36c905ba6475204bda28bd32481b08b7b7931197354ee3691)
(br 32 (br 72 (k 5 11 0x2629aa5e23c6f4f0831ee8a4e96155aa6c59358dcec1c499458f669d8c97a6b13) (k 5 16 0x11b0a3474bd50696c1aceac8ad9e8f2979934f26a6ea3aa097a64cec418f669d8c2fe6a5e99313)) (br 27 (k 6 12 0x5b916b09ba6897e8115d1b18a689ba5f9353262622596ab2268f1465f9621fcca2b8dd16ecb558ad1f477374d14091e91) (br 137 (k 4 7 0x156a293b352f4c92629ea76263459aa5e91) (br 157 (br 22 (k 4 7 0x2746eaac5496e9ac6c5397e629ba6895a7d) (br 17 (k 5 10 0x5ba6a810ed8b15c2bb1691103531ba53962ab16e9a9bb1b) (k 6 13 0x5ed358daa6559ada30d655e2c5ba0d5b1a24d5022fcae1a281a98bf4e8dd558a0a9d01376367d07d418d6244dd3da3646d7620cdd29d560f135a2aa62fd3a8d95619))) (k 5 12 0x22c7b34cbb46c9c847cd539a5ace9ea5e2e8ab0ce539f59f1fd461573d4bca3119634f)))))))))))))
(br 142
(br 95
(br 72
(k 6 11 0x22c2ea4aa695b4eccb398cb1e4d132d14575733453b61316ad923a5ac28f1526493b515a2588f22cd4a47aacafb1e9aa8aa6a829e95f9dc6c929a269a82d5)
(br 82 (k 5 9 0x8511b4eda2a096250ebc448e23c9924ed394bda2589746ea1a8ca7aa0942ab) (br 57 (k 5 8 0x13a6ad44d93254111e8698a44956b114b9d93b29e8ad1) (br 67 (k 4 5 0x345411c45e91a2cd92a10a134486b1) (br 47 (k 5 9 0x285710672dd42b89a434a1a1a68a4eb44525428c9bab3a1b411c4d5) (br 42 (k 4 8 0xd11c541284c92f4d512532c7150962355a269) (br 37 (k 4 8 0x16264a741fe4aad8e265992a11125e9427d) (br 32 (k 4 8 0xa2a3695a5ea0d8ca6a6aa0c9c354d66ca373b) (k 6 10 0x28541344b12729ea82344fa364b50c8a12c4d11184f4d2a1504b13445b272b6c5864956a11aad13e8b1118a12c45b3b0a9325a2a08e246c64c34ab23d422ad6237)))))))))
(br 88
(k 6 13 0xb30c9919a65594eafc3486cf48f10d4f566afa243254e528962a8b73495ea1156699922ad5e48b1452d6a48c5529ca546942558ab46d92d1)
(br 158
(k 6 11 0xdd1ba55abe16f61a594749e32911bba160452db535b126cd4455a1a6591b2adbb411ba1a48d93abd297221f49918a512bc3eaf44795657a954ea1)
(br 151
(br 110 (k 5 7 0xb09ccd128450ac2b7a8f0d1768f0b6a69923248231546ab) (k 6 12 0x176d1256c51a25ea0ca8922afad2ab1515bd4791a842dd35316966c895d2d49a38d1584c5b28d9596d2afad455942928e65a61ac916623d428686128447a458ad3))
(br 81
(br 160 (k 4 4 0x5b5491568db744eaa30d) (k 6 11 0xb2ce43254b9cc7c46cab9cc8c14559325a24348f2ad4252ea3470ab5d632b497591abe2a36152525a5923284dd2cecf3b2466ea4aa891ba4a8a5d5839dcac50a4a38b02b8aa335))
(br 67 (k 6 10 0x4948ca9c8cb2cd128e43656dd14247947599533563f4b2324355e5e976598a123cb3a5e445d9662ce97831ba8c9a2a088f46cd5a5dd4579929190d15c736e91e5096648d9767) (br 46 (k 4 7 0x1a247912325ba34551629974b) (br 60 (br 179 (k 3 5 0x50468942629bb4b) (br 186 (k 3 7 0xd149d3b12c5f1cca5) (br 193 (k 4 7 0x16a931fc9f2cca4aacbb) (k 6 13 0x4e535504a3a56595479da6aa0d2c49d4268ae29da83bb22a5b4d1454c537697ad0a7d2e7248949506569a94193a76374be345413490d3754b9f14149cd5489274d5413994b91)))) (k 5 8 0xb7ac27315191a765856da3aac6958ab68b369a6b1b2329292268b5491a8e8f)))))))))
(br 145
(br 88
(br 57 (k 6 12 0x46acc6056641c948f125598ee4193b3891f0d0da86a245991f0127635a36518b32dda60a50120d56ad236259065b44f45956d115623cabb69318695ac5) (br 70 (br 87 (k 0 0 0x0) (br 72 (k 3 3 0x19455ab4c5) (k 6 16 0xd12b58b4ed2740420c89284bf2b61aa986b478ad8d93a87101599a25f94a372026897e5095a410d14050e552acc5))) (br 200 (k 6 13 0x34c5e95a34e1a4ed8c3717a4ed3d2715a5e93a871544d4d54955a2e97a4ea442b58b49e1a4ea94af) (br 18 (k 6 16 0x20cd306cbb46c599a262d3d2718b3b0c9599426895a871325195637202449426898a569046998a4b0ba5e95a55142569a280a942d5125055a62a446898aaf) (k 6 12 0xb320cbb18b4f1833fb0e6fcec999b32717e268ba5e8dc699063169e20e76939042fcfe9a98a6992c2655a5e95462a44af)))))
(br 95
(br 106 (k 5 8 0x545011515053ad90b6d05495689aab4b52f60258d3b92a44559454654ad1) (br 94 (k 4 8 0x2590e93afa8f28a8118a9d262ada4b1b) (br 100 (k 5 6 0x5d8e6505576f141b7931b2ab71b0a1a6a321b34d98a830d) (br 154 (k 6 10 0x2b4a513ac54045651a8914aa10895298a808f2489525114a5a98a54a025d13e1428dc495749e82b2931157014965e81) (br 82 (k 6 10 0x1015f44c501a6e24a6dc4a6e6c86a7c86cbc52465cc4811c501448732d4856891b51523652a237549464ad489425360341) (k 6 10 0x8dac67349ca8cec5a95486a365597c5693a50a1c8d931a2a445698d275522a56a2a4ab809b2245422a4912884ea442ad5b0111aa1152dd152b5364d341))))))
(br 151
(br 98 (k 4 6 0x5593a4ccd44ea1ac913abd) (br 104 (k 5 9 0x14b21c93aec5a9ba2444fa6ab2a52a2aca3e53c4b2bd27a4a1a92b54535594961ac9) (br 110 (k 5 8 0x1a693952a512734d5e9908f5d9328d21ac928abd) (br 101 (k 5 8 0x16d1429d142c926292ada5ad149a9326494aab1063c956d51b362caf5bada54a4f0d) (br 86 (k 6 13 0x3550d101a0a6a5edaca310d15198dbd77ab101a6a92aea8f9b131435777b62c28f45354d61d8b518d5f34c974b13a58daa86cac404f22e946ab) (k 5 10 0x2ac5149d524ab989422db414c61a4d4bd324d52ae4a2ae02b3))))))
(br 81
(br 179
(k 4 6 0x344a6b36b2a830d15e39a9f53)
(br 193 (k 5 7 0xd1282c587662caf65aacac8cb285922b6830d18a568c96885f21d971b) (br 186 (k 5 8 0x141595593142a51a508cb40cd46591e56966a51426caf45090d62966c9) (br 200 (k 5 9 0x54933352cabd324b2d042cd22c0ae22f54268a022868359) (br 207 (k 5 6 0xb2a8eab2ca68a83452ca80af2a3c6c4051ab293e32e8359) (br 214 (k 5 7 0x2cb3513abd325411254051a4951951541ae96d504e759) (br 221 (k 4 5 0x344ab54cbca8eadc6d0d) (br 228 (k 5 9 0x57d4d9b5954132654d0dc3b4ecb92bbf8b3a3abf59) (k 6 13 0x18928b652379b28eabd0461d5fc590e57d4c808d15458140535c4899e24ae54501346ca51d39a99012053e2e6b2ad29921539a0d6456541a295b51e365061bd7)))))))))
(br 67
(br 179 (k 5 7 0xa0aca39dbcb28e681282b2c346991613a45add9753) (br 186 (k 4 5 0x29f1b282b2d141d9975319759) (br 193 (k 3 3 0x46cb32830d) (br 200 (k 4 6 0x13513abd3242f5ba2f596599a359) (br 207 (k 5 8 0x34cb32ec9d2ca4fa04b2ab2469a34513e46ab31b2830d) (k 6 9 0x16311a9d17da0d14a7c6c65bb657d4c2f4bb6e94f59886964afa9f5d659a35923655da73274faceeca7aaa39aba5ed1a2028d2db5d1ceb3ad))))))
(br 46
(k 4 8 0xc518a58d962f4af324d131498b2cd74b)
(br 179
(k 4 5 0x355532dea99196aa1a79)
(br 186
(k 6 14 0x1410230dc4b2969e5bd1f5fd4f2f91b205453567614b6f3656937ec62dcc9374c5399453555e46d5323c732bcd51984b0dd634ec6497c732bc821cc5f58d3b2bc9f4b)
(br 193
(k 6 8 0x595415f58b15e68996d516f51d574999655c6c8dade86a82345aa316d3aac55dbc55c6c65b569679)
(br 200 (k 6 10 0x5e95b4f0dc4b1565f294569ba649cc55abc50a9e32496938bd354be274dd4354a2750d344ad374e679) (br 60 (br 207 (k 5 8 0x13a55a3468d94525665699741236a2afa9f1a265b5480902689422868359) (br 214 (k 5 9 0x515414e440483374e632cbe5069e506c6376774b) (br 221 (k 4 6 0x62d4f58c559073b156a9a1a6aa8359) (br 228 (k 5 9 0x504911baa51666498a6e9cc2b4dd398ab2f8b7b6eafd14d9b1941a7941356774b) (br 235 (k 4 7 0x731bb1b23c9d2cac4aac4ed5ad52830d) (k 6 12 0x101504a134473142689526e9766497a629acae8b23546617142689926e98a5e9764f1ba345012b4c537541398ab23cb727cbe1a3454c541a78506dedbd14d95a6c640549376774b)))))) (k 6 10 0x61d7f55d472caa0d14a0acb6f11a51e82b296551d3f1b1a262a3c2d56951d5e36569b1d4c4ae0248aa2a091e68996d5))))))))))))
(br 151
(br 165
(br 143 (k 5 8 0x49501344629529d2c28f16a629ba58da65fd142755ec5ac7531a6d5) (k 6 11 0x202b6aacd5142809a262d84a9ac33105b96a8da68c2d34a698b5352562314dd34d7a2049d2ad7d535926056967cc8ccd514066a23cb362dab251c32d545b7b066caa215eab2d36f365613562b2b))
(br 160
(k 6 12 0xab4c4afd84d526237498a0473b0961479af202b9adab0e2ca6ac331559016ac9d2b1ba69abe58d5f57569594589533d51e570d2d6514bf54abe2bd5f2fd6ea89a71f)
(br 110 (k 6 10 0x20243aecaf46a8f4d27a5ce4e86a3e95a94a6a8ea89518a96154c7318aab57e72c903ed85014091ebd) (br 105 (br 175 (k 3 4 0x2ac5d90d95afcc5) (br 190 (k 4 5 0xa129cad28ac510d509022856369) (br 195 (k 3 5 0x54ed36b2ac5997ebb) (br 200 (k 4 5 0x2ac92d15532ca64ad30d21ad5) (br 205 (k 4 8 0x55d34b1294bd5c4c915ad5) (k 6 12 0xbb4ad6b156869354355a1c58a5f94f6917ba6a844356653b2453535478e64095686aa66aee421b692d55a5096b5f935325534358a53ebc4d4a54796f559495a61aa990d2fdaba5)))))) (k 6 12 0x5767a9aa7359354b79aab0d44435aa58ab29ad244355645d3492b32b697a9eaca44c6e316de86a3f450a71cea655a1a24a86d34b0a1b394d6bec9)))))
(k 6 13 0x559ac8da4ab323cc58b247aaa59c4c598818ca8269a1c439662ce278311254dd480d6459a824796ab110229602a8a82504b8a82a8d55254052249562bf15641aeaaca828c8a8a8349495194057ecb))))))
(br 95
(br 139
(br 140
(br 106 (k 5 12 0x4e545071568aa2f8fa5297b512d76111a5ec04a0a3a9a8d2d90bb2ad3ad1) (k 6 10 0x1469d15c7362d61064c4d46ab13a51a3c2ac8babad64ed4bb3a3eb709d15c9f23ed6ba834a749113a93a3eae2a473245563251d416c2cb))
(br 128
(br 82
(k 5 10 0x2ecab23c35a62aaa76479433515a479ab27056519068fadc6aa8b51)
(br 57 (k 5 11 0x26a47c8f6a91aad16346ad4a0a6a46aa41168d0f4653769a4c4b6356c6bcaf48d956b1) (br 47 (k 5 11 0x2b4d12d4c5167569b2508a25ad045196e8d4d494af4d5) (br 42 (k 4 6 0xb111a5898b1b58411ebccd522d5) (br 37 (k 5 12 0xad344b7314b5081569ba369b2508a25ad05351965baf428c975697a4f96ad5) (br 32 (k 5 6 0x129354a09bb455549aa5246d7a46c8b2dd6228daa91) (br 27 (k 5 9 0x8b4ecb71465d9a66595c6996e2be846d17a6add4c5) (br 22 (k 4 7 0xbd17b7d163454a4d5126698cb418da2b98a91) (k 6 13 0x5f56b56498c8d35272ada7aaa95b94956b09ab271aa516ceadcec65a5f131625ea526a864358b732d06368ae6289eaab1b17b7d11a629634524e9ea2729354d223)))))))))
(br 143 (k 6 10 0x1135498aa30c534e96ad8a934c5529576ad16765d7ba2945a88aaaa6c25451394b2c39916e3b3e18a8bb1adc5b9a6d5) (br 137 (k 6 9 0x5852913951aac55a142ed5a8f135bea8ab094b49cab2ee531118b829ba58d4f5da772f26698a524c66a5852993b2c689a6d5) (k 5 9 0x2ca46d54c1acf234149e9311c6364c55a889270e652a3d675542fada45acf3165b74d5)))))
(br 143
(br 145
(k 6 11 0x1b24886e34cc525a5c59e96bdab6459cc356d6c983797b6e770e7a7252658ad32d2e871161529765925214ad06e4bb2ca8a3269b550da788f2b4cb43d5c0a66710c932ccb1a2d0e22f1658ce6b7)
(br 142
(k 6 9 0x24ca597664c944baee538e6a30a554abeb690d58632324a593b2c4994ad52664be5649d634cd9655d9f21c12f6eafacf634be96b7)
(br 130 (br 106 (k 4 8 0x4ac6b46d2258ab519162d1) (br 141 (k 5 8 0x15297464d30875491a69d5c39ac61cd63a496365adca70a51bb6ba0a525ae7b27) (k 6 9 0x5496f2f0d397897cad6e2dca0c9d191547365d842ec8b23e5e14ea9465962c699b2d7b08f97a832b5bd144f5455059616e69cf5515065f29))) (br 160 (k 6 12 0x2594a398a943a4f015547d14db5b1f3114f3d10e39c346494a3990e4f6a20e643a04a8a94c9548589aa5288b1b8ce4b2967323695aee875b8932dda72f) (br 166 (k 5 9 0x2eeb5adca5d4489aeed349c34cb78d9512a4a534d762dd9669d5721d63a5cbc9792fa5aaad5) (br 106 (k 5 9 0xa28529a6bb32e5f5f15734cb797d2ca2ad69cd5519) (br 148 (k 6 13 0x11ab293e34d5455ebf452aebbb4d6928aa8cbc5458faacc4644b1586be57c9faacf53f041996b729ce6234a94399729d8759ec621f3e29e274b) (k 5 9 0x2974546d0d0b723d165997669ac440a362ce8a32d3abd0a532cb7a286596f45455398da1ac9))))))))
(br 147
(br 106
(k 6 14 0x1011a29da6a569673464a4d58b535298989aa528f8091d4ed2986d7c4066a49623551554352914b3980c8d050bd2b4b359d5d556034127282a829da3b19)
(br 148
(k 5 11 0x1230b0cf55da0a462bb414d53f988b732eaa32eb70125e555236594f0d056d7e7a9ca0a5aeab13)
(br 134
(k 5 8 0x12f4e4ad2474d156529a646cad2de46b119691b2497a573b2364ad6e285971d)
(br 141 (k 6 13 0x14d307412d73d14d57d4989a6208e98aca59d055f80cbc4162692cd4554a12b626629a26ea63110c5af9baaba9ea0a6a9ea5e57e4b1d08b6e93956d558095b8cc8d3b) (br 176 (k 6 11 0x3246586ecf54f4c65f0520b4d13197d053b13e2e725525319793359549a0c446e8cb8c92b4bd1f1d) (br 85 (k 6 12 0x80a632f23aa6a769a95b254449291d8ca02cb1962c6228ecac9c89f8890557e5f130d19598a92a3280adc5b9964e51991a768e868a62a4b745291a58c04afae6a4c4e5e30697c4e238b) (br 78 (br 197 (k 5 7 0x8b6ecc44bd965dc4d3b0d188a3a5bcac9c95b19) (br 204 (k 5 9 0x44caac951914188a6a92a768ea465ac8b4ee5f6f) (br 211 (k 5 9 0x23244d4998b2cb324c82a6aa0a3b2b1ba92a2cbb) (k 6 13 0x4ac6ec9497c4d19099c45414d498acf2f48d96106a096311476569d92f2d5776f12f48d1d65926598cb474b395a762d665a5f332d577c325698a262b6324be4bb5)))) (k 5 8 0x32cb713e58a83114d51d2022ecd389cbc4be0232e3323))))))))
(br 151
(br 137
(br 83 (k 3 4 0x15298c14d3) (br 75 (k 5 9 0x3f9a6bb5ac2850dcbb2d2b05b1cebe4197669ad33b13a9898a94a1b77) (k 6 13 0x6eab51132cd51aab595f9d90d658a7b4c932ed6b1533b32f0e0935dad69de1ccbe390d214d55acb5e1ccbdb853da64995f5daf78732f4e46d7b5ad3b32f2e87)))
(br 134
(br 98 (k 2 3 0x59ac4c9) (br 105 (k 4 6 0x23c4bc6cd512ead15aa72568da76b7) (br 91 (k 5 9 0x325a2a4a02474a5509635f115c5ace17e561072b43a77411671cf164ad0f23) (br 84 (k 5 9 0xe643a3c5288bbb88eb392e53b2c2ceae3252e53a8cad) (br 83 (k 0 0 0x0) (k 6 16 0x1ab23374c90ad32eee22ccbb3b0e2c664caccbab8cb20d0e096b12348b1cca32accb0e96761d57158d52b4cb1c8cb25c87238ad324ab5f1aa2575759d87afdec569962575f506ae4bb0e63))))))
(br 128 (k 6 12 0x585311ab254ad1b29b290963990ea782b4a96591ece508bd62d7cb0a62312bdac6afdccb6abf4f8da5611b7b695892cf5f94d048db742bf6755cb76a8b78d95723) (br 146 (k 6 11 0x16f4b48c47d7cb193b398a7d2ca7ced2b48d3a4ad1e55cb729d56c526aa8b2e21d1e6769e3583712c5f21d9726b4f50a622a29ea5254d7d23b3b2c59d23516a228b67af88f629a6dd) (br 110 (k 5 9 0x5f59d3b544a2862d5ca755a372b156a2a3634cd95466299d3d4923a2cd318d98b3d) (k 6 14 0x2c2a123c2baea43906a794f9aaa3315242dca916f51c88b4d476a2defe23ab765951538a5d46da5469211b6d2534d27662d11634d4b3d7caface5f2ce53e2d3b95a8269cf43e8d298a7ac5))))))
(br 171
(br 167 (br 136 (k 3 4 0x514ab262d118add) (br 130 (k 5 11 0x13950533659aa8dc64d13753d13362d6165a7331) (br 142 (k 4 8 0x86c948f1418ca1ad50d523e326ea4a9eb2d1b) (k 6 13 0xa0c641465e95b19262a4a76d33156d8da5626a56a825ec64d1404b2cad9653535122b1928435a280a83194d4d32a2699a42b97c689f45e60268a45ab23)))) (br 67 (k 5 9 0x5cc2dd272b256cb8a6ad96c6b18c48d1d446569dab6831515963a6a95f94a6acb) (k 6 11 0x12b4452943501196bf9654a50544657771ba24a559975f94a822ac4b918dd82a6b632628091d8c9199592b466b24a6b6314a9466cf3b)))
(br 175
(br 159 (br 91 (k 5 11 0x435019d99767163658b6cda7ac5a02b5a377322247505bb89332d0e49539b1a772b) (k 6 10 0xbb1cc8332d0d2c662d3bad839b2cbb46ee689a5d2b222129475233fb2d0e32ce6272b0a8d119dd9c26711156318e3294d5964ad1944d4777)) (k 5 8 0x4ed1b43491a7a4467689a569722291a776720a88b4e4ad136594777))
(br 179 (k 6 14 0x1655056b5345bcd595a9298c4488a9a65c8c88cec16b92996a6d3d631969cade871ce4629b1d11991b567629691e2486ab695a635114b9dad691b16525360a54492b1531376233f) (br 183 (k 6 11 0x32d7353c227936a91d4a64a19d93888d51f84ae6aa8c4495a27054a597772364fd96a7088ddc8758e56d9b2e9d92b4eefe58ee6b7) (br 187 (k 6 15 0x44d3321b1d09d95a62c59516aa8b110cb444d595a62586270522a5363a4acd5516220b4abaa8b2f4b62997254ac9dc050d50652534d52de0b3f) (br 91 (k 5 9 0x2ad630eca5a333b2c643b2c91ad6a590161f16cf90eb1dcc48ec643a772b) (br 83 (k 5 8 0xcb2ad1b5fc9590e89a37a70cb9fa379718a8ce6c88a533b) (k 6 12 0x2e6c1cfc6aa0a94c4d3366c8dced6b086d05354c5119198322294b2d9b2e7239f846e468ea234f9da262226a9969ac8d3f23a94a233b44efe62c65b074f44c88a2694cec4a67665dff0e97))))))))))))
(br 101
(br 67
(br 91 (br 143 (k 5 11 0x97979aa2b6528ed0450a975509d569a32315f97a3a91a9668b251911b5099305) (k 6 11 0x48dc3a5b072b4f44ae824b9314052b21b979184e9a2539430d15f3164823d4264cae0b2f101a0a964349d23d299192b13a50c359282d9ca09674b8d156646495928ca0a32446d42689ab054665727)) (br 140 (k 6 12 0x267535644f64f5f15aa9d5cb5aca6ac7cdf2a64e53d8fa7e6f93d93c74a5ab29e8ac94aa182d04a0a3a6aa366fcd4415835653d46e9e9f93d4163f0b27e8f882ab2bd2d48da1ab3aba4f23) (br 133 (k 6 12 0x11b49d3f4f50147c9492f9289fd9e565152f8fc8ca4ac22d4a18091f9e82cd6f23d436749c9748e574111b9ea022ce9ed149ed4c52c6e3e2049d95b744f51d5152349d295063e1614e91ea13465705) (br 154 (k 5 9 0x2f2ad28282a47494f449d1b4a6573112964898ad4a125c47a592f91c94a5a824a64701) (br 147 (k 6 13 0x14a5e99246e22dd14f97d345653ab0a37553545bc8dcf50197a3f411babaa5e9ea831d0538f73d4ceaaa0ca44cd39899413263e1028dcf5419596123c99d4d2998c1468a022b61b23) (k 6 12 0x1114a50529c88a5282942b32ecc93542474faf9be97837505326bf2f48c4c592aa9ba91913b6cfc64b7ece0bd2b417afa5c6f19b1ed53af91eee37505324b30be5ed7eae7f))))))
(br 130
(br 140
(br 82 (k 5 12 0x1c4389438912ead24eab95a2eb3abe8daaea3b7515757d27a98a155a8b392468fa4f1b) (br 87 (k 4 10 0x1564ec5d6f57d2747c2d59361152d52bedf) (br 47 (k 5 8 0x2d4ad37c9caea8d9ab2715a56dbe6ac5c4f9dcb0a366fa3eaf8c99396e73) (k 6 13 0x25691a634f47c5a92eae8ad33d5c2b587a7abe771395069f172668da3e5047795a63771318b9beafc4c5467295a7a98a832712e4e91e2b3514d5122a4b34596e7316a5e9391c54255))))
(br 137 (k 6 11 0x2b4c92cc29e5e6f8a78f9392a7318baa4539318b98c25d5231d7c13e5bbd9315a8d54a6666cc9c56a7aa491752e63352ce3988f1669d27c39a5e4e15f27339673b9be7f) (br 149 (br 147 (k 5 9 0x143394d53d4444c682aba9e9edbc9ea228ea9e98a836127a9ac6cd5) (k 6 11 0x15f21652a6a2c34faf95e9729e85d9c9aa9c1b8962f8a157adc28a9a9f6c6bb881295314d69e284d14c55f34d5c2a6ae0ba57aa52e5383392c5f2bd6f1f)) (br 154 (k 0 0 0x0) (br 143 (br 91 (k 4 6 0x50cf44794e25d4a50b4450906ad) (br 147 (k 3 5 0xb0a373d4ccd094b41) (k 6 13 0xa5354d1364c92cc59e8a29e6614bb30aeae4cf4a5aaa4515234a541a8e5c2be961994b23889379077b08f46cd554db424717548c92954e630a925eae31d7c29e9215ea1584d19ea8294a470b))) (k 6 11 0xad15b270ad939fc93adc316beaad6193a3a4e5514be2a296362af174ccb6c8c558ada9ac32724e8ad46624c692dd))))))
(br 137
(br 140 (k 4 10 0x4cefa2aa98d954ab8ab26493f9a9ab17) (br 110 (k 6 12 0xafc9c25e4e222976289ec9ebebb8a2d7c5bb38633155fc3ad22ca6ca7a8aa5c938dee62a4ef2f13d5364e4458b17) (k 6 10 0x15262c5d5f53c4d4c58b96552e224d44b94f2747e52b4929afa5eb518aaf955939279494f4a66a31531345698b8c50c52852e3bd7e5ec9)))
(br 81
(br 139
(br 140 (k 6 12 0x16ba293aa99aab0d3c4e91e559aab092c2ad535869e584969115655f3e6f89d54e9e6aac25f14bbb85599d3f21697a79cc4eac2559aaaf) (k 5 7 0x52d6a628c564a471f1564d4af14aaac2cc55a94f2be4701))
(br 83
(k 5 8 0xb55545556a48a5c39a1ac923a3ea822f481326168895edd11f39a8257a6b19)
(br 171 (br 43 (k 6 10 0x62c7ca0a3a52855a94b23554148d35c8aba4bd234d491a6b912ad3c475414d69e8f88ca949777216a09aa324a597a529a8596455d4a6465f) (br 47 (k 3 5 0x2161c50b1fe474f) (br 187 (k 4 6 0x11f8ea1697d3c85a5297a3e37) (k 6 13 0x25c198763f862d749ae44ce0f10b5d53da7ace8f8d5c8a5225e858ff4f0fe62d75294b9354752925e91a5297d992c8f842d569714a5ea3d612331b3569e3723e11e8ed1481216ab3569f9f)))) (br 75 (br 57 (k 5 9 0x4751192a62506533f29eafc6c3150b6e925a59932f0e262a331f) (br 167 (k 6 12 0x2a47f1c4a09aa8ec644d5114755f548fe3898a595b3859f48c8811bd523898a912328587564d51cbacea5) (k 6 11 0xfe1d9ab3f37d1f25ead8a0cbeee8d923325b367cc54663e32480aca64a570b4d5191fc858fe8ce7e7e4b))) (k 4 6 0x8fa6286b2485a22dd29e2f95f23)))))
(br 151
(br 46
(br 110 (k 6 12 0x55a64892ec9f0c54972e3a8ab2048f54ea23170e97035d15532bd0d4bd9c5291e4884b18aa8d3ca8ddd2f5719240ae65ce1662a9c59e7a8fa626291f85c5cbeae62f4b0aa3673167a98a023461b27) (br 100 (k 5 12 0x1613e8d62ca3e68c947115192b141c469629a32b0c5a5ad3310a9af98a57d3252ad30d) (k 6 10 0x3153140426286aaeae238af1e56e93c8c62a628084894a868dc5d98a4b2bd2791a5c4c4b2d587e939014c53531696b5)))
(br 53
(br 165 (k 4 7 0x62a6a91c04dd1354bb0e53aaf252af1f) (br 145 (k 5 7 0x85acecba5c4051fa788fd3cae2fd5c4c5395256780a1b27) (br 160 (k 5 13 0x2055914e8baae47b2e59acf3d08f55d3c939aa9aa234910252a2264a6b3143425d071f) (k 6 15 0x26b2547d0d1254f51f4bb5e435015595765d6d5ed1718c711fc8ea232727b0bb98a5474bd2168faa2c94472255ca4a9b27222c55450bc38a4a028fc2caf1fc88b16d2dd))))
(br 32
(br 60 (k 6 10 0xc948cdd2be629234f20286c9c5a9926e92c93a7a551425aa966e9922aca1324dd4897c64a466e911a784fb24a12d523374963750d4f64e7d21a4b9ba12f0d53d9273) (k 6 14 0x95a1a8fd0443682ab0abd7d594d5535354b9288d9f44d2751d958b71c4c549c4ad6eb6d061a3163ec912e59d975b85faba4f230c5268691ccaf9f8bd29cc668976dd))
(br 25 (br 60 (k 6 12 0xa4d2cdd156649ba9192c3ba6a48d4b3256e5391f8bace29c7b27eee5f0c985abe6293d9ad3c8692e6e9927324664a8327) (k 5 9 0x14b375410ee95ace8f92c5387b5b97c628c95ba16af1ba649cc59dba91a8327)) (br 18 (k 6 10 0x2628fa1b4120cab08b2ad6e93c8c4c62249d4add065929a298a3e116b729e56c913d4c51f436824355655c3711c47cbeb749e464c50d345922f4c9445ba79) (br 11 (br 60 (k 6 9 0x29cb7282a59bb770ae8b94e4894b4f1673ba2e3256e4b12b47d6eb390b315350deae324dd8b97c9ea824f4dd80a1b27) (k 6 13 0x68a9691c94b9adadd1bb4914152e026e9a33124e3b94e5b98b0d21a6ecf417caf3152792901a48b73152786a7b9721a6e90b57d41375316490d35647670b767c6e258be2dca742d5f2b14f1f)) (br 60 (k 6 13 0x11f5342860298a3e86d04970ad5354b8098a9ea6268a1aab163ab86e2384b0dd2e33e8fb165f5b90d93c8c959a21c54d346621944c9f4692961ac919242ca952a22dd) (br 110 (k 5 8 0x1b8e70b18c4b9fc4f48e1789753b2e436cf2727e268c6c5) (k 6 11 0x12b525014c51f2922cc9d2867a98a3e86d0443682ab10b59d974b9975b85fab898c364f2316e62a4e0bb3ea1a770ee53a4e653464a988528dc4b08e53b3e5f14e516ceaf958c542e3ec9)))))))))
(br 158 (br 148 (k 5 10 0x1328daa7014351f4ac47d6e9a9beab9018bd2c52d6b5f25624f014c52b4356b41) (br 142 (k 6 10 0x24e47d5149d4a47cdedd2ae8fa4f1923262d2d3504c8d152aacbb315ba1bb61604938b7a5abe4eb456a246325d) (br 154 (k 4 9 0x23719504244732be3298a824ea3717) (br 160 (k 5 9 0xa7a3f1b455194cd2b16e2366ed3d6793a668f8a9d5e3317) (k 6 9 0x2731949cb71a255abe345018cc2c6e893b75698babe55d2746d258cd645096a42c80c66ca61d9b5cea655d27af901544c54669646569acaf4161bec9d6d17a52c2dbaafa974d))))) (br 165 (k 6 12 0x94a028ccfd2359c28298d3e4757055d3d559a91d4fd614e6324651d6ec5c5ecb555d5248e331f0ab98ac3acf4f14f47c67abac65b97e460bea78e7193743993fa798b1f8b92b94a2279) (k 5 9 0x48c5296b013445ed04c914520656dd2824ce2e9a8e693c6491a830d))))))))
(br 89
(br 137
(br 151 (k 6 12 0x3153530e23ece46cb0dad4f11e8e46d3b53b4c51d11698775589ec9cd33170e54b742a2a3a936b24e9ac6cbbc3b5e49d065346fcf531374ad6988d2a4d31526999c573172729d5705) (br 148 (k 6 13 0x34ca75dc62952a88546aa80ab4c54c53d699924c4d182d1cdf1393560a469065ad56244d96999327) (k 6 13 0x1c4b1049e9aab5149d5855a23269a6b4753c9ea729ac9c69a4f1f8d9274e5aa6fc1458cec2771b584d5a394e23698a6747356ee1ab47b39be2a4c59f88d9ab0531ea3d564f11)))
(br 134
(br 151 (k 6 12 0x5b5ccab2af23050d1d579188d6e9936d2e6b4992919fc6ea46c511fa09561ce46b708f4391f4ed6e2dcc953b4c34ee65ed6b62d315364727) (k 6 10 0x11948c91a73413062de466aa8d3b11d3554648d279ddd4ac956649a6a0ca449c8fb4c52a364624a2594b235092355923649393553b4a682b123b3d))
(br 128
(br 85 (k 4 6 0x13d28e3154e48d6f2f056d04dd97c9c48e4eb1) (k 6 9 0x11b0b5376372f24e3765e58a3d352b64bd5b8dc8c93a6aa09a62954b28e5aa8e46588468f25ac8d4b97b5442cc52de3ea3a4e5f49aab53d2f56a256b9d1c9ec9c5dd2758c7da729))
(br 110
(br 85 (k 5 8 0x14e98a32444ad95c144bd3dab93ba39054be4e37f165dd8737d5751efe6b) (br 78 (k 5 9 0x12f4ca8c51d46a54f4529e442c7f315468da623cc444ad1f93a16584ad8c9116c85b4cd5305) (br 71 (k 5 8 0xdf4950b2b32314a98a4a8fcbd1114a549b3052ae46d0ea394ea3) (k 6 11 0x5e91f4c8d94f55b2f13256c9468b7c8f9194acdf51d1fa596f47c69cae5e24f2b27e93c7e0a0d3438ee9394ea551c939ec6c9295a3b9be5394f4153d37d2727b2f47e3673))))
(br 140 (k 6 10 0x28a56d5d2546c51d85514c428c8fa1daa4e49d2ac54946a894a4eb563a2ad9215a549bed524e9ec6e0ad1) (br 104 (br 146 (k 5 11 0x1635719cb721c29d1f85ada62a4eb5246a12ac5394643d54476528d956c9) (br 143 (k 5 10 0xde1bd528594b1bd6e93c14534d582d5482a3a4ea84a28b76aa5323236c9) (k 6 14 0x94d2d552daadc8c2a55a3e91b0516a2775751c9dadc87918ab648a3ab61b8ae4394ea927ea3add0b82a4f2b0a3c8e564aeaa16e85cae0b4912b829054749d42d425aaab3d))) (k 5 9 0xdf1a6559292ad9291cbd3d15646992b128c46d924752f69aaa16f454a6471f)))))))
(br 110
(br 137
(br 136 (k 5 9 0x569768f3142ee4e3f98a9d0ad1ec8f93aa26998aab29b1b) (br 139 (k 4 6 0x9ca9a9909d5796a5eab4629a6df) (br 157 (k 4 8 0x192bb8d6971dcafa9b6761d69) (br 163 (k 5 10 0x46c25e568d97655959535a646f0e2f4c9536e65452734e0b2f) (br 166 (k 4 7 0x3bdedab62ecf2f20b27) (br 151 (k 6 16 0x11b2362d9763d8a8e5d1f35835e5fae1ac8e4191e2f441b2505db8bb2ac8fd3a5c770bdd1533545533d9314e551958c95dd9c92a63772b264a1a92a6327) (k 3 4 0x29eacce4df)))))))
(br 143
(br 134 (k 4 7 0xbb51a4a6fc75750bb54abe6998b2f) (br 141 (k 5 10 0x6457b3d2166989e94b0b34d7a5d99262cbc5088725d275d99305) (br 169 (k 5 9 0x1a71748c34d5135881324f6b59175dcbc27a91c2d7a6295a57b7c3263a3252785a4725) (br 71 (k 5 10 0x25e928994bd4d247254e57a25e3da16bd56d1433e4bcbca34e525a2aec5193ac5) (k 6 10 0xb52f4ad264324c626a7e68b7c85a47250f242ca751a0a9d0df2b456ad4c5a29cc28abb5690a1aca7518bd2b49d6fa4a81)))))
(br 71
(br 173 (k 5 11 0x10e53a0b1b246a337c8ea47254442174f5eab43c8d651a22c527abb) (br 167 (k 6 14 0x910875aa649710e82a849d0915ea8c8d9264594682a94459a649a9c46d46414a3858a34151646d26a90809470b12d1b5eab44c9028ea2251aac97a7a5191d4450ebb0bd3c90b48c8d51a22c5) (k 2 3 0x10b22cc5)))
(br 167 (k 6 13 0x264ad559272f21d051054e8b5324ad2ed02869051dd5693a0c97a16458992b68a12b5192645af4ad2d5022168c98aa322cd38d8ad2d48b4e8b586956a7) (br 173 (k 5 9 0x2c693c6d0d13f49e3a888ad82a2ea727e8b9dc889236fa2e83) (br 149 (br 147 (k 3 4 0x274ab4351b) (br 163 (k 5 14 0x1024ea1a25aee29c99544bf2f4ed23414ad1564ec44aa90e258a94655f2fc6c88a3677) (br 111 (k 4 6 0x8daf4ab2b4c521a4e956af) (br 171 (k 5 9 0x1dc9729d1914e51a36a9222b509d888d2c52b440a36bd) (k 6 13 0x9fa964193b53ac6c7aff9721652d3b18b65365834049dc2e5f77050556779792f5392f29f4f6f22249453aa32f4eade2168ecbd39a292f4e61b670498f65d8f32f4f5053b90e298be4bc5f436cf5f))))) (k 4 7 0x8bd1480a625a992810ad858f645a750d)))))))
(br 104
(br 137
(k 6 12 0x97a4e6fa375f51c51ebf3b2d292a9a93c45170c55a90655a2e6a8b2b16234b2ce1f4d52b5524cd4d4a5314691b3564e25255cbcdfa8c146a91b4f531829be9da4b19)
(br 143
(br 93 (k 5 8 0x35c8cc94650520a649425f232829927d10535666af) (br 81 (k 6 11 0x2d45ab24af1174656a1e4b52856e628869c46b285925f0672dd4745cbe3995e4394c21d92469424b929aa8732be0a8ca9c42d195a98a8f) (k 6 9 0x21c4b56c4794f2b25f1b0c52c5be296a75b83cad4c52c51e8b15e5a91e2d4c9499ac8d905459cc64aaa82a32414c9465267b)))
(br 149
(br 83
(k 5 10 0x43417caf25e52889574b2535514a42cbea7a4e8da2257c1446e0b19)
(br 71 (k 6 13 0x16a56963570aba7ea35a8d63d92641576871225286e25a5cada022f8bb5451943d1c9184188d4982a9614b05464961fcbe2ed0ea3adc82a3327) (br 47 (k 5 10 0xd554aa28cd1d5715c8749c43aae293051034b5b8af6fa4e83) (br 41 (k 5 9 0x21a8d9aa9721c3390e8dd1d5749c438ce2bd7f2333b4bd6e6f88737d7faba4e83) (br 35 (k 6 10 0x4ec912bcdf4bc38a9280d1c4b8f65dd9c8749c6aa22978f64652e6f84655f675dcce4ed6369c92a229cd9d9714982a46a5cbc43ac6df5ba4e83) (br 29 (k 6 12 0x65cdf5bc6bd495cd232af2f4755ccb92fbb8b762d7737eae8349c232a89ad2e0ae85ad6ae5546f48e8e93d3c9d95ed38af4ee8e4eeae57cdf55d6f7f) (br 23 (k 5 10 0xe21aa2b9c76680a5c672228749c339114392e2772f5ba4e83) (br 191 (k 5 6 0x4bc55d5d6751c6725e18a97a78b737c9753d5e83) (k 6 13 0x25d272ac4bd6e3392eaba4e83055a366b4b81ad2e3390ea30ce43a2c33a4c41aaeae48caba3a4f4f2da445755853955c82a472f37d27418dfad95552c3567e97c8d199289ca53234660367)))))))))
(k 6 12 0x9721e4a80a63230abad4972ae4a9ea634b1aa52c65050a7a5e93c95014356a52d0b5545564b4f435921466f96f1d45e3282a9ca5a3282893c94c941452a0a56a2f194354f5b))))
(br 98
(br 137 (br 140 (k 0 0 0x0) (br 151 (k 6 14 0x43495af63dad66f8e2649294374a444c9cd91b192abc8864c6d0dc38a72ac53aeeb3a8f69beb4c4b93e479928d96a55a4f5f) (k 5 8 0x11b2bf27494df09d2b56a2569d2f5921455697b4737da71116a26592699bf17))) (br 143 (br 88 (k 5 7 0x1950d46c4a55e48cd339a1a830a38ded339a9c1cc8d20e46349428f) (k 6 10 0x94ce4ad37d1b23a5096a48e5252ca764a8c8ba8e919258e8ef83253750a5a2c8309d43507731063bd7d9209e93325476982df16b59928b4ad0b91cbc4663a4c6533d)) (br 149 (k 6 13 0x123202308e2549921dc69a3c475dc672dcd2938589468f2751b488ab2755f2526a28e3a1bf1da5c6469857a52c9266d22dcaf91a330d) (k 6 16 0x1a6aaa97252462363e916972ad5549cd313a47a365592f69aaaa792d3c2f4c94469f310d3a7cf411f252b485a8e9da46df46e9f1923a53c3492a629e9a645e3286894b4d551258ea2f194354f5b))))
(br 86 (br 130 (k 0 0 0x0) (br 137 (k 5 11 0xa3c7d27948df8bb4c9aad46ac652f053cbd3b69c3511) (br 140 (k 4 8 0x91d04d54eca2c5c4794f354f50d) (br 143 (k 6 11 0x17d29b410bb16d1a8596ed52165496e92ca497a468da842174157d29a2ad4578f25159f1b56945d2355c4194e9158b4c4bd51a08a4a4a53cbda6544d32de470d) (br 83 (k 4 6 0x11eb11354a682b516758b4d0d) (k 6 13 0x2c458a832b0a1a089ea6b415a8ab96ed54a4ab51e462c5a61574f1764398b51c8c21b414a65e9ead424caba7d2ca5dfc496164a656b4abea594152d295ad9cd347823e9f2334eb701)))))) (br 83 (k 6 9 0xd32d56117a5bc6cab11f1cd625791b2aab74956a55ca42be32699561a68cd9d6e2f6371726a2c4af2f44790b4d54661d7347d6eb5a09572f) (k 5 11 0x43adebd2c4ab2ec15f2a61a85a6b41978ab4e6472b0a0cbe8a47a3625f412d55534e1a5ec7d13))))))))))
  · exact (br 147
(br 62
(br 67
(br 130
(k 6 12 0xa932446e32bf2334f2333d4c45fa6264cac5f9ab1f2b415d41889aa97b444c551648d194864cac649aa56902688b30d8885a94f0d224d153c8fcf5b2cb272479524651f8da5edd)
(br 140
(br 148 (k 4 7 0x27a80accad344b39061cab65e94ebf) (k 6 11 0x9334c6b20c6897e8f2cc35566809a26e8b328ad1376b224cb729c8f2ccd5b384e86647a374113a8691e690d28693b771a21177750982d5086a7aee6ea7d7f11))
(br 136 (br 95 (k 6 12 0x56c114659a49f4e8d96a91f0753c4e8d24789cb44c16aa372b0a0b2d3a479ab2519641d8353d339794932ca7116ca4f89534dab0d102449a2dd) (br 151 (k 6 11 0x21a98a4a689676ea9eb321aa712d48e026e92d3253392858f5f552eeb0cb523164dd29e1acb1022ec8b4ea1a4790f6a9a707) (br 172 (k 5 9 0x53e1ab323ca714f0711ed115f5a92e968b291b2c23d6a5997add) (br 193 (k 3 6 0xdd14e698f64596767) (k 6 12 0x2cca732cd137415cddb28cb2cc8f34853ddc65d14b34a48f3d8cb344dd4952b8586ea7492d168216637ad49743cd36ad9c6e9a228b014c54912d65c9453c3486a92d1376cf91))))) (br 146 (k 5 14 0x5f9825a9a6d52f5b264a1a5466280a1f2f0b543d2d80a1a6e9830b) (br 148 (k 6 12 0x345972476702cb252d48e1a9eb2c8f20264996a7123ab8c13294ebf15743e1b3125a6496743e031f) (k 6 13 0x1474ee92969a251e629cb242fe5e699a287b5446d0f42c694ec75236820998daa7411d4814364611e59c8d3b42d7a4bd234f66a4bd0b43c85b4dab01))))))
(br 130 (k 4 6 0x64c7c97cc5110b75f95a88c644653188a5edd) (br 140 (k 5 11 0x8d15a60a4611ab72b4c19486497a4088b415dc9f88afc2acbf1ec9f88a4630652950c194a473d) (br 136 (br 95 (k 5 11 0x99cbd413541988abbaca4f949364716ac1c5bd4583cc4c51aa62cac2ad3edd) (k 6 15 0x142b6c04dd12b4c54f6582f6e8c927cd583a5441d2b83149293776861699889254ad2848323c91a5b4f12db1d0cb380a6223d014c58a0bc896e83ca748f1924eadeab1526cd146cb560f2f)) (br 148 (k 4 9 0x15746d964794ea1cf4a0a5a47966a1cbc95) (k 6 13 0xc5858bf8bb24355963da763762e4be16d90a8b24d99792b311aa1526ca042ad452348135cd4bd0b7659a25688247b565e4f4815e5592b2bd354ba2b2995046889f2856a6095ad53c92b01))))))
(br 57
(br 72
(br 130
(k 4 6 0x1a298c7c27e2250e3668c640f71988a5edd)
(br 140
(br 145 (k 4 6 0xb32fc4c9930717ea2b36634ddb293f11) (br 136 (k 6 10 0x11eb3374a720e6ed64c51822cca7b3a5483e0c8d856e346f164dd25262e8b773481155a5e9bb8b69439a093ebf) (k 6 10 0xc12f48d264305255fb2447d96ada365f52d516862c35b28b43ac88da5abf517223055b2368fb2e7a2e29ed0ecf29)))
(br 136
(br 131 (k 6 9 0x5f864dbe5eacaac8f152374c52c53a225013755656d1f610a9314d99792d6b562366ceacd142ad5a4a996d5) (br 128 (k 6 10 0x32c374d24f9aabf25419d431ecb7b3ac443d23569299697a1325aaac8f46dbb2f0ab5f94f539452ad67831bb59) (k 6 12 0x952fc4eb1698ade408b12cc6b254bf55a36dd0f653e5e292649526ca1699cbc2ca54629126ed6454afe4acb)))
(br 148 (k 5 12 0x17e9eab2cb11e8fb54cfa7a2feb62fd62ac91e5393d51d5965a3f1b16b5061e8da2f2f23f43) (br 150 (k 4 7 0x10b4bc2932fa09795e94141e464be6b01) (br 152 (k 5 10 0x649826cc1cc5374aa9ba5ec051b202688ae99c5c83a3723) (br 154 (k 5 11 0x6089e9bb072e6a7c2e5e555795148f8b8a9c1e466ac04a792f21cbf4f5968fb645998ac9) (br 146 (k 5 10 0x166cb62e0ed9304354bd87c041bdba4f5418098a4f5a2608d164c2d3b0d5809b2649a2345bb17) (br 162 (k 3 5 0x5665e8b9ab41) (k 6 16 0xb0a37592c2bd3543571a41d1b3567a31aa1afa8d9ab59132c6ea4a95e6cad8885a466ad95595e57d17a6ad573242ebb410ab35553a0d445565e3564749))))))))))
(br 101 (br 83 (k 5 12 0x9aa3e8ca0a6e90d46592327864725faf0c923e6c2256a569326153a4296c4165e5ae22bf) (k 6 12 0x26b251d52e4591e204893253ab508ca3c8b5a982991324793ab71194ca4a609a25b9015fab42d4854c9164792a16a9925506b3)) (br 131 (k 6 12 0x465394c52d163010ae4f945358f629cb345853a2d5b16f162670d274b3d1676bdc4469b544c6233506b599a6498b63db16304952cd161eef72f) (br 143 (k 4 7 0x11b809a286ca441966689bb052026e9a30b) (br 95 (br 157 (k 5 10 0x119344dd4f50d21ab7266670b719d9788c9434e1a9ea4a6ecbd1b) (k 6 11 0x1114d5052d6478ce6996623d265aef66b2226a85a8db6b6098b6ad9b56d6e21b0153d494f5314965e8b08b2cc9356e029ea0a504a094f054a63222ca786a4b1b)) (br 89 (k 6 11 0x1734ee369790f5ccf6a7069c35018590d4c5254650134cf68f2e691891c0519435a641e5c48d0f80a0a34cc943e4a1ec8f8c9bb670752235122d313261a9ea4a8c9a34f) (k 5 8 0xdea7ad51943cad1063d916dd13b1ad061824ba0c67a7916d1)))))))
(br 52
(br 72
(br 130 (k 4 7 0x98c7c56855ab49d888f71923288ab2dd) (br 140 (br 136 (k 6 15 0xb33745b53a6e8d1aeead27ca9324b5374ba3c855a36ad2752d13a8db775abf0b32aece9506f10c5968cdd04a3cd05775f92b8318a369bb59) (k 6 10 0x376b2b3a6456a044c95abd0e2c915a2b7430d12195f8fb2e7aac943266cf294945b88f4957e24abf25494cf59717)) (br 148 (k 5 8 0x15644566446ce1a2bfad8ad2f442cf596a1a3f01) (br 136 (br 110 (k 5 12 0x2b4cb28452599b3a5eac8c91bd334951722d7eab2049d15695a037d25f1b) (k 6 14 0x9d11e2cc89284c5254b127658cbd59a28952cca1558b5285ab070a2d04792855a2e97996c046a85fa8698a569d124813551bbb8992c84e8b52eb5abf0ba98a032f5671acb)) (br 152 (k 4 8 0x11714560e1e808cb2fe2f254b4ac97b23) (k 6 13 0x8dd64812f45667ab28d9566ba264a9d8b4b41544d51234be826ad25451074cd92505a26c8b12f602324c534501859496aa7617f411626ac062f252169da2e217412f6032d))))))
(br 130 (k 6 16 0x6a90a479830d2229c97e47850afdab1921a8cab447d2b6a98297b4417a46a84d98c95a68a9e98a7a2848f234952749f2ccc12b61a2c90a51cc98fb2c459a2dd) (br 148 (k 6 10 0x11e2557f0d17e17f113548fada371921e689413457e41883346b647c044357e535a31f2462fcd98c91988a02cb) (br 133 (k 5 11 0x10e829e9ab0123ed91aad14e52d202609a30d0dd32e47a9f0d598dd27656256a0ad4dd48d9711) (br 151 (k 6 13 0x2aa6894598c1cdd0b54cd7e689ba4191e4ccd1599771a24c9648537596a7c346585dafd3b32ede99a7b252ce505255f90647832d148f3560e1455f92a68a2c83a79233759701) (br 136 (br 101 (k 5 11 0x13a56afd6702b72abd98c830cd7eb3ddc6497e5921a47a36dd) (k 6 11 0x359764191ed13748391e5d8f641ab44ec6b0ec7b868932b4956a91e29f598d88f376ceb3145478bb22cdd4e9494cd19345016a8b334c5b8ce4f93395a2c8393f3b8684c5414eeaec6a8a8b2d636bf)) (k 6 11 0x3048d98265cc54919660b24344bf32e823a9025e82c8e26eb2d3964c652d1961327f55cd98d957478b12361b01)))))))
(br 47
(br 72
(br 130 (k 4 6 0x1414c45ba36305a3191171f15add) (br 140 (k 6 11 0x8dd64404b3314ddacc442ccc5346b32918a5596e60c5c22c7b27e2291a529516e5594346e5246e46102249143327e22bf2825e8cb2b71b94a473d) (br 136 (k 6 13 0xdd06ad9e02839ba8760c6e98a9502111479a091b4f85ac1d254a5016aafc5aa8e2e6a7a865dda185a66cb2ccbf3164a099a0a1e91ab45d4b494af42fd568db76022c699b2c7b5ed3b2ae0f2f) (br 148 (k 5 10 0xcb255592fcc135465ab6acc6c50596b3a164f5458bcbc59e8296d0d1f) (br 128 (k 6 13 0x6c90e3ca345651a39114a4944750dd9e82ce5ed10db5523c871e68299055902cb20c8f157072ce5e15a32a64819e8815fcd4688bf568999e8ba36b5447aa65f8d9265aabd) (k 6 12 0x559421d4bd6e92a5fa3e83b645565e2ccc525616c91072ceb25b926649164bd3d50495354c985a7632c8324c5fb662ed10ab32e5f31))))))
(br 152
(k 6 13 0x5ab24bd4b5011ba23c689ba9d4351bac98f48ece48c9f5fc45351966ea36a391b8090f868506decb5450f92cbc56e024650d405968fca4689665f9ba444c9344c1658cb3765f05)
(br 162
(br 148 (k 4 8 0x5997f01232d12329ab2c80a6b5b4f51f) (br 136 (k 6 12 0x11b17e2fd598ca6acb276ada6610c6f8cb44b9ab6b3a9e5f94e20d6734ca72feee23d6729d4f218df0d2ce4197e47ab665a9f012be9d8bb5ed3b978a14346bba955ac93b1eccbb391f07) (k 6 14 0x4bd494e4a0a730521a8fb25354b4a0a1e86a1664a732512fa09aa9ac046482f56147d42cb2ccad374a9324d182a7719)))
(br 172
(br 42 (k 6 13 0xa111c590d388a468ca0a8f25a91a2282e644650547df485a5a8ca0b5320292a0f1b19620268a857e46566d52229c8a7265a280a3264c3465a0329) (br 32 (k 5 9 0x659a3194f442d9668c9453d665f8b565c34356228ca1b0713e53c04508ca59a1add) (br 2 (k 6 11 0xd14153d4a456d665f9970d1a24a59691c644c91edd22291a6b07142609295ec04324bf92a7a4a850b2cb3346322cca1809191ab118389d54dba2544056a5fa84a91a250b261a2d) (br 22 (k 6 12 0x88992cb193250a13059668c6456d9753d669594e3557e16aa123ca727d970d1325e98251d4301196a993a434f62ed1edd27686a023550d88a3691a6b07) (k 6 13 0x1aad13743653388a1e9aa168dc94918a12d62264c344c90d375426097b01047185651ee23191a2869bb051969ea0329)))))
(br 182 (br 42 (k 5 11 0x10f225ab0134480cb46aa37112226ac341aabf88a7b191618ca230521ac9) (br 12 (k 6 9 0x4bd3942c6ac044065e40a4664c34838d5436ce3549f5fc44434bf8892a9ec6451c6accd3d8ca568fa1b05) (br 2 (k 5 8 0x40492c450d4645053d8cc14c90d580a1a17ad9929118c8a0a7b19829922d) (k 6 9 0x649a32514e54c04889930d05eafd6788a7b190c1675755863288993051ba46cd580a3e354c986888b64c9928b397f114f6320d1a0a7b193260a2d)))) (br 192 (br 22 (k 6 12 0x5060a6aa5a9dc646ea3311405291115a9a30d2728cc944be2227ad95e53992a324be5232cd13760a55) (k 6 10 0xd559d3d0d523e4a86cbc659bb05197291ba3451192a02444c98691151d3d8c93d344dd47d0d82a524121a2fe228c888c355346cd582a5222c4c9764e982d91166d17627901375a645ad46ac3c8219)) (k 5 9 0x8dc44d54d4356229194d94d9c80a5a689ba3564a4e5655361a32e532f13953e1a8f9bb05)))))))
(br 42
(br 72
(br 130 (k 4 5 0x2628fb44888f719222dd) (br 140 (k 5 8 0x2645663640af4c9193172b25592ac18409569f5fc4459d43ac92a2b4c132e7b29) (br 148 (k 5 8 0x8898246d66ad887cf55925b2f6592da1896d9e3f01) (br 136 (k 6 13 0x5acbc87324bf92a62cb15b14253a2c831ed1e65902559ab0706ca0ccb1ecd3478a12b8b132a8a2fd594be366ac04448aca24d9162c9558d940a36dd) (k 6 13 0xb0af48127ab6aca41cadd2abb41544a8b546ad14649aa324d56c8c9375171a30ba08b1282d580c946c84c9628f14e6ea04acb560264cd48d844ab26ca032f92a4731262264b148d355e479226032d)))))
(br 148 (k 6 13 0x1664191eadc04ad46459b4413268ad4b327cad29e1a9e92d48e025653d8cb2c3460a58898d9e031f) (br 134 (br 130 (k 5 9 0x11f5ab2c8b29ca9192b33745b9165d9664b952d1) (br 133 (k 3 6 0x16a919a66ec44d5) (k 6 16 0x29cf6b293e5f8afb06bf4b4dd59434e8b6f4ce5f1112d34e22d554c88a1e98d354717e4f8d357cdd41cb397cec465924bc5727e2323))) (br 130 (k 5 11 0x11f065af4c1235425395259c6498a7a8fa32a2aa66ab448da22dd) (br 140 (k 5 7 0xca40af456a7260d04c91ba27d1b5f88fb3c4468996d5) (br 136 (k 6 12 0x344dd32c4ad7e6e9a26595736533cca3c34ccb47876495a94c49223ccb2b8499a68f32e2c508bf32cdd47df45f95a988ad688d95660345196d50bf29d2b32e026ea631b) (k 6 13 0x15983a3f0132cc14b414298a05530dd4b576698f6bda3c5aa1e9a9a696b560e2cccb8dcbc2b52f46cd5808d39c982658d568897a730196c2c55d1e25abd2c4a7d063723)))))))
(br 37
(br 72
(br 130
(k 4 7 0x98a3ed109f5f95a598f719236dd)
(br 140
(k 6 12 0x18359166374c5acb07112b268ca51704095c9f60e2294a540ada0c4465b23292286e9568bd053b48d2919929204abbb8219bb114fafc2757aa094127e5213ecb09f5ec1e473d)
(br 136 (br 110 (k 5 8 0x12b17e62c872851f61099366c28110797aceac92a5faad1b) (br 131 (k 5 9 0x2c6de2bb169d116318d63d9668f15aab1124c8b1566926cd144a962284cba4b32ac9b2d5) (k 6 12 0x5f8b794f6861699cbc9510e97aef59106bf9282fedeada672598b2c598d55f92a2fcb3588bf23cb3c19234b45d1b65e162bd1b6b301))) (br 148 (k 5 10 0xab24d5b17ecb1ac830ba5ea5aad95a8f246b350d1f) (br 150 (k 4 7 0xd1325494c42932f23723a0a6a42d7b01) (br 152 (k 4 6 0x56dbd0146d171625ea3723) (br 154 (k 5 11 0x2fd6147859a4a87cbd1755a8a2b479524996ac044057e59a5617e454ad968fb64c9) (k 6 10 0x114851b5323ad0446e46b1123568dad522e4f4b185af46a9626090764a02404dd304c5344c985a761ac8f254bf3262f25))))))))
(br 152
(br 148 (k 3 4 0x1013451f1a2cb) (k 6 12 0x40458c3417ecb4e93351d6f478b3c1ccba284fa8f1934ca7a8f2d17e6593f238684fafc8f32e37110cb88cd4868bf1c4b34588dad48b80865dbd0192cbc4357e59a3e3052f689ba304c93459705))
(br 162
(br 148 (k 4 8 0x5690647c04d10bf2cc8f8ca7a9ab2d1f) (br 136 (k 6 10 0x23d4f86a02b315b8ca0286afc358f6598bf5d91669c1c32519414bfb08d932482d86ba24a809922d1763392e17c889720baf2036741c80a1abfbba6acb) (k 6 14 0x2730521a8fb25354b4504c997c9497ab29da8e1b4b11d68221f2f9a9ab0117a6482fcb35a8de99917776455d3460a9da1f19)))
(br 172 (br 32 (k 5 9 0x929298ca1acb17f0712b0110694916d113253e1a5491e94acc2fd078693add) (br 2 (k 6 10 0x1764991641afc2dd3228f7718294d85355a8a6cb13a479aa23d8386a52d124a82a325494f8691e404d194acc2c4c94161a478bf23ec2dd) (br 110 (k 4 5 0x32c82a329d0632a6c28f13264a0b0d) (k 6 13 0x182a1458d613ad54bd262dda641afc8390641d7645b445a885a6aa78feb54b9822857e2757620cbf41c8f5b8534fb2c5fa9e1d8d32dca96a8ae1930d464ca478cb3456740652b3)))) (br 182 (br 12 (k 6 12 0x83a4b1111647953014646aa37050d5808d55347520523444c98689e886d93264a446323551f3750d46e0a2d) (br 2 (k 5 8 0x43499a4b11465052f44e902c92c222d258d905869192a5aa435924653a2d) (k 6 11 0x82a03410a9809928ca0ab50c94b5196595b2523e92a0e56ccc6590659b446894259a2c5a8b6415192a5aa408b51bc8b496364454d25a8ca1687b55058690d64925222a3c653a2d))) (k 5 10 0x8323ccb5ec34e4a4c9a2d91a2459b42b61a4353a2ccd36a8bb47982b506b435963d9167f43d29))))))
(br 32
(br 72
(br 130
(k 4 4 0x23ed118268c644295add)
(br 140 (k 6 9 0xc10ddacb07110c5ac9a329183170dd88a464b6529511e60896b2c46a82b730652918219ba9f88afca0a533d) (br 136 (br 110 (k 5 13 0xb35f41672f556921672f6c992c1ab22cd0b4a97eab1b28125f1b) (k 6 13 0xbf3247b2ce1932f255592fe4acb116699663d931364ad4eb1640895284ad559493668a6ac1c1672f2d523254d32fcb1568ba4a57a4a65b01)) (br 148 (k 5 8 0x87916bf27acb1965fa2e91d9c68d6c5facf1f23f43) (br 150 (k 4 5 0xa4b44c94c448e822257a4be6b01) (br 152 (k 4 9 0x1410659ba8bdbd834065f250b155a3723) (br 154 (k 5 14 0xcb2a248d1e4bea611eaaa9f2f2dc6597f254acacaf307558a4cbd59a28cb6ac0423cd580b04c9) (k 6 13 0x156a9133551e4d95e559354bcdb4566823a96223d7a6acf41ba99236826aaab490ad2346d35683451b258982504b12f4d5809921aad130497962c985a762b26ac04c11aad13262f25))))))))
(br 152
(br 148 (k 3 4 0x464659a30d28301) (br 130 (k 4 7 0xd1375394bcad232648ad68b2c32e1ac1) (k 6 12 0x5045c562ac902658b5345930d4b486c045bd1e2824fafc6eac468d653a41c56b44cb4068a34d1948e1a28219b06bf32e37110bf88a7b351baa391b809a25bd5143e4a48cd343e1b2f)))
(br 182 (k 6 15 0x2c4ad2a5025e88f9a9aa91c04205352f6032d324375624b50f34d0b6a99291c3483945689ba4ce1a1a6d93264a80c445e98213a969ba5eafc60d656788c64234b3346326e9514461a9e9413263f05) (br 172 (br 131 (k 5 12 0x13d5052d4e5011335450192a7a9ca5a86cbcd508b214d32ed02358a743db260c4535) (k 6 12 0x3442848d4b596599a3194f4464c9658d568c944c916929256884eb4499494b565c342cd7a9e8cb86c045397e43566dd)) (br 202 (k 6 12 0x3746897988c948d9ab011924e52d496230d1ab1921b0521b292729aa5a68a1a648a4c1cd125b012aa96b230d88a46446321970d3752b47e0a15b014665345) (br 212 (k 6 12 0x9d24b0d2229ab552911a568da2ecd322cb6494d16c8d5878fe430b3a5ed92662264a0a94d843f9055a8d587cb488a523461b7b24a356024e549404c93230d889114ed238c896c065345) (br 222 (k 6 13 0x4050d0d9225393257eba92597c44baace9ec644f6329cc15290d5809a2969929aa1a91a0a1b29ca93074046597ea7c36224453b48e3247e5345) (br 162 (k 6 11 0x149505354b525179366826aa6b011a264a72a48bf32d918692d80c445057eb38bb94e46b2cd13760a9d88d91c6465a929ea3f29) (k 6 11 0x3746c9a21aad92257988c94a39b28d9ab012466492d4955188c343461a95a3f0525ab2a7aa9a82a48689bb05a3a7627c8d306471912a5994e4ca8329)))))))))
(br 72
(br 130
(k 6 8 0xa0a8ad925e4291e56cc4649b26891b59c7c5b9828d855b05111825695b25716afc6d7f192229795add)
(br 140
(br 158 (k 5 8 0x13abd504132cb3d8ae2f6824fca432e82608ae374c14f84faf60f23) (br 95 (k 6 13 0x204752f4c91963895a608de5b9924b722ac8c1b3ca4324e256983230422b4b38b3c1d948a10d773753f11) (k 6 9 0x5ba3660d6448d1e4e8dd0b36ea1eb221f07110cb314d1acca45b98317060b262e156572367b27c59e0e2259e5295)))
(br 136
(br 131 (br 106 (k 4 8 0x954eada5ea5abf12655ab45596acb) (br 162 (k 5 7 0x4c955a49b32f2c4548f244955a49b3672aaa4a0359) (br 85 (k 5 11 0x595334045fa5f6f0fe808561b9a62df0c4e9ba56ed49786f5fe9c6e94256e64bc9538b) (k 6 10 0xc52544ee5e4ab06ac89dd052f27d7e58a744bcb14ee2c69916598b6142b7dad993db362cef660e5625e8b34f168f)))) (br 128 (br 172 (k 3 4 0x1b46aa52bd2c2dd) (k 6 11 0x51529354a093e2b5496aafc2cc7b2ac75204d5b3a54156bf15aa715640b74b3b3ac4539662a5493157f83054d046ac3d23568ba2a5991e4994a65a4a57a2d47945cd926aaaa65bb2f)) (br 110 (k 5 10 0x58a74811124cd6fa7b06acaac55afc5f95a2b8ca408ad55cc42ccb14e97e132b160cbf55cad1b) (k 6 11 0x58a3c9d04499325164b3ddd2a4b4c948d0e2ad255f951684a49938d364a7b430b4ce5e56d3317e8dcae62cb))))
(br 148 (k 6 12 0x22cd30ab344995bacc22cab5fa0ca7262a49552cd319e97d17e47add47978bdacb2c6090f659665f9418b8b391d9cac91b45cd15f9675b2aa4f555a0a5b431aa4a9628da86357231f) (br 150 (k 5 10 0xd132464d253125e1434c8f2a4cbc8daa723a09235e4895e8a7cbe6b01) (br 152 (k 5 13 0x97d04bd0c92f4b15ccb5d04d9635834065f2510f809ba8da2f351964bd562f63723) (br 154 (k 6 15 0x548b24cab2554d357c97c8d1e42d2fa989e95a44ab2cb2fc3c9625fa474f4ac5f8b397c1d564be8a2c450d6479524996ac044c84cb2ca72cd5b8088bc951b6ea568fb645890ec9) (br 146 (k 6 12 0x29aa0b44b1107a4a82c90c9659a6498f655b642c4bd3561f011418086f6e98a0b36ea1e99234d5688cb404c5608b353c952c5930b2373b1b212a35b2cbfa083597f41254b13560317) (br 162 (k 4 5 0x33b593545665e8b9ab41) (br 164 (k 4 6 0x23759246978ea4bd5554d1b4113d91a16d5) (k 6 10 0x2f4ad354548f26cec45697ba52b35d0f2bc9536d16146eb20b136a668256449584572057a364996acf4329595e9026a83697a99132d5a0d546a84caacd554e8351)))))))))))
(br 152
(br 130 (k 5 9 0xbb21abf0b74be1ab347c2ed6e4795a60a5ed121a568952b5a229cd164982cb11e5495add) (br 148 (k 5 8 0x11b56c87a470d464d11012f646a08c8afd735653d8cb2c878bf346331f) (br 151 (k 5 10 0x11653dbccb3751b51c8dc04599965a9926894e6ea1f0d107436de87aa325) (br 154 (k 3 6 0x9d23d4546d7f11) (br 136 (br 141 (k 4 6 0x2026e997751965724749) (k 6 11 0x1e489464a9266c7a8e4ac7b32ede32f4e4952dcc8b148f168f1a6498ad375762dd163d9592fd969d0bf59e0e8096765d14565478c9a641d479685d9a6458b6b115ccb27e470d)) (k 5 11 0xb332cdd2f46eb2456e9a2e8ea40ab2658d12d5930d4b42c63647a1b01))))))
(br 162
(br 22
(br 148 (k 4 6 0x17365c6468d2468cf480a369ca9b1f) (br 136 (k 6 9 0x324a794e5697f0d16586a92d129e5659614268b557f1917e4191e59cbf53a9e65c04596722eaa120632275325494148d1934db307) (k 6 10 0x545494e49cc14c94d52d28285a9264a732512fa090bac9aa4bd5947e6b012b25e9922ccad374a9324d1828a96aa7719)))
(br 2 (br 148 (k 4 8 0x15a6891e5392d8f9970123e47d9719) (br 140 (k 5 12 0x35429c8d5091264b2cdd1aad10bf346aa41cbf508bf86ace5988637c44b3cec6e88723) (k 6 11 0x9cc145253b48e1a8fb25354b4a0a1e64a1725099ac9022e9629a9ab0119256cd9177514cd65838cb688a7accd11769da36bf32ca7868ad554d31b50d4b60311))) (br 148 (k 4 7 0x65c645991e5fab68f99701) (br 140 (k 5 12 0x1ec8b29ca0afc68d64569a21772b42ea1324d147d966ec14ac88637ced23) (k 6 9 0x4e4a0a730514986a3ec94d52d2828799285c94aca829a9ab01192292a1162ad83925525a2152acacca713ea8afc5fb2e1a2fcd343d414b60311)))))
(br 172
(br 2
(br 22 (k 6 12 0x1965997e3269f0d17e6594e3456759c04659665fc9432d4e5facea7c643463260a726488f1948146c58acb0d152d588a7641501306169acac96901979aa274b3434d588a6b07) (k 6 11 0x344dd1a26e8f664c9426622a4a7229c4718565689930d2826e9b22d8b13696a87c04182471847b596231927a688cb869bb0521a659a256e0329))
(br 22 (br 167 (k 5 9 0x41cdd2ceaac94b38bd2ecb5aaaf301223191a29e9bb051019799246e4685a0b0d) (br 182 (k 5 9 0x5cd4ecb1118ca1abf21a59af397155436229da169acac8ca1a404cb6a93aa9d9c86a2291a6b07) (br 131 (k 5 10 0x4f5394352d10286c44d524ab2aa29ea7296a1a80cbd35) (k 6 11 0x10147accb98ce16d7353b2c2860286a4a496b6bf21a1190dad8d559e5c68a4a809ba17653c34609932514301658d54a56767149535338891934525404dda0a8e9d8d132cdd404c185a6b2b)))) (br 167 (k 5 7 0xdd2ae99c94b0a366ac0485a4664c35191a26ea1b05) (br 182 (k 5 9 0x23286afcdd11e53ab6cb166ade5c809ba659676710d32cdd8891b82a6b2b22291a6b07) (k 6 12 0xb33743394ecb24a406b6bf17e65af64652570d8d5eeb7970bf86a3229d5b809ba435014959659d9c8098212e87b44bf4042cb2cdd888d13760a9acac9689d4362232daa4953d4e52d4350197a6b07)))))
(k 6 12 0x1aad146cdd11ea99118d8d343dab010dd34d2d888b1a691a4450b6a92364c34889929cc945e99259ca0aee869aabf88a7b19222166549ba68d0551153a0ccca8cfd3d8c99305))))))))))))
(br 130
(br 110 (k 5 11 0x6f95a34ac4535634928428d62a956429c772a52347dbec9312b095b1915656519686c311) (k 6 13 0x2c4a1324c1091d64a2d24c915a3e993295b9494a51a4bcad37c8fd35524cd5b1ed155252d4ad292c2a2c3e86d144456982674bd5b62253c1a54156ada3eb7c29cb3568fa46d0da319))
(br 136
(br 110 (br 141 (k 4 6 0x4ec8cd3cdf45c4ee7f83292629a72f) (k 6 13 0xd3464c50bf459963d8b390f19b0a3c64a321358cad4ad2c6de232836853331786314c91a4b1da91919695dbf4e2933531519cc91911665dbf169d18b319432fcfe4cd8b8c9a6ab)) (br 131 (br 162 (k 6 11 0x4cd432d6cd8f6bd98b53d5665d9c53666d0b2ec6a466c88cad28b2ee712d34158cd9a3a034b2d2a49b2b2a032f) (br 176 (k 6 15 0x504b2a2b2f27c7b2c45fa3c978f65891e2d1a64bcb14e8ec2e8b14e924595154e95cb6a9a969942ccb5314b14e9cc5047b27d2f6496a58aac6598a81) (k 6 14 0x22c8310ed31edb51464990628c83658c5458f658a74458d63d9964914e5f95c51906499163599431516358f6659cc4653a811415947b4bcb1cfb8ea792f174b12754d23244ab716ab))) (br 128 (k 6 10 0xbf34c2e98b6655aa6a5aab17e2a556810cb50e2e6fa9e2f65e96c6c2a4c5b4b72cca926cd142d55aa697b29) (br 146 (k 5 7 0x2a47f2dd35133a290228c954ea52c513a47a8a948a94d596bf) (k 6 14 0x1495ba6a9d204ab2472946ca58bd1052dac94b418b315a2e97a2ccab28cae1f56d20e2c1e53a55a5247aae5167ea7ccca0aca34a0d7f1905e95a96d2d675645eafc958cb14b1)))))
(br 140
(br 148 (k 6 10 0x21c9556459cf4ceac2c498256917a1a36bf21e20883104a3cce962b72230561ac9572dc5ea0c419eb2c56b124f582c5) (k 6 10 0x3048d15a6091b46c8c3895a60863d23a0b12bf5662ebd0ddc48e2608a1a0ebf1c4c18bb245bd6555d3b838c3dbd4554e9e8f84093a47b2255afd5920e55cf62f35))
(br 138
(br 148 (k 3 3 0x192cb192d1) (br 154 (k 4 5 0x5a453916c93646cad264a1f17) (k 6 10 0x21e6cc5cbd0dd58d641753a4be365552d2aa29c8b346972fa9b2447956b0d1c8d9963174346e5e4051f346f646c4b58c8dcbd6f410b132556375554b4346972fa98c553d434be373b)))
(br 148
(br 128 (br 98 (k 5 10 0xa5aceacd740e68d6446587a46aad347d11a95aaabd) (br 161 (k 0 0 0x0) (br 105 (k 4 7 0x10f45d1f23c8fc948bc6cdf) (k 6 12 0x15da15249ea2e9292f4961e2ceaa919414954d55457527121668f9970f48f66b702a4c1a6e251aaea7a3ee945355d87a3e17f412ae3691dec4accb87a3e32d1747e4619695c3e9735)))) (k 6 10 0x2dca96855b3124695269d2d1b12aa4a664d489649826cb2c5f9123e93a3257a5695253582c515d5349d2b6a235a97a34ad277126244d65cad548ad62a86d1))
(br 150
(k 6 12 0x16728b0743c326a6ccc7c46d925e90758c5c83ace65ab687a3e8b98268d048ba0f3b2a6b297acc85ec1c972de3701)
(br 139 (br 153 (k 0 0 0x0) (br 128 (k 6 9 0x1523c9b2a6ab28d1562ad1eccade2b4c5376365368ab112f17f635bd0755a8b3511e54c39564594098f5656353636bd) (k 5 10 0x23e326a307095648b2449526cb2c2754546d9260b1418a8f37cad58a5edd0dd6489d36682d1))) (br 146 (br 154 (k 6 13 0x54766a7b170748d3f1526c9628f0659bb230e4492b6a62ca04649629d0c92a4abac454af2acabb014ee0e25eabc1d4387aac8fd8454e0f1b) (br 157 (k 2 2 0x20f23) (br 160 (k 6 13 0x31a8d274bd31abc9625693a6ea5e80e245269ba50b1c1edec3953b3ab68f8d1a7eb3dbd1f97db441cbd589ba46a0264b4d43) (k 6 12 0x8fe3447f1b2f6f5ad37497db43156247e5f712f4576a287a022969d3746eac44093abd46e47590c9a59ba47d57aaa1e2d6a7ab65fd4c4eb2c8f316a7aac649b34546e474d)))) (k 6 9 0x4f4b1534a6d14bd0ccaf51e624852b54d409352c4a3a9f4d55c8ca6a82a292f9ac7cae96aa794d564bd3165f1b))))))))))

theorem main : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1.H3 := by
  intro c p hlo hhi hc hp hq hsym hr hb
  have hpv : p = 115 := by omega
  subst hpv
  obtain ⟨F, hF, hmem⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl
  · exact use [(114, true), (123, false), (115, false), (116, false), (117, false), (118, false), (113, false), (124, false), (125, false), (112, false), (126, false), (127, false), (129, true), (97, false), (109, false), (103, true), (102, false), (107, false), (132, true), (122, false), (121, false), (120, false), (119, false)] hsym (closedAll).1 (by decide) (by decide) hr hb (by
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
      · have hcell : c 130 = 0 := hmem (130, 0) (by decide)
        simp [hcell]
      · have hcell : c 98 = 1 := hmem (98, 1) (by decide)
        simp [hcell]
      · have hcell : c 110 = 1 := hmem (110, 1) (by decide)
        simp [hcell]
      · have hcell : c 104 = 0 := hmem (104, 0) (by decide)
        simp [hcell]
      · have hcell : c 103 = 1 := hmem (103, 1) (by decide)
        simp [hcell]
      · have hcell : c 108 = 1 := hmem (108, 1) (by decide)
        simp [hcell]
      · have hcell : c 133 = 0 := hmem (133, 0) (by decide)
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
  · exact use [(114, true), (123, false), (115, false), (116, false), (117, false), (118, false), (113, false), (124, false), (125, false), (112, false), (126, false), (127, false), (129, true), (97, false), (109, false), (103, true), (102, false), (107, false), (132, false), (87, false), (82, false), (137, false), (142, false), (122, false), (121, false), (120, false), (119, false)] hsym (closedAll).2 (by decide) (by decide) hr hb (by
      intro q hq'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
      rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
      · have hcell : c 130 = 0 := hmem (130, 0) (by decide)
        simp [hcell]
      · have hcell : c 98 = 1 := hmem (98, 1) (by decide)
        simp [hcell]
      · have hcell : c 110 = 1 := hmem (110, 1) (by decide)
        simp [hcell]
      · have hcell : c 104 = 0 := hmem (104, 0) (by decide)
        simp [hcell]
      · have hcell : c 103 = 1 := hmem (103, 1) (by decide)
        simp [hcell]
      · have hcell : c 108 = 1 := hmem (108, 1) (by decide)
        simp [hcell]
      · have hcell : c 133 = 1 := hmem (133, 1) (by decide)
        simp [hcell]
      · have hcell : c 88 = 1 := hmem (88, 1) (by decide)
        simp [hcell]
      · have hcell : c 83 = 1 := hmem (83, 1) (by decide)
        simp [hcell]
      · have hcell : c 138 = 1 := hmem (138, 1) (by decide)
        simp [hcell]
      · have hcell : c 143 = 1 := hmem (143, 1) (by decide)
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

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3

theorem omaChildProof2 : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1.H3 := OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3.main

end

section

/-! Compacted lane-parallel no-fold `rejectFast` certificate for `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H4.R1.H4.R1.H2.R1.H4.R1.H4.R1.H4.R1.H3.R1.H1.R1.H4` (p = 115).
Adapted from merged/open W(3, 15) and W(3, 16) lane-parallel propagation and compaction
certificates by Michael Siebert, @para1lel, @bigdegenenergy, @jmillertasirio, and @wholien. -/

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H4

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
    ClosedState 115 238 (0x200040080000400000000000000000000, 0x10fffb2842008000000000000000000000) ∧
    ClosedState 115 238 (0x400200040080000000000000000000000000, 0x210fffb2842008400000000000000000000) := by
  refine ⟨?_, ?_⟩
  · exact (br 142
(br 110
(br 134
(k 6 12 0xa31c5622c51311264a90b52c892175414e47d1c5524c4494447134844546bf272b544932d11a2d09622c682acad2a492742e222c662c9146389124e4acc1d523c93319)
(br 141
(k 6 13 0x9eaa42ccbf9ed243328bd067ad9292b114f68a8258cac95b246cda513226a4b060bf6899307adaca14e93b467b39095b64d124923da88bb67333116698a8625d4789a1711)
(br 85
(br 136 (k 5 10 0x49d190927f42cd324e8c8fe859a7a7232938fe859a7b524e8c8fe859a26c93269e6497) (br 140 (k 5 9 0x73225525a98926522cb0cb62499ab94f9ca8e4ba8c489322459307) (br 108 (k 5 9 0x29c6144cb5091504a19e842aa5352366295b2c89a64235064491ea392ea3) (k 6 12 0x48c1ca10cb2cf1241d13649076c46fcf54da48a8a7aa91fd322a549266e237ca32a3075357513d548fe99acb442a492a69325e46164d0414f0768a82508a32667b39048aa48d6594632d9331))))
(br 93 (k 0 0 0x0) (br 149 (k 0 0 0x0) (br 162 (k 6 13 0x18329cab94e8f17e4915da3395a4265a250963490bf68d4441db34104ca44395445391b5765a0e2824cb467319232c9) (br 169 (k 6 12 0x15124497996d94c46f94638b44c9051a0ecb68ab628d929dafc839beb119697a0e41c87519be244d94c4a1146d1196adafc85ac51e3b08f659a606b839cd464910732d7e5893128451b44bf2c51e57) (k 4 6 0x34ca32c4bf0df5897a59a2d0b))))))))
(br 104
(br 143
(br 73 (k 5 9 0xa90e23191a54a4e5b1aa3991e869ac839aa4e91f2b1668b) (br 89 (k 5 8 0x2345f9cc46a7423f36398962d4c985ca49ca830d16a5f942d5) (br 69 (k 5 8 0x6f17f4c56a50a3c4b8c9ce93225ca494a9aa8a72a0c349d) (br 57 (k 5 10 0x2fcb12dc2f96c6b1225a94e2fc9754883d4d9b60c4b435824156ecb1630b) (br 53 (k 5 7 0x16a4a9828f30654a830d21654b544369e2f8d5bba26a3) (k 6 11 0xb12fcb705f47d2c4797ec18c925cac2fc2c5f89d4b86308649cc6b547886ad54e3549d1123e8c649d7e8f548438fb2910f0d6081f46d244b625a3c6721c43a5d6ecb))))))
(br 88
(k 6 12 0x107a492a8f29c5ba726aa22988d983a0c0fe85a3cd5459ac10646a2e0e9ea627344c2dcd523d166f9b24eacc35a0e274839c438a34b742d0643cc9415661c51ea3)
(br 165
(br 137 (k 6 9 0x949173185198cab432a616655559aa94c64305565f946438b549966a911b4e54d58cb3558915b4e62cd3a8d) (br 152 (k 6 14 0xc12226f8a95451923557b511a5b8a9545430d2a49b29cadcb7c65579916e153075451951ca7096b755924a190f4fd47559cc46a74979bea1a9b2925e9ca9b530975495b5ba871b) (br 131 (k 6 13 0xb32856727297d0c4b473b79391c6fa4e9498d9aaa9db42d4c9548a4ad52d285175b855a73495451b9d063a189d468d55be446cab29ce14a8a72a1a765165b19) (k 6 10 0x1431b24cadca0aa36d10e2354e504df5bd249faaea3cf4a793a2dcb6a93575fdaa2ee43a9f57658d517f539c86cdbd45274d5888398971757d572670f2de9fd3e8719))))
(br 55
(br 137 (k 5 11 0x77548feab29c4b95653ad483b4ebba8e468ae3b90e53acc4660e4ee2ebf) (br 131 (k 6 16 0xab22d2b41996598e247a8c519ac55e4443d477529c4199643d6464a541cd562d8d6545759d9968d851cac6b46ede4b62abf) (br 134 (k 6 9 0x32c6594e4e50e465232ecf419c874191e59996a318265891b2c8f2cdbe8dc149da3665a9e53a4ebf) (br 140 (k 6 11 0x2cc8f53c9d1665fb5462c8753eaecb0c135506bf8934a905a48b35387353d97431462cd4f9e97f3909d5192a5bd7f11) (k 6 15 0x22323324a691b88aa32d0fab692b41253050b70ad565bcaa53c7331aa23f91a4e6a64e9895454d94a373128296a0a56494aa7054b66287d0c91a8254d295052343e633d)))))
(br 44
(br 198 (k 6 13 0xbf20aa0cad4f10586d0ca0a2f3d25a2b286c14a14b4d95b8aa305115484ea365d46cc498a82baab211b315fc1c94a62a88aa888e21c51b13) (br 187 (k 6 13 0x15144435505ab8d59ca231903eafd134163343115beaa6b79274bd3a6aa370723294a832b16e3245457945717993166fa5fb555853a26abb793a283756254d94a37310bf8ca823060a44e1f0d) (br 231 (br 209 (k 6 9 0x29d5b17e82c654317e8dcf4538cf2b2764ed464ed0e97c1c94a32a195210e5d46cc46595695a3713) (k 6 12 0x13141d964c56f41eb68da5624c979dafc2f93141ce620c979da8c6aa5286a629ea1c355298ca5a41e1f130df46ede46f1305)) (br 209 (k 6 14 0x25a82a832b17f6756d4f25a43e1b43282b2cf51710d5b932659821673d4a5414b5aa88c649d92d518d543a5f07022cba82946b52856e2a8a34bd05324875484e91e5d46cc4548aa388df1c51b13) (br 137 (k 5 8 0x1b288a72a915471196959566aa5319236839be8d) (br 131 (k 5 6 0xa9244b515b39943c587120d5b9da8c8691e4e9aa87) (k 6 11 0xa32768dafc32d46b394e4e5115fa0b1917e8693b51d0c41ada3894e5f9673d2769ea6621d33a39bea0cac50cc62a84bafc8728c94c156e4e51b31)))))))
(br 198 (k 6 11 0x12d46c82cac82c3496a0a87c4c2de0a87a5b310ab5b9be88a7648d29275968d9234165621c3896e60a370586a2643) (br 187 (br 0 (k 6 11 0x20b19252b7aa64ea373120b0d237130cb8c97eada9e12b19a18ab3549d46e26465114a6562dd2954c9d46e62196bf1ad134161a17) (br 11 (k 6 13 0x618cb5483dbc5fd4c55d145f90e97a746a9972946c1fd566a8c943d3a8dc4ca186a9f6f2b38ab324d62754159cac6f96e292a8c14c946541536520fe5baaea64ea373113b32d7e97a263060b0d) (k 5 11 0x252cb98a93052fd0f4b43060a438c1b2d7f190d55f90e82a5f2b1969da3713))) (k 5 10 0x43d234a49d28635dbd1b0693260a2fe4687c34aba864aa0a4397f192aea3a4f2b0fe4392713))))))))
(br 101
(br 134 (br 100 (k 5 11 0x388c28896550582596e4548e283a1693e344c666bc91988a82432cabca52309bc94892a0c7ca1) (k 6 11 0x9ed040e34154a9243cb4d065250672c10d5a096a545654a53d60c64548e3112228ca64414bf4f6322fe22a1)) (br 140 (br 148 (k 6 10 0x2a5692269e92a991134ca637f22ebce744c92a44a638912b2d552b88a9a09326cdd4674e2c11b2d5) (br 106 (k 3 7 0x549135150511364a1) (k 6 12 0x4c493c7c4ad0c2552288d144aa8b7d37245d5fa5a6a21d27ab94f4d686285415468a889351b94d5825bd4efa8f106488a34c91a2a4c928c91265114491129cc92652a11ac150aac266a6a2afa9d))) (k 6 11 0x50d510e4609b264a3460cd4b725246d92889c49893188a528908db26624cada4c6222632960a5460992236268f91b10aab98a8416f3125489948b72646d1f4a924e54a25b33d)))
(br 95 (br 140 (br 106 (k 3 7 0x63c879e89a94b0489) (k 6 11 0x9715757224911464ecae39a1a5d85b325562ae72c12829c93b4acab6092250adc4e9459da1a45ca755977072765bc7d2a53a509821ad2b479414cca75585d9bdb915635a76595de1b11)) (k 6 11 0xa72d44ac1d2b22e878a75e5412d496c5e0f3108f98a844e54941d8295a533d25264869ca6631f0b529d6216b11549494e4a9608c12245aaa652156c128d930d)) (br 134 (k 5 11 0x8fc64a0a72284a92acb534e222c48926652284989433d28d058c907264a364acc97) (br 80 (k 5 8 0x459a68f1396099244aac232d528258a733d83a6241d114c636b3) (k 6 11 0x236a995647c1c558d94ac94cc5668fa24324c183a5414e44b64953060f3d1aa225495b47d0a5131aaaea76359767128a1ac8b478c922556a70ab23cd559a560f19)))))))
(br 137
(br 130
(br 104 (k 6 12 0x56997271dc55d9c4094632ca32b5568dddc6fa361029751d2745cd2108bf20c60aacaf5310a5698222549a69be286368d0574365240a568d894a9377375572f11b59906b1) (br 110 (k 4 8 0x222148a630d3c378a73315a88c5cdf) (br 89 (k 5 8 0x468fa14d3c5891a3e87715c53330718891e65a9c48942b514edf) (k 6 13 0x30445cb55d83ec9c5745c6f29d5649ca3958b529e36bf12a2730d164952b5828c84faa622465124445a957195084ecc5492850d465922853d525b2cb))))
(br 139
(br 128 (k 6 15 0xa9093ab37d5a5a964d671d596509a2b52a6a2afab99276aa52b4afc2f672ac8bda1a8a9f852e7365355715667a2f6763553f2976f2f3459aa53191022bade24d1e32cbb2d556dd) (br 148 (k 5 8 0xbab2c8f06965a64ad304d50d58c8bf64d6756967989a311) (k 6 13 0xe25949f54eeacb23c1a5969928a5955647ab4544d1366cacd96fbb93ea9c1c2a499346cab89929ace464a6ac10a368982d515546458a5ed1a288c9a3454e899a969ae2c8cd152f55896b45ab11)))
(br 136
(br 105 (k 5 13 0xd941d192856641d628695a41d7ea717e53a0e435aab516641d5a6ea6459a0edf) (br 84 (k 5 9 0x4aa028c92d465a25fcac86a023256632519689bf6d244bd) (br 63 (k 6 13 0x142b30a12ad662ada32d15f9390e4ba0ecdb222aee6b4907aaafc2ee1a4e90d5592751e36dd0d2bb93e345ab19) (br 49 (k 5 12 0xd52534b05ac9e1a949ab2b15b1b1ac7312f5393ecb10e2b97e8392ea30d2979aaab) (br 140 (k 5 10 0x2374f49d4715a274ad389ba176553743a6923694ddc8d93a94a7cd524e2b471374d2bb9aa2b) (k 6 10 0x14b554dd544569ba404aaafcc91478db74e214ebf324ab3743a4bcb135457350e21a2715557e55883d54d16491b2adba324ddb98a7264d112f659326aad4852ee5b27))))))
(br 151 (br 128 (br 135 (k 4 6 0x9588d55a9c6a956b516655b44df) (k 6 12 0x25ca12cc93a869aa9c5a8f2af8b350ae632d3b24d2e419772d1325994e29d6a68aac4c9621c4a3265075a9a246dbedd2ee4b8bb93a0e47da232d2b46c932ad4ebf)) (k 6 12 0x6ccf4304c9539bf3127298b44aa9a619287b44b134e5250cd34e6e2286549a729b486896329ac8c1a486896aae9bf0f374549a6a4da6630d)) (br 148 (k 6 12 0x344c917e6493c87a9c6fa732b34c59cbd29e3ea38539a2b525e4e5596b152df5361e29d3b5fc04698d5879bf1516b6598250cc1a39775f5478d9276a98b3561f19) (k 5 6 0x21e2d57f013052d2024097e25ab550899afd8319))))))
(br 157
(br 128
(br 95 (br 83 (k 3 3 0x10d21a8316e19d1aab) (br 139 (k 5 9 0x514570d651b541530728cd6ab0a36a88155964a14c51b) (k 6 11 0x245565d8f24095249d5746d0753d2937d040ba1ecf48d435aa4358241c975182ca6286a0ca15bad428daa409568689728e5e4b5193754d8892d43652d1))) (br 131 (k 6 12 0x5ace54b49ca0a9697a6a8bdf49ca1e8aaa2a5ed42864688a5f990ab88a6a8bd1487a3293a6b531625591a2b33d6354d235424486facd2a569a2d513d1558cabf4b566471b) (br 83 (k 6 11 0x86a5283111466523761b6724c25a5d464c59e4955baaca18c1234b7559277f0b74648d37d1155a1a8dacc869574f10f869022dd19235572b) (br 89 (k 6 10 0x42c43d6e93cbc465aaa2a522b97755cac49daa4f61a4f6535b52c2d5234665216b2f51cdf5594b465ab67) (k 6 14 0x28cdf12655a84dd3442d4d13765e9ea4e4bc6b2b4dd3449528c6eac4939bb59a18a13752f49c3765eaba2f43b386ed66b64b46aa5e55cae9e83)))))
(br 110 (k 5 9 0x151525314e48daa30b10d8390753e3628f1b59a562a7072b62e46e17191561c4d386a3711) (br 134 (br 95 (k 6 9 0x152c14e4a8a7253b4451b2456c6468a32d5292af9194b55f53e66566a31112a256cea1a92344b5bf94f29) (k 6 12 0x56c97dfd06a78be3b8a3564b12cb2f8393d10b2f2c54ed12542c52f4193d3552f838b153ab4428949bc431a285ac8a0a66689932342d2958939525114a4879425a99269cc65e4a5494667ab3)) (br 131 (br 136 (k 5 9 0xa74bc8ca5a5095a2b78646716d52cea485fd9d592c535adaa22c68f45) (k 6 10 0x64aac9d2831b4d4d55245f49529c9ca96bbd4ca5a6b451a29d3562e2ad1b354346362b5aaa2d2c596364093a559bc60ae29894259cd64719)) (br 140 (k 6 12 0x56c2de7a51d0c4a86b51cac50ca15b95a4a58214656983179ca362537727d4188851982889642d22f4b4d48912635956a16aafc509526489ed248ddb49ea5abeade4eaef5b29da2b3) (k 5 11 0xd54448127488dbd7d514569555262b29222a2cb446ca9276222a65246cc53d))))))
(br 147
(br 130
(br 110 (k 5 12 0xa0818cc4611c59250854afcb32ada26cb2c9c93d4e6331b2362c61b111a2ad) (br 134 (k 6 11 0x2ae665396ac123cb716294a3250992b3272a88c18cab229cb594a224652b2fd922d552cb0c1a56c19994e3eab4a88e2888aeaa357166a79494d50d1b446b2448716488dd4c8d2b46944632d1) (k 6 12 0xc9445310cb284b13066256c7c235825b8a091a5917a3691a4eddc60aeb1f6595a32d6719199a0a221771bc9555aa55932529988695759d1f460a34ad4f6322ae49966a1ca449d14949b2a0c6e3ed1)))
(br 140
(br 139 (k 5 10 0x1ba8f12a3767acb1aa1a541235a3354b250d67bb8ab2ed4f3785591ecb445babf) (br 136 (k 6 10 0x5954135459996809a26ed64599ba435a3376ce376ea951ba41d43376ca32d2bbb8dcab4bd237a35dc8db768228489404c16a93ebf) (br 163 (k 3 5 0x11b55c46d5b50e7b29) (br 160 (k 5 8 0x15d2f423eb9d5ed6b3abf3d15d4f49eabba32c9072fd4f378a795abf565674f5bb23) (k 6 13 0x2fcbd564d51ab3ddc964838ab2ed7ea79bc20f3d2fc8395b67b2992266b2dd0bab2cad304d546d4321a969aa56e457e21b4356eb2356ce47c8d97ea1b36659a4ab9a6d527e7b29)))))
(br 134
(br 148 (k 5 9 0x2fd43196a197e8f93c345335f99247ebe2fcb356e475716a5f99287a9c5f94e56992d3) (br 133 (k 5 13 0x3544cee656a9e5399695a5b111a739272d130465982c9) (br 145 (k 6 13 0x5252f564c917e4c555b3a5eac947a4aa280d5c598bb46d7e5255783e0c2f88b5255b46e0e5653d658cb2ad1b5f93c60a02648e4d3) (br 106 (k 4 8 0x13388aa6a6afc2d622a8a932d34d0f) (k 6 12 0x60b2559344acc0419660b261e6ecc44cd4f5f96a272a8dccaca9aa8954979c5876e9a61fc6d22d8d5145a93cb2b1a5acaca734e5a1a49527cbf2aeb7a8eb2cbeab11)))))
(br 148 (k 6 13 0x1232d67a12aac97c2f21ea7b997d2aa47966b7196559670f52432cb32ad6e2ae1ecbcc57e5049697e32d5787a473d4fc504bf97aae88d2531b392d23c9ea2e68afeb64b6870110f29cd15f9631f) (br 128 (br 106 (k 6 13 0x1234d424646a3a1e1f44da090f9aa168bcf4a086b1e487a1cfb6d13962549366da6d2b2b68f2a29b28b8aab3b593666a42d239ca342649555a465fa1ead) (br 141 (br 151 (k 5 9 0x14145cd165cb992ea723c29cab2ccbbb9afc5694e5fab24b50a142cb2edba28a96916cbd19634f) (k 6 16 0x17ec1ab258d05391a20992ca84d12b5732fcb332d47a0cf458b072d06927d7e58b06acc44a7ab62833d65a3f0b06ecf5964e5454f57f17)) (br 85 (k 6 13 0xb1b2cb32fd430a9eecb64e4ad2156707059c1cad344d2ac74f9789113c83d067a4a9413457f2305f96d6397a871713d65941b3820e5ecb3069e95c2c3745bab52d5165e5f92b11) (br 169 (k 5 11 0x1553750f2ec56443aae8f6597e5d8cb2ecae22ce723282a2c5c65aaf0b) (k 6 15 0x1ba53a2d6750d7b246cdabe8bd6d0b4acb332cbf2f6479165d8a0a9f2f55d398594143e2e88d1495966658cb2a4b12ce8a5d95c4588b45c97a730b4468a81))))) (k 6 10 0x2b25fc6c479024e9568d896b551b2ae5625ab14be86d1162478bf558b12fd2f50e36dd14e6e9a234d5b0a75892a8b4786894e19afcb7cbc95558d12849ccc4aeadb495568a524a9365ab07))))))
(br 167
(br 162
(br 136 (k 6 14 0x262a18fa4792a545425395a2cebf59899db55d2b52d68c6418ca9a592f9a9630717e8ca7e2b66a9891996a9b010a74158359cbfbb90b379435450b29d630d) (br 128 (k 6 11 0xa1c7d2b41c536daafc6ca0a7e9ea62a1aa31735437682bea7ab2c646e8b131eb1af34b8ba56968d58ccd44e5353556a32c955495a32ca15d9630b) (br 134 (k 4 10 0x569bf05068d056954a9269a62a1cbd0b) (br 140 (k 6 14 0x504d53263ea3ce56523f3d20ea09929ccc52d0d58b90e504d5ab8b2d5e36a394b4f60f2320e28cdd8b9aa4e4d55fcd41927106b7517596376725063656c142a305283754f5970b) (k 4 7 0x22e9cb74c923e9eb645363e95a868ba36d1)))))
(br 141 (k 5 7 0x4352d17b1110188deca9d0cd32b2ba90752ca5a7add91aa719) (br 134 (k 5 7 0x1191a68cc8ca19a72f26638a324ccbf41d013455311) (br 169 (k 3 5 0x10728669c5d2324719) (k 6 12 0x3768f112a283a6a88a3269c8c65c5c3462a95a5a8290134e462de46c5d4750535273058c87f4d4a94be2220268c552b4b52346511ccaacc4ab2a3a829aa869c8389536f88a5e8a8c92c60a9d)))))
(br 172
(br 152
(br 134
(k 6 13 0x594b152622a9911a0cfd2948c6e885765b120311a094991cbc50d499783450ad8cbe82828cb37d2f94a9b0f293470b134646575154e65f07)
(br 148 (k 4 9 0x44515095acf3f45eba5e8c19ec6446a8701) (br 141 (k 3 6 0x11112b41d6ea1c0519) (br 169 (k 3 5 0x1a3054b51522f19) (br 78 (k 4 6 0x20e6e9a3110bac48b7a44d188c6515) (br 85 (br 204 (k 4 9 0x48eda5067a6ec04d14b468c1511) (br 211 (k 5 9 0xa09174d6ca979014beef8b22b63083a678b8b9079a98b5c622919113765e73) (k 6 12 0x20ab353497f1c45d3548eca4058d4f4dda091a1bea6c05119788ba6a91d9480a7a6ed052f25e2c8aa0297ddc82a2e88a2b6325691923829058a8dd8c87d37623b5))) (k 3 4 0x10545483c6517)))))))
(k 6 11 0x22ea0cbd2b46c1cc83e2e46404dd859334f5238bc652d132ba9a26a88ccf48d53603292aa2751b4a4659a32d2f632a4a03111118cc148c8ba589a2a690750c85a8f2f889118091b4ae730d))
(br 177
(br 152 (br 134 (k 5 10 0x1414149493f43cae2fcabb2c97c5a925351183aa429e5e87aaea3a9283d0c2b56264b4c51e0b51) (br 130 (k 5 9 0x65c7c234ada28b72355640aa6234a1cf652d116264a22dd) (br 136 (k 5 10 0x11b21e9692d5b8fe4a66a54c044b56e3fa86d1236dd0659cc8fa293b07) (k 6 13 0x15351d4110fb2b125eaa6a3a9a152a1c5e83010ab5151747d5380cd445c73a994745d568dc8c8ba8b2d1971f4ad2f53d27b3550e0329)))) (br 136 (k 4 7 0x4b497a8e8da7291c343665ea4a728ba5b07) (br 134 (k 4 6 0x5052342d51524a0a8f01) (k 6 16 0x1b31f10b52d5550e5eafa5a9fa8e839414b54987a3e47e6a4e53f4d62f0112d4f5a20fb7d15f5fab54d21f3d29aa0cb60329))))
(br 182
(br 162
(br 67
(k 6 11 0x324d90d13264682a1719262a8a929c9928c91982a170d0df3449cd04d99789cd04df85c041a2b394e65cbcdf86a0251e3210691c64bf2b70f34e0f11)
(br 57
(br 134 (k 4 6 0x19283cbc2c65f1142c4ba8f23) (k 6 12 0xa0ad2a5aab1742c97a171b2628fc3c5d4a3ce62e3543760ed191a1664c652d0d1664a9524d9838bf4b6024cd0b2b71746d2351e331112d44523989b251d2346d3f8ca3f05))
(br 187 (br 47 (k 5 10 0x13952e3296c5c37e2f2f42c2fe32a4a8634e0e80c448ca3e8dc144065e5f91182a170d) (br 17 (k 5 8 0x17e58c5d0b0d58ba171920283c448ca3e8dc14a69013265e2fe22406170d) (k 6 12 0x2fcb14b45887128cad3563296c5c6fa1e96a568fa372f20296c2c8ca92a189d838d546e031126288a328fa370514d324df9791137e0a466170d))) (br 47 (br 217 (k 5 7 0xc921682c652d25e9ca170d0df83a1b1122e6faf301) (br 227 (k 5 8 0x32485a6a82c652d2728ca170d2169ac04c690b37a6b11) (k 6 12 0x5fc5d3542c505358ba4659a17193248cc148c94ea18df838df80c448792faba0f0d0659ab1743d078c9494653942e1a4354309d37e969ac1e2242d1729cb53457937e039f))) (k 6 13 0x45d2b46d0b43c27365325414d62eafa4685c64689b264a330529a9ca0e85a470d2028ca1a3660f11)))))
(br 67
(k 6 11 0x20ea39bf0d46d010b72a636a9a1e51d6586a2b2f4d4658cb479474be1a8dc4451d0f4fd2f86a3e466a705)
(br 187 (k 5 10 0x6e9a31145d1922a96a0a8caad1b1415a65e16799a934743d3f4be0b0d11f4650d82a6b53) (br 57 (k 6 15 0x5f9a26eaac8b222cb20f1956ca69be812f6adf1c374d188a329d20a8cd4c1930f304b197a3251d2f56e2291c3497a7e8ba0f1b22e45c97c45154148ba7f1955868c45194e905466a6446364fe1b8b) (br 47 (br 217 (k 5 6 0xb2aac5be329d24682a335322a9aa228cc6c5f96597a0b0d) (br 227 (k 5 10 0x5048db791597888cbf32ab12f88a2a9d22a8cd4ca3a0e27e2297c344be231b) (br 237 (k 5 7 0x22d5b2ec55d53c5aac8aaa69d2225fa0a5765f0d22e8fa0f1b) (br 134 (k 4 7 0x28c83afca6a02b2a2aa3cbca3a5f05) (k 6 15 0x4551945c344dd88a2a45d478c91780919e190755c5fc5fa25d4c14e511daaac20a69234452732f55a04445159793f991073448bafc68cbd9988a2a9d22a4ea335312f48e0288a331b))))) (k 5 9 0x41d1713fa0aca4565eab12f55a04344dd2c6228aa7488c6c97a470d))))))
(br 187
(br 152 (br 130 (k 6 11 0xdd1bb191928ca23455bc8b9ba8caac29cbf649629d115444c965a322b5a32905cd9695967335268e4ae7e87a5f0d) (br 139 (k 5 7 0x25b0747cdd23e83a6aa1aa3011a254c5eb22b3ca57e4a52b19) (br 136 (k 6 11 0x4fd5750d4714739c1c56b45010cb29cb38c9a26ea74689a62cf5d51e3280ca4438d3589575f94334cdd97c3432d439f8a934e5f1b) (k 6 11 0x5b9a6a1c34b99a71b47c86a37151a22eacb50d1b8ca9a2a489344b11bec934d198694d46d0d50e032923335)))) (br 134 (k 5 12 0x28258b129ca92649a72f10197ab6aba8e2ee7e9c94956e668ca37110cb2b62282a330b) (br 136 (k 5 10 0xa1d2d055d5964cd434fd7f190b2cb63246557a1b449fa0f4918329cd137d4196a9b01) (br 130 (k 5 10 0x1c575534ad8fa368bb44a0a72dd0a09431f51d969ca3651d395b95b19) (k 6 12 0x46d2b43d0b1418ba1f35165354c95051f4fc2b4d55f947358ba171929aa3a6aa0a332d17ea88bf3572234551506eab389c9193edf48c97ea0b1aad53456932a6cb60329)))))
(br 197
(br 152
(br 67
(k 6 15 0x2a4d35ac9f5c622546524066aa9cfd232528a94d37e0b1f0dd889bf0f0cb4450191c1c2cc95a0ca332cbb5b8cb28cbb2a6f6415159aaa32f)
(br 47
(br 139 (k 6 16 0x23ca19ba8c92f9aaac5394c50d53558767311e3f93e4b17e97aa63996c4788f2b5566b15359e329aa868fa0c9334c809ba8b12645d6d1b) (k 6 10 0x46d23808b729d43869ba1dca5add5168cbc82a326ea031f1434aeaeb395759e5e26aa8cbf0691c3ca5a86464a5c4501919239a9114365f07))
(br 27 (br 57 (k 6 13 0x50c6ecd4d312954d354167e6fa3e97adc770a797a1e9712e3b86b1dd56499a645c5c3464622e2e1c54d325114365f07) (k 6 9 0x37d1f43c88a6a22e522d48b37d5197d5c23ccb9f9be8f8cb37e5eb71963757e8fc5c4bd2a8099707)) (br 17 (k 6 14 0x1624fb372928741534b5c453526a8fe0c47ccb5456e3fa6aa1cbd2308f59d96375015fa3f171970730ecb93f52d53b3a468f9512dd9759e5e50c8fcd4559171934e2e45d2f48e0e73) (br 57 (k 6 14 0x1295053554d0543cdf2369727ea5aa76748c8dc7c25ca7809ba50e1b2f232465ba2a47f234b7283196893550e03171114365e4662e12b112a28dc064707) (br 131 (k 3 4 0x2229525eabb2d01) (br 139 (k 5 10 0xb7659dd9723d054bd6727e2b4d6cd86928a5e4f9a6bf23280a531f) (br 91 (k 5 8 0x65d05719f9bf112ca5acab0ce8258ca4689bea693a2fe1b2f) (k 6 10 0x2a57b1fd1934c88acaa6a6a2fe5268d6b22cdf5465f5711bab93550e5e91e1cbd8fe8c9292a32fab9dca0a9ac1a6a17ea950d3597a4697)))))))))
(br 57
(k 6 12 0xd921e43cbf4d62e8f8bf8dc0443d1b80b749f93fcbafeafade87868a034317ed52868fce62eb3c6459e3311097e0d4165d6e5392f466cf0d12350632464b19a9334d52f88a1b07)
(br 47 (k 6 11 0x10f45d3d0bf2ca6acf62e283072b6a5c5e471917e50917809b264cd45a97e878cb4056717ea1c5c65c3e33290ad8fa5645e33051a28ca030d08ba0ecb2ce3268a92808a1cbe1b11) (br 27 (br 67 (k 5 9 0x13f56d5f2fd2b2369490b43e3286a235710d65a565991eb7126459a6a708dc8e3286a2307) (k 6 9 0x11f07d6587f47a5c47e824c916671a294a1a889dc8f91e23d96b709a9bacb8c8a6afe021ab194163f171418ca6a58a2286a5f07)) (br 17 (br 67 (k 5 11 0x8da522171f43e3286a23571a6a72568c8d1435018f94f9721686a3288d9c48e3286a2307) (k 6 10 0x11f2fc86a02971dc80a1a8ca3e47f6eb720294a3288d9c4cd23506329a8bf3465282a23170a38c90188a1b07)) (br 67 (k 6 11 0x68c7d2b14b97a1694a3687c0480c34b5a72afade4a5394d52b42eaeb396b87c6486a331123286a2307) (br 131 (k 4 9 0x48ecac49aaa0c653526a97c450d) (k 6 12 0x32d0d0bd1f16abf09ae5d969597e4795d37cd18fa5c94a1a889dc80a528ca23670bf34632536028891186adc27f575ac4cecb438ca6a17f01346524e60a275013462317))))))))
(br 67
(br 192
(br 162 (br 217 (k 5 11 0x3646ac64356332910f94abea6a8e5465e9ac04a6a4685c350721aaaacf11) (br 237 (k 5 10 0x4d447d4741e4685c6480ca48cc1497a1680c3480a1b11) (k 6 14 0xd12ae9ca362f60e9a9aa878cb59d0f85c64a6a7297a170d4a4a6a8e9792b9ac0498a1a56e0eb3c446c9353550b8c85d535394bd0b86a524655142d358095b41e23c7))) (k 6 11 0x414456a68f20a8aa7437e469fa2234e5f0d2231b0cb8c8b356ccb8693580ca497a1e247074150f4fd2f8692f8daa632e539f))
(br 207 (br 162 (k 6 14 0x3444fd47a097a64a0a9a9aa85c648c91965ca441e32a4a7297a170d15f94a5e2cea5c7d6f3364bcfd5f4bd0f85c045f9963648c95269d2cb14d60f11) (k 5 9 0xcb0d665a3c5ba326993f82a5f0d25f530cb4ae7e4ad15404cb97a3e83c6c8097e4659729)) (br 162 (br 237 (k 6 11 0x54495c2d350c94d54191ace59d0f85c6485a6a32d1b8cca45063e95a3305232a4a7297a1680c3483907b3ab711) (br 217 (k 6 11 0xdd32cd9256d10cdc7d966aa728dc648ca7297a170d232a892b4fd1f37d7985a6b012028c9a25f96765c44868b59be99d2cb14d62307) (k 6 14 0xc9364cb25687b442f2cb3551b4e63eb39053553d59e8e87c65072929ca3297a170d10fafa32a892f54d3f56c2bcacb3abf1f85a6b0115b8699646e028ca0f11))) (k 6 11 0xcb4ac80a0a97d4c88a2a82a74162b72a48d68a3e5d5118c887cd6032909aece7e4065e8fa0f1b1059fa46a3a1e0de5e2c4bf4f5674be0e1176b32d5b46ce70d))))
(br 192
(br 57 (br 152 (br 227 (k 5 9 0x4bd5b50d3f2869fa5eada0c2b236addd46e9a3492a707) (k 6 11 0x27e8ba5e4beea4bf6e5722e97a0c91a5f4922280a2a8da1b071968fa864a51bba8bda47174fd2f47d0648cd1a492345c8bcbe0fb30cb5d5a12b9534350659ca751e9246e0fdb)) (br 227 (k 5 7 0x4d485a6b1911943e0329414809358cc44b3a0f0d) (k 6 15 0x1394b48bcd4596729fa5a5e99241e462f323a08bf9a93d59e1719038cf4d5658912b4952ccbf29e03292330514b1bd358c9436894d80c443456e5390f47d2fb3a0f0d))) (k 6 14 0x157114152f45c8122a9d22f1b23280d4c465964a95a5fca483c348b857e0ea3c8ca743c65af6676971742e322f301254ad2fe52464ad2fcafb460a131a5a6b07406224bd5f43d6741e1b45))
(br 207
(br 37
(br 162 (k 6 14 0x55caba86ade5d6f4bc7757d6743c8fa57472868fc5c9aa5e4d4cb88a1b0712f47f2e47f4e42cdf47ece1ba80d0d1f8b8cba38919aa9ac6469997114360e73) (k 5 13 0x41d9759d471dcb725e7320468a7517111399074ae5e91c348bc6c809a225eb750ca3c659729))
(br 27
(br 162 (br 47 (k 6 11 0x34ca71de3e88a5f571018f97eb7a5eafadc8c96e9aabf4723280a2297c1c6591140686838a31dc932de3f17) (k 6 10 0x88b2cbf23e97a9c7715a6894e2c51e43d7e47cafc074eb723f470772fcd3a1a3f172462c62286a5f07)) (k 6 10 0x4bd6e4b8ee4368f4927e8fa5e8b95c8f8cb47d438ba8f3312f55a1a8dc1c50e5e46e3e879495d533a38cb50d1f8b88caad0d46e0e5f))
(br 162 (br 17 (k 6 12 0x4bc7747c8fb1eb7abe4167e32e5eb727e859be8fd9c4cece464dd2ff01a190b8fc5c65a3f471464d4b18892f80a1b07077ab90f4bd4ea3905254a35b97e20288d0c5196f1f8b9234bd114360e5f) (br 47 (k 6 11 0x2cc778fa2297d5c8fa22878d397a9c29d338ca6aafd1c68a32868a34f6025fadc4650b6597e16f01a1865c64d14063f17165504d58ca6a9786fd2d3588a1b07) (br 152 (k 5 9 0x1191968ba8632ece5721a832ce6fa3e8ba8f3314eb3d242c4cb88a322c61b07) (k 6 10 0x11f8bb448591f4d62f0109129da2a08a72fe032923e8cc14297196894d80c444bd6eb3a8e83c34466826c992504c941529435a20df0d8893516e4f60c41d469792b4129e027d)))) (br 17 (k 6 10 0x465972925eab12f41b42a4a675328e97c34a59970722e83c6c46e3e87933a38a1b2d1b8b89d23d0d46e0e5f) (br 47 (k 6 11 0x26b5795a872f59c5b8ee8dc7d0f0cb2ed6e20329434ef4708cd4d1f59d436591632ede8dc5c88a5a8ca024792f86a3707) (k 6 11 0x51d2f45c22d338ba6a97a47530a3c659643d4b80ca49f9be918a1e1d9797a8f0d12f5591e4be1b0725e8ba0f1b))))))
(br 202 (k 6 11 0xbf6aa471937488c1c88c341c9aab8c048f91268a0e45d2f54d2920b0d20f1bd286ecbc9ca5f051c94741caec5d114d6e247e4731) (br 152 (k 6 11 0x15d46e3280a1b294d423e83526a6535393051a5893f05147b29624f8dd20e9f596e31110f8091b445ba46e1a83cbc45a3723) (k 6 10 0x14f2945d0568907a8c650d0d548d358c8b186c4494a0eb8a6a47cbfc18d522f3d488b7545354654f01))))))))))))))))
  · exact (br 72
(br 110
(br 141
(br 136 (k 3 3 0x53c6fcad43) (br 152 (k 4 8 0x12558cd4a124cd129e6fa2e97b2523) (k 6 15 0x17f072965fc942cd4341d9d4948da4932495924f6f2b88c92d6c2d12c46894d514665459290b7d5b68234448e4a6453341c0983162a0cf6f2b89252f250d06d2d9)))
(br 85
(br 136 (k 5 9 0x83a5eb525ec92844bd925aa544c8f648d1e83a62b128c1fd92bf) (br 108 (k 6 13 0x3094e5d978ea35a0a5085fc95628f10647992990d1284999e84ccf52b4c65e29a46b457ecb1964ba8ea3) (br 88 (k 3 4 0x11e51cc499) (br 140 (k 5 8 0xd32558451a0e32ca3b0a4ac91966fa0e4f4bf28cc992b449e92a3aad44f566839966494699) (br 152 (k 4 5 0x1a47f1d48d14e26a2ac9) (k 6 15 0x1251492a5250491a494d21435260e96974a4d35256492f28c51b2532bc97db88990da50a4ac9b08cb5353d58464a6452ca32fcc9a8c945fc1eb2d10d2469322fc954ad9341))))))
(br 71 (br 136 (k 5 9 0x48d9b5ed5b1ed0b25e2fd513163292a6250d84b0a337d) (k 6 14 0x1610629a64a1756db08b529c17d275a8652f552539ac4f4df5a8ea62966539e4874cc64a117aa98de24a97997539aa8e264a12c6fa42eded9145598755056ad1)) (br 136 (k 0 0 0x0) (br 176 (k 4 7 0x794cc65412c45ab4531) (br 162 (k 6 15 0x4940425e98b8110b9e90f3f1e5326059217a99a8c6541284b10df64a0a0326a2a4a8d7e54566309947146897d45654f4a74cb4428e4a266ae38a9a978f6344b12f60e0cab32fd96d9) (k 5 12 0x5f91283b240debf5493e4194e4c8991ecbf5897ad90a35f96ad11435fd96314b55cc3f3660f19)))))))
(br 131
(br 104
(br 106
(k 4 6 0x2fcc12822c8f2b72a451e92b5)
(br 141 (k 5 9 0x246ada2abf2928aa8f4b282bca8f5916d50e96d6ab2c1af33108d5f942d9) (br 162 (k 6 11 0x91b646cd04792d4acc64a5a5e284ab2d64a2d4e2364b5a69a4390ca5a94b1e52f3a914464a956d1f92ac238a34979464793a539525598a99) (br 71 (k 4 7 0x8ca5a5a974464ba4506f166dea99a499) (br 85 (br 197 (k 5 10 0x52d7357d2310f9895197a87590eaa8d04a1c648cd957928315) (br 176 (k 4 8 0x995648d504a0d5c2257951d922291aa128371) (br 204 (k 4 9 0x4aedf23265655e54711a4ce9444932bcacb71) (k 6 15 0x14b635835e51551c50d254c519506eed99235ece65ee9e4be4f6f2b2a0f44c496fa095163632bca8e8af0c55d712eb626093225697dbe4bb52a648ce6a7a4fa7)))) (k 5 7 0x65afc5f996a921ea72d45194e629324ac7b59a74988b32d53b61))))))
(br 98 (k 6 8 0x8f5088f4cc641a519478b54b4898db043c81197f314e9258daa2c917e698bf4e8b54958553e8b11) (br 101 (k 6 11 0xa711954adc99304b509a6c8c69d232a4a628898226860d052731aac889191f5325093a5e8a6a85b345149495925953d989494f5316cc6c31b022a5b2d5) (br 89 (k 6 10 0x890ab23d524e94211e995ec642a4b5285564e9494968b11232508a11e53a47892afca18db641351bcb8b5c08f2c9) (br 80 (k 5 9 0xb712629d56464ab0c955b04d5c09193651126898c4519364f228d1ebf) (br 74 (k 4 5 0x111305190fac914632556a7) (br 71 (k 4 9 0x2a488ad4b107321d524f9624198b51956bf) (br 68 (k 5 9 0x8c90aab111324304a95593b19c08b545cf223f2545c9abf) (k 6 13 0x5fc6c832746c992388bf268ab318ee418b3250c93051b27662262bf6c9f455a3629c5f9f483058afd0f20db25a9838118e4b49182988bf549633d28a4e8c9558a9514591929d1924eaad7f19)))))))))
(br 104
(br 140
(br 146 (k 6 13 0x52c6f065974b59e97e5192aab12a6513d4ee7eab8b332cbf878c562e2f2917e65a975312a4397e9d9b29d2465b8eaac932264862c9232de968f) (br 111 (k 6 12 0x539966296629ccb5591ea2e745390665b26990ab23d7d4a4ba38943c28ab3696f4a66389053e868329ccb5591ec114b5dcbe32d1f3994552d77a7a777f) (br 96 (k 4 8 0x29cba4693265ca48f0b718c8d2d8b748e16ab) (br 101 (k 5 7 0xab23d2917d5595723652a2e243291e50ea64e9c45190e99) (k 6 16 0xab4a49d16632849c934192a8f88356d666746553ade8623eb7a993a5d1ec2dc7b398922ccb532aa64e9c46257f6756e8f079156a321d6e99)))))
(br 143
(br 53 (k 5 7 0x2fc9929ca928e3da4649ad44a5522b97ec90e6b3) (br 196 (k 5 12 0x10f545050f2829cc57364a5a0b4120a4cac28f4c45fa741948d5f8b72fcb382ca428d7ed5) (br 78 (k 0 0 0x0) (br 209 (k 5 9 0x1493654124e21d271d8a3c5ca43d95c659be48e4a730bf2d6524ca3c51926d5) (k 6 13 0x3368592729146398f665927452926ca6216649afca341432d7e9e8bf51a0a73948bf2ccae33abcae2651cd4d19325584afaf741a28691d496a0a5d283232651fbd1264a77ad5)))))
(br 152
(br 98 (k 4 6 0x1a48d07b37e96c94b50f) (br 91 (k 6 14 0x174cb14e59b7c87b0eb9a46a5cbca3d34c11b2a8c945a8724694b64a82174c182ca45499294d8453997530bf1e4b0c15234b4ba3a92d34a3c4ee7e8ba5e91a5b1b) (k 6 9 0x28eb524c82b243a8c9b08df46c96b2cba16a5d92aa496a0a479fc2fc8daccab518732ac9d65a343483eaacb52851ac1)))
(br 158 (k 6 10 0xa4a5ea3a4e99c14a8a674b2a32311b93a8f41252b8ac2ac8a916a6935499a0887d257158541564a93654325) (br 161 (k 6 16 0x65c27eab274d5a4aae6457994ac2a3a8377085d242dd6729f22bcca67e2cf295465f632a34f20b274ec4a446d46965454252d6a5655164894aaea8c5d5f53d27a08592a34b1be1f25) (br 164 (br 149 (k 6 10 0x4bddc8da9ca6a369dadc82a9757296df0d960d6f546962de0a91cbca0a4682a5e9dd1c5f99246e5b27) (k 5 8 0x97a8287a9c42d27359422a34b47b2c4be1ea0a46b315b545423591e2dc8f598b73047523d8abf)) (br 167 (k 5 6 0x37d4d25eabd44509923249956683250a15064ad9) (br 173 (k 5 8 0x4fd5754527282b8ac25053349d2bac9b24fe5325) (br 176 (k 5 8 0x325295654115158e9696a0aac84c993274a4b6d1e832b) (k 6 9 0x153998d99f923a2d4450dc46588f315175f89facccb2fe1f29129658cb508a347848eceb9a8d665bd295fd0482a469296d3254b4b6a225b5146ef22fcb55e505949272534d5b57946cdf51e832b))))))))))
(br 101
(br 140
(br 158 (k 6 13 0x32aa4549b2710a2d0d695a93a5e98a99304559415e6522ae992868b89117c5b0e999b351ce6a7dfc2f95357d3f39953a792943a4f252524e956df) (br 95 (k 5 7 0x161495111b26096a8f14e5aa748b8de53aacc4b3ab0a4b29) (br 165 (k 5 8 0x1566b2a65593b77156519cc919574f14753ec26fa4a88a1c3050e2ae9e95) (k 6 13 0xca98ad4a1324c10a14793a558a714e43a2c92d6c32d06b2304d9c8a8c4e9560496487228a4b610b5b0aa2989744c59389444c1ac8c590e91b272295))))
(br 143 (k 5 9 0x24ab4a82bf4c4b304aad48d4b4bf54ca45256150529314ca18a98e249f4eb24948e6c1) (br 152 (k 5 7 0x17ea7d4d6146c606a2c4a86a0ca494a8296a472b) (br 158 (k 4 9 0x990a5a82a992ca41415493a65134892864ad9) (br 98 (k 3 4 0x4452b30529) (br 146 (br 148 (k 5 9 0x2a34b504b0aa2c891243b2499192a0a1e5f89a2cb64c1) (k 6 11 0xb724e99a16b528a6aaa4bd10f2fc7d549322a4b32dd42d904aaac73a8a36858ab05a218df4554d1b9f855a17415851126843d64a8d2cc6c910b55a36c1)) (k 4 6 0x3058117e27592609416ca5349)))))))
(br 140 (br 89 (k 5 7 0x9e92ab70a329d32df13b2511f1116e929434951e23c8b5196abf) (br 95 (k 6 11 0x1890d92d53a7116e1d93a399576116e8f1464e917948b75592b28c832ad1f2516a4fafea1a4a1463690f6125325398ae16caba4ac92355647b04604a2cfd3a34c8b49d1e2755711) (k 5 12 0x7323c9f82b9cc8b53a9e958c18f91ea31465ba4a60cf460a542dd326f98279))) (br 98 (k 6 12 0x994e93146e4ac90bf34d5951d62968b1988c5d858517f2517e928e46f8bf92cc592494b14ee57291538f88fafd0f4b53194a3695b042fd2334d1e324a14c53b11) (k 5 10 0xb72a4d30b13256e519828b0b70e659aa6965b11e6a9ac6c992494959492998d6c94a632b)))))))
(br 57
(br 67
(br 101 (k 6 12 0x4b622b52f4a72dd29127545334a64a4c63283a1ac90c94646911e611256a4c9665bb444491e4293a35546538a75f966d90892154e46d0d4b9325e87143546c1) (br 110 (k 5 10 0xa72a445906c92f51f2fcb325e839bf450b12d8d649cd33d8df85a3c5997e3260f1b) (br 104 (k 6 12 0x535255cd0f37d4749c28c9347d3c28ca79d8d61ad263d91707085a9d461ad271f0a98396e47926bf06aac4b52a5461bd160f615a16a34691e3255b494834c84d1dd4eb3) (k 6 13 0xa3aef5b62c97e5d4f47c988c0d261ab689a16b819287146469c354e132b324d12418b34786490a2691eb33052b0712f49c92ced5b838b323260a2e3e4ec4b11692c1c5b0ce6b23e1a18264c1e36bf))))
(br 104 (br 131 (k 6 11 0x4191649956790a9458e25991e418cb23c714e926bf15695028ce40d30471468c111aa9254ba2ccc12dd32a3) (k 6 12 0x6b54aa26096ecb1058ba1ebf16eb31664799648d462a60a32c835fc3451a62dd05ba0e86358ee28d66444a089f435fc642ce8e2cda337a46274bf4989728c932656f1f)) (br 96 (k 6 12 0x2a42d8d6a32ac5489922c832ad4e4792b0705b1ac8b5fc7c2ad1b5fc345f93141d9296b2c2729ea9c4f1ee3298996234b50a72d96aab83a3ec5) (br 108 (k 6 13 0x4e90a44952b326486a3282b24bd0219c54113a47c4632237074a6629e94b1ac5b66d3b46e4a16c6b22e3e5461abf146429124e90d6491a4cb2c5e90a4491a18471548b364932dd) (br 100 (k 6 11 0x12f6592f538a71c52a255660a2cb5f9bb250b75986b1dc65415965fc348284eadd7f1906e2792a5f92f2fc95268bf3190f504492d4f307) (k 6 11 0x375411c44650723d8a5ea1b112821c6623084fa8c9520e65a1a464659297445196992f622a918a23262cc4711855329))))))
(br 52
(br 67
(br 110 (k 4 9 0x8950992549625fc346ca231b0b15d90a8f) (br 104 (br 106 (k 4 6 0x2fc88c3c83a3f2d4143e977165424a93319) (k 6 12 0x28c5092a5a9622a51e4449923caf450d95664a8c8b147d4c2a34d444c122271b693b42d0644507306b648cc95050f928c1265970d0ee4191e598b73057e2659729)) (br 101 (k 6 13 0xd52d4309494654238aa2c910d6497a47a373111b64a248d837c354546d926a913114a4509295a9aa991312248d5a90a0fab728cb54e90d4cb64868bf47a52c1) (br 131 (k 5 12 0xb14ea2c5491a6a97a5a962d320c931aa469255497a2256264acc2fd6264a544591b35566a1) (k 6 11 0x304d50c145860a2c3b318d6499062644cb645b9463db256617e47c44c9305430d272888b723c55c6723cb750b557f19)))))
(br 104
(br 106 (k 5 9 0x8b25c509565187120d2eb516aa8a24a4aa2948e2c125499) (br 96 (k 4 8 0x32d572b263291468f1570747c549126ca530d) (br 136 (k 5 11 0x98a0e3594341cbfb79ba4b8ddbeaac3668296a626ec6c8cd14979470d) (k 6 13 0x12946c4b92a64942448ab09a23d5f659baa9324890a355a3647a54ba12aa31fca11165b942518fea923c9212ea9254b538dd428d6e1bacb548a35991f465762a58a99))))
(br 110 (k 5 10 0x5996ad924aa08a2388c2c922499156869b24793311222a1) (br 98 (k 6 12 0x82308e2c94645588caa46bbea8a3891e8dc445fa242ac9d46c8f88a72948e23ca642a4b548d0f928b52ad1183a3ec1) (br 101 (k 6 14 0x10721a2764a98aa4d5224142ab2751b92a0e8fa62504bf4161ac9264a885f947410c55114461929129e89d23e62d9092cc45a9c4615493244ca4495318dafaa985d2fca38686f51c5d9491ec1) (br 131 (k 6 16 0x9abf1e44457ea9234b520cd52f44eb2499304891b22a57e8f166275925a9aa4ca54329528d97a6a99235582a1) (k 6 14 0x131224c1324549aa888bf648a928d824c9122dc8d224d53049947c340e298afd52469aa1aabf5a97a449924cc646496a16abf8c886afcb5889aa4ca54146972ad056a8a9324c18684cc64c14c63ea1)))))))
(br 47
(br 67
(br 110 (k 5 11 0xc936414e4ca8d666596a2d591255765fc34658cb5a8a95da3c509416ca624c6231b) (br 104 (br 78 (k 4 7 0x37c650b0c63f91ab529ca9127659aabf) (br 106 (k 4 8 0x28d6e5fa84b320a50a1ea925499) (k 6 10 0x2dc7f2fcbb1923aad4359063d9965996e5da3c53932264953288d2651e57c8343cbf2bca422546599260c28d08f2256a3c9d4c95088d1345d0ba7d1d55227b1948cc943d330d))) (br 95 (k 6 13 0x2848d91ac1354b70d9508e23c906449762ed5220cbb608831bca764c1c1762bd5d82284893049519c536aa0e4ad4b5bc641343f98d421352918d4ecb) (br 89 (k 5 7 0x324d92842a5aa888614454164885265b2193811e5430d) (br 101 (k 6 14 0x28b24d52d531132711928911b64c441129d23d7a0c71923d6a2f592a110a3193a4696a9491e4c9295193e2d54e5db6429c9f319190b75749c6737d1e5da52c1) (k 5 12 0x1bd0f21a47a3637ae687a8c631ac7b22c5b916d3))))))
(br 104
(br 78 (k 4 6 0x1aa950e233afc3791e79099838ce8b9aaa3) (br 76 (k 5 8 0x65adc3c9764a996ab0d68f8f665aa45489e36976b30c183a3e65966a3) (br 84 (k 6 11 0x15479558de5d1d415cab224792e8a0aad299c9828d17e51a528fa54175393051a8b02c87eab5bd0718cb71ecba175393051a8f) (k 6 9 0x4791a4aaac60aec49adc2dd766c96a124d9255823ca848b8558ca8d4460e3390720f1f5ba8c5a94623542b3))))
(br 96 (k 6 10 0x156839aa2bafc1156316d113257f0d47c2b8a3868892648d5591ecb1320792dc1d561e51e41e36c5) (br 108 (k 6 12 0x6b4f50528c1748d979462563bc360a35b2d19196479430708dc9542888e29e88dc956d4f60e988a1275298c8288ea46992a14461abf0b52661a266361e505234a92651edd) (br 148 (k 4 5 0xbf314308bf38b2c30a2499) (br 100 (k 6 12 0x3752a604bb978f22dd7e22443110bb558a29893b5117e3cd044349a44aa22fccb4ea841ae5e3ca0a6124a1861a71) (k 6 9 0x1bb391e42fd076a91a5ec6438942308711d4bd88aa4508c2629ba2f4518f2a188a245190a4793a5d95299)))))))
(br 42
(br 67
(br 148 (k 6 10 0x99464d9026a8d4e3b8a747906494b735499599414151913656d11254353149d92304d9829258ca5acb) (br 106 (k 6 10 0x2a4a183c65392c425e4a2849726897264e2146a12249726506d10a12c4893449a46489344e2304b12264a41afc8c912429b24c97acb) (br 141 (k 5 12 0x86a624c4b150453a85b260c1c41e6260cac435b260afc9593d4950d6ca62dd1b22de62cb1bb11) (br 134 (br 96 (k 4 7 0x538d63d976d10facb176bf) (k 6 12 0x2a4176bf54c4454a645a91a05a878b275235424cb64389464b8751f4dd17505548b544892aa51a1d511185422ed32d11424a892a8cb74bd05598a92cdba264a16597ec9)) (br 169 (k 5 8 0x151325414654d03dc7da28c858aed4b5f8d1364996594b1ee0e8f) (br 162 (k 6 12 0x12556592285323cb44a0b64b0a4a6fc65110a36897a5084cb45525885ea339129c8d6c8cb88a3c5f99658875689196492588924565a22f6326c9232c4d94d45d47a2257) (k 6 11 0x2fcb31b22a4ee50b44235763da16dd0d6419a63d97e598c126511659ba1ba50aa49968d846ca22344b32fe4a6e8b38c8a8932d14446ec66c37d)))))))
(br 157
(k 6 14 0x11112f4f54e4a9424657e465661328320e3b97e9568864aa4a16eaac689662dcb2aa2c12157e97a7b0d0d95053d83a8688c6c41ca38ca723648522483b04bd5f9a2d5119629a329)
(br 147
(k 6 12 0x48e72d10d568d049ca82c10d14f57950982b88d5a8a82d913d83a4a608c1264d16ac64264c94a8711568db257e3752597c44869a262a3329)
(br 167
(br 37 (k 5 8 0x414689824ca3c929076585fb25baab1ba9ea4a83c6c5a982325665fc34444c15fa0e68996d5) (br 17 (k 6 13 0x10512537d076493249507505824f5a2265978caac174bd44552449826c9328f2629ea4a83c6c2a5a25a92a6493260c346c97a4c982d5) (br 27 (k 6 11 0x444549322647522da260a3c41d1937d924c8bf32d821dccb3744d68aac6c860d0d7b34e6288c6c325056e94e26525599821935725ca75fc3468996d5) (k 6 11 0x88aa49912642952444d55e91a4cb6465b04196954bc79414bf5592f4163686b24469924c91132556d1))))
(br 177
(br 37 (k 6 11 0x12a9ea0acb41c6091f4c50d6cafc60a22c50cb558ca94a3620e1a2563e25e6fa3eb795a0ed10ca47956dd) (br 7 (k 6 10 0x23e8394e6b1742ecf468a1a166c9234995591e951a3050a76c9822ad92bf282285514c5416c8cb3158232cc1182c594886b2cc53762225c95284992cc6eaada237) (br 27 (k 6 11 0x15150449542a8a62a0b646598b2908f9c86a24854b2c952e8e24c9aad1252479aa34556c112b41e5e3c8d141e9711) (k 5 8 0x9cb45411933118a4e4d568ca46f92e27976c10d62849f29d7e82b643589e4352b11))))
(br 187 (br 17 (k 6 11 0xa741c869566aafd4b233050b34a8cb8294347d7f9720a3557e4523f150ab4a51b648e26fcbc34506628ee8f877598894ad96838ab1825eb557e4b) (br 7 (k 6 12 0x1110c937e5e5fa0b0d29651a5e82c6c869a259927290951152f1e5052fd929a926ab1a265b54868ee8392a5091f6e8d1598a3156952726cc159616ad52ad7e4b) (br 27 (k 6 12 0x12544432c655f97b50d5f43cd397a0b0d1ba86a4a3060f1b192a08c950932159b0cc5414645999739265a260aac659326c9828c8c16291f1dcb368ca4222a11c4bd3057e68996d5) (k 6 11 0x12b4947747d0743441a848fb744bc954161a559aab321eaf9ba96897278ab4a9464c60acb21a344c12f5aa30556bf)))) (k 6 11 0xdd32cbf099339276711c498cbab9dc64a32869425f9ba265a29712b4c51f6898a929a321596b71a2509ba3757e4a5971717a62982689322cd2a196ab46d9307)))))))
(br 37
(br 67
(br 110 (k 6 11 0xa0b65193442656a648a3588a332d765497f0d0bb2d4a96450f2fe1b6112742c63c890a2ca3c5fa0f1b) (br 101 (br 96 (k 3 5 0x9916a51c351b14729) (k 6 12 0x23296ad4d54a496886ad48f274a31663298a8428493a5e99d8450d153a264a18690d4953145636495514c652c906f5856a5f8a12656e59b442dcbf508a14a48f112975a8b74e932d9)) (br 104 (k 6 13 0x1623596e3d9768f0631c4c92c44b9beb749e56831dc5a992589825dc1c3b91e35c7c608e2478d65d906bf12620d32548ae2dca96a8a99491eb3) (br 131 (k 5 8 0x3241c516359a6a10a16c962889192dcd38685bb65196a91eb3) (k 6 11 0xb722c116a127cb514cb76a93a20d1f19069d5daa55c7b88957565279291e979462842eaa56e24a9da36b708b4aa4a35976c11768f20d7f0d)))))
(br 104
(br 131 (k 5 9 0x13a50956791746b0de5b95660942bf16a4c99255a543f98a4c8992dd1b1c88a254baa3) (br 143 (k 4 7 0x8f4a4d514436547a19be97e8c599266b) (br 140 (k 5 9 0x5d966d514749d3ba1adc42e86c128695b7c598ee3557e47c445f91f39) (k 6 11 0x2cc7723c2e93a47a0a51b2cbf0a93152e4451b4bd3b37d6e2cc59ddd3ba386a933413252d4164f2b0b586b745a97625475414c954947318c9628bf1dc8f2ccd1b2d6f31))))
(br 110 (k 5 11 0xab2f4790c555a1a8db24992a454cc48f13264c642661a47a36d9) (br 98 (k 5 10 0x24a41988c238b25190c92748f92a3283c4438a22992528d956c1) (br 101 (k 6 11 0x24a86aa4892645aa222fd3da0a1e16b0d82b645e9b3310bd549124b53329111156a1144714a911435312e92f3589d13ea92ec971c57e82b242ec8f28d528588f318e2c1) (br 131 (k 5 9 0x16e5193a4cb64c9254c11b2648ad92a60a32d52f438b257ea1) (k 6 11 0xc13244e97a174752f55244833b54a32dc572ad420e2d515d292ad8264c6454932648c116ec95f88f99c2715d472dc7718264afd430d)))))))
(br 32
(br 67
(br 110 (k 5 9 0xd90b15196a2157665851b454153d665fc3492a726ca624c6231b) (br 104 (br 78 (k 4 7 0xcb0fea8953311974736497) (k 6 12 0x2cc91aec6342c6b1ec958b78f91a366a226632234a747911324af4524a8c8a347d4c508a3588cb2fd2e3048d2c532174b51c52554c345997e539825887d5492b291464b92a54932d5)) (br 101 (br 96 (k 4 7 0x9944492a2295a631b24a6fc3529) (k 6 13 0x2fca75091b191641322c91aa18caf47117a8da25314a4494974148ccc53a0b29d185658690d495318d9254c652c9059644a75099294850adca329cb54e8a14f50743532d9)) (k 6 15 0x22c830e254b4c6997619516106699169d23c2c5a63d9171b53c1c1926cc6c3da3cd583acc2542152a591944d4585d298b618283aecc63590669898a8f3315264d0446d3c649b2b55985aacd430d))))
(br 157
(br 110 (k 4 8 0x1074aa5e5197eab1665f96b0d2871b) (br 134 (k 4 9 0x4bca4a829996a9292a41afc9797ed1) (k 6 10 0x2ae62928ab8cafc236d93260eb322294a862fe3217f19959663046554d4546e0ec50ab274d546e0e28c37afd2fa1a7a41d1b54c9d4a66212a4baac9d132d54a656d1)))
(br 147
(br 130
(k 3 5 0xc93452b374689bb19)
(br 151
(k 4 6 0xb353d070b29eb443461add1b325)
(br 158
(k 3 4 0x12932cc5232a0a46d1)
(br 95 (k 5 7 0x13ad12245eaa46596e4b8e2c916a99b043590659976d9) (br 53 (k 2 2 0x314dd) (br 179 (k 4 9 0x2759237a544a8fc5d12bb51a26ea5cd9) (br 46 (k 2 2 0x304d1) (br 193 (k 3 3 0x29c839b2b3) (br 74 (br 200 (k 3 4 0x324a1304d1) (k 6 13 0xe4c91ba8ca3f47152648a4609a23f182949a31b1966e9a2970fe374d1a39455ecb58df245993c6a91ea38522647e2d50f4ba37bb111305926a8ea1d47115d1b4ceb438932549a260a539f)) (k 2 3 0xd1314dd))))))))))
(br 167 (br 27 (k 6 11 0x2842ecde1c8a9264ba18a9935646d113948da3310bd4c91250c443a9a2549325eb64538a75597665b045f489494a122d56495078da1ac9) (br 7 (k 6 9 0x34434d325d0ba688c660d1c689194c5826cc8c2fc5d3558335132265a2608996cc44374c53c8ba2752a2ae5e5fa0ac9) (k 6 11 0x2f4bb232a1132a91966f93283b2447d7e6584915d1b62b0432e7ecb8bf5d91ed90063388ea3a2e3b85719c773586119c471dd4745ede1b4a228e0ed1))) (br 177 (br 7 (k 6 14 0xb70b741e62288e2a0b2499284869bad920e62b044ac443b8a235ade83b445f9a259a362649727cb386929444d1328c5344993051e6a8cb2fcb3344dd4355637) (br 17 (k 6 10 0x32d0734464a5218c6b689b2344bb2f0d1358bb3d13d65a3e5992b47da22cc77869ba95112509a26090730592bf21a8f9ba16671355a305) (k 6 13 0x4fd2f4f487cc547192609426ac7cb311e6ac1c5a932889b260966839425fc3464a22c51052fd56dd15643485c7d2b41d96268b3389bad1))) (k 6 11 0xd9345110d14c52b658d12eca32cc762fcd124ca46e8c183a4b1b12f4149f658d6838955997f0d0995494212a45975a1167471664cadda26088b113311776118541284c164aac509a24c982d5))))))
(br 27
(br 67
(br 110 (k 6 10 0xb12cc41566658955d8752656a28d2f47d07588855fc345f9625196623576659113da168f28298a2257d931b) (br 101 (br 106 (k 4 7 0x1d48916632a114750b6499) (k 6 11 0x132d12f492b2442e4a8cb6483c453d1b2889a2175116092a48cb54653236579595930d11a9a8a38c919bda4e28c7b238d98596e8f192989b24353153e231b0f6318fe47d478c919938635ba1729)) (br 104 (br 106 (k 4 9 0x49aa4992c47b2ccbb25c49566a3) (k 6 11 0x15258932bb1ec3dacca317656c5329d4628d1e2fc8f2bd142328297ebb1ed1f5317e598a324cbf478c92bca4499072feda2cc7741c4dad8c92b34143e4a16c305170f2fd4f0d)) (br 95 (k 6 14 0x43d4f4592669a5525182bb4eca71932b0f2448a76c9523548f2ed8264c1c2dd2919516599271f1825b8a125c9f255aa948bb2cd1f19) (br 80 (k 5 9 0x6ca8c8b1463da3d1b4350f08b1ec6b86876434ae6a8d944636b3) (k 6 16 0x1193249311ed343c20b495b54f56c4d29e1a4a52a3667a1b25ac348f4a66221e64c1e4a3252995a3e1526a959415926cc3632b3))))))
(br 157
(k 6 10 0x1072cca7095599ba1dcb368dd44c5295998a68cf43560e95cbc192ab46cd583d2c6e8b73048586a52284d1328ae284d111ac15591917ad9224d1305aabf)
(br 147
(br 130 (k 4 6 0x1a264c346c9ab1f4ac689bb19) (br 151 (k 3 6 0xcb4f4c534483b7525) (br 158 (k 4 7 0x5f98a60c643057e65b652923287a46d1) (br 95 (k 5 9 0x6590a60c35291b268a526508d549828f1426892a60b544286b54a523250f58d82ab) (k 6 13 0xa1314d13746e98a6591f68a0e305293589e2a4c930483a3ed14a776324c123ed1d68a1344c132529cf8a1304c5347229512a6898b83)))))
(br 177
(br 104 (k 6 13 0x57354ab20a41ea22ac7f18e865ba16cb0c94adb45b966509324ad6c52e3e9ea5683d24559aa4d176499325496683a1a7108f54926559424c966dd) (k 6 13 0x1512a341184710e243592a08a212acb308f24493329142829074357e08d508a238afc5d4150b65882a3d0d46ca16eb641acbb2ad7e124ab23d9662b0464907a590d3765e374f311))
(br 197
(br 187 (k 6 13 0x34511192196c95093241ccb688bf60aac4657e49597290c92d4d9599ba689962dc99a86cb5f95f43e5e32c8537e0b0d2be699ba4969651a5e82c6c304d11c4955f996d5) (k 6 14 0x2fc5d93ecb0cb9fa968f8609a29528d3d4161646cd543457c7a5f5708f2fd2e33e1c6c982a71925153d91a868d8c997c1c24d1e8d9ab17))
(br 207
(br 167 (br 139 (k 2 2 0x2acd5) (br 131 (k 5 7 0x599929534a64cbc4994e6b09245942790b33f94ea3) (k 6 14 0x10d354ab17fa721a6a95612a82c8d2f3bd5c2ada25d99629a3e358ab5f93d2fd6650d5b19783d38cb47f0e571568d91ea71a2458d1464d9306fa32d4347))) (k 6 11 0xd14444a90f34e5e828cb2ed7f0d54c34656928d1254c93060f1b23e8ca1a688b732d7f2910768a829584698ad198a5228cdf8c982ab05dc7d7e8396642d96d5))
(br 217
(br 167 (k 6 14 0x345110c250a62142951e4a32fe2232d2b2fda260aac55d4c2b35122c7568a224c9115bd536c8bf60a3c4967298a231b0b3549b25a992608dd688a75fc3425d175f996d5) (k 6 9 0xb32965dafc8da1a92b2caca0aa59259fabe3452597cac6e8d54a9465fb062ad1b3569697c1c4be1a4165232dab1f))
(br 227 (br 187 (k 6 13 0xa1314d13743061a2b8b3948d1559aa950d14ae442ad1b3552b83236949566aa8c458d65d9294d4d5658d52dd0755afc86b4a949aa252c9559be8dcbc8685f9672b689ba4a4d58f868ca6622fe3305) (k 6 11 0x184d14443ba0e53931445965997eab0b35d916559964f479bd93d416168f1ba538a3415664ad7f0d1a29890b6c8c542d8288c6c5f996d5)) (br 187 (br 106 (k 4 9 0xb341c8fa0e95a9628cd65d956bf1426c932cb) (br 85 (k 6 11 0x79308792ee62a0b24991051348918592a10dd2560e3b9662dd7e15754932b89465a974b765b4451854b257ec1) (k 6 13 0x14146441d966eb451102bcac7765a3215c77689664acbb32c575f8d132ca44acb72cc776898a4c5ba324c13660e92c6c324b51e4a12659160cc14a8dd57cd343e5e3460a24cd32eca1b2d7f0d))) (br 106 (k 4 6 0xd12645e93283996d920ec1) (br 134 (k 4 8 0x4a9469ea0ab31665a992d130460eae9594ebf) (k 6 11 0x61345112c28585b2ed269190bb7a3c3450747d4c17f11549422545d4bc79414bf6494b48d2f18b311665fc653d2af2b6887919685a8cbf60aac57e569e9592b2a352d3d838c13264b1b))))))))))))
(br 67
(br 110
(br 141 (k 5 6 0x21b414e45893d509074f682d91624d5933117e95a6311) (br 71 (k 6 13 0x1bc234999a8de2e926d90308923c8e25a8faa92557649b445496a2d495689331917685b16be93142ec311) (k 5 10 0x266a2d150519196d90a321566658955d8d1464a92656a125468fe54a16a306568a65622157f0d)))
(br 104
(br 148
(br 150 (k 3 4 0x1ac5168d19) (k 6 11 0xaecad1f51c4e8a95aa174b15149d934125c5b952a8992a0a4ebf2f2b0ab6624b358692255619e8a942e5698c14538d6418d55997f0f0996a8bf29d8213b57658cb6f8b39673f43e4b19))
(br 106 (k 6 12 0x139142368e23a92a4ec643fa162749a42d06389e44e9643f8e285a248782d175255a8958292ea90a143e8eac92699) (br 134 (br 135 (k 4 9 0x14e8b2fcb320c6b20e7b5ec60a0e5fa5f3b) (br 130 (k 4 8 0x143895d561304cb37d2f) (k 6 10 0xcb2b25491a4b97e4cd049cb024e6f251ec2ac858ade82c924a1c4a942e222dca942e82235915f5410c2a1a88a998c8c3782ec8a3e134a7b397e2657532cdf41eb24e67b19))) (br 78 (k 5 12 0x9731a8f8df1942c858fe46ad464a8ca1216a72a44b91eb108d1fd964988d2a51ebf) (br 169 (k 5 9 0x5646fab325177190d95463e98851496322eca93587b42d19b7a0e8f) (br 176 (k 4 8 0x44495d442dd2757d6a1ad319697e4c60a8f) (k 6 12 0x28cb307791926bb1766b14659c2c7b16a6f8ce5d87d549461b351494a8cac659be8395149e4b49256a4a4b594445a93319328a491e95a7ab74647f2a4920d946a3293c8cc944488a3caf45)))))))
(br 101 (br 96 (k 5 9 0x92c64bf1199a919a3d857d4443651a2e9922ec7d4cc34afa4a86a4e85c6c46a3293a1729) (br 108 (k 6 10 0x53912b5234850bf2d61a2b9192d4bf6aa3647a8422cb5509122c94e09e338b231a85115ba7450a7a83a1a99) (br 100 (k 6 12 0x4c4144612d4c6184512fc9a5dd848ca4a5a9777d08899632a494995a4b4505947d3a1c6f230acb0d29286a4a98c6cb0a568ca4a496a228a6329) (k 5 10 0x2b296a22b54a4d524a83a1a1d49913a47af43a93a309124c8b2d58ca62a1)))) (br 95 (br 140 (k 5 9 0x5db04b71121acb322d424ab546a88b5ba7455cb760a4a6aca42cd52609428f) (k 6 13 0x53c608d347aec5bcec2692a9294f1b08988a622c65264cac2c8f2449115484449a3191e5de548da965d90c5d6c87923c832ed821bca764c1c5a8de434b741cc145906599271f)) (br 80 (k 6 10 0x3d8d69591669c3445a74379a71b1a63da3c60495a173f16279869074ad2547d196a864c1d2b49636b3) (k 6 15 0x10516f194444cb64919a687ac44c9464ad1f5bb241e48b4acbb644834944d868c98d854c65aa21e8c9a70d296969a71b2754e2a459b64b13051e192b33052b07))))))
(br 157
(br 110 (k 5 8 0x1665a97f0d0df41d2a979465faac92a0e2fe871b) (br 104 (k 6 11 0x41cc42fd498cd0c5fd6d4f1dcb325e3b97f0d16e48c832dd46c19669e97e97cac60d46ba84192b8d28c6f2257e2ad535146546cd5a592d4565f07) (br 98 (k 4 6 0xc94a44c8ab60c6488925608caa2a3707) (k 6 10 0x28d3d4bc32529306be69a82879434349d14260b54ab8cafc4e952649326086130512264d53052a1838170c22d7f9715b5faec79508a0c349d46cab13a559354f07))))
(br 147
(br 130
(k 4 7 0x86b64c923ed13752b1aa689bb19)
(br 151
(k 5 8 0xc94e551364a7a1e5264669c3468cf45261add1b325)
(br 158 (k 4 6 0xa0942d9216c14a4305398c8cb8fa56d1) (br 95 (k 6 13 0x1192226e91aa92248693aae92e8d8b72151b25d42288e2c90dd88862b8a36a089d32d1b374e21e542d94a44191e2469d388712d5aa2ad965bb442d46d43cd9b1a6638992c1) (br 179 (k 5 11 0x314a7434dd1565d89d2a4ab29c7e2a4a13045241f6a31455b44c145eba3592e95) (br 193 (k 3 5 0x1071668394e3051f59) (br 74 (br 200 (k 3 4 0x324a1304d1) (br 207 (k 4 8 0x22246aa499232acb2495a0e8fb4462b0529) (k 6 11 0x2a5291baacb2483a32a130423e5665a0e8fb444c9823468e144d34b87f8df244c9826893c68982949ac50523ab8609b4bb25ef6304a15aa1e99eec6498247da3ad))) (k 4 8 0xa116583ab647906d1314dd))))))))
(br 167 (br 7 (br 104 (k 6 12 0x10d609ab232a691d1c35a164ac445d18cc928e2e9ba64a646a90725e228b9052fd92ab0471ae0e3b92e93) (k 6 13 0x1e5190ab2f622a92225097654a64142ab434714a8ba978c53ca0a1c57ec911f5f8a132511265ba284a78388d65b646598ac1)) (br 104 (k 5 10 0x1466711d4745c771662ea0a519444b87e338ae3b9ac598ce238eea3a2f6f0d61bd4707) (k 6 10 0xba2fc452f622a90a34bcdd88a2423e225da644352a97a0a5fb245e8cb9fb2e355762fd1ed923286a0e2645f946ab46d8ac1))) (k 6 11 0x18268a523044c916d12ecbc8fa0e25d076598a5383bb467a6b1114f4993058a4ad3d659ba4c52b47da29505bb6542355a2314b760afc86a3e6e846aacb3284a91ad6f145a305)))))))))))))

theorem main : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1.H4 := by
  intro c p hlo hhi hc hp hq hsym hr hb
  have hpv : p = 115 := by omega
  subst hpv
  obtain ⟨F, hF, hmem⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl
  · exact use [(114, true), (123, false), (115, false), (116, false), (117, false), (118, false), (113, false), (124, false), (125, false), (112, false), (126, false), (127, false), (129, true), (97, false), (109, false), (103, true), (102, false), (107, false), (132, false), (87, false), (82, true), (122, false), (121, false), (120, false), (119, false)] hsym (closedAll).1 (by decide) (by decide) hr hb (by
      intro q hq'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
      rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
      · have hcell : c 130 = 0 := hmem (130, 0) (by decide)
        simp [hcell]
      · have hcell : c 98 = 1 := hmem (98, 1) (by decide)
        simp [hcell]
      · have hcell : c 110 = 1 := hmem (110, 1) (by decide)
        simp [hcell]
      · have hcell : c 104 = 0 := hmem (104, 0) (by decide)
        simp [hcell]
      · have hcell : c 103 = 1 := hmem (103, 1) (by decide)
        simp [hcell]
      · have hcell : c 108 = 1 := hmem (108, 1) (by decide)
        simp [hcell]
      · have hcell : c 133 = 1 := hmem (133, 1) (by decide)
        simp [hcell]
      · have hcell : c 88 = 1 := hmem (88, 1) (by decide)
        simp [hcell]
      · have hcell : c 83 = 0 := hmem (83, 0) (by decide)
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
  · exact use [(114, true), (123, false), (115, false), (116, false), (117, false), (118, false), (113, false), (124, false), (125, false), (112, false), (126, false), (127, false), (129, true), (97, false), (109, false), (103, true), (102, false), (107, false), (132, false), (87, false), (82, false), (137, false), (142, true), (122, false), (121, false), (120, false), (119, false)] hsym (closedAll).2 (by decide) (by decide) hr hb (by
      intro q hq'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
      rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
      · have hcell : c 130 = 0 := hmem (130, 0) (by decide)
        simp [hcell]
      · have hcell : c 98 = 1 := hmem (98, 1) (by decide)
        simp [hcell]
      · have hcell : c 110 = 1 := hmem (110, 1) (by decide)
        simp [hcell]
      · have hcell : c 104 = 0 := hmem (104, 0) (by decide)
        simp [hcell]
      · have hcell : c 103 = 1 := hmem (103, 1) (by decide)
        simp [hcell]
      · have hcell : c 108 = 1 := hmem (108, 1) (by decide)
        simp [hcell]
      · have hcell : c 133 = 1 := hmem (133, 1) (by decide)
        simp [hcell]
      · have hcell : c 88 = 1 := hmem (88, 1) (by decide)
        simp [hcell]
      · have hcell : c 83 = 1 := hmem (83, 1) (by decide)
        simp [hcell]
      · have hcell : c 138 = 1 := hmem (138, 1) (by decide)
        simp [hcell]
      · have hcell : c 143 = 0 := hmem (143, 0) (by decide)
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

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H4

theorem omaChildProof3 : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1.H4 := OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H4.main

end

theorem OMA.solution : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1.H1 :=
  OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1.main _root_.omaChildProof0 _root_.omaChildProof1 _root_.omaChildProof2 _root_.omaChildProof3
